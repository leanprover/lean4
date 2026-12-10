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
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
lean_object* l_Nat_Big_ofUInt64(uint64_t);
lean_object* l_Nat_Big_toDecimal(lean_object*);
uint64_t lean_int32_to_int64(uint32_t);
uint64_t lean_int64_of_nat(lean_object*);
uint8_t lean_int64_dec_lt(uint64_t, uint64_t);
size_t lean_sarray_size(lean_object*);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint32_t lean_usize_to_uint32(size_t);
extern lean_object* l_System_Platform_numBits;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_uint32_land(uint32_t, uint32_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint32_t lean_uint32_lor(uint32_t, uint32_t);
uint64_t l_Nat_Big_low64(lean_object*);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
uint8_t lean_uint64_to_uint8(uint64_t);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t l_Nat_Big_cmp(lean_object*, lean_object*);
uint32_t lean_uint64_to_uint32(uint64_t);
size_t lean_uint64_to_usize(uint64_t);
lean_object* l_Nat_Big_add(lean_object*, lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
size_t lean_usize_shift_left(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_byte_array_shrink(lean_object*, lean_object*);
uint8_t lean_uint64_dec_le(uint64_t, uint64_t);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
lean_object* l_Nat_Big_divMod(lean_object*, lean_object*);
lean_object* l_Nat_Big_mul(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
uint64_t lean_uint8_to_uint64(uint8_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Nat_Big_ofDigitsDC(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_Big_sub(lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint64_t lean_uint64_log2(uint64_t);
lean_object* l_Nat_Big_shiftLeft(lean_object*, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_empty_byte_array(lean_object*);
uint64_t lean_uint64_land(uint64_t, uint64_t);
size_t l_Nat_Big_trailingZeros(lean_object*);
lean_object* l_Nat_Big_lor(lean_object*, lean_object*);
uint16_t lean_uint64_to_uint16(uint64_t);
lean_object* l_Nat_Big_shiftRight(lean_object*, size_t);
lean_object* l_Nat_Big_gcd(lean_object*, lean_object*);
size_t lean_usize_mod(size_t, size_t);
lean_object* l_Nat_Big_xor(lean_object*, lean_object*);
size_t l_Nat_Big_log2(lean_object*);
lean_object* l_Nat_Big_powMod(lean_object*, lean_object*, lean_object*);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Nat_Big_pow(lean_object*, size_t);
size_t lean_usize_div(size_t, size_t);
lean_object* l_Nat_Big_land(lean_object*, lean_object*);
uint8_t lean_is_scalar(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isScalar___boxed(lean_object*);
size_t lean_unbox(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_unbox___boxed(lean_object*);
lean_object* lean_box(size_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_box___boxed(lean_object*);
uint8_t lean_is_scalar(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isScalarInt___boxed(lean_object*);
size_t lean_unbox(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_unboxInt___boxed(lean_object*);
lean_object* lean_int64_to_int_sint(uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofSmallInt64___boxed(lean_object*);
lean_object* lean_bignum_panic_exponent_too_big(uint8_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_exponentTooBig___boxed(lean_object*);
lean_object* lean_bignum_panic_invalid_numeral(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_invalidNumeral___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Nat_Big_Runtime_scalarToInt64(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_scalarToInt64___boxed(lean_object*);
LEAN_EXPORT size_t l_Nat_Big_Runtime_maxSmallNat;
LEAN_EXPORT uint64_t l_Nat_Big_Runtime_smallIntBound;
LEAN_EXPORT size_t l_Nat_Big_Runtime_uintMax;
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_one___redArg();
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_one___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_one(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_toBigNat(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_toBigNat___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofBigNat(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofBigNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_isNegBig(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isNegBig___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_toBigInt(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_toBigInt___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofIntMag(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofIntMag___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofBigInt(lean_object*);
LEAN_EXPORT lean_object* lean_big_usize_to_nat(size_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigUSizeToNat___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_big_uint64_to_nat(uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigUInt64ToNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_digitsFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_digitsFrom___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_of_decimal(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_of_decimal(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_scanDigits(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_scanDigits___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_collectDigits(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_collectDigits___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_digitsToNat(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_digitsToNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_string_slice_to_nat(lean_object*);
LEAN_EXPORT lean_object* lean_decode_decimal_lit(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_to_decimal(lean_object*);
LEAN_EXPORT lean_object* lean_big_size_t_to_int(size_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigSizeTToInt___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_big_int64_to_int(uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigInt64ToInt___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_big_int_to_int(uint32_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigIntToInt___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_succ(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_nat_overflow_mul(size_t, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natOverflowMul___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_isZero(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isZero___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_div(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_div_exact(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_mod(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_nat_big_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_nat_big_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natLe___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_nat_big_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_land(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_lor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_xor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_pow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_powmod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l_Nat_Big_Runtime_gcdUSize(size_t, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_gcdUSize___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_gcd(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Nat_Big_Runtime_log2USize(size_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_log2USize___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_log2(lean_object*);
LEAN_EXPORT size_t lean_bignum_nat_size_in_bytes(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natSizeInBytes___boxed(lean_object*);
LEAN_EXPORT size_t l_Nat_Big_Runtime_trailingZerosUSize(size_t);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_trailingZerosUSize___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_nat_trailing_zeros(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_trailing_zeros(lean_object*);
LEAN_EXPORT lean_object* lean_big_int_to_nat(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intBinop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intBinop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_neg(lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_div(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_div_exact(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_mod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_ediv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_bignum_int_big_emod(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_intCmp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intCmp___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_int_big_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_int_big_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intLe___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_int_big_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_bignum_int_big_nonneg(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intNonneg___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_bignum_uint8_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint8OfBigNat___boxed(lean_object*);
LEAN_EXPORT uint16_t lean_bignum_uint16_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint16OfBigNat___boxed(lean_object*);
LEAN_EXPORT uint32_t lean_bignum_uint32_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint32OfBigNat___boxed(lean_object*);
LEAN_EXPORT uint64_t lean_bignum_uint64_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint64OfBigNat___boxed(lean_object*);
LEAN_EXPORT size_t lean_bignum_usize_of_big_nat(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_usizeOfBigNat___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Nat_Big_Runtime_low64Int(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_low64Int___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_bignum_int8_of_big_int(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int8OfBigInt___boxed(lean_object*);
LEAN_EXPORT uint16_t lean_bignum_int16_of_big_int(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int16OfBigInt___boxed(lean_object*);
LEAN_EXPORT uint32_t lean_bignum_int32_of_big_int(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int32OfBigInt___boxed(lean_object*);
LEAN_EXPORT uint64_t lean_bignum_int64_of_big_int(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int64OfBigInt___boxed(lean_object*);
LEAN_EXPORT size_t lean_bignum_isize_of_big_int(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isizeOfBigInt___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isScalar___boxed(lean_object* v_n_2_){
_start:
{
uint8_t v_res_3_; lean_object* v_r_4_; 
v_res_3_ = lean_is_scalar(v_n_2_);
lean_dec(v_n_2_);
v_r_4_ = lean_box(v_res_3_);
return v_r_4_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_unbox___boxed(lean_object* v_n_6_){
_start:
{
size_t v_res_7_; lean_object* v_r_8_; 
v_res_7_ = lean_unbox(v_n_6_);
lean_dec(v_n_6_);
v_r_8_ = lean_box_usize(v_res_7_);
return v_r_8_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_box___boxed(lean_object* v_n_10_){
_start:
{
size_t v_n_boxed_11_; lean_object* v_res_12_; 
v_n_boxed_11_ = lean_unbox_usize(v_n_10_);
lean_dec(v_n_10_);
v_res_12_ = lean_box(v_n_boxed_11_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isScalarInt___boxed(lean_object* v_n_14_){
_start:
{
uint8_t v_res_15_; lean_object* v_r_16_; 
v_res_15_ = lean_is_scalar(v_n_14_);
lean_dec(v_n_14_);
v_r_16_ = lean_box(v_res_15_);
return v_r_16_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_unboxInt___boxed(lean_object* v_n_18_){
_start:
{
size_t v_res_19_; lean_object* v_r_20_; 
v_res_19_ = lean_unbox(v_n_18_);
lean_dec(v_n_18_);
v_r_20_ = lean_box_usize(v_res_19_);
return v_r_20_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofSmallInt64___boxed(lean_object* v_n_22_){
_start:
{
uint64_t v_n_boxed_23_; lean_object* v_res_24_; 
v_n_boxed_23_ = lean_unbox_uint64(v_n_22_);
lean_dec_ref(v_n_22_);
v_res_24_ = lean_int64_to_int_sint(v_n_boxed_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_exponentTooBig___boxed(lean_object* v_op_26_){
_start:
{
uint8_t v_op_boxed_27_; lean_object* v_res_28_; 
v_op_boxed_27_ = lean_unbox(v_op_26_);
v_res_28_ = lean_bignum_panic_exponent_too_big(v_op_boxed_27_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_invalidNumeral___boxed(lean_object* v_u_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = lean_bignum_panic_invalid_numeral(v_u_30_);
return v_res_31_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_Runtime_scalarToInt64(lean_object* v_n_32_){
_start:
{
size_t v___x_33_; uint32_t v_v_34_; lean_object* v___x_35_; lean_object* v___x_36_; uint8_t v___x_37_; 
v___x_33_ = lean_unbox(v_n_32_);
v_v_34_ = lean_usize_to_uint32(v___x_33_);
v___x_35_ = l_System_Platform_numBits;
v___x_36_ = lean_unsigned_to_nat(64u);
v___x_37_ = lean_nat_dec_eq(v___x_35_, v___x_36_);
if (v___x_37_ == 0)
{
uint32_t v___x_38_; uint32_t v___x_39_; uint32_t v___x_40_; uint8_t v___x_41_; 
v___x_38_ = 1073741824;
v___x_39_ = lean_uint32_land(v_v_34_, v___x_38_);
v___x_40_ = 0;
v___x_41_ = lean_uint32_dec_eq(v___x_39_, v___x_40_);
if (v___x_41_ == 0)
{
uint32_t v___x_42_; uint32_t v___x_43_; uint64_t v___x_44_; 
v___x_42_ = 2147483648;
v___x_43_ = lean_uint32_lor(v_v_34_, v___x_42_);
v___x_44_ = lean_int32_to_int64(v___x_43_);
return v___x_44_;
}
else
{
uint64_t v___x_45_; 
v___x_45_ = lean_int32_to_int64(v_v_34_);
return v___x_45_;
}
}
else
{
uint64_t v___x_46_; 
v___x_46_ = lean_int32_to_int64(v_v_34_);
return v___x_46_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_scalarToInt64___boxed(lean_object* v_n_47_){
_start:
{
uint64_t v_res_48_; lean_object* v_r_49_; 
v_res_48_ = l_Nat_Big_Runtime_scalarToInt64(v_n_47_);
lean_dec(v_n_47_);
v_r_49_ = lean_box_uint64(v_res_48_);
return v_r_49_;
}
}
static size_t _init_l_Nat_Big_Runtime_maxSmallNat(void){
_start:
{
size_t v___x_50_; size_t v___x_51_; size_t v___x_52_; 
v___x_50_ = ((size_t)1ULL);
v___x_51_ = ((size_t)18446744073709551615ULL);
v___x_52_ = lean_usize_shift_right(v___x_51_, v___x_50_);
return v___x_52_;
}
}
static uint64_t _init_l_Nat_Big_Runtime_smallIntBound(void){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; 
v___x_53_ = l_System_Platform_numBits;
v___x_54_ = lean_unsigned_to_nat(64u);
v___x_55_ = lean_nat_dec_eq(v___x_53_, v___x_54_);
if (v___x_55_ == 0)
{
uint64_t v___x_56_; 
v___x_56_ = 1073741824ULL;
return v___x_56_;
}
else
{
uint64_t v___x_57_; 
v___x_57_ = 2147483648ULL;
return v___x_57_;
}
}
}
static size_t _init_l_Nat_Big_Runtime_uintMax(void){
_start:
{
size_t v___x_58_; 
v___x_58_ = ((size_t)4294967295ULL);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_one___redArg(){
_start:
{
uint64_t v___x_60_; lean_object* v___x_61_; 
v___x_60_ = 1ULL;
v___x_61_ = l_Nat_Big_ofUInt64(v___x_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_one___redArg___boxed(lean_object* v___dummy_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = l_Nat_Big_Runtime_one___redArg();
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_one(lean_object* v_x_64_){
_start:
{
uint64_t v___x_65_; lean_object* v___x_66_; 
v___x_65_ = 1ULL;
v___x_66_ = l_Nat_Big_ofUInt64(v___x_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_toBigNat(lean_object* v_n_67_){
_start:
{
uint8_t v___x_68_; 
v___x_68_ = lean_is_scalar(v_n_67_);
if (v___x_68_ == 0)
{
lean_inc(v_n_67_);
return v_n_67_;
}
else
{
size_t v___x_69_; uint64_t v___x_70_; lean_object* v___x_71_; 
v___x_69_ = lean_unbox(v_n_67_);
v___x_70_ = lean_usize_to_uint64(v___x_69_);
v___x_71_ = l_Nat_Big_ofUInt64(v___x_70_);
return v___x_71_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_toBigNat___boxed(lean_object* v_n_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = l_Nat_Big_Runtime_toBigNat(v_n_72_);
lean_dec(v_n_72_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofBigNat(lean_object* v_m_74_){
_start:
{
size_t v___x_75_; size_t v___x_76_; size_t v___x_77_; size_t v___x_78_; uint8_t v___x_79_; 
v___x_75_ = lean_sarray_size(v_m_74_);
v___x_76_ = ((size_t)3ULL);
v___x_77_ = lean_usize_shift_right(v___x_75_, v___x_76_);
v___x_78_ = ((size_t)1ULL);
v___x_79_ = lean_usize_dec_le(v___x_77_, v___x_78_);
if (v___x_79_ == 0)
{
lean_inc_ref(v_m_74_);
return v_m_74_;
}
else
{
uint64_t v_v_80_; size_t v___x_81_; size_t v___x_82_; uint64_t v___x_83_; uint8_t v___x_84_; 
v_v_80_ = l_Nat_Big_low64(v_m_74_);
v___x_81_ = ((size_t)18446744073709551615ULL);
v___x_82_ = lean_usize_shift_right(v___x_81_, v___x_78_);
v___x_83_ = lean_usize_to_uint64(v___x_82_);
v___x_84_ = lean_uint64_dec_le(v_v_80_, v___x_83_);
if (v___x_84_ == 0)
{
lean_inc_ref(v_m_74_);
return v_m_74_;
}
else
{
size_t v___x_85_; lean_object* v___x_86_; 
v___x_85_ = lean_uint64_to_usize(v_v_80_);
v___x_86_ = lean_box(v___x_85_);
return v___x_86_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofBigNat___boxed(lean_object* v_m_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l_Nat_Big_Runtime_ofBigNat(v_m_87_);
lean_dec_ref(v_m_87_);
return v_res_88_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_isNegBig(lean_object* v_b_89_){
_start:
{
size_t v___x_90_; size_t v___x_91_; size_t v___x_92_; size_t v___x_93_; uint8_t v___x_94_; 
v___x_90_ = lean_sarray_size(v_b_89_);
v___x_91_ = ((size_t)7ULL);
v___x_92_ = lean_usize_land(v___x_90_, v___x_91_);
v___x_93_ = ((size_t)1ULL);
v___x_94_ = lean_usize_dec_eq(v___x_92_, v___x_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isNegBig___boxed(lean_object* v_b_95_){
_start:
{
uint8_t v_res_96_; lean_object* v_r_97_; 
v_res_96_ = l_Nat_Big_Runtime_isNegBig(v_b_95_);
lean_dec_ref(v_b_95_);
v_r_97_ = lean_box(v_res_96_);
return v_r_97_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_toBigInt(lean_object* v_i_98_){
_start:
{
uint8_t v___x_99_; uint32_t v___y_101_; 
v___x_99_ = lean_is_scalar(v_i_98_);
if (v___x_99_ == 0)
{
size_t v___x_112_; size_t v___x_113_; size_t v___x_114_; size_t v___x_115_; uint8_t v___x_116_; lean_object* v___x_117_; 
v___x_112_ = lean_sarray_size(v_i_98_);
v___x_113_ = ((size_t)7ULL);
v___x_114_ = lean_usize_land(v___x_112_, v___x_113_);
v___x_115_ = ((size_t)1ULL);
v___x_116_ = lean_usize_dec_eq(v___x_114_, v___x_115_);
lean_inc(v_i_98_);
v___x_117_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_117_, 0, v_i_98_);
lean_ctor_set_uint8(v___x_117_, sizeof(void*)*1, v___x_116_);
return v___x_117_;
}
else
{
size_t v___x_118_; uint32_t v_v_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; 
v___x_118_ = lean_unbox(v_i_98_);
v_v_119_ = lean_usize_to_uint32(v___x_118_);
v___x_120_ = l_System_Platform_numBits;
v___x_121_ = lean_unsigned_to_nat(64u);
v___x_122_ = lean_nat_dec_eq(v___x_120_, v___x_121_);
if (v___x_122_ == 0)
{
uint32_t v___x_123_; uint32_t v___x_124_; uint32_t v___x_125_; uint8_t v___x_126_; 
v___x_123_ = 1073741824;
v___x_124_ = lean_uint32_land(v_v_119_, v___x_123_);
v___x_125_ = 0;
v___x_126_ = lean_uint32_dec_eq(v___x_124_, v___x_125_);
if (v___x_126_ == 0)
{
uint32_t v___x_127_; uint32_t v___x_128_; 
v___x_127_ = 2147483648;
v___x_128_ = lean_uint32_lor(v_v_119_, v___x_127_);
v___y_101_ = v___x_128_;
goto v___jp_100_;
}
else
{
v___y_101_ = v_v_119_;
goto v___jp_100_;
}
}
else
{
v___y_101_ = v_v_119_;
goto v___jp_100_;
}
}
v___jp_100_:
{
uint64_t v___x_102_; lean_object* v___x_103_; uint64_t v___x_104_; uint8_t v___x_105_; 
v___x_102_ = lean_int32_to_int64(v___y_101_);
v___x_103_ = lean_unsigned_to_nat(0u);
v___x_104_ = lean_int64_of_nat(v___x_103_);
v___x_105_ = lean_int64_dec_lt(v___x_102_, v___x_104_);
if (v___x_105_ == 0)
{
lean_object* v___x_106_; lean_object* v___x_107_; 
v___x_106_ = l_Nat_Big_ofUInt64(v___x_102_);
v___x_107_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_107_, 0, v___x_106_);
lean_ctor_set_uint8(v___x_107_, sizeof(void*)*1, v___x_105_);
return v___x_107_;
}
else
{
uint64_t v___x_108_; uint64_t v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_108_ = 0ULL;
v___x_109_ = lean_uint64_sub(v___x_108_, v___x_102_);
v___x_110_ = l_Nat_Big_ofUInt64(v___x_109_);
v___x_111_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_111_, 0, v___x_110_);
lean_ctor_set_uint8(v___x_111_, sizeof(void*)*1, v___x_99_);
return v___x_111_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_toBigInt___boxed(lean_object* v_i_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_Nat_Big_Runtime_toBigInt(v_i_129_);
lean_dec(v_i_129_);
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofIntMag(uint8_t v_neg_131_, lean_object* v_m_132_){
_start:
{
lean_object* v___y_134_; size_t v___x_137_; size_t v___x_138_; size_t v_n_139_; size_t v___x_148_; uint8_t v___x_149_; 
v___x_137_ = lean_sarray_size(v_m_132_);
v___x_138_ = ((size_t)3ULL);
v_n_139_ = lean_usize_shift_right(v___x_137_, v___x_138_);
v___x_148_ = ((size_t)1ULL);
v___x_149_ = lean_usize_dec_le(v_n_139_, v___x_148_);
if (v___x_149_ == 0)
{
goto v___jp_140_;
}
else
{
uint64_t v_v_150_; uint8_t v___y_152_; uint64_t v___y_158_; uint64_t v___y_161_; 
v_v_150_ = l_Nat_Big_low64(v_m_132_);
if (v_neg_131_ == 0)
{
lean_object* v___x_163_; lean_object* v___x_164_; uint8_t v___x_165_; 
v___x_163_ = l_System_Platform_numBits;
v___x_164_ = lean_unsigned_to_nat(64u);
v___x_165_ = lean_nat_dec_eq(v___x_163_, v___x_164_);
if (v___x_165_ == 0)
{
uint64_t v___x_166_; 
v___x_166_ = 1073741824ULL;
v___y_161_ = v___x_166_;
goto v___jp_160_;
}
else
{
uint64_t v___x_167_; 
v___x_167_ = 2147483648ULL;
v___y_161_ = v___x_167_;
goto v___jp_160_;
}
}
else
{
lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v___x_168_ = l_System_Platform_numBits;
v___x_169_ = lean_unsigned_to_nat(64u);
v___x_170_ = lean_nat_dec_eq(v___x_168_, v___x_169_);
if (v___x_170_ == 0)
{
uint64_t v___x_171_; 
v___x_171_ = 1073741824ULL;
v___y_158_ = v___x_171_;
goto v___jp_157_;
}
else
{
uint64_t v___x_172_; 
v___x_172_ = 2147483648ULL;
v___y_158_ = v___x_172_;
goto v___jp_157_;
}
}
v___jp_151_:
{
if (v___y_152_ == 0)
{
goto v___jp_140_;
}
else
{
lean_dec_ref(v_m_132_);
if (v_neg_131_ == 0)
{
lean_object* v___x_153_; 
v___x_153_ = lean_int64_to_int_sint(v_v_150_);
return v___x_153_;
}
else
{
uint64_t v___x_154_; uint64_t v___x_155_; lean_object* v___x_156_; 
v___x_154_ = 0ULL;
v___x_155_ = lean_uint64_sub(v___x_154_, v_v_150_);
v___x_156_ = lean_int64_to_int_sint(v___x_155_);
return v___x_156_;
}
}
}
v___jp_157_:
{
uint8_t v___x_159_; 
v___x_159_ = lean_uint64_dec_le(v_v_150_, v___y_158_);
v___y_152_ = v___x_159_;
goto v___jp_151_;
}
v___jp_160_:
{
uint8_t v___x_162_; 
v___x_162_ = lean_uint64_dec_lt(v_v_150_, v___y_161_);
v___y_152_ = v___x_162_;
goto v___jp_151_;
}
}
v___jp_133_:
{
if (v_neg_131_ == 0)
{
return v___y_134_;
}
else
{
uint8_t v___x_135_; lean_object* v___x_136_; 
v___x_135_ = 1;
v___x_136_ = lean_byte_array_push(v___y_134_, v___x_135_);
return v___x_136_;
}
}
v___jp_140_:
{
size_t v___x_141_; size_t v___x_142_; size_t v___x_143_; uint8_t v___x_144_; 
v___x_141_ = ((size_t)7ULL);
v___x_142_ = lean_usize_land(v___x_137_, v___x_141_);
v___x_143_ = ((size_t)0ULL);
v___x_144_ = lean_usize_dec_eq(v___x_142_, v___x_143_);
if (v___x_144_ == 0)
{
size_t v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_145_ = lean_usize_shift_left(v_n_139_, v___x_138_);
v___x_146_ = lean_usize_to_nat(v___x_145_);
v___x_147_ = lean_byte_array_shrink(v_m_132_, v___x_146_);
lean_dec(v___x_146_);
v___y_134_ = v___x_147_;
goto v___jp_133_;
}
else
{
v___y_134_ = v_m_132_;
goto v___jp_133_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofIntMag___boxed(lean_object* v_neg_173_, lean_object* v_m_174_){
_start:
{
uint8_t v_neg_boxed_175_; lean_object* v_res_176_; 
v_neg_boxed_175_ = lean_unbox(v_neg_173_);
v_res_176_ = l_Nat_Big_Runtime_ofIntMag(v_neg_boxed_175_, v_m_174_);
return v_res_176_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofBigInt(lean_object* v_x_177_){
_start:
{
uint8_t v_isNeg_178_; lean_object* v_mag_179_; lean_object* v___x_180_; 
v_isNeg_178_ = lean_ctor_get_uint8(v_x_177_, sizeof(void*)*1);
v_mag_179_ = lean_ctor_get(v_x_177_, 0);
lean_inc_ref(v_mag_179_);
lean_dec_ref(v_x_177_);
v___x_180_ = l_Nat_Big_Runtime_ofIntMag(v_isNeg_178_, v_mag_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* lean_big_usize_to_nat(size_t v_n_181_){
_start:
{
size_t v___x_182_; size_t v___x_183_; size_t v___x_184_; uint8_t v___x_185_; 
v___x_182_ = ((size_t)1ULL);
v___x_183_ = ((size_t)18446744073709551615ULL);
v___x_184_ = lean_usize_shift_right(v___x_183_, v___x_182_);
v___x_185_ = lean_usize_dec_le(v_n_181_, v___x_184_);
if (v___x_185_ == 0)
{
uint64_t v___x_186_; lean_object* v___x_187_; 
v___x_186_ = lean_usize_to_uint64(v_n_181_);
v___x_187_ = l_Nat_Big_ofUInt64(v___x_186_);
return v___x_187_;
}
else
{
lean_object* v___x_188_; 
v___x_188_ = lean_box(v_n_181_);
return v___x_188_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigUSizeToNat___boxed(lean_object* v_n_189_){
_start:
{
size_t v_n_boxed_190_; lean_object* v_res_191_; 
v_n_boxed_190_ = lean_unbox_usize(v_n_189_);
lean_dec(v_n_189_);
v_res_191_ = lean_big_usize_to_nat(v_n_boxed_190_);
return v_res_191_;
}
}
LEAN_EXPORT lean_object* lean_big_uint64_to_nat(uint64_t v_n_192_){
_start:
{
size_t v___x_193_; size_t v___x_194_; size_t v___x_195_; uint64_t v___x_196_; uint8_t v___x_197_; 
v___x_193_ = ((size_t)1ULL);
v___x_194_ = ((size_t)18446744073709551615ULL);
v___x_195_ = lean_usize_shift_right(v___x_194_, v___x_193_);
v___x_196_ = lean_usize_to_uint64(v___x_195_);
v___x_197_ = lean_uint64_dec_le(v_n_192_, v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; 
v___x_198_ = l_Nat_Big_ofUInt64(v_n_192_);
return v___x_198_;
}
else
{
size_t v___x_199_; lean_object* v___x_200_; 
v___x_199_ = lean_uint64_to_usize(v_n_192_);
v___x_200_ = lean_box(v___x_199_);
return v___x_200_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigUInt64ToNat___boxed(lean_object* v_n_201_){
_start:
{
uint64_t v_n_boxed_202_; lean_object* v_res_203_; 
v_n_boxed_202_ = lean_unbox_uint64(v_n_201_);
lean_dec_ref(v_n_201_);
v_res_203_ = lean_big_uint64_to_nat(v_n_boxed_202_);
return v_res_203_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_digitsFrom(lean_object* v_b_204_, lean_object* v_i_205_){
_start:
{
lean_object* v___x_206_; uint8_t v___x_207_; 
v___x_206_ = lean_byte_array_size(v_b_204_);
v___x_207_ = lean_nat_dec_lt(v_i_205_, v___x_206_);
if (v___x_207_ == 0)
{
uint8_t v___x_208_; 
lean_dec(v_i_205_);
v___x_208_ = 1;
return v___x_208_;
}
else
{
uint8_t v___x_209_; uint8_t v___x_210_; uint8_t v___x_211_; 
v___x_209_ = 48;
v___x_210_ = lean_byte_array_fget(v_b_204_, v_i_205_);
v___x_211_ = lean_uint8_dec_le(v___x_209_, v___x_210_);
if (v___x_211_ == 0)
{
lean_dec(v_i_205_);
return v___x_211_;
}
else
{
uint8_t v___x_212_; uint8_t v___x_213_; 
v___x_212_ = 57;
v___x_213_ = lean_uint8_dec_le(v___x_210_, v___x_212_);
if (v___x_213_ == 0)
{
lean_dec(v_i_205_);
return v___x_213_;
}
else
{
lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_214_ = lean_unsigned_to_nat(1u);
v___x_215_ = lean_nat_add(v_i_205_, v___x_214_);
lean_dec(v_i_205_);
v_i_205_ = v___x_215_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_digitsFrom___boxed(lean_object* v_b_217_, lean_object* v_i_218_){
_start:
{
uint8_t v_res_219_; lean_object* v_r_220_; 
v_res_219_ = l_Nat_Big_Runtime_digitsFrom(v_b_217_, v_i_218_);
lean_dec_ref(v_b_217_);
v_r_220_ = lean_box(v_res_219_);
return v_r_220_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_of_decimal(lean_object* v_s_221_){
_start:
{
lean_object* v_b_225_; lean_object* v___x_226_; lean_object* v___x_227_; uint8_t v___x_228_; 
v_b_225_ = lean_string_to_utf8(v_s_221_);
v___x_226_ = lean_unsigned_to_nat(0u);
v___x_227_ = lean_byte_array_size(v_b_225_);
v___x_228_ = lean_nat_dec_lt(v___x_226_, v___x_227_);
if (v___x_228_ == 0)
{
lean_dec_ref(v_b_225_);
goto v___jp_222_;
}
else
{
uint8_t v___x_229_; 
v___x_229_ = l_Nat_Big_Runtime_digitsFrom(v_b_225_, v___x_226_);
if (v___x_229_ == 0)
{
lean_dec_ref(v_b_225_);
goto v___jp_222_;
}
else
{
lean_object* v___x_230_; size_t v___x_231_; size_t v___x_232_; size_t v___x_233_; size_t v___x_234_; uint8_t v___x_235_; 
v___x_230_ = l_Nat_Big_ofDigitsDC(v_b_225_, v___x_226_, v___x_227_);
lean_dec_ref(v_b_225_);
v___x_231_ = lean_sarray_size(v___x_230_);
v___x_232_ = ((size_t)3ULL);
v___x_233_ = lean_usize_shift_right(v___x_231_, v___x_232_);
v___x_234_ = ((size_t)1ULL);
v___x_235_ = lean_usize_dec_le(v___x_233_, v___x_234_);
if (v___x_235_ == 0)
{
return v___x_230_;
}
else
{
uint64_t v_v_236_; size_t v___x_237_; size_t v___x_238_; uint64_t v___x_239_; uint8_t v___x_240_; 
v_v_236_ = l_Nat_Big_low64(v___x_230_);
v___x_237_ = ((size_t)18446744073709551615ULL);
v___x_238_ = lean_usize_shift_right(v___x_237_, v___x_234_);
v___x_239_ = lean_usize_to_uint64(v___x_238_);
v___x_240_ = lean_uint64_dec_le(v_v_236_, v___x_239_);
if (v___x_240_ == 0)
{
return v___x_230_;
}
else
{
size_t v___x_241_; lean_object* v___x_242_; 
lean_dec_ref(v___x_230_);
v___x_241_ = lean_uint64_to_usize(v_v_236_);
v___x_242_ = lean_box(v___x_241_);
return v___x_242_;
}
}
}
}
v___jp_222_:
{
lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_223_ = lean_box(0);
v___x_224_ = lean_bignum_panic_invalid_numeral(v___x_223_);
return v___x_224_;
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_of_decimal(lean_object* v_s_243_){
_start:
{
lean_object* v_b_248_; lean_object* v___x_249_; lean_object* v___x_250_; uint8_t v___y_252_; lean_object* v___y_253_; uint8_t v___x_259_; 
v_b_248_ = lean_string_to_utf8(v_s_243_);
v___x_249_ = lean_unsigned_to_nat(0u);
v___x_250_ = lean_byte_array_size(v_b_248_);
v___x_259_ = lean_nat_dec_lt(v___x_249_, v___x_250_);
if (v___x_259_ == 0)
{
v___y_252_ = v___x_259_;
v___y_253_ = v___x_249_;
goto v___jp_251_;
}
else
{
uint8_t v___x_260_; uint8_t v___x_261_; uint8_t v___x_262_; 
v___x_260_ = lean_byte_array_fget(v_b_248_, v___x_249_);
v___x_261_ = 45;
v___x_262_ = lean_uint8_dec_eq(v___x_260_, v___x_261_);
if (v___x_262_ == 0)
{
v___y_252_ = v___x_262_;
v___y_253_ = v___x_249_;
goto v___jp_251_;
}
else
{
lean_object* v___x_263_; 
v___x_263_ = lean_unsigned_to_nat(1u);
v___y_252_ = v___x_262_;
v___y_253_ = v___x_263_;
goto v___jp_251_;
}
}
v___jp_244_:
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_245_ = lean_box(0);
v___x_246_ = lean_bignum_panic_invalid_numeral(v___x_245_);
v___x_247_ = lean_nat_to_int(v___x_246_);
return v___x_247_;
}
v___jp_251_:
{
uint8_t v___x_254_; 
v___x_254_ = lean_nat_dec_lt(v___y_253_, v___x_250_);
if (v___x_254_ == 0)
{
lean_dec(v___y_253_);
lean_dec_ref(v_b_248_);
goto v___jp_244_;
}
else
{
uint8_t v___x_255_; 
lean_inc(v___y_253_);
v___x_255_ = l_Nat_Big_Runtime_digitsFrom(v_b_248_, v___y_253_);
if (v___x_255_ == 0)
{
lean_dec(v___y_253_);
lean_dec_ref(v_b_248_);
goto v___jp_244_;
}
else
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_256_ = lean_nat_sub(v___x_250_, v___y_253_);
v___x_257_ = l_Nat_Big_ofDigitsDC(v_b_248_, v___y_253_, v___x_256_);
lean_dec(v___x_256_);
lean_dec_ref(v_b_248_);
v___x_258_ = l_Nat_Big_Runtime_ofIntMag(v___y_252_, v___x_257_);
return v___x_258_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_scanDigits(lean_object* v_s_264_, uint8_t v_strict_265_, lean_object* v_stop_266_, lean_object* v_i_267_, uint8_t v_prev_268_, lean_object* v_cnt_269_, uint64_t v_v_270_){
_start:
{
uint8_t v___y_272_; uint8_t v___y_281_; uint8_t v___x_283_; 
v___x_283_ = lean_nat_dec_lt(v_i_267_, v_stop_266_);
if (v___x_283_ == 0)
{
lean_dec(v_i_267_);
v___y_281_ = v___x_283_;
goto v___jp_280_;
}
else
{
lean_object* v___x_284_; uint8_t v___x_285_; 
v___x_284_ = lean_string_utf8_byte_size(v_s_264_);
v___x_285_ = lean_nat_dec_lt(v_i_267_, v___x_284_);
if (v___x_285_ == 0)
{
lean_dec(v_i_267_);
v___y_281_ = v___x_285_;
goto v___jp_280_;
}
else
{
uint8_t v_c_286_; uint8_t v___y_288_; uint8_t v___x_293_; uint8_t v___x_294_; 
lean_inc(v_i_267_);
v_c_286_ = lean_string_get_byte_fast(v_s_264_, v_i_267_);
v___x_293_ = 48;
v___x_294_ = lean_uint8_dec_le(v___x_293_, v_c_286_);
if (v___x_294_ == 0)
{
v___y_288_ = v___x_294_;
goto v___jp_287_;
}
else
{
uint8_t v___x_295_; uint8_t v___x_296_; 
v___x_295_ = 57;
v___x_296_ = lean_uint8_dec_le(v_c_286_, v___x_295_);
if (v___x_296_ == 0)
{
v___y_288_ = v___x_296_;
goto v___jp_287_;
}
else
{
lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; uint64_t v___x_300_; uint64_t v___x_301_; uint8_t v___x_302_; uint64_t v___x_303_; uint64_t v___x_304_; 
v___x_297_ = lean_unsigned_to_nat(1u);
v___x_298_ = lean_nat_add(v_i_267_, v___x_297_);
lean_dec(v_i_267_);
v___x_299_ = lean_nat_add(v_cnt_269_, v___x_297_);
lean_dec(v_cnt_269_);
v___x_300_ = 10ULL;
v___x_301_ = lean_uint64_mul(v_v_270_, v___x_300_);
v___x_302_ = lean_uint8_sub(v_c_286_, v___x_293_);
v___x_303_ = lean_uint8_to_uint64(v___x_302_);
v___x_304_ = lean_uint64_add(v___x_301_, v___x_303_);
v_i_267_ = v___x_298_;
v_prev_268_ = v___x_285_;
v_cnt_269_ = v___x_299_;
v_v_270_ = v___x_304_;
goto _start;
}
}
v___jp_287_:
{
uint8_t v___x_289_; uint8_t v___x_290_; 
v___x_289_ = 95;
v___x_290_ = lean_uint8_dec_eq(v_c_286_, v___x_289_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; 
lean_dec(v_cnt_269_);
lean_dec(v_i_267_);
v___x_291_ = lean_box(0);
return v___x_291_;
}
else
{
if (v_prev_268_ == 0)
{
if (v_strict_265_ == 0)
{
v___y_272_ = v___y_288_;
goto v___jp_271_;
}
else
{
if (v___y_288_ == 0)
{
lean_object* v___x_292_; 
lean_dec(v_cnt_269_);
lean_dec(v_i_267_);
v___x_292_ = lean_box(0);
return v___x_292_;
}
else
{
v___y_272_ = v___y_288_;
goto v___jp_271_;
}
}
}
else
{
v___y_272_ = v___y_288_;
goto v___jp_271_;
}
}
}
}
}
v___jp_271_:
{
lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_273_ = lean_unsigned_to_nat(1u);
v___x_274_ = lean_nat_add(v_i_267_, v___x_273_);
lean_dec(v_i_267_);
v_i_267_ = v___x_274_;
v_prev_268_ = v___y_272_;
goto _start;
}
v___jp_276_:
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_277_ = lean_box_uint64(v_v_270_);
v___x_278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_278_, 0, v_cnt_269_);
lean_ctor_set(v___x_278_, 1, v___x_277_);
v___x_279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_279_, 0, v___x_278_);
return v___x_279_;
}
v___jp_280_:
{
if (v_prev_268_ == 0)
{
if (v_strict_265_ == 0)
{
goto v___jp_276_;
}
else
{
if (v___y_281_ == 0)
{
lean_object* v___x_282_; 
lean_dec(v_cnt_269_);
v___x_282_ = lean_box(0);
return v___x_282_;
}
else
{
goto v___jp_276_;
}
}
}
else
{
goto v___jp_276_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_scanDigits___boxed(lean_object* v_s_306_, lean_object* v_strict_307_, lean_object* v_stop_308_, lean_object* v_i_309_, lean_object* v_prev_310_, lean_object* v_cnt_311_, lean_object* v_v_312_){
_start:
{
uint8_t v_strict_boxed_313_; uint8_t v_prev_boxed_314_; uint64_t v_v_boxed_315_; lean_object* v_res_316_; 
v_strict_boxed_313_ = lean_unbox(v_strict_307_);
v_prev_boxed_314_ = lean_unbox(v_prev_310_);
v_v_boxed_315_ = lean_unbox_uint64(v_v_312_);
lean_dec_ref(v_v_312_);
v_res_316_ = l_Nat_Big_Runtime_scanDigits(v_s_306_, v_strict_boxed_313_, v_stop_308_, v_i_309_, v_prev_boxed_314_, v_cnt_311_, v_v_boxed_315_);
lean_dec(v_stop_308_);
lean_dec_ref(v_s_306_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_collectDigits(lean_object* v_s_317_, lean_object* v_stop_318_, lean_object* v_i_319_, lean_object* v_acc_320_){
_start:
{
uint8_t v___x_321_; 
v___x_321_ = lean_nat_dec_lt(v_i_319_, v_stop_318_);
if (v___x_321_ == 0)
{
lean_dec(v_i_319_);
return v_acc_320_;
}
else
{
lean_object* v___x_322_; uint8_t v___x_323_; 
v___x_322_ = lean_string_utf8_byte_size(v_s_317_);
v___x_323_ = lean_nat_dec_lt(v_i_319_, v___x_322_);
if (v___x_323_ == 0)
{
lean_dec(v_i_319_);
return v_acc_320_;
}
else
{
uint8_t v_c_324_; lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v___x_327_; uint8_t v___x_328_; 
lean_inc(v_i_319_);
v_c_324_ = lean_string_get_byte_fast(v_s_317_, v_i_319_);
v___x_325_ = lean_unsigned_to_nat(1u);
v___x_326_ = lean_nat_add(v_i_319_, v___x_325_);
lean_dec(v_i_319_);
v___x_327_ = 95;
v___x_328_ = lean_uint8_dec_eq(v_c_324_, v___x_327_);
if (v___x_328_ == 0)
{
lean_object* v___x_329_; 
v___x_329_ = lean_byte_array_push(v_acc_320_, v_c_324_);
v_i_319_ = v___x_326_;
v_acc_320_ = v___x_329_;
goto _start;
}
else
{
v_i_319_ = v___x_326_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_collectDigits___boxed(lean_object* v_s_332_, lean_object* v_stop_333_, lean_object* v_i_334_, lean_object* v_acc_335_){
_start:
{
lean_object* v_res_336_; 
v_res_336_ = l_Nat_Big_Runtime_collectDigits(v_s_332_, v_stop_333_, v_i_334_, v_acc_335_);
lean_dec(v_stop_333_);
lean_dec_ref(v_s_332_);
return v_res_336_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_digitsToNat(lean_object* v_s_337_, uint8_t v_strict_338_, lean_object* v_start_339_, lean_object* v_stop_340_){
_start:
{
uint8_t v___x_341_; lean_object* v___x_342_; uint64_t v___x_343_; lean_object* v___x_344_; 
v___x_341_ = 0;
v___x_342_ = lean_unsigned_to_nat(0u);
v___x_343_ = 0ULL;
lean_inc(v_start_339_);
v___x_344_ = l_Nat_Big_Runtime_scanDigits(v_s_337_, v_strict_338_, v_stop_340_, v_start_339_, v___x_341_, v___x_342_, v___x_343_);
if (lean_obj_tag(v___x_344_) == 0)
{
lean_object* v___x_345_; 
lean_dec(v_start_339_);
v___x_345_ = lean_box(0);
return v___x_345_;
}
else
{
lean_object* v_val_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_384_; 
v_val_346_ = lean_ctor_get(v___x_344_, 0);
v_isSharedCheck_384_ = !lean_is_exclusive(v___x_344_);
if (v_isSharedCheck_384_ == 0)
{
v___x_348_ = v___x_344_;
v_isShared_349_ = v_isSharedCheck_384_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_val_346_);
lean_dec(v___x_344_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_384_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v_fst_350_; lean_object* v_snd_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
v_fst_350_ = lean_ctor_get(v_val_346_, 0);
lean_inc(v_fst_350_);
v_snd_351_ = lean_ctor_get(v_val_346_, 1);
lean_inc(v_snd_351_);
lean_dec(v_val_346_);
v___x_352_ = lean_unsigned_to_nat(19u);
v___x_353_ = lean_nat_dec_le(v_fst_350_, v___x_352_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; lean_object* v_b_355_; lean_object* v___x_356_; lean_object* v___x_357_; size_t v___x_358_; size_t v___x_359_; size_t v___x_360_; size_t v___x_361_; uint8_t v___x_362_; 
lean_dec(v_snd_351_);
v___x_354_ = lean_mk_empty_byte_array(v_fst_350_);
lean_dec(v_fst_350_);
v_b_355_ = l_Nat_Big_Runtime_collectDigits(v_s_337_, v_stop_340_, v_start_339_, v___x_354_);
v___x_356_ = lean_byte_array_size(v_b_355_);
v___x_357_ = l_Nat_Big_ofDigitsDC(v_b_355_, v___x_342_, v___x_356_);
lean_dec_ref(v_b_355_);
v___x_358_ = lean_sarray_size(v___x_357_);
v___x_359_ = ((size_t)3ULL);
v___x_360_ = lean_usize_shift_right(v___x_358_, v___x_359_);
v___x_361_ = ((size_t)1ULL);
v___x_362_ = lean_usize_dec_le(v___x_360_, v___x_361_);
if (v___x_362_ == 0)
{
lean_object* v___x_364_; 
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 0, v___x_357_);
v___x_364_ = v___x_348_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v___x_357_);
v___x_364_ = v_reuseFailAlloc_365_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
return v___x_364_;
}
}
else
{
uint64_t v_v_366_; size_t v___x_367_; size_t v___x_368_; uint64_t v___x_369_; uint8_t v___x_370_; 
v_v_366_ = l_Nat_Big_low64(v___x_357_);
v___x_367_ = ((size_t)18446744073709551615ULL);
v___x_368_ = lean_usize_shift_right(v___x_367_, v___x_361_);
v___x_369_ = lean_usize_to_uint64(v___x_368_);
v___x_370_ = lean_uint64_dec_le(v_v_366_, v___x_369_);
if (v___x_370_ == 0)
{
lean_object* v___x_372_; 
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 0, v___x_357_);
v___x_372_ = v___x_348_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v___x_357_);
v___x_372_ = v_reuseFailAlloc_373_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
return v___x_372_;
}
}
else
{
size_t v___x_374_; lean_object* v___x_375_; lean_object* v___x_377_; 
lean_dec_ref(v___x_357_);
v___x_374_ = lean_uint64_to_usize(v_v_366_);
v___x_375_ = lean_box(v___x_374_);
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 0, v___x_375_);
v___x_377_ = v___x_348_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v___x_375_);
v___x_377_ = v_reuseFailAlloc_378_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
return v___x_377_;
}
}
}
}
else
{
uint64_t v___x_379_; lean_object* v___x_380_; lean_object* v___x_382_; 
lean_dec(v_fst_350_);
lean_dec(v_start_339_);
v___x_379_ = lean_unbox_uint64(v_snd_351_);
lean_dec(v_snd_351_);
v___x_380_ = lean_big_uint64_to_nat(v___x_379_);
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 0, v___x_380_);
v___x_382_ = v___x_348_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v___x_380_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
return v___x_382_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_digitsToNat___boxed(lean_object* v_s_385_, lean_object* v_strict_386_, lean_object* v_start_387_, lean_object* v_stop_388_){
_start:
{
uint8_t v_strict_boxed_389_; lean_object* v_res_390_; 
v_strict_boxed_389_ = lean_unbox(v_strict_386_);
v_res_390_ = l_Nat_Big_Runtime_digitsToNat(v_s_385_, v_strict_boxed_389_, v_start_387_, v_stop_388_);
lean_dec(v_stop_388_);
lean_dec_ref(v_s_385_);
return v_res_390_;
}
}
LEAN_EXPORT lean_object* lean_string_slice_to_nat(lean_object* v_s_391_){
_start:
{
lean_object* v_str_392_; lean_object* v_startInclusive_393_; lean_object* v_endExclusive_394_; uint8_t v___x_395_; uint8_t v___x_396_; lean_object* v___x_397_; uint64_t v___x_398_; lean_object* v___x_399_; 
v_str_392_ = lean_ctor_get(v_s_391_, 0);
lean_inc_ref(v_str_392_);
v_startInclusive_393_ = lean_ctor_get(v_s_391_, 1);
lean_inc_n(v_startInclusive_393_, 2);
v_endExclusive_394_ = lean_ctor_get(v_s_391_, 2);
lean_inc(v_endExclusive_394_);
lean_dec_ref(v_s_391_);
v___x_395_ = 1;
v___x_396_ = 0;
v___x_397_ = lean_unsigned_to_nat(0u);
v___x_398_ = 0ULL;
v___x_399_ = l_Nat_Big_Runtime_scanDigits(v_str_392_, v___x_395_, v_endExclusive_394_, v_startInclusive_393_, v___x_396_, v___x_397_, v___x_398_);
if (lean_obj_tag(v___x_399_) == 0)
{
lean_object* v___x_400_; 
lean_dec(v_endExclusive_394_);
lean_dec(v_startInclusive_393_);
lean_dec_ref(v_str_392_);
v___x_400_ = lean_box(0);
return v___x_400_;
}
else
{
lean_object* v_val_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_439_; 
v_val_401_ = lean_ctor_get(v___x_399_, 0);
v_isSharedCheck_439_ = !lean_is_exclusive(v___x_399_);
if (v_isSharedCheck_439_ == 0)
{
v___x_403_ = v___x_399_;
v_isShared_404_ = v_isSharedCheck_439_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_val_401_);
lean_dec(v___x_399_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_439_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
lean_object* v_fst_405_; lean_object* v_snd_406_; lean_object* v___x_407_; uint8_t v___x_408_; 
v_fst_405_ = lean_ctor_get(v_val_401_, 0);
lean_inc(v_fst_405_);
v_snd_406_ = lean_ctor_get(v_val_401_, 1);
lean_inc(v_snd_406_);
lean_dec(v_val_401_);
v___x_407_ = lean_unsigned_to_nat(19u);
v___x_408_ = lean_nat_dec_le(v_fst_405_, v___x_407_);
if (v___x_408_ == 0)
{
lean_object* v___x_409_; lean_object* v_b_410_; lean_object* v___x_411_; lean_object* v___x_412_; size_t v___x_413_; size_t v___x_414_; size_t v___x_415_; size_t v___x_416_; uint8_t v___x_417_; 
lean_dec(v_snd_406_);
v___x_409_ = lean_mk_empty_byte_array(v_fst_405_);
lean_dec(v_fst_405_);
v_b_410_ = l_Nat_Big_Runtime_collectDigits(v_str_392_, v_endExclusive_394_, v_startInclusive_393_, v___x_409_);
lean_dec(v_endExclusive_394_);
lean_dec_ref(v_str_392_);
v___x_411_ = lean_byte_array_size(v_b_410_);
v___x_412_ = l_Nat_Big_ofDigitsDC(v_b_410_, v___x_397_, v___x_411_);
lean_dec_ref(v_b_410_);
v___x_413_ = lean_sarray_size(v___x_412_);
v___x_414_ = ((size_t)3ULL);
v___x_415_ = lean_usize_shift_right(v___x_413_, v___x_414_);
v___x_416_ = ((size_t)1ULL);
v___x_417_ = lean_usize_dec_le(v___x_415_, v___x_416_);
if (v___x_417_ == 0)
{
lean_object* v___x_419_; 
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 0, v___x_412_);
v___x_419_ = v___x_403_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v___x_412_);
v___x_419_ = v_reuseFailAlloc_420_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
return v___x_419_;
}
}
else
{
uint64_t v_v_421_; size_t v___x_422_; size_t v___x_423_; uint64_t v___x_424_; uint8_t v___x_425_; 
v_v_421_ = l_Nat_Big_low64(v___x_412_);
v___x_422_ = ((size_t)18446744073709551615ULL);
v___x_423_ = lean_usize_shift_right(v___x_422_, v___x_416_);
v___x_424_ = lean_usize_to_uint64(v___x_423_);
v___x_425_ = lean_uint64_dec_le(v_v_421_, v___x_424_);
if (v___x_425_ == 0)
{
lean_object* v___x_427_; 
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 0, v___x_412_);
v___x_427_ = v___x_403_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v___x_412_);
v___x_427_ = v_reuseFailAlloc_428_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
return v___x_427_;
}
}
else
{
size_t v___x_429_; lean_object* v___x_430_; lean_object* v___x_432_; 
lean_dec_ref(v___x_412_);
v___x_429_ = lean_uint64_to_usize(v_v_421_);
v___x_430_ = lean_box(v___x_429_);
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 0, v___x_430_);
v___x_432_ = v___x_403_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v___x_430_);
v___x_432_ = v_reuseFailAlloc_433_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
return v___x_432_;
}
}
}
}
else
{
uint64_t v___x_434_; lean_object* v___x_435_; lean_object* v___x_437_; 
lean_dec(v_fst_405_);
lean_dec(v_endExclusive_394_);
lean_dec(v_startInclusive_393_);
lean_dec_ref(v_str_392_);
v___x_434_ = lean_unbox_uint64(v_snd_406_);
lean_dec(v_snd_406_);
v___x_435_ = lean_big_uint64_to_nat(v___x_434_);
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 0, v___x_435_);
v___x_437_ = v___x_403_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v___x_435_);
v___x_437_ = v_reuseFailAlloc_438_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
return v___x_437_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lean_decode_decimal_lit(lean_object* v_s_440_){
_start:
{
uint8_t v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; uint64_t v___x_444_; lean_object* v___x_445_; 
v___x_441_ = 0;
v___x_442_ = lean_unsigned_to_nat(0u);
v___x_443_ = lean_string_utf8_byte_size(v_s_440_);
v___x_444_ = 0ULL;
v___x_445_ = l_Nat_Big_Runtime_scanDigits(v_s_440_, v___x_441_, v___x_443_, v___x_442_, v___x_441_, v___x_442_, v___x_444_);
if (lean_obj_tag(v___x_445_) == 0)
{
lean_object* v___x_446_; 
lean_dec_ref(v_s_440_);
v___x_446_ = lean_box(0);
return v___x_446_;
}
else
{
lean_object* v_val_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_485_; 
v_val_447_ = lean_ctor_get(v___x_445_, 0);
v_isSharedCheck_485_ = !lean_is_exclusive(v___x_445_);
if (v_isSharedCheck_485_ == 0)
{
v___x_449_ = v___x_445_;
v_isShared_450_ = v_isSharedCheck_485_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_val_447_);
lean_dec(v___x_445_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_485_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v_fst_451_; lean_object* v_snd_452_; lean_object* v___x_453_; uint8_t v___x_454_; 
v_fst_451_ = lean_ctor_get(v_val_447_, 0);
lean_inc(v_fst_451_);
v_snd_452_ = lean_ctor_get(v_val_447_, 1);
lean_inc(v_snd_452_);
lean_dec(v_val_447_);
v___x_453_ = lean_unsigned_to_nat(19u);
v___x_454_ = lean_nat_dec_le(v_fst_451_, v___x_453_);
if (v___x_454_ == 0)
{
lean_object* v___x_455_; lean_object* v_b_456_; lean_object* v___x_457_; lean_object* v___x_458_; size_t v___x_459_; size_t v___x_460_; size_t v___x_461_; size_t v___x_462_; uint8_t v___x_463_; 
lean_dec(v_snd_452_);
v___x_455_ = lean_mk_empty_byte_array(v_fst_451_);
lean_dec(v_fst_451_);
v_b_456_ = l_Nat_Big_Runtime_collectDigits(v_s_440_, v___x_443_, v___x_442_, v___x_455_);
lean_dec_ref(v_s_440_);
v___x_457_ = lean_byte_array_size(v_b_456_);
v___x_458_ = l_Nat_Big_ofDigitsDC(v_b_456_, v___x_442_, v___x_457_);
lean_dec_ref(v_b_456_);
v___x_459_ = lean_sarray_size(v___x_458_);
v___x_460_ = ((size_t)3ULL);
v___x_461_ = lean_usize_shift_right(v___x_459_, v___x_460_);
v___x_462_ = ((size_t)1ULL);
v___x_463_ = lean_usize_dec_le(v___x_461_, v___x_462_);
if (v___x_463_ == 0)
{
lean_object* v___x_465_; 
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 0, v___x_458_);
v___x_465_ = v___x_449_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v___x_458_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
else
{
uint64_t v_v_467_; size_t v___x_468_; size_t v___x_469_; uint64_t v___x_470_; uint8_t v___x_471_; 
v_v_467_ = l_Nat_Big_low64(v___x_458_);
v___x_468_ = ((size_t)18446744073709551615ULL);
v___x_469_ = lean_usize_shift_right(v___x_468_, v___x_462_);
v___x_470_ = lean_usize_to_uint64(v___x_469_);
v___x_471_ = lean_uint64_dec_le(v_v_467_, v___x_470_);
if (v___x_471_ == 0)
{
lean_object* v___x_473_; 
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 0, v___x_458_);
v___x_473_ = v___x_449_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v___x_458_);
v___x_473_ = v_reuseFailAlloc_474_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
return v___x_473_;
}
}
else
{
size_t v___x_475_; lean_object* v___x_476_; lean_object* v___x_478_; 
lean_dec_ref(v___x_458_);
v___x_475_ = lean_uint64_to_usize(v_v_467_);
v___x_476_ = lean_box(v___x_475_);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 0, v___x_476_);
v___x_478_ = v___x_449_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v___x_476_);
v___x_478_ = v_reuseFailAlloc_479_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
return v___x_478_;
}
}
}
}
else
{
uint64_t v___x_480_; lean_object* v___x_481_; lean_object* v___x_483_; 
lean_dec(v_fst_451_);
lean_dec_ref(v_s_440_);
v___x_480_ = lean_unbox_uint64(v_snd_452_);
lean_dec(v_snd_452_);
v___x_481_ = lean_big_uint64_to_nat(v___x_480_);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 0, v___x_481_);
v___x_483_ = v___x_449_;
goto v_reusejp_482_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v___x_481_);
v___x_483_ = v_reuseFailAlloc_484_;
goto v_reusejp_482_;
}
v_reusejp_482_:
{
return v___x_483_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_to_decimal(lean_object* v_n_486_){
_start:
{
uint8_t v___x_487_; 
v___x_487_ = lean_is_scalar(v_n_486_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; 
v___x_488_ = l_Nat_Big_toDecimal(v_n_486_);
return v___x_488_;
}
else
{
size_t v___x_489_; uint64_t v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; 
v___x_489_ = lean_unbox(v_n_486_);
lean_dec(v_n_486_);
v___x_490_ = lean_usize_to_uint64(v___x_489_);
v___x_491_ = l_Nat_Big_ofUInt64(v___x_490_);
v___x_492_ = l_Nat_Big_toDecimal(v___x_491_);
return v___x_492_;
}
}
}
LEAN_EXPORT lean_object* lean_big_size_t_to_int(size_t v_n_493_){
_start:
{
uint8_t v___x_494_; uint64_t v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_494_ = 0;
v___x_495_ = lean_usize_to_uint64(v_n_493_);
v___x_496_ = l_Nat_Big_ofUInt64(v___x_495_);
v___x_497_ = l_Nat_Big_Runtime_ofIntMag(v___x_494_, v___x_496_);
return v___x_497_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigSizeTToInt___boxed(lean_object* v_n_498_){
_start:
{
size_t v_n_boxed_499_; lean_object* v_res_500_; 
v_n_boxed_499_ = lean_unbox_usize(v_n_498_);
lean_dec(v_n_498_);
v_res_500_ = lean_big_size_t_to_int(v_n_boxed_499_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* lean_bignum_big_int64_to_int(uint64_t v_n_501_){
_start:
{
lean_object* v___x_502_; uint64_t v___x_503_; uint8_t v___x_504_; 
v___x_502_ = lean_unsigned_to_nat(0u);
v___x_503_ = lean_int64_of_nat(v___x_502_);
v___x_504_ = lean_int64_dec_lt(v_n_501_, v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = l_Nat_Big_ofUInt64(v_n_501_);
v___x_506_ = l_Nat_Big_Runtime_ofIntMag(v___x_504_, v___x_505_);
return v___x_506_;
}
else
{
uint64_t v___x_507_; uint64_t v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_507_ = 0ULL;
v___x_508_ = lean_uint64_sub(v___x_507_, v_n_501_);
v___x_509_ = l_Nat_Big_ofUInt64(v___x_508_);
v___x_510_ = l_Nat_Big_Runtime_ofIntMag(v___x_504_, v___x_509_);
return v___x_510_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigInt64ToInt___boxed(lean_object* v_n_511_){
_start:
{
uint64_t v_n_boxed_512_; lean_object* v_res_513_; 
v_n_boxed_512_ = lean_unbox_uint64(v_n_511_);
lean_dec_ref(v_n_511_);
v_res_513_ = lean_bignum_big_int64_to_int(v_n_boxed_512_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* lean_bignum_big_int_to_int(uint32_t v_n_514_){
_start:
{
uint64_t v___x_515_; lean_object* v___x_516_; 
v___x_515_ = lean_int32_to_int64(v_n_514_);
v___x_516_ = lean_bignum_big_int64_to_int(v___x_515_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigIntToInt___boxed(lean_object* v_n_517_){
_start:
{
uint32_t v_n_boxed_518_; lean_object* v_res_519_; 
v_n_boxed_518_ = lean_unbox_uint32(v_n_517_);
lean_dec(v_n_517_);
v_res_519_ = lean_bignum_big_int_to_int(v_n_boxed_518_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_succ(lean_object* v_a_520_){
_start:
{
lean_object* v___y_522_; uint8_t v___x_538_; 
v___x_538_ = lean_is_scalar(v_a_520_);
if (v___x_538_ == 0)
{
v___y_522_ = v_a_520_;
goto v___jp_521_;
}
else
{
size_t v___x_539_; uint64_t v___x_540_; lean_object* v___x_541_; 
v___x_539_ = lean_unbox(v_a_520_);
lean_dec(v_a_520_);
v___x_540_ = lean_usize_to_uint64(v___x_539_);
v___x_541_ = l_Nat_Big_ofUInt64(v___x_540_);
v___y_522_ = v___x_541_;
goto v___jp_521_;
}
v___jp_521_:
{
uint64_t v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; size_t v___x_526_; size_t v___x_527_; size_t v___x_528_; size_t v___x_529_; uint8_t v___x_530_; 
v___x_523_ = 1ULL;
v___x_524_ = l_Nat_Big_ofUInt64(v___x_523_);
v___x_525_ = l_Nat_Big_add(v___y_522_, v___x_524_);
lean_dec_ref(v___x_524_);
lean_dec_ref(v___y_522_);
v___x_526_ = lean_sarray_size(v___x_525_);
v___x_527_ = ((size_t)3ULL);
v___x_528_ = lean_usize_shift_right(v___x_526_, v___x_527_);
v___x_529_ = ((size_t)1ULL);
v___x_530_ = lean_usize_dec_le(v___x_528_, v___x_529_);
if (v___x_530_ == 0)
{
return v___x_525_;
}
else
{
uint64_t v_v_531_; size_t v___x_532_; size_t v___x_533_; uint64_t v___x_534_; uint8_t v___x_535_; 
v_v_531_ = l_Nat_Big_low64(v___x_525_);
v___x_532_ = ((size_t)18446744073709551615ULL);
v___x_533_ = lean_usize_shift_right(v___x_532_, v___x_529_);
v___x_534_ = lean_usize_to_uint64(v___x_533_);
v___x_535_ = lean_uint64_dec_le(v_v_531_, v___x_534_);
if (v___x_535_ == 0)
{
return v___x_525_;
}
else
{
size_t v___x_536_; lean_object* v___x_537_; 
lean_dec_ref(v___x_525_);
v___x_536_ = lean_uint64_to_usize(v_v_531_);
v___x_537_ = lean_box(v___x_536_);
return v___x_537_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_add(lean_object* v_a_542_, lean_object* v_b_543_){
_start:
{
lean_object* v___y_545_; lean_object* v___y_546_; lean_object* v___y_561_; uint8_t v___x_566_; 
v___x_566_ = lean_is_scalar(v_a_542_);
if (v___x_566_ == 0)
{
v___y_561_ = v_a_542_;
goto v___jp_560_;
}
else
{
size_t v___x_567_; uint64_t v___x_568_; lean_object* v___x_569_; 
v___x_567_ = lean_unbox(v_a_542_);
lean_dec(v_a_542_);
v___x_568_ = lean_usize_to_uint64(v___x_567_);
v___x_569_ = l_Nat_Big_ofUInt64(v___x_568_);
v___y_561_ = v___x_569_;
goto v___jp_560_;
}
v___jp_544_:
{
lean_object* v___x_547_; size_t v___x_548_; size_t v___x_549_; size_t v___x_550_; size_t v___x_551_; uint8_t v___x_552_; 
v___x_547_ = l_Nat_Big_add(v___y_545_, v___y_546_);
lean_dec_ref(v___y_546_);
lean_dec_ref(v___y_545_);
v___x_548_ = lean_sarray_size(v___x_547_);
v___x_549_ = ((size_t)3ULL);
v___x_550_ = lean_usize_shift_right(v___x_548_, v___x_549_);
v___x_551_ = ((size_t)1ULL);
v___x_552_ = lean_usize_dec_le(v___x_550_, v___x_551_);
if (v___x_552_ == 0)
{
return v___x_547_;
}
else
{
uint64_t v_v_553_; size_t v___x_554_; size_t v___x_555_; uint64_t v___x_556_; uint8_t v___x_557_; 
v_v_553_ = l_Nat_Big_low64(v___x_547_);
v___x_554_ = ((size_t)18446744073709551615ULL);
v___x_555_ = lean_usize_shift_right(v___x_554_, v___x_551_);
v___x_556_ = lean_usize_to_uint64(v___x_555_);
v___x_557_ = lean_uint64_dec_le(v_v_553_, v___x_556_);
if (v___x_557_ == 0)
{
return v___x_547_;
}
else
{
size_t v___x_558_; lean_object* v___x_559_; 
lean_dec_ref(v___x_547_);
v___x_558_ = lean_uint64_to_usize(v_v_553_);
v___x_559_ = lean_box(v___x_558_);
return v___x_559_;
}
}
}
v___jp_560_:
{
uint8_t v___x_562_; 
v___x_562_ = lean_is_scalar(v_b_543_);
if (v___x_562_ == 0)
{
v___y_545_ = v___y_561_;
v___y_546_ = v_b_543_;
goto v___jp_544_;
}
else
{
size_t v___x_563_; uint64_t v___x_564_; lean_object* v___x_565_; 
v___x_563_ = lean_unbox(v_b_543_);
lean_dec(v_b_543_);
v___x_564_ = lean_usize_to_uint64(v___x_563_);
v___x_565_ = l_Nat_Big_ofUInt64(v___x_564_);
v___y_545_ = v___y_561_;
v___y_546_ = v___x_565_;
goto v___jp_544_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_sub(lean_object* v_a_570_, lean_object* v_b_571_){
_start:
{
lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_589_; uint8_t v___x_594_; 
v___x_594_ = lean_is_scalar(v_a_570_);
if (v___x_594_ == 0)
{
v___y_589_ = v_a_570_;
goto v___jp_588_;
}
else
{
size_t v___x_595_; uint64_t v___x_596_; lean_object* v___x_597_; 
v___x_595_ = lean_unbox(v_a_570_);
lean_dec(v_a_570_);
v___x_596_ = lean_usize_to_uint64(v___x_595_);
v___x_597_ = l_Nat_Big_ofUInt64(v___x_596_);
v___y_589_ = v___x_597_;
goto v___jp_588_;
}
v___jp_572_:
{
lean_object* v___x_575_; size_t v___x_576_; size_t v___x_577_; size_t v___x_578_; size_t v___x_579_; uint8_t v___x_580_; 
v___x_575_ = l_Nat_Big_sub(v___y_573_, v___y_574_);
lean_dec_ref(v___y_574_);
lean_dec_ref(v___y_573_);
v___x_576_ = lean_sarray_size(v___x_575_);
v___x_577_ = ((size_t)3ULL);
v___x_578_ = lean_usize_shift_right(v___x_576_, v___x_577_);
v___x_579_ = ((size_t)1ULL);
v___x_580_ = lean_usize_dec_le(v___x_578_, v___x_579_);
if (v___x_580_ == 0)
{
return v___x_575_;
}
else
{
uint64_t v_v_581_; size_t v___x_582_; size_t v___x_583_; uint64_t v___x_584_; uint8_t v___x_585_; 
v_v_581_ = l_Nat_Big_low64(v___x_575_);
v___x_582_ = ((size_t)18446744073709551615ULL);
v___x_583_ = lean_usize_shift_right(v___x_582_, v___x_579_);
v___x_584_ = lean_usize_to_uint64(v___x_583_);
v___x_585_ = lean_uint64_dec_le(v_v_581_, v___x_584_);
if (v___x_585_ == 0)
{
return v___x_575_;
}
else
{
size_t v___x_586_; lean_object* v___x_587_; 
lean_dec_ref(v___x_575_);
v___x_586_ = lean_uint64_to_usize(v_v_581_);
v___x_587_ = lean_box(v___x_586_);
return v___x_587_;
}
}
}
v___jp_588_:
{
uint8_t v___x_590_; 
v___x_590_ = lean_is_scalar(v_b_571_);
if (v___x_590_ == 0)
{
v___y_573_ = v___y_589_;
v___y_574_ = v_b_571_;
goto v___jp_572_;
}
else
{
size_t v___x_591_; uint64_t v___x_592_; lean_object* v___x_593_; 
v___x_591_ = lean_unbox(v_b_571_);
lean_dec(v_b_571_);
v___x_592_ = lean_usize_to_uint64(v___x_591_);
v___x_593_ = l_Nat_Big_ofUInt64(v___x_592_);
v___y_573_ = v___y_589_;
v___y_574_ = v___x_593_;
goto v___jp_572_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_mul(lean_object* v_a_598_, lean_object* v_b_599_){
_start:
{
lean_object* v___y_601_; lean_object* v___y_602_; lean_object* v___y_617_; uint8_t v___x_622_; 
v___x_622_ = lean_is_scalar(v_a_598_);
if (v___x_622_ == 0)
{
v___y_617_ = v_a_598_;
goto v___jp_616_;
}
else
{
size_t v___x_623_; uint64_t v___x_624_; lean_object* v___x_625_; 
v___x_623_ = lean_unbox(v_a_598_);
lean_dec(v_a_598_);
v___x_624_ = lean_usize_to_uint64(v___x_623_);
v___x_625_ = l_Nat_Big_ofUInt64(v___x_624_);
v___y_617_ = v___x_625_;
goto v___jp_616_;
}
v___jp_600_:
{
lean_object* v___x_603_; size_t v___x_604_; size_t v___x_605_; size_t v___x_606_; size_t v___x_607_; uint8_t v___x_608_; 
v___x_603_ = l_Nat_Big_mul(v___y_601_, v___y_602_);
lean_dec_ref(v___y_602_);
lean_dec_ref(v___y_601_);
v___x_604_ = lean_sarray_size(v___x_603_);
v___x_605_ = ((size_t)3ULL);
v___x_606_ = lean_usize_shift_right(v___x_604_, v___x_605_);
v___x_607_ = ((size_t)1ULL);
v___x_608_ = lean_usize_dec_le(v___x_606_, v___x_607_);
if (v___x_608_ == 0)
{
return v___x_603_;
}
else
{
uint64_t v_v_609_; size_t v___x_610_; size_t v___x_611_; uint64_t v___x_612_; uint8_t v___x_613_; 
v_v_609_ = l_Nat_Big_low64(v___x_603_);
v___x_610_ = ((size_t)18446744073709551615ULL);
v___x_611_ = lean_usize_shift_right(v___x_610_, v___x_607_);
v___x_612_ = lean_usize_to_uint64(v___x_611_);
v___x_613_ = lean_uint64_dec_le(v_v_609_, v___x_612_);
if (v___x_613_ == 0)
{
return v___x_603_;
}
else
{
size_t v___x_614_; lean_object* v___x_615_; 
lean_dec_ref(v___x_603_);
v___x_614_ = lean_uint64_to_usize(v_v_609_);
v___x_615_ = lean_box(v___x_614_);
return v___x_615_;
}
}
}
v___jp_616_:
{
uint8_t v___x_618_; 
v___x_618_ = lean_is_scalar(v_b_599_);
if (v___x_618_ == 0)
{
v___y_601_ = v___y_617_;
v___y_602_ = v_b_599_;
goto v___jp_600_;
}
else
{
size_t v___x_619_; uint64_t v___x_620_; lean_object* v___x_621_; 
v___x_619_ = lean_unbox(v_b_599_);
lean_dec(v_b_599_);
v___x_620_ = lean_usize_to_uint64(v___x_619_);
v___x_621_ = l_Nat_Big_ofUInt64(v___x_620_);
v___y_601_ = v___y_617_;
v___y_602_ = v___x_621_;
goto v___jp_600_;
}
}
}
}
LEAN_EXPORT lean_object* lean_nat_overflow_mul(size_t v_a_626_, size_t v_b_627_){
_start:
{
uint64_t v___x_628_; lean_object* v___x_629_; uint64_t v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; size_t v___x_633_; size_t v___x_634_; size_t v___x_635_; size_t v___x_636_; uint8_t v___x_637_; 
v___x_628_ = lean_usize_to_uint64(v_a_626_);
v___x_629_ = l_Nat_Big_ofUInt64(v___x_628_);
v___x_630_ = lean_usize_to_uint64(v_b_627_);
v___x_631_ = l_Nat_Big_ofUInt64(v___x_630_);
v___x_632_ = l_Nat_Big_mul(v___x_629_, v___x_631_);
lean_dec_ref(v___x_631_);
lean_dec_ref(v___x_629_);
v___x_633_ = lean_sarray_size(v___x_632_);
v___x_634_ = ((size_t)3ULL);
v___x_635_ = lean_usize_shift_right(v___x_633_, v___x_634_);
v___x_636_ = ((size_t)1ULL);
v___x_637_ = lean_usize_dec_le(v___x_635_, v___x_636_);
if (v___x_637_ == 0)
{
return v___x_632_;
}
else
{
uint64_t v_v_638_; size_t v___x_639_; size_t v___x_640_; uint64_t v___x_641_; uint8_t v___x_642_; 
v_v_638_ = l_Nat_Big_low64(v___x_632_);
v___x_639_ = ((size_t)18446744073709551615ULL);
v___x_640_ = lean_usize_shift_right(v___x_639_, v___x_636_);
v___x_641_ = lean_usize_to_uint64(v___x_640_);
v___x_642_ = lean_uint64_dec_le(v_v_638_, v___x_641_);
if (v___x_642_ == 0)
{
return v___x_632_;
}
else
{
size_t v___x_643_; lean_object* v___x_644_; 
lean_dec_ref(v___x_632_);
v___x_643_ = lean_uint64_to_usize(v_v_638_);
v___x_644_ = lean_box(v___x_643_);
return v___x_644_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natOverflowMul___boxed(lean_object* v_a_645_, lean_object* v_b_646_){
_start:
{
size_t v_a_boxed_647_; size_t v_b_boxed_648_; lean_object* v_res_649_; 
v_a_boxed_647_ = lean_unbox_usize(v_a_645_);
lean_dec(v_a_645_);
v_b_boxed_648_ = lean_unbox_usize(v_b_646_);
lean_dec(v_b_646_);
v_res_649_ = lean_nat_overflow_mul(v_a_boxed_647_, v_b_boxed_648_);
return v_res_649_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_isZero(lean_object* v_n_650_){
_start:
{
uint8_t v___x_651_; 
v___x_651_ = lean_is_scalar(v_n_650_);
if (v___x_651_ == 0)
{
return v___x_651_;
}
else
{
size_t v___x_652_; size_t v___x_653_; uint8_t v___x_654_; 
v___x_652_ = lean_unbox(v_n_650_);
v___x_653_ = ((size_t)0ULL);
v___x_654_ = lean_usize_dec_eq(v___x_652_, v___x_653_);
return v___x_654_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isZero___boxed(lean_object* v_n_655_){
_start:
{
uint8_t v_res_656_; lean_object* v_r_657_; 
v_res_656_ = l_Nat_Big_Runtime_isZero(v_n_655_);
lean_dec(v_n_655_);
v_r_657_ = lean_box(v_res_656_);
return v_r_657_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_div(lean_object* v_a_658_, lean_object* v_b_659_){
_start:
{
lean_object* v___y_661_; lean_object* v___y_662_; lean_object* v___y_678_; uint8_t v___x_688_; 
v___x_688_ = lean_is_scalar(v_b_659_);
if (v___x_688_ == 0)
{
goto v___jp_683_;
}
else
{
size_t v___x_689_; size_t v___x_690_; uint8_t v___x_691_; 
v___x_689_ = lean_unbox(v_b_659_);
v___x_690_ = ((size_t)0ULL);
v___x_691_ = lean_usize_dec_eq(v___x_689_, v___x_690_);
if (v___x_691_ == 0)
{
goto v___jp_683_;
}
else
{
lean_object* v___x_692_; 
lean_dec(v_b_659_);
lean_dec(v_a_658_);
v___x_692_ = lean_box(v___x_690_);
return v___x_692_;
}
}
v___jp_660_:
{
lean_object* v___x_663_; lean_object* v_fst_664_; size_t v___x_665_; size_t v___x_666_; size_t v___x_667_; size_t v___x_668_; uint8_t v___x_669_; 
v___x_663_ = l_Nat_Big_divMod(v___y_661_, v___y_662_);
v_fst_664_ = lean_ctor_get(v___x_663_, 0);
lean_inc(v_fst_664_);
lean_dec_ref(v___x_663_);
v___x_665_ = lean_sarray_size(v_fst_664_);
v___x_666_ = ((size_t)3ULL);
v___x_667_ = lean_usize_shift_right(v___x_665_, v___x_666_);
v___x_668_ = ((size_t)1ULL);
v___x_669_ = lean_usize_dec_le(v___x_667_, v___x_668_);
if (v___x_669_ == 0)
{
return v_fst_664_;
}
else
{
uint64_t v_v_670_; size_t v___x_671_; size_t v___x_672_; uint64_t v___x_673_; uint8_t v___x_674_; 
v_v_670_ = l_Nat_Big_low64(v_fst_664_);
v___x_671_ = ((size_t)18446744073709551615ULL);
v___x_672_ = lean_usize_shift_right(v___x_671_, v___x_668_);
v___x_673_ = lean_usize_to_uint64(v___x_672_);
v___x_674_ = lean_uint64_dec_le(v_v_670_, v___x_673_);
if (v___x_674_ == 0)
{
return v_fst_664_;
}
else
{
size_t v___x_675_; lean_object* v___x_676_; 
lean_dec(v_fst_664_);
v___x_675_ = lean_uint64_to_usize(v_v_670_);
v___x_676_ = lean_box(v___x_675_);
return v___x_676_;
}
}
}
v___jp_677_:
{
uint8_t v___x_679_; 
v___x_679_ = lean_is_scalar(v_b_659_);
if (v___x_679_ == 0)
{
v___y_661_ = v___y_678_;
v___y_662_ = v_b_659_;
goto v___jp_660_;
}
else
{
size_t v___x_680_; uint64_t v___x_681_; lean_object* v___x_682_; 
v___x_680_ = lean_unbox(v_b_659_);
lean_dec(v_b_659_);
v___x_681_ = lean_usize_to_uint64(v___x_680_);
v___x_682_ = l_Nat_Big_ofUInt64(v___x_681_);
v___y_661_ = v___y_678_;
v___y_662_ = v___x_682_;
goto v___jp_660_;
}
}
v___jp_683_:
{
uint8_t v___x_684_; 
v___x_684_ = lean_is_scalar(v_a_658_);
if (v___x_684_ == 0)
{
v___y_678_ = v_a_658_;
goto v___jp_677_;
}
else
{
size_t v___x_685_; uint64_t v___x_686_; lean_object* v___x_687_; 
v___x_685_ = lean_unbox(v_a_658_);
lean_dec(v_a_658_);
v___x_686_ = lean_usize_to_uint64(v___x_685_);
v___x_687_ = l_Nat_Big_ofUInt64(v___x_686_);
v___y_678_ = v___x_687_;
goto v___jp_677_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_div_exact(lean_object* v_a_693_, lean_object* v_b_694_){
_start:
{
lean_object* v___x_695_; 
v___x_695_ = lean_bignum_nat_big_div(v_a_693_, v_b_694_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_mod(lean_object* v_a_696_, lean_object* v_b_697_){
_start:
{
lean_object* v___y_699_; lean_object* v___y_700_; lean_object* v___y_716_; uint8_t v___x_726_; 
v___x_726_ = lean_is_scalar(v_b_697_);
if (v___x_726_ == 0)
{
goto v___jp_721_;
}
else
{
size_t v___x_727_; size_t v___x_728_; uint8_t v___x_729_; 
v___x_727_ = lean_unbox(v_b_697_);
v___x_728_ = ((size_t)0ULL);
v___x_729_ = lean_usize_dec_eq(v___x_727_, v___x_728_);
if (v___x_729_ == 0)
{
goto v___jp_721_;
}
else
{
lean_dec(v_b_697_);
return v_a_696_;
}
}
v___jp_698_:
{
lean_object* v___x_701_; lean_object* v_snd_702_; size_t v___x_703_; size_t v___x_704_; size_t v___x_705_; size_t v___x_706_; uint8_t v___x_707_; 
v___x_701_ = l_Nat_Big_divMod(v___y_699_, v___y_700_);
v_snd_702_ = lean_ctor_get(v___x_701_, 1);
lean_inc(v_snd_702_);
lean_dec_ref(v___x_701_);
v___x_703_ = lean_sarray_size(v_snd_702_);
v___x_704_ = ((size_t)3ULL);
v___x_705_ = lean_usize_shift_right(v___x_703_, v___x_704_);
v___x_706_ = ((size_t)1ULL);
v___x_707_ = lean_usize_dec_le(v___x_705_, v___x_706_);
if (v___x_707_ == 0)
{
return v_snd_702_;
}
else
{
uint64_t v_v_708_; size_t v___x_709_; size_t v___x_710_; uint64_t v___x_711_; uint8_t v___x_712_; 
v_v_708_ = l_Nat_Big_low64(v_snd_702_);
v___x_709_ = ((size_t)18446744073709551615ULL);
v___x_710_ = lean_usize_shift_right(v___x_709_, v___x_706_);
v___x_711_ = lean_usize_to_uint64(v___x_710_);
v___x_712_ = lean_uint64_dec_le(v_v_708_, v___x_711_);
if (v___x_712_ == 0)
{
return v_snd_702_;
}
else
{
size_t v___x_713_; lean_object* v___x_714_; 
lean_dec(v_snd_702_);
v___x_713_ = lean_uint64_to_usize(v_v_708_);
v___x_714_ = lean_box(v___x_713_);
return v___x_714_;
}
}
}
v___jp_715_:
{
uint8_t v___x_717_; 
v___x_717_ = lean_is_scalar(v_b_697_);
if (v___x_717_ == 0)
{
v___y_699_ = v___y_716_;
v___y_700_ = v_b_697_;
goto v___jp_698_;
}
else
{
size_t v___x_718_; uint64_t v___x_719_; lean_object* v___x_720_; 
v___x_718_ = lean_unbox(v_b_697_);
lean_dec(v_b_697_);
v___x_719_ = lean_usize_to_uint64(v___x_718_);
v___x_720_ = l_Nat_Big_ofUInt64(v___x_719_);
v___y_699_ = v___y_716_;
v___y_700_ = v___x_720_;
goto v___jp_698_;
}
}
v___jp_721_:
{
uint8_t v___x_722_; 
v___x_722_ = lean_is_scalar(v_a_696_);
if (v___x_722_ == 0)
{
v___y_716_ = v_a_696_;
goto v___jp_715_;
}
else
{
size_t v___x_723_; uint64_t v___x_724_; lean_object* v___x_725_; 
v___x_723_ = lean_unbox(v_a_696_);
lean_dec(v_a_696_);
v___x_724_ = lean_usize_to_uint64(v___x_723_);
v___x_725_ = l_Nat_Big_ofUInt64(v___x_724_);
v___y_716_ = v___x_725_;
goto v___jp_715_;
}
}
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_eq(lean_object* v_a_730_, lean_object* v_b_731_){
_start:
{
lean_object* v___y_733_; lean_object* v___y_734_; lean_object* v___y_741_; uint8_t v___x_746_; 
v___x_746_ = lean_is_scalar(v_a_730_);
if (v___x_746_ == 0)
{
v___y_741_ = v_a_730_;
goto v___jp_740_;
}
else
{
size_t v___x_747_; uint64_t v___x_748_; lean_object* v___x_749_; 
v___x_747_ = lean_unbox(v_a_730_);
lean_dec(v_a_730_);
v___x_748_ = lean_usize_to_uint64(v___x_747_);
v___x_749_ = l_Nat_Big_ofUInt64(v___x_748_);
v___y_741_ = v___x_749_;
goto v___jp_740_;
}
v___jp_732_:
{
uint8_t v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; uint8_t v___x_739_; 
v___x_735_ = l_Nat_Big_cmp(v___y_733_, v___y_734_);
lean_dec_ref(v___y_734_);
lean_dec_ref(v___y_733_);
v___x_736_ = lean_box(v___x_735_);
v___x_737_ = lean_obj_tag_nat(v___x_736_);
lean_dec(v___x_736_);
v___x_738_ = lean_unsigned_to_nat(1u);
v___x_739_ = lean_nat_dec_eq(v___x_737_, v___x_738_);
return v___x_739_;
}
v___jp_740_:
{
uint8_t v___x_742_; 
v___x_742_ = lean_is_scalar(v_b_731_);
if (v___x_742_ == 0)
{
v___y_733_ = v___y_741_;
v___y_734_ = v_b_731_;
goto v___jp_732_;
}
else
{
size_t v___x_743_; uint64_t v___x_744_; lean_object* v___x_745_; 
v___x_743_ = lean_unbox(v_b_731_);
lean_dec(v_b_731_);
v___x_744_ = lean_usize_to_uint64(v___x_743_);
v___x_745_ = l_Nat_Big_ofUInt64(v___x_744_);
v___y_733_ = v___y_741_;
v___y_734_ = v___x_745_;
goto v___jp_732_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natEq___boxed(lean_object* v_a_750_, lean_object* v_b_751_){
_start:
{
uint8_t v_res_752_; lean_object* v_r_753_; 
v_res_752_ = lean_bignum_nat_big_eq(v_a_750_, v_b_751_);
v_r_753_ = lean_box(v_res_752_);
return v_r_753_;
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_le(lean_object* v_a_754_, lean_object* v_b_755_){
_start:
{
lean_object* v___y_757_; lean_object* v___y_758_; lean_object* v___y_767_; uint8_t v___x_772_; 
v___x_772_ = lean_is_scalar(v_a_754_);
if (v___x_772_ == 0)
{
v___y_767_ = v_a_754_;
goto v___jp_766_;
}
else
{
size_t v___x_773_; uint64_t v___x_774_; lean_object* v___x_775_; 
v___x_773_ = lean_unbox(v_a_754_);
lean_dec(v_a_754_);
v___x_774_ = lean_usize_to_uint64(v___x_773_);
v___x_775_ = l_Nat_Big_ofUInt64(v___x_774_);
v___y_767_ = v___x_775_;
goto v___jp_766_;
}
v___jp_756_:
{
uint8_t v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; uint8_t v___x_763_; 
v___x_759_ = l_Nat_Big_cmp(v___y_757_, v___y_758_);
lean_dec_ref(v___y_758_);
lean_dec_ref(v___y_757_);
v___x_760_ = lean_box(v___x_759_);
v___x_761_ = lean_obj_tag_nat(v___x_760_);
lean_dec(v___x_760_);
v___x_762_ = lean_unsigned_to_nat(2u);
v___x_763_ = lean_nat_dec_eq(v___x_761_, v___x_762_);
if (v___x_763_ == 0)
{
uint8_t v___x_764_; 
v___x_764_ = 1;
return v___x_764_;
}
else
{
uint8_t v___x_765_; 
v___x_765_ = 0;
return v___x_765_;
}
}
v___jp_766_:
{
uint8_t v___x_768_; 
v___x_768_ = lean_is_scalar(v_b_755_);
if (v___x_768_ == 0)
{
v___y_757_ = v___y_767_;
v___y_758_ = v_b_755_;
goto v___jp_756_;
}
else
{
size_t v___x_769_; uint64_t v___x_770_; lean_object* v___x_771_; 
v___x_769_ = lean_unbox(v_b_755_);
lean_dec(v_b_755_);
v___x_770_ = lean_usize_to_uint64(v___x_769_);
v___x_771_ = l_Nat_Big_ofUInt64(v___x_770_);
v___y_757_ = v___y_767_;
v___y_758_ = v___x_771_;
goto v___jp_756_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natLe___boxed(lean_object* v_a_776_, lean_object* v_b_777_){
_start:
{
uint8_t v_res_778_; lean_object* v_r_779_; 
v_res_778_ = lean_bignum_nat_big_le(v_a_776_, v_b_777_);
v_r_779_ = lean_box(v_res_778_);
return v_r_779_;
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_lt(lean_object* v_a_780_, lean_object* v_b_781_){
_start:
{
lean_object* v___y_783_; lean_object* v___y_784_; lean_object* v___y_791_; uint8_t v___x_796_; 
v___x_796_ = lean_is_scalar(v_a_780_);
if (v___x_796_ == 0)
{
v___y_791_ = v_a_780_;
goto v___jp_790_;
}
else
{
size_t v___x_797_; uint64_t v___x_798_; lean_object* v___x_799_; 
v___x_797_ = lean_unbox(v_a_780_);
lean_dec(v_a_780_);
v___x_798_ = lean_usize_to_uint64(v___x_797_);
v___x_799_ = l_Nat_Big_ofUInt64(v___x_798_);
v___y_791_ = v___x_799_;
goto v___jp_790_;
}
v___jp_782_:
{
uint8_t v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; uint8_t v___x_789_; 
v___x_785_ = l_Nat_Big_cmp(v___y_783_, v___y_784_);
lean_dec_ref(v___y_784_);
lean_dec_ref(v___y_783_);
v___x_786_ = lean_box(v___x_785_);
v___x_787_ = lean_obj_tag_nat(v___x_786_);
lean_dec(v___x_786_);
v___x_788_ = lean_unsigned_to_nat(0u);
v___x_789_ = lean_nat_dec_eq(v___x_787_, v___x_788_);
return v___x_789_;
}
v___jp_790_:
{
uint8_t v___x_792_; 
v___x_792_ = lean_is_scalar(v_b_781_);
if (v___x_792_ == 0)
{
v___y_783_ = v___y_791_;
v___y_784_ = v_b_781_;
goto v___jp_782_;
}
else
{
size_t v___x_793_; uint64_t v___x_794_; lean_object* v___x_795_; 
v___x_793_ = lean_unbox(v_b_781_);
lean_dec(v_b_781_);
v___x_794_ = lean_usize_to_uint64(v___x_793_);
v___x_795_ = l_Nat_Big_ofUInt64(v___x_794_);
v___y_783_ = v___y_791_;
v___y_784_ = v___x_795_;
goto v___jp_782_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natLt___boxed(lean_object* v_a_800_, lean_object* v_b_801_){
_start:
{
uint8_t v_res_802_; lean_object* v_r_803_; 
v_res_802_ = lean_bignum_nat_big_lt(v_a_800_, v_b_801_);
v_r_803_ = lean_box(v_res_802_);
return v_r_803_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_land(lean_object* v_a_804_, lean_object* v_b_805_){
_start:
{
lean_object* v___y_807_; lean_object* v___y_808_; lean_object* v___y_823_; uint8_t v___x_828_; 
v___x_828_ = lean_is_scalar(v_a_804_);
if (v___x_828_ == 0)
{
v___y_823_ = v_a_804_;
goto v___jp_822_;
}
else
{
size_t v___x_829_; uint64_t v___x_830_; lean_object* v___x_831_; 
v___x_829_ = lean_unbox(v_a_804_);
lean_dec(v_a_804_);
v___x_830_ = lean_usize_to_uint64(v___x_829_);
v___x_831_ = l_Nat_Big_ofUInt64(v___x_830_);
v___y_823_ = v___x_831_;
goto v___jp_822_;
}
v___jp_806_:
{
lean_object* v___x_809_; size_t v___x_810_; size_t v___x_811_; size_t v___x_812_; size_t v___x_813_; uint8_t v___x_814_; 
v___x_809_ = l_Nat_Big_land(v___y_807_, v___y_808_);
lean_dec_ref(v___y_808_);
lean_dec_ref(v___y_807_);
v___x_810_ = lean_sarray_size(v___x_809_);
v___x_811_ = ((size_t)3ULL);
v___x_812_ = lean_usize_shift_right(v___x_810_, v___x_811_);
v___x_813_ = ((size_t)1ULL);
v___x_814_ = lean_usize_dec_le(v___x_812_, v___x_813_);
if (v___x_814_ == 0)
{
return v___x_809_;
}
else
{
uint64_t v_v_815_; size_t v___x_816_; size_t v___x_817_; uint64_t v___x_818_; uint8_t v___x_819_; 
v_v_815_ = l_Nat_Big_low64(v___x_809_);
v___x_816_ = ((size_t)18446744073709551615ULL);
v___x_817_ = lean_usize_shift_right(v___x_816_, v___x_813_);
v___x_818_ = lean_usize_to_uint64(v___x_817_);
v___x_819_ = lean_uint64_dec_le(v_v_815_, v___x_818_);
if (v___x_819_ == 0)
{
return v___x_809_;
}
else
{
size_t v___x_820_; lean_object* v___x_821_; 
lean_dec_ref(v___x_809_);
v___x_820_ = lean_uint64_to_usize(v_v_815_);
v___x_821_ = lean_box(v___x_820_);
return v___x_821_;
}
}
}
v___jp_822_:
{
uint8_t v___x_824_; 
v___x_824_ = lean_is_scalar(v_b_805_);
if (v___x_824_ == 0)
{
v___y_807_ = v___y_823_;
v___y_808_ = v_b_805_;
goto v___jp_806_;
}
else
{
size_t v___x_825_; uint64_t v___x_826_; lean_object* v___x_827_; 
v___x_825_ = lean_unbox(v_b_805_);
lean_dec(v_b_805_);
v___x_826_ = lean_usize_to_uint64(v___x_825_);
v___x_827_ = l_Nat_Big_ofUInt64(v___x_826_);
v___y_807_ = v___y_823_;
v___y_808_ = v___x_827_;
goto v___jp_806_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_lor(lean_object* v_a_832_, lean_object* v_b_833_){
_start:
{
lean_object* v___y_835_; lean_object* v___y_836_; lean_object* v___y_851_; uint8_t v___x_856_; 
v___x_856_ = lean_is_scalar(v_a_832_);
if (v___x_856_ == 0)
{
v___y_851_ = v_a_832_;
goto v___jp_850_;
}
else
{
size_t v___x_857_; uint64_t v___x_858_; lean_object* v___x_859_; 
v___x_857_ = lean_unbox(v_a_832_);
lean_dec(v_a_832_);
v___x_858_ = lean_usize_to_uint64(v___x_857_);
v___x_859_ = l_Nat_Big_ofUInt64(v___x_858_);
v___y_851_ = v___x_859_;
goto v___jp_850_;
}
v___jp_834_:
{
lean_object* v___x_837_; size_t v___x_838_; size_t v___x_839_; size_t v___x_840_; size_t v___x_841_; uint8_t v___x_842_; 
v___x_837_ = l_Nat_Big_lor(v___y_835_, v___y_836_);
lean_dec_ref(v___y_836_);
lean_dec_ref(v___y_835_);
v___x_838_ = lean_sarray_size(v___x_837_);
v___x_839_ = ((size_t)3ULL);
v___x_840_ = lean_usize_shift_right(v___x_838_, v___x_839_);
v___x_841_ = ((size_t)1ULL);
v___x_842_ = lean_usize_dec_le(v___x_840_, v___x_841_);
if (v___x_842_ == 0)
{
return v___x_837_;
}
else
{
uint64_t v_v_843_; size_t v___x_844_; size_t v___x_845_; uint64_t v___x_846_; uint8_t v___x_847_; 
v_v_843_ = l_Nat_Big_low64(v___x_837_);
v___x_844_ = ((size_t)18446744073709551615ULL);
v___x_845_ = lean_usize_shift_right(v___x_844_, v___x_841_);
v___x_846_ = lean_usize_to_uint64(v___x_845_);
v___x_847_ = lean_uint64_dec_le(v_v_843_, v___x_846_);
if (v___x_847_ == 0)
{
return v___x_837_;
}
else
{
size_t v___x_848_; lean_object* v___x_849_; 
lean_dec_ref(v___x_837_);
v___x_848_ = lean_uint64_to_usize(v_v_843_);
v___x_849_ = lean_box(v___x_848_);
return v___x_849_;
}
}
}
v___jp_850_:
{
uint8_t v___x_852_; 
v___x_852_ = lean_is_scalar(v_b_833_);
if (v___x_852_ == 0)
{
v___y_835_ = v___y_851_;
v___y_836_ = v_b_833_;
goto v___jp_834_;
}
else
{
size_t v___x_853_; uint64_t v___x_854_; lean_object* v___x_855_; 
v___x_853_ = lean_unbox(v_b_833_);
lean_dec(v_b_833_);
v___x_854_ = lean_usize_to_uint64(v___x_853_);
v___x_855_ = l_Nat_Big_ofUInt64(v___x_854_);
v___y_835_ = v___y_851_;
v___y_836_ = v___x_855_;
goto v___jp_834_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_xor(lean_object* v_a_860_, lean_object* v_b_861_){
_start:
{
lean_object* v___y_863_; lean_object* v___y_864_; lean_object* v___y_879_; uint8_t v___x_884_; 
v___x_884_ = lean_is_scalar(v_a_860_);
if (v___x_884_ == 0)
{
v___y_879_ = v_a_860_;
goto v___jp_878_;
}
else
{
size_t v___x_885_; uint64_t v___x_886_; lean_object* v___x_887_; 
v___x_885_ = lean_unbox(v_a_860_);
lean_dec(v_a_860_);
v___x_886_ = lean_usize_to_uint64(v___x_885_);
v___x_887_ = l_Nat_Big_ofUInt64(v___x_886_);
v___y_879_ = v___x_887_;
goto v___jp_878_;
}
v___jp_862_:
{
lean_object* v___x_865_; size_t v___x_866_; size_t v___x_867_; size_t v___x_868_; size_t v___x_869_; uint8_t v___x_870_; 
v___x_865_ = l_Nat_Big_xor(v___y_863_, v___y_864_);
lean_dec_ref(v___y_864_);
lean_dec_ref(v___y_863_);
v___x_866_ = lean_sarray_size(v___x_865_);
v___x_867_ = ((size_t)3ULL);
v___x_868_ = lean_usize_shift_right(v___x_866_, v___x_867_);
v___x_869_ = ((size_t)1ULL);
v___x_870_ = lean_usize_dec_le(v___x_868_, v___x_869_);
if (v___x_870_ == 0)
{
return v___x_865_;
}
else
{
uint64_t v_v_871_; size_t v___x_872_; size_t v___x_873_; uint64_t v___x_874_; uint8_t v___x_875_; 
v_v_871_ = l_Nat_Big_low64(v___x_865_);
v___x_872_ = ((size_t)18446744073709551615ULL);
v___x_873_ = lean_usize_shift_right(v___x_872_, v___x_869_);
v___x_874_ = lean_usize_to_uint64(v___x_873_);
v___x_875_ = lean_uint64_dec_le(v_v_871_, v___x_874_);
if (v___x_875_ == 0)
{
return v___x_865_;
}
else
{
size_t v___x_876_; lean_object* v___x_877_; 
lean_dec_ref(v___x_865_);
v___x_876_ = lean_uint64_to_usize(v_v_871_);
v___x_877_ = lean_box(v___x_876_);
return v___x_877_;
}
}
}
v___jp_878_:
{
uint8_t v___x_880_; 
v___x_880_ = lean_is_scalar(v_b_861_);
if (v___x_880_ == 0)
{
v___y_863_ = v___y_879_;
v___y_864_ = v_b_861_;
goto v___jp_862_;
}
else
{
size_t v___x_881_; uint64_t v___x_882_; lean_object* v___x_883_; 
v___x_881_ = lean_unbox(v_b_861_);
lean_dec(v_b_861_);
v___x_882_ = lean_usize_to_uint64(v___x_881_);
v___x_883_ = l_Nat_Big_ofUInt64(v___x_882_);
v___y_863_ = v___y_879_;
v___y_864_ = v___x_883_;
goto v___jp_862_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftl(lean_object* v_a_888_, lean_object* v_b_889_){
_start:
{
lean_object* v___y_894_; uint8_t v___y_910_; uint8_t v___x_919_; 
v___x_919_ = lean_is_scalar(v_a_888_);
if (v___x_919_ == 0)
{
v___y_910_ = v___x_919_;
goto v___jp_909_;
}
else
{
size_t v___x_920_; size_t v___x_921_; uint8_t v___x_922_; 
v___x_920_ = lean_unbox(v_a_888_);
v___x_921_ = ((size_t)0ULL);
v___x_922_ = lean_usize_dec_eq(v___x_920_, v___x_921_);
if (v___x_922_ == 0)
{
v___y_910_ = v___x_922_;
goto v___jp_909_;
}
else
{
lean_object* v___x_923_; 
lean_dec(v_b_889_);
lean_dec(v_a_888_);
v___x_923_ = lean_box(v___x_921_);
return v___x_923_;
}
}
v___jp_890_:
{
uint8_t v___x_891_; lean_object* v___x_892_; 
v___x_891_ = 0;
v___x_892_ = lean_bignum_panic_exponent_too_big(v___x_891_);
return v___x_892_;
}
v___jp_893_:
{
size_t v___x_895_; lean_object* v___x_896_; size_t v___x_897_; size_t v___x_898_; size_t v___x_899_; size_t v___x_900_; uint8_t v___x_901_; 
v___x_895_ = lean_unbox(v_b_889_);
lean_dec(v_b_889_);
v___x_896_ = l_Nat_Big_shiftLeft(v___y_894_, v___x_895_);
lean_dec_ref(v___y_894_);
v___x_897_ = lean_sarray_size(v___x_896_);
v___x_898_ = ((size_t)3ULL);
v___x_899_ = lean_usize_shift_right(v___x_897_, v___x_898_);
v___x_900_ = ((size_t)1ULL);
v___x_901_ = lean_usize_dec_le(v___x_899_, v___x_900_);
if (v___x_901_ == 0)
{
return v___x_896_;
}
else
{
uint64_t v_v_902_; size_t v___x_903_; size_t v___x_904_; uint64_t v___x_905_; uint8_t v___x_906_; 
v_v_902_ = l_Nat_Big_low64(v___x_896_);
v___x_903_ = ((size_t)18446744073709551615ULL);
v___x_904_ = lean_usize_shift_right(v___x_903_, v___x_900_);
v___x_905_ = lean_usize_to_uint64(v___x_904_);
v___x_906_ = lean_uint64_dec_le(v_v_902_, v___x_905_);
if (v___x_906_ == 0)
{
return v___x_896_;
}
else
{
size_t v___x_907_; lean_object* v___x_908_; 
lean_dec_ref(v___x_896_);
v___x_907_ = lean_uint64_to_usize(v_v_902_);
v___x_908_ = lean_box(v___x_907_);
return v___x_908_;
}
}
}
v___jp_909_:
{
uint8_t v___x_911_; 
v___x_911_ = lean_is_scalar(v_b_889_);
if (v___x_911_ == 0)
{
lean_dec(v_b_889_);
lean_dec(v_a_888_);
goto v___jp_890_;
}
else
{
if (v___y_910_ == 0)
{
size_t v___x_912_; size_t v___x_913_; uint8_t v___x_914_; 
v___x_912_ = ((size_t)4294967295ULL);
v___x_913_ = lean_unbox(v_b_889_);
v___x_914_ = lean_usize_dec_lt(v___x_912_, v___x_913_);
if (v___x_914_ == 0)
{
uint8_t v___x_915_; 
v___x_915_ = lean_is_scalar(v_a_888_);
if (v___x_915_ == 0)
{
v___y_894_ = v_a_888_;
goto v___jp_893_;
}
else
{
size_t v___x_916_; uint64_t v___x_917_; lean_object* v___x_918_; 
v___x_916_ = lean_unbox(v_a_888_);
lean_dec(v_a_888_);
v___x_917_ = lean_usize_to_uint64(v___x_916_);
v___x_918_ = l_Nat_Big_ofUInt64(v___x_917_);
v___y_894_ = v___x_918_;
goto v___jp_893_;
}
}
else
{
lean_dec(v_b_889_);
lean_dec(v_a_888_);
goto v___jp_890_;
}
}
else
{
lean_dec(v_b_889_);
lean_dec(v_a_888_);
goto v___jp_890_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftr(lean_object* v_a_924_, lean_object* v_b_925_){
_start:
{
lean_object* v___y_927_; uint8_t v___x_942_; 
v___x_942_ = lean_is_scalar(v_b_925_);
if (v___x_942_ == 0)
{
size_t v___x_943_; lean_object* v___x_944_; 
lean_dec(v_b_925_);
lean_dec(v_a_924_);
v___x_943_ = ((size_t)0ULL);
v___x_944_ = lean_box(v___x_943_);
return v___x_944_;
}
else
{
uint8_t v___x_945_; 
v___x_945_ = lean_is_scalar(v_a_924_);
if (v___x_945_ == 0)
{
v___y_927_ = v_a_924_;
goto v___jp_926_;
}
else
{
size_t v___x_946_; uint64_t v___x_947_; lean_object* v___x_948_; 
v___x_946_ = lean_unbox(v_a_924_);
lean_dec(v_a_924_);
v___x_947_ = lean_usize_to_uint64(v___x_946_);
v___x_948_ = l_Nat_Big_ofUInt64(v___x_947_);
v___y_927_ = v___x_948_;
goto v___jp_926_;
}
}
v___jp_926_:
{
size_t v___x_928_; lean_object* v___x_929_; size_t v___x_930_; size_t v___x_931_; size_t v___x_932_; size_t v___x_933_; uint8_t v___x_934_; 
v___x_928_ = lean_unbox(v_b_925_);
lean_dec(v_b_925_);
v___x_929_ = l_Nat_Big_shiftRight(v___y_927_, v___x_928_);
lean_dec_ref(v___y_927_);
v___x_930_ = lean_sarray_size(v___x_929_);
v___x_931_ = ((size_t)3ULL);
v___x_932_ = lean_usize_shift_right(v___x_930_, v___x_931_);
v___x_933_ = ((size_t)1ULL);
v___x_934_ = lean_usize_dec_le(v___x_932_, v___x_933_);
if (v___x_934_ == 0)
{
return v___x_929_;
}
else
{
uint64_t v_v_935_; size_t v___x_936_; size_t v___x_937_; uint64_t v___x_938_; uint8_t v___x_939_; 
v_v_935_ = l_Nat_Big_low64(v___x_929_);
v___x_936_ = ((size_t)18446744073709551615ULL);
v___x_937_ = lean_usize_shift_right(v___x_936_, v___x_933_);
v___x_938_ = lean_usize_to_uint64(v___x_937_);
v___x_939_ = lean_uint64_dec_le(v_v_935_, v___x_938_);
if (v___x_939_ == 0)
{
return v___x_929_;
}
else
{
size_t v___x_940_; lean_object* v___x_941_; 
lean_dec_ref(v___x_929_);
v___x_940_ = lean_uint64_to_usize(v_v_935_);
v___x_941_ = lean_box(v___x_940_);
return v___x_941_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_pow(lean_object* v_a_949_, lean_object* v_b_950_){
_start:
{
uint8_t v___x_959_; 
v___x_959_ = lean_is_scalar(v_b_950_);
if (v___x_959_ == 0)
{
lean_dec(v_b_950_);
goto v___jp_954_;
}
else
{
size_t v___x_960_; size_t v___x_961_; size_t v___y_963_; size_t v___y_964_; lean_object* v___y_981_; lean_object* v___y_996_; uint8_t v___x_1011_; 
v___x_960_ = ((size_t)4294967295ULL);
v___x_961_ = lean_unbox(v_b_950_);
lean_dec(v_b_950_);
v___x_1011_ = lean_usize_dec_lt(v___x_960_, v___x_961_);
if (v___x_1011_ == 0)
{
uint8_t v___x_1012_; 
v___x_1012_ = lean_is_scalar(v_a_949_);
if (v___x_1012_ == 0)
{
v___y_996_ = v_a_949_;
goto v___jp_995_;
}
else
{
size_t v___x_1013_; uint64_t v___x_1014_; lean_object* v___x_1015_; 
v___x_1013_ = lean_unbox(v_a_949_);
lean_dec(v_a_949_);
v___x_1014_ = lean_usize_to_uint64(v___x_1013_);
v___x_1015_ = l_Nat_Big_ofUInt64(v___x_1014_);
v___y_996_ = v___x_1015_;
goto v___jp_995_;
}
}
else
{
goto v___jp_954_;
}
v___jp_962_:
{
uint64_t v___x_965_; lean_object* v___x_966_; size_t v___x_967_; lean_object* v___x_968_; size_t v___x_969_; size_t v___x_970_; size_t v___x_971_; uint8_t v___x_972_; 
v___x_965_ = 1ULL;
v___x_966_ = l_Nat_Big_ofUInt64(v___x_965_);
v___x_967_ = lean_usize_mul(v___y_963_, v___x_961_);
v___x_968_ = l_Nat_Big_shiftLeft(v___x_966_, v___x_967_);
lean_dec_ref(v___x_966_);
v___x_969_ = lean_sarray_size(v___x_968_);
v___x_970_ = lean_usize_shift_right(v___x_969_, v___y_964_);
v___x_971_ = ((size_t)1ULL);
v___x_972_ = lean_usize_dec_le(v___x_970_, v___x_971_);
if (v___x_972_ == 0)
{
return v___x_968_;
}
else
{
uint64_t v_v_973_; size_t v___x_974_; size_t v___x_975_; uint64_t v___x_976_; uint8_t v___x_977_; 
v_v_973_ = l_Nat_Big_low64(v___x_968_);
v___x_974_ = ((size_t)18446744073709551615ULL);
v___x_975_ = lean_usize_shift_right(v___x_974_, v___x_971_);
v___x_976_ = lean_usize_to_uint64(v___x_975_);
v___x_977_ = lean_uint64_dec_le(v_v_973_, v___x_976_);
if (v___x_977_ == 0)
{
return v___x_968_;
}
else
{
size_t v___x_978_; lean_object* v___x_979_; 
lean_dec_ref(v___x_968_);
v___x_978_ = lean_uint64_to_usize(v_v_973_);
v___x_979_ = lean_box(v___x_978_);
return v___x_979_;
}
}
}
v___jp_980_:
{
lean_object* v___x_982_; size_t v___x_983_; size_t v___x_984_; size_t v___x_985_; size_t v___x_986_; uint8_t v___x_987_; 
v___x_982_ = l_Nat_Big_pow(v___y_981_, v___x_961_);
v___x_983_ = lean_sarray_size(v___x_982_);
v___x_984_ = ((size_t)3ULL);
v___x_985_ = lean_usize_shift_right(v___x_983_, v___x_984_);
v___x_986_ = ((size_t)1ULL);
v___x_987_ = lean_usize_dec_le(v___x_985_, v___x_986_);
if (v___x_987_ == 0)
{
return v___x_982_;
}
else
{
uint64_t v_v_988_; size_t v___x_989_; size_t v___x_990_; uint64_t v___x_991_; uint8_t v___x_992_; 
v_v_988_ = l_Nat_Big_low64(v___x_982_);
v___x_989_ = ((size_t)18446744073709551615ULL);
v___x_990_ = lean_usize_shift_right(v___x_989_, v___x_986_);
v___x_991_ = lean_usize_to_uint64(v___x_990_);
v___x_992_ = lean_uint64_dec_le(v_v_988_, v___x_991_);
if (v___x_992_ == 0)
{
return v___x_982_;
}
else
{
size_t v___x_993_; lean_object* v___x_994_; 
lean_dec_ref(v___x_982_);
v___x_993_ = lean_uint64_to_usize(v_v_988_);
v___x_994_ = lean_box(v___x_993_);
return v___x_994_;
}
}
}
v___jp_995_:
{
size_t v___x_997_; size_t v___x_998_; size_t v___x_999_; size_t v___x_1000_; uint8_t v___x_1001_; 
v___x_997_ = lean_sarray_size(v___y_996_);
v___x_998_ = ((size_t)3ULL);
v___x_999_ = lean_usize_shift_right(v___x_997_, v___x_998_);
v___x_1000_ = ((size_t)0ULL);
v___x_1001_ = lean_usize_dec_eq(v___x_999_, v___x_1000_);
if (v___x_1001_ == 0)
{
size_t v___x_1002_; size_t v___x_1003_; uint8_t v___x_1004_; 
v___x_1002_ = l_Nat_Big_trailingZeros(v___y_996_);
v___x_1003_ = l_Nat_Big_log2(v___y_996_);
v___x_1004_ = lean_usize_dec_eq(v___x_1002_, v___x_1003_);
if (v___x_1004_ == 0)
{
v___y_981_ = v___y_996_;
goto v___jp_980_;
}
else
{
uint8_t v___x_1005_; 
lean_dec_ref(v___y_996_);
v___x_1005_ = lean_usize_dec_eq(v___x_1003_, v___x_1000_);
if (v___x_1005_ == 0)
{
size_t v___x_1006_; size_t v___x_1007_; uint8_t v___x_1008_; 
v___x_1006_ = ((size_t)18446744073709551615ULL);
v___x_1007_ = lean_usize_div(v___x_1006_, v___x_1003_);
v___x_1008_ = lean_usize_dec_lt(v___x_1007_, v___x_961_);
if (v___x_1008_ == 0)
{
v___y_963_ = v___x_1003_;
v___y_964_ = v___x_998_;
goto v___jp_962_;
}
else
{
uint8_t v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = 1;
v___x_1010_ = lean_bignum_panic_exponent_too_big(v___x_1009_);
return v___x_1010_;
}
}
else
{
v___y_963_ = v___x_1003_;
v___y_964_ = v___x_998_;
goto v___jp_962_;
}
}
}
else
{
v___y_981_ = v___y_996_;
goto v___jp_980_;
}
}
}
v___jp_951_:
{
uint8_t v___x_952_; lean_object* v___x_953_; 
v___x_952_ = 1;
v___x_953_ = lean_bignum_panic_exponent_too_big(v___x_952_);
return v___x_953_;
}
v___jp_954_:
{
uint8_t v___x_955_; 
v___x_955_ = lean_is_scalar(v_a_949_);
if (v___x_955_ == 0)
{
lean_dec(v_a_949_);
goto v___jp_951_;
}
else
{
size_t v___x_956_; size_t v___x_957_; uint8_t v___x_958_; 
v___x_956_ = lean_unbox(v_a_949_);
v___x_957_ = ((size_t)1ULL);
v___x_958_ = lean_usize_dec_le(v___x_956_, v___x_957_);
if (v___x_958_ == 0)
{
lean_dec(v_a_949_);
goto v___jp_951_;
}
else
{
return v_a_949_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_powmod(lean_object* v_b_1016_, lean_object* v_e_1017_, lean_object* v_m_1018_){
_start:
{
lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1044_; uint8_t v___x_1061_; 
v___x_1061_ = lean_is_scalar(v_m_1018_);
if (v___x_1061_ == 0)
{
goto v___jp_1054_;
}
else
{
size_t v___x_1062_; size_t v___x_1063_; uint8_t v___x_1064_; 
v___x_1062_ = lean_unbox(v_m_1018_);
v___x_1063_ = ((size_t)0ULL);
v___x_1064_ = lean_usize_dec_eq(v___x_1062_, v___x_1063_);
if (v___x_1064_ == 0)
{
goto v___jp_1054_;
}
else
{
lean_object* v___x_1065_; 
lean_dec(v_m_1018_);
v___x_1065_ = lean_bignum_nat_pow(v_b_1016_, v_e_1017_);
return v___x_1065_;
}
}
v___jp_1019_:
{
lean_object* v___x_1023_; size_t v___x_1024_; size_t v___x_1025_; size_t v___x_1026_; size_t v___x_1027_; uint8_t v___x_1028_; 
v___x_1023_ = l_Nat_Big_powMod(v___y_1020_, v___y_1021_, v___y_1022_);
lean_dec_ref(v___y_1021_);
v___x_1024_ = lean_sarray_size(v___x_1023_);
v___x_1025_ = ((size_t)3ULL);
v___x_1026_ = lean_usize_shift_right(v___x_1024_, v___x_1025_);
v___x_1027_ = ((size_t)1ULL);
v___x_1028_ = lean_usize_dec_le(v___x_1026_, v___x_1027_);
if (v___x_1028_ == 0)
{
return v___x_1023_;
}
else
{
uint64_t v_v_1029_; size_t v___x_1030_; size_t v___x_1031_; uint64_t v___x_1032_; uint8_t v___x_1033_; 
v_v_1029_ = l_Nat_Big_low64(v___x_1023_);
v___x_1030_ = ((size_t)18446744073709551615ULL);
v___x_1031_ = lean_usize_shift_right(v___x_1030_, v___x_1027_);
v___x_1032_ = lean_usize_to_uint64(v___x_1031_);
v___x_1033_ = lean_uint64_dec_le(v_v_1029_, v___x_1032_);
if (v___x_1033_ == 0)
{
return v___x_1023_;
}
else
{
size_t v___x_1034_; lean_object* v___x_1035_; 
lean_dec_ref(v___x_1023_);
v___x_1034_ = lean_uint64_to_usize(v_v_1029_);
v___x_1035_ = lean_box(v___x_1034_);
return v___x_1035_;
}
}
}
v___jp_1036_:
{
uint8_t v___x_1039_; 
v___x_1039_ = lean_is_scalar(v_m_1018_);
if (v___x_1039_ == 0)
{
v___y_1020_ = v___y_1037_;
v___y_1021_ = v___y_1038_;
v___y_1022_ = v_m_1018_;
goto v___jp_1019_;
}
else
{
size_t v___x_1040_; uint64_t v___x_1041_; lean_object* v___x_1042_; 
v___x_1040_ = lean_unbox(v_m_1018_);
lean_dec(v_m_1018_);
v___x_1041_ = lean_usize_to_uint64(v___x_1040_);
v___x_1042_ = l_Nat_Big_ofUInt64(v___x_1041_);
v___y_1020_ = v___y_1037_;
v___y_1021_ = v___y_1038_;
v___y_1022_ = v___x_1042_;
goto v___jp_1019_;
}
}
v___jp_1043_:
{
uint8_t v___x_1045_; 
v___x_1045_ = lean_is_scalar(v_e_1017_);
if (v___x_1045_ == 0)
{
v___y_1037_ = v___y_1044_;
v___y_1038_ = v_e_1017_;
goto v___jp_1036_;
}
else
{
size_t v___x_1046_; uint64_t v___x_1047_; lean_object* v___x_1048_; 
v___x_1046_ = lean_unbox(v_e_1017_);
lean_dec(v_e_1017_);
v___x_1047_ = lean_usize_to_uint64(v___x_1046_);
v___x_1048_ = l_Nat_Big_ofUInt64(v___x_1047_);
v___y_1037_ = v___y_1044_;
v___y_1038_ = v___x_1048_;
goto v___jp_1036_;
}
}
v___jp_1049_:
{
uint8_t v___x_1050_; 
v___x_1050_ = lean_is_scalar(v_b_1016_);
if (v___x_1050_ == 0)
{
v___y_1044_ = v_b_1016_;
goto v___jp_1043_;
}
else
{
size_t v___x_1051_; uint64_t v___x_1052_; lean_object* v___x_1053_; 
v___x_1051_ = lean_unbox(v_b_1016_);
lean_dec(v_b_1016_);
v___x_1052_ = lean_usize_to_uint64(v___x_1051_);
v___x_1053_ = l_Nat_Big_ofUInt64(v___x_1052_);
v___y_1044_ = v___x_1053_;
goto v___jp_1043_;
}
}
v___jp_1054_:
{
uint8_t v___x_1055_; 
v___x_1055_ = lean_is_scalar(v_m_1018_);
if (v___x_1055_ == 0)
{
goto v___jp_1049_;
}
else
{
size_t v___x_1056_; size_t v___x_1057_; uint8_t v___x_1058_; 
v___x_1056_ = lean_unbox(v_m_1018_);
v___x_1057_ = ((size_t)1ULL);
v___x_1058_ = lean_usize_dec_eq(v___x_1056_, v___x_1057_);
if (v___x_1058_ == 0)
{
goto v___jp_1049_;
}
else
{
size_t v___x_1059_; lean_object* v___x_1060_; 
lean_dec(v_m_1018_);
lean_dec(v_e_1017_);
lean_dec(v_b_1016_);
v___x_1059_ = ((size_t)0ULL);
v___x_1060_ = lean_box(v___x_1059_);
return v___x_1060_;
}
}
}
}
}
LEAN_EXPORT size_t l_Nat_Big_Runtime_gcdUSize(size_t v_a_1066_, size_t v_b_1067_){
_start:
{
size_t v___x_1068_; uint8_t v___x_1069_; 
v___x_1068_ = ((size_t)0ULL);
v___x_1069_ = lean_usize_dec_eq(v_b_1067_, v___x_1068_);
if (v___x_1069_ == 0)
{
size_t v___x_1070_; 
v___x_1070_ = lean_usize_mod(v_a_1066_, v_b_1067_);
v_a_1066_ = v_b_1067_;
v_b_1067_ = v___x_1070_;
goto _start;
}
else
{
return v_a_1066_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_gcdUSize___boxed(lean_object* v_a_1072_, lean_object* v_b_1073_){
_start:
{
size_t v_a_boxed_1074_; size_t v_b_boxed_1075_; size_t v_res_1076_; lean_object* v_r_1077_; 
v_a_boxed_1074_ = lean_unbox_usize(v_a_1072_);
lean_dec(v_a_1072_);
v_b_boxed_1075_ = lean_unbox_usize(v_b_1073_);
lean_dec(v_b_1073_);
v_res_1076_ = l_Nat_Big_Runtime_gcdUSize(v_a_boxed_1074_, v_b_boxed_1075_);
v_r_1077_ = lean_box_usize(v_res_1076_);
return v_r_1077_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_gcd(lean_object* v_a_1078_, lean_object* v_b_1079_){
_start:
{
lean_object* v___y_1081_; lean_object* v___y_1082_; lean_object* v___y_1097_; uint8_t v___x_1107_; 
v___x_1107_ = lean_is_scalar(v_a_1078_);
if (v___x_1107_ == 0)
{
goto v___jp_1102_;
}
else
{
uint8_t v___x_1108_; 
v___x_1108_ = lean_is_scalar(v_b_1079_);
if (v___x_1108_ == 0)
{
goto v___jp_1102_;
}
else
{
size_t v___x_1109_; size_t v___x_1110_; size_t v___x_1111_; lean_object* v___x_1112_; 
v___x_1109_ = lean_unbox(v_a_1078_);
lean_dec(v_a_1078_);
v___x_1110_ = lean_unbox(v_b_1079_);
lean_dec(v_b_1079_);
v___x_1111_ = l_Nat_Big_Runtime_gcdUSize(v___x_1109_, v___x_1110_);
v___x_1112_ = lean_box(v___x_1111_);
return v___x_1112_;
}
}
v___jp_1080_:
{
lean_object* v___x_1083_; size_t v___x_1084_; size_t v___x_1085_; size_t v___x_1086_; size_t v___x_1087_; uint8_t v___x_1088_; 
v___x_1083_ = l_Nat_Big_gcd(v___y_1081_, v___y_1082_);
v___x_1084_ = lean_sarray_size(v___x_1083_);
v___x_1085_ = ((size_t)3ULL);
v___x_1086_ = lean_usize_shift_right(v___x_1084_, v___x_1085_);
v___x_1087_ = ((size_t)1ULL);
v___x_1088_ = lean_usize_dec_le(v___x_1086_, v___x_1087_);
if (v___x_1088_ == 0)
{
return v___x_1083_;
}
else
{
uint64_t v_v_1089_; size_t v___x_1090_; size_t v___x_1091_; uint64_t v___x_1092_; uint8_t v___x_1093_; 
v_v_1089_ = l_Nat_Big_low64(v___x_1083_);
v___x_1090_ = ((size_t)18446744073709551615ULL);
v___x_1091_ = lean_usize_shift_right(v___x_1090_, v___x_1087_);
v___x_1092_ = lean_usize_to_uint64(v___x_1091_);
v___x_1093_ = lean_uint64_dec_le(v_v_1089_, v___x_1092_);
if (v___x_1093_ == 0)
{
return v___x_1083_;
}
else
{
size_t v___x_1094_; lean_object* v___x_1095_; 
lean_dec_ref(v___x_1083_);
v___x_1094_ = lean_uint64_to_usize(v_v_1089_);
v___x_1095_ = lean_box(v___x_1094_);
return v___x_1095_;
}
}
}
v___jp_1096_:
{
uint8_t v___x_1098_; 
v___x_1098_ = lean_is_scalar(v_b_1079_);
if (v___x_1098_ == 0)
{
v___y_1081_ = v___y_1097_;
v___y_1082_ = v_b_1079_;
goto v___jp_1080_;
}
else
{
size_t v___x_1099_; uint64_t v___x_1100_; lean_object* v___x_1101_; 
v___x_1099_ = lean_unbox(v_b_1079_);
lean_dec(v_b_1079_);
v___x_1100_ = lean_usize_to_uint64(v___x_1099_);
v___x_1101_ = l_Nat_Big_ofUInt64(v___x_1100_);
v___y_1081_ = v___y_1097_;
v___y_1082_ = v___x_1101_;
goto v___jp_1080_;
}
}
v___jp_1102_:
{
uint8_t v___x_1103_; 
v___x_1103_ = lean_is_scalar(v_a_1078_);
if (v___x_1103_ == 0)
{
v___y_1097_ = v_a_1078_;
goto v___jp_1096_;
}
else
{
size_t v___x_1104_; uint64_t v___x_1105_; lean_object* v___x_1106_; 
v___x_1104_ = lean_unbox(v_a_1078_);
lean_dec(v_a_1078_);
v___x_1105_ = lean_usize_to_uint64(v___x_1104_);
v___x_1106_ = l_Nat_Big_ofUInt64(v___x_1105_);
v___y_1097_ = v___x_1106_;
goto v___jp_1096_;
}
}
}
}
LEAN_EXPORT size_t l_Nat_Big_Runtime_log2USize(size_t v_n_1113_){
_start:
{
uint64_t v___x_1114_; uint64_t v___x_1115_; size_t v___x_1116_; 
v___x_1114_ = lean_usize_to_uint64(v_n_1113_);
v___x_1115_ = lean_uint64_log2(v___x_1114_);
v___x_1116_ = lean_uint64_to_usize(v___x_1115_);
return v___x_1116_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_log2USize___boxed(lean_object* v_n_1117_){
_start:
{
size_t v_n_boxed_1118_; size_t v_res_1119_; lean_object* v_r_1120_; 
v_n_boxed_1118_ = lean_unbox_usize(v_n_1117_);
lean_dec(v_n_1117_);
v_res_1119_ = l_Nat_Big_Runtime_log2USize(v_n_boxed_1118_);
v_r_1120_ = lean_box_usize(v_res_1119_);
return v_r_1120_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_log2(lean_object* v_a_1121_){
_start:
{
uint8_t v___x_1122_; 
v___x_1122_ = lean_is_scalar(v_a_1121_);
if (v___x_1122_ == 0)
{
size_t v___x_1123_; lean_object* v___x_1124_; 
v___x_1123_ = l_Nat_Big_log2(v_a_1121_);
lean_dec(v_a_1121_);
v___x_1124_ = lean_usize_to_nat(v___x_1123_);
return v___x_1124_;
}
else
{
size_t v___x_1125_; size_t v___x_1126_; lean_object* v___x_1127_; 
v___x_1125_ = lean_unbox(v_a_1121_);
lean_dec(v_a_1121_);
v___x_1126_ = l_Nat_Big_Runtime_log2USize(v___x_1125_);
v___x_1127_ = lean_box(v___x_1126_);
return v___x_1127_;
}
}
}
LEAN_EXPORT size_t lean_bignum_nat_size_in_bytes(lean_object* v_a_1128_){
_start:
{
uint8_t v___x_1129_; 
v___x_1129_ = lean_is_scalar(v_a_1128_);
if (v___x_1129_ == 0)
{
size_t v___x_1130_; 
v___x_1130_ = lean_sarray_size(v_a_1128_);
lean_dec(v_a_1128_);
return v___x_1130_;
}
else
{
lean_object* v___x_1131_; lean_object* v___x_1132_; uint8_t v___x_1133_; 
lean_dec(v_a_1128_);
v___x_1131_ = l_System_Platform_numBits;
v___x_1132_ = lean_unsigned_to_nat(64u);
v___x_1133_ = lean_nat_dec_eq(v___x_1131_, v___x_1132_);
if (v___x_1133_ == 0)
{
size_t v___x_1134_; 
v___x_1134_ = ((size_t)4ULL);
return v___x_1134_;
}
else
{
size_t v___x_1135_; 
v___x_1135_ = ((size_t)8ULL);
return v___x_1135_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natSizeInBytes___boxed(lean_object* v_a_1136_){
_start:
{
size_t v_res_1137_; lean_object* v_r_1138_; 
v_res_1137_ = lean_bignum_nat_size_in_bytes(v_a_1136_);
v_r_1138_ = lean_box_usize(v_res_1137_);
return v_r_1138_;
}
}
LEAN_EXPORT size_t l_Nat_Big_Runtime_trailingZerosUSize(size_t v_n_1139_){
_start:
{
size_t v___x_1140_; size_t v___x_1141_; size_t v___x_1142_; size_t v___x_1143_; 
v___x_1140_ = ((size_t)0ULL);
v___x_1141_ = lean_usize_sub(v___x_1140_, v_n_1139_);
v___x_1142_ = lean_usize_land(v_n_1139_, v___x_1141_);
v___x_1143_ = l_Nat_Big_Runtime_log2USize(v___x_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_trailingZerosUSize___boxed(lean_object* v_n_1144_){
_start:
{
size_t v_n_boxed_1145_; size_t v_res_1146_; lean_object* v_r_1147_; 
v_n_boxed_1145_ = lean_unbox_usize(v_n_1144_);
lean_dec(v_n_1144_);
v_res_1146_ = l_Nat_Big_Runtime_trailingZerosUSize(v_n_boxed_1145_);
v_r_1147_ = lean_box_usize(v_res_1146_);
return v_r_1147_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_trailing_zeros(lean_object* v_a_1148_){
_start:
{
uint8_t v___x_1149_; 
v___x_1149_ = lean_is_scalar(v_a_1148_);
if (v___x_1149_ == 0)
{
size_t v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = l_Nat_Big_trailingZeros(v_a_1148_);
lean_dec(v_a_1148_);
v___x_1151_ = lean_usize_to_nat(v___x_1150_);
return v___x_1151_;
}
else
{
size_t v___x_1152_; size_t v___x_1153_; size_t v___x_1154_; size_t v___x_1155_; size_t v___x_1156_; lean_object* v___x_1157_; 
v___x_1152_ = lean_unbox(v_a_1148_);
lean_dec(v_a_1148_);
v___x_1153_ = ((size_t)0ULL);
v___x_1154_ = lean_usize_sub(v___x_1153_, v___x_1152_);
v___x_1155_ = lean_usize_land(v___x_1152_, v___x_1154_);
v___x_1156_ = l_Nat_Big_Runtime_log2USize(v___x_1155_);
v___x_1157_ = lean_box(v___x_1156_);
return v___x_1157_;
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_trailing_zeros(lean_object* v_a_1158_){
_start:
{
uint32_t v___y_1160_; uint8_t v___x_1168_; 
v___x_1168_ = lean_is_scalar(v_a_1158_);
if (v___x_1168_ == 0)
{
size_t v___x_1169_; lean_object* v___x_1170_; 
v___x_1169_ = l_Nat_Big_trailingZeros(v_a_1158_);
lean_dec(v_a_1158_);
v___x_1170_ = lean_usize_to_nat(v___x_1169_);
return v___x_1170_;
}
else
{
size_t v___x_1171_; uint32_t v_v_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; uint8_t v___x_1175_; 
v___x_1171_ = lean_unbox(v_a_1158_);
lean_dec(v_a_1158_);
v_v_1172_ = lean_usize_to_uint32(v___x_1171_);
v___x_1173_ = l_System_Platform_numBits;
v___x_1174_ = lean_unsigned_to_nat(64u);
v___x_1175_ = lean_nat_dec_eq(v___x_1173_, v___x_1174_);
if (v___x_1175_ == 0)
{
uint32_t v___x_1176_; uint32_t v___x_1177_; uint32_t v___x_1178_; uint8_t v___x_1179_; 
v___x_1176_ = 1073741824;
v___x_1177_ = lean_uint32_land(v_v_1172_, v___x_1176_);
v___x_1178_ = 0;
v___x_1179_ = lean_uint32_dec_eq(v___x_1177_, v___x_1178_);
if (v___x_1179_ == 0)
{
uint32_t v___x_1180_; uint32_t v___x_1181_; 
v___x_1180_ = 2147483648;
v___x_1181_ = lean_uint32_lor(v_v_1172_, v___x_1180_);
v___y_1160_ = v___x_1181_;
goto v___jp_1159_;
}
else
{
v___y_1160_ = v_v_1172_;
goto v___jp_1159_;
}
}
else
{
v___y_1160_ = v_v_1172_;
goto v___jp_1159_;
}
}
v___jp_1159_:
{
uint64_t v_v_1161_; uint64_t v___x_1162_; uint64_t v___x_1163_; uint64_t v___x_1164_; uint64_t v___x_1165_; size_t v___x_1166_; lean_object* v___x_1167_; 
v_v_1161_ = lean_int32_to_int64(v___y_1160_);
v___x_1162_ = 0ULL;
v___x_1163_ = lean_uint64_sub(v___x_1162_, v_v_1161_);
v___x_1164_ = lean_uint64_land(v_v_1161_, v___x_1163_);
v___x_1165_ = lean_uint64_log2(v___x_1164_);
v___x_1166_ = lean_uint64_to_usize(v___x_1165_);
v___x_1167_ = lean_box(v___x_1166_);
return v___x_1167_;
}
}
}
LEAN_EXPORT lean_object* lean_big_int_to_nat(lean_object* v_a_1182_){
_start:
{
size_t v___x_1183_; size_t v___x_1184_; size_t v___x_1185_; size_t v___x_1186_; uint8_t v___x_1187_; 
v___x_1183_ = lean_sarray_size(v_a_1182_);
v___x_1184_ = ((size_t)3ULL);
v___x_1185_ = lean_usize_shift_right(v___x_1183_, v___x_1184_);
v___x_1186_ = ((size_t)1ULL);
v___x_1187_ = lean_usize_dec_le(v___x_1185_, v___x_1186_);
if (v___x_1187_ == 0)
{
return v_a_1182_;
}
else
{
uint64_t v_v_1188_; size_t v___x_1189_; size_t v___x_1190_; uint64_t v___x_1191_; uint8_t v___x_1192_; 
v_v_1188_ = l_Nat_Big_low64(v_a_1182_);
v___x_1189_ = ((size_t)18446744073709551615ULL);
v___x_1190_ = lean_usize_shift_right(v___x_1189_, v___x_1186_);
v___x_1191_ = lean_usize_to_uint64(v___x_1190_);
v___x_1192_ = lean_uint64_dec_le(v_v_1188_, v___x_1191_);
if (v___x_1192_ == 0)
{
return v_a_1182_;
}
else
{
size_t v___x_1193_; lean_object* v___x_1194_; 
lean_dec(v_a_1182_);
v___x_1193_ = lean_uint64_to_usize(v_v_1188_);
v___x_1194_ = lean_box(v___x_1193_);
return v___x_1194_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intBinop(lean_object* v_f_1195_, lean_object* v_a_1196_, lean_object* v_b_1197_){
_start:
{
lean_object* v___y_1199_; uint8_t v___y_1200_; uint8_t v_isNeg_1201_; lean_object* v_mag_1202_; uint8_t v___y_1210_; lean_object* v___y_1211_; uint8_t v___y_1212_; uint32_t v___y_1213_; uint8_t v_isNeg_1223_; lean_object* v_mag_1224_; uint8_t v___x_1242_; uint32_t v___y_1244_; 
v___x_1242_ = lean_is_scalar(v_a_1196_);
if (v___x_1242_ == 0)
{
size_t v___x_1253_; size_t v___x_1254_; size_t v___x_1255_; size_t v___x_1256_; uint8_t v___x_1257_; 
v___x_1253_ = lean_sarray_size(v_a_1196_);
v___x_1254_ = ((size_t)7ULL);
v___x_1255_ = lean_usize_land(v___x_1253_, v___x_1254_);
v___x_1256_ = ((size_t)1ULL);
v___x_1257_ = lean_usize_dec_eq(v___x_1255_, v___x_1256_);
lean_inc(v_a_1196_);
v_isNeg_1223_ = v___x_1257_;
v_mag_1224_ = v_a_1196_;
goto v___jp_1222_;
}
else
{
size_t v___x_1258_; uint32_t v_v_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; uint8_t v___x_1262_; 
v___x_1258_ = lean_unbox(v_a_1196_);
v_v_1259_ = lean_usize_to_uint32(v___x_1258_);
v___x_1260_ = l_System_Platform_numBits;
v___x_1261_ = lean_unsigned_to_nat(64u);
v___x_1262_ = lean_nat_dec_eq(v___x_1260_, v___x_1261_);
if (v___x_1262_ == 0)
{
uint32_t v___x_1263_; uint32_t v___x_1264_; uint32_t v___x_1265_; uint8_t v___x_1266_; 
v___x_1263_ = 1073741824;
v___x_1264_ = lean_uint32_land(v_v_1259_, v___x_1263_);
v___x_1265_ = 0;
v___x_1266_ = lean_uint32_dec_eq(v___x_1264_, v___x_1265_);
if (v___x_1266_ == 0)
{
uint32_t v___x_1267_; uint32_t v___x_1268_; 
v___x_1267_ = 2147483648;
v___x_1268_ = lean_uint32_lor(v_v_1259_, v___x_1267_);
v___y_1244_ = v___x_1268_;
goto v___jp_1243_;
}
else
{
v___y_1244_ = v_v_1259_;
goto v___jp_1243_;
}
}
else
{
v___y_1244_ = v_v_1259_;
goto v___jp_1243_;
}
}
v___jp_1198_:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; uint8_t v_isNeg_1206_; lean_object* v_mag_1207_; lean_object* v___x_1208_; 
v___x_1203_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1203_, 0, v___y_1199_);
lean_ctor_set_uint8(v___x_1203_, sizeof(void*)*1, v___y_1200_);
v___x_1204_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1204_, 0, v_mag_1202_);
lean_ctor_set_uint8(v___x_1204_, sizeof(void*)*1, v_isNeg_1201_);
v___x_1205_ = lean_apply_2(v_f_1195_, v___x_1203_, v___x_1204_);
v_isNeg_1206_ = lean_ctor_get_uint8(v___x_1205_, sizeof(void*)*1);
v_mag_1207_ = lean_ctor_get(v___x_1205_, 0);
lean_inc_ref(v_mag_1207_);
lean_dec_ref(v___x_1205_);
v___x_1208_ = l_Nat_Big_Runtime_ofIntMag(v_isNeg_1206_, v_mag_1207_);
return v___x_1208_;
}
v___jp_1209_:
{
uint64_t v___x_1214_; lean_object* v___x_1215_; uint64_t v___x_1216_; uint8_t v___x_1217_; 
v___x_1214_ = lean_int32_to_int64(v___y_1213_);
v___x_1215_ = lean_unsigned_to_nat(0u);
v___x_1216_ = lean_int64_of_nat(v___x_1215_);
v___x_1217_ = lean_int64_dec_lt(v___x_1214_, v___x_1216_);
if (v___x_1217_ == 0)
{
lean_object* v___x_1218_; 
v___x_1218_ = l_Nat_Big_ofUInt64(v___x_1214_);
v___y_1199_ = v___y_1211_;
v___y_1200_ = v___y_1212_;
v_isNeg_1201_ = v___x_1217_;
v_mag_1202_ = v___x_1218_;
goto v___jp_1198_;
}
else
{
uint64_t v___x_1219_; uint64_t v___x_1220_; lean_object* v___x_1221_; 
v___x_1219_ = 0ULL;
v___x_1220_ = lean_uint64_sub(v___x_1219_, v___x_1214_);
v___x_1221_ = l_Nat_Big_ofUInt64(v___x_1220_);
v___y_1199_ = v___y_1211_;
v___y_1200_ = v___y_1212_;
v_isNeg_1201_ = v___y_1210_;
v_mag_1202_ = v___x_1221_;
goto v___jp_1198_;
}
}
v___jp_1222_:
{
uint8_t v___x_1225_; 
v___x_1225_ = lean_is_scalar(v_b_1197_);
if (v___x_1225_ == 0)
{
size_t v___x_1226_; size_t v___x_1227_; size_t v___x_1228_; size_t v___x_1229_; uint8_t v___x_1230_; 
v___x_1226_ = lean_sarray_size(v_b_1197_);
v___x_1227_ = ((size_t)7ULL);
v___x_1228_ = lean_usize_land(v___x_1226_, v___x_1227_);
v___x_1229_ = ((size_t)1ULL);
v___x_1230_ = lean_usize_dec_eq(v___x_1228_, v___x_1229_);
lean_inc(v_b_1197_);
v___y_1199_ = v_mag_1224_;
v___y_1200_ = v_isNeg_1223_;
v_isNeg_1201_ = v___x_1230_;
v_mag_1202_ = v_b_1197_;
goto v___jp_1198_;
}
else
{
size_t v___x_1231_; uint32_t v_v_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; uint8_t v___x_1235_; 
v___x_1231_ = lean_unbox(v_b_1197_);
v_v_1232_ = lean_usize_to_uint32(v___x_1231_);
v___x_1233_ = l_System_Platform_numBits;
v___x_1234_ = lean_unsigned_to_nat(64u);
v___x_1235_ = lean_nat_dec_eq(v___x_1233_, v___x_1234_);
if (v___x_1235_ == 0)
{
uint32_t v___x_1236_; uint32_t v___x_1237_; uint32_t v___x_1238_; uint8_t v___x_1239_; 
v___x_1236_ = 1073741824;
v___x_1237_ = lean_uint32_land(v_v_1232_, v___x_1236_);
v___x_1238_ = 0;
v___x_1239_ = lean_uint32_dec_eq(v___x_1237_, v___x_1238_);
if (v___x_1239_ == 0)
{
uint32_t v___x_1240_; uint32_t v___x_1241_; 
v___x_1240_ = 2147483648;
v___x_1241_ = lean_uint32_lor(v_v_1232_, v___x_1240_);
v___y_1210_ = v___x_1225_;
v___y_1211_ = v_mag_1224_;
v___y_1212_ = v_isNeg_1223_;
v___y_1213_ = v___x_1241_;
goto v___jp_1209_;
}
else
{
v___y_1210_ = v___x_1225_;
v___y_1211_ = v_mag_1224_;
v___y_1212_ = v_isNeg_1223_;
v___y_1213_ = v_v_1232_;
goto v___jp_1209_;
}
}
else
{
v___y_1210_ = v___x_1225_;
v___y_1211_ = v_mag_1224_;
v___y_1212_ = v_isNeg_1223_;
v___y_1213_ = v_v_1232_;
goto v___jp_1209_;
}
}
}
v___jp_1243_:
{
uint64_t v___x_1245_; lean_object* v___x_1246_; uint64_t v___x_1247_; uint8_t v___x_1248_; 
v___x_1245_ = lean_int32_to_int64(v___y_1244_);
v___x_1246_ = lean_unsigned_to_nat(0u);
v___x_1247_ = lean_int64_of_nat(v___x_1246_);
v___x_1248_ = lean_int64_dec_lt(v___x_1245_, v___x_1247_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1249_; 
v___x_1249_ = l_Nat_Big_ofUInt64(v___x_1245_);
v_isNeg_1223_ = v___x_1248_;
v_mag_1224_ = v___x_1249_;
goto v___jp_1222_;
}
else
{
uint64_t v___x_1250_; uint64_t v___x_1251_; lean_object* v___x_1252_; 
v___x_1250_ = 0ULL;
v___x_1251_ = lean_uint64_sub(v___x_1250_, v___x_1245_);
v___x_1252_ = l_Nat_Big_ofUInt64(v___x_1251_);
v_isNeg_1223_ = v___x_1242_;
v_mag_1224_ = v___x_1252_;
goto v___jp_1222_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intBinop___boxed(lean_object* v_f_1269_, lean_object* v_a_1270_, lean_object* v_b_1271_){
_start:
{
lean_object* v_res_1272_; 
v_res_1272_ = l_Nat_Big_Runtime_intBinop(v_f_1269_, v_a_1270_, v_b_1271_);
lean_dec(v_b_1271_);
lean_dec(v_a_1270_);
return v_res_1272_;
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_neg(lean_object* v_a_1273_){
_start:
{
lean_object* v_mag_1275_; lean_object* v_mag_1279_; uint32_t v___y_1283_; uint8_t v___x_1292_; 
v___x_1292_ = lean_is_scalar(v_a_1273_);
if (v___x_1292_ == 0)
{
size_t v___x_1293_; size_t v___x_1294_; size_t v___x_1295_; size_t v___x_1296_; uint8_t v___x_1297_; 
v___x_1293_ = lean_sarray_size(v_a_1273_);
v___x_1294_ = ((size_t)7ULL);
v___x_1295_ = lean_usize_land(v___x_1293_, v___x_1294_);
v___x_1296_ = ((size_t)1ULL);
v___x_1297_ = lean_usize_dec_eq(v___x_1295_, v___x_1296_);
if (v___x_1297_ == 0)
{
v_mag_1275_ = v_a_1273_;
goto v___jp_1274_;
}
else
{
v_mag_1279_ = v_a_1273_;
goto v___jp_1278_;
}
}
else
{
size_t v___x_1298_; uint32_t v_v_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; uint8_t v___x_1302_; 
v___x_1298_ = lean_unbox(v_a_1273_);
lean_dec(v_a_1273_);
v_v_1299_ = lean_usize_to_uint32(v___x_1298_);
v___x_1300_ = l_System_Platform_numBits;
v___x_1301_ = lean_unsigned_to_nat(64u);
v___x_1302_ = lean_nat_dec_eq(v___x_1300_, v___x_1301_);
if (v___x_1302_ == 0)
{
uint32_t v___x_1303_; uint32_t v___x_1304_; uint32_t v___x_1305_; uint8_t v___x_1306_; 
v___x_1303_ = 1073741824;
v___x_1304_ = lean_uint32_land(v_v_1299_, v___x_1303_);
v___x_1305_ = 0;
v___x_1306_ = lean_uint32_dec_eq(v___x_1304_, v___x_1305_);
if (v___x_1306_ == 0)
{
uint32_t v___x_1307_; uint32_t v___x_1308_; 
v___x_1307_ = 2147483648;
v___x_1308_ = lean_uint32_lor(v_v_1299_, v___x_1307_);
v___y_1283_ = v___x_1308_;
goto v___jp_1282_;
}
else
{
v___y_1283_ = v_v_1299_;
goto v___jp_1282_;
}
}
else
{
v___y_1283_ = v_v_1299_;
goto v___jp_1282_;
}
}
v___jp_1274_:
{
uint8_t v___x_1276_; lean_object* v___x_1277_; 
v___x_1276_ = 1;
v___x_1277_ = l_Nat_Big_Runtime_ofIntMag(v___x_1276_, v_mag_1275_);
return v___x_1277_;
}
v___jp_1278_:
{
uint8_t v___x_1280_; lean_object* v___x_1281_; 
v___x_1280_ = 0;
v___x_1281_ = l_Nat_Big_Runtime_ofIntMag(v___x_1280_, v_mag_1279_);
return v___x_1281_;
}
v___jp_1282_:
{
uint64_t v___x_1284_; lean_object* v___x_1285_; uint64_t v___x_1286_; uint8_t v___x_1287_; 
v___x_1284_ = lean_int32_to_int64(v___y_1283_);
v___x_1285_ = lean_unsigned_to_nat(0u);
v___x_1286_ = lean_int64_of_nat(v___x_1285_);
v___x_1287_ = lean_int64_dec_lt(v___x_1284_, v___x_1286_);
if (v___x_1287_ == 0)
{
lean_object* v___x_1288_; 
v___x_1288_ = l_Nat_Big_ofUInt64(v___x_1284_);
v_mag_1275_ = v___x_1288_;
goto v___jp_1274_;
}
else
{
uint64_t v___x_1289_; uint64_t v___x_1290_; lean_object* v___x_1291_; 
v___x_1289_ = 0ULL;
v___x_1290_ = lean_uint64_sub(v___x_1289_, v___x_1284_);
v___x_1291_ = l_Nat_Big_ofUInt64(v___x_1290_);
v_mag_1279_ = v___x_1291_;
goto v___jp_1278_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_add(lean_object* v_a_1309_, lean_object* v_b_1310_){
_start:
{
lean_object* v___y_1312_; uint8_t v___y_1313_; uint8_t v___y_1314_; lean_object* v___y_1315_; lean_object* v___y_1326_; uint8_t v___y_1327_; lean_object* v___y_1328_; lean_object* v___y_1332_; uint8_t v___y_1333_; uint8_t v_isNeg_1334_; lean_object* v_mag_1335_; lean_object* v___y_1337_; uint8_t v___y_1338_; uint8_t v_isNeg_1339_; lean_object* v_mag_1340_; lean_object* v___y_1342_; uint8_t v___y_1343_; uint8_t v___y_1344_; uint32_t v___y_1345_; uint8_t v_isNeg_1355_; lean_object* v_mag_1356_; uint8_t v___x_1374_; uint32_t v___y_1376_; 
v___x_1374_ = lean_is_scalar(v_a_1309_);
if (v___x_1374_ == 0)
{
size_t v___x_1385_; size_t v___x_1386_; size_t v___x_1387_; size_t v___x_1388_; uint8_t v___x_1389_; 
v___x_1385_ = lean_sarray_size(v_a_1309_);
v___x_1386_ = ((size_t)7ULL);
v___x_1387_ = lean_usize_land(v___x_1385_, v___x_1386_);
v___x_1388_ = ((size_t)1ULL);
v___x_1389_ = lean_usize_dec_eq(v___x_1387_, v___x_1388_);
v_isNeg_1355_ = v___x_1389_;
v_mag_1356_ = v_a_1309_;
goto v___jp_1354_;
}
else
{
size_t v___x_1390_; uint32_t v_v_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; uint8_t v___x_1394_; 
v___x_1390_ = lean_unbox(v_a_1309_);
lean_dec(v_a_1309_);
v_v_1391_ = lean_usize_to_uint32(v___x_1390_);
v___x_1392_ = l_System_Platform_numBits;
v___x_1393_ = lean_unsigned_to_nat(64u);
v___x_1394_ = lean_nat_dec_eq(v___x_1392_, v___x_1393_);
if (v___x_1394_ == 0)
{
uint32_t v___x_1395_; uint32_t v___x_1396_; uint32_t v___x_1397_; uint8_t v___x_1398_; 
v___x_1395_ = 1073741824;
v___x_1396_ = lean_uint32_land(v_v_1391_, v___x_1395_);
v___x_1397_ = 0;
v___x_1398_ = lean_uint32_dec_eq(v___x_1396_, v___x_1397_);
if (v___x_1398_ == 0)
{
uint32_t v___x_1399_; uint32_t v___x_1400_; 
v___x_1399_ = 2147483648;
v___x_1400_ = lean_uint32_lor(v_v_1391_, v___x_1399_);
v___y_1376_ = v___x_1400_;
goto v___jp_1375_;
}
else
{
v___y_1376_ = v_v_1391_;
goto v___jp_1375_;
}
}
else
{
v___y_1376_ = v_v_1391_;
goto v___jp_1375_;
}
}
v___jp_1311_:
{
uint8_t v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; uint8_t v___x_1320_; 
v___x_1316_ = l_Nat_Big_cmp(v___y_1312_, v___y_1315_);
v___x_1317_ = lean_box(v___x_1316_);
v___x_1318_ = lean_obj_tag_nat(v___x_1317_);
lean_dec(v___x_1317_);
v___x_1319_ = lean_unsigned_to_nat(0u);
v___x_1320_ = lean_nat_dec_eq(v___x_1318_, v___x_1319_);
if (v___x_1320_ == 0)
{
lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1321_ = l_Nat_Big_sub(v___y_1312_, v___y_1315_);
lean_dec_ref(v___y_1315_);
lean_dec_ref(v___y_1312_);
v___x_1322_ = l_Nat_Big_Runtime_ofIntMag(v___y_1313_, v___x_1321_);
return v___x_1322_;
}
else
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1323_ = l_Nat_Big_sub(v___y_1315_, v___y_1312_);
lean_dec_ref(v___y_1312_);
lean_dec_ref(v___y_1315_);
v___x_1324_ = l_Nat_Big_Runtime_ofIntMag(v___y_1314_, v___x_1323_);
return v___x_1324_;
}
}
v___jp_1325_:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1329_ = l_Nat_Big_add(v___y_1326_, v___y_1328_);
lean_dec_ref(v___y_1328_);
lean_dec_ref(v___y_1326_);
v___x_1330_ = l_Nat_Big_Runtime_ofIntMag(v___y_1327_, v___x_1329_);
return v___x_1330_;
}
v___jp_1331_:
{
if (v___y_1333_ == 0)
{
v___y_1326_ = v___y_1332_;
v___y_1327_ = v___y_1333_;
v___y_1328_ = v_mag_1335_;
goto v___jp_1325_;
}
else
{
v___y_1312_ = v___y_1332_;
v___y_1313_ = v___y_1333_;
v___y_1314_ = v_isNeg_1334_;
v___y_1315_ = v_mag_1335_;
goto v___jp_1311_;
}
}
v___jp_1336_:
{
if (v_isNeg_1339_ == 0)
{
v___y_1332_ = v___y_1337_;
v___y_1333_ = v___y_1338_;
v_isNeg_1334_ = v_isNeg_1339_;
v_mag_1335_ = v_mag_1340_;
goto v___jp_1331_;
}
else
{
if (v___y_1338_ == 0)
{
v___y_1312_ = v___y_1337_;
v___y_1313_ = v___y_1338_;
v___y_1314_ = v_isNeg_1339_;
v___y_1315_ = v_mag_1340_;
goto v___jp_1311_;
}
else
{
v___y_1326_ = v___y_1337_;
v___y_1327_ = v___y_1338_;
v___y_1328_ = v_mag_1340_;
goto v___jp_1325_;
}
}
}
v___jp_1341_:
{
uint64_t v___x_1346_; lean_object* v___x_1347_; uint64_t v___x_1348_; uint8_t v___x_1349_; 
v___x_1346_ = lean_int32_to_int64(v___y_1345_);
v___x_1347_ = lean_unsigned_to_nat(0u);
v___x_1348_ = lean_int64_of_nat(v___x_1347_);
v___x_1349_ = lean_int64_dec_lt(v___x_1346_, v___x_1348_);
if (v___x_1349_ == 0)
{
lean_object* v___x_1350_; 
v___x_1350_ = l_Nat_Big_ofUInt64(v___x_1346_);
v___y_1332_ = v___y_1342_;
v___y_1333_ = v___y_1344_;
v_isNeg_1334_ = v___x_1349_;
v_mag_1335_ = v___x_1350_;
goto v___jp_1331_;
}
else
{
uint64_t v___x_1351_; uint64_t v___x_1352_; lean_object* v___x_1353_; 
v___x_1351_ = 0ULL;
v___x_1352_ = lean_uint64_sub(v___x_1351_, v___x_1346_);
v___x_1353_ = l_Nat_Big_ofUInt64(v___x_1352_);
v___y_1337_ = v___y_1342_;
v___y_1338_ = v___y_1344_;
v_isNeg_1339_ = v___y_1343_;
v_mag_1340_ = v___x_1353_;
goto v___jp_1336_;
}
}
v___jp_1354_:
{
uint8_t v___x_1357_; 
v___x_1357_ = lean_is_scalar(v_b_1310_);
if (v___x_1357_ == 0)
{
size_t v___x_1358_; size_t v___x_1359_; size_t v___x_1360_; size_t v___x_1361_; uint8_t v___x_1362_; 
v___x_1358_ = lean_sarray_size(v_b_1310_);
v___x_1359_ = ((size_t)7ULL);
v___x_1360_ = lean_usize_land(v___x_1358_, v___x_1359_);
v___x_1361_ = ((size_t)1ULL);
v___x_1362_ = lean_usize_dec_eq(v___x_1360_, v___x_1361_);
v___y_1337_ = v_mag_1356_;
v___y_1338_ = v_isNeg_1355_;
v_isNeg_1339_ = v___x_1362_;
v_mag_1340_ = v_b_1310_;
goto v___jp_1336_;
}
else
{
size_t v___x_1363_; uint32_t v_v_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; uint8_t v___x_1367_; 
v___x_1363_ = lean_unbox(v_b_1310_);
lean_dec(v_b_1310_);
v_v_1364_ = lean_usize_to_uint32(v___x_1363_);
v___x_1365_ = l_System_Platform_numBits;
v___x_1366_ = lean_unsigned_to_nat(64u);
v___x_1367_ = lean_nat_dec_eq(v___x_1365_, v___x_1366_);
if (v___x_1367_ == 0)
{
uint32_t v___x_1368_; uint32_t v___x_1369_; uint32_t v___x_1370_; uint8_t v___x_1371_; 
v___x_1368_ = 1073741824;
v___x_1369_ = lean_uint32_land(v_v_1364_, v___x_1368_);
v___x_1370_ = 0;
v___x_1371_ = lean_uint32_dec_eq(v___x_1369_, v___x_1370_);
if (v___x_1371_ == 0)
{
uint32_t v___x_1372_; uint32_t v___x_1373_; 
v___x_1372_ = 2147483648;
v___x_1373_ = lean_uint32_lor(v_v_1364_, v___x_1372_);
v___y_1342_ = v_mag_1356_;
v___y_1343_ = v___x_1357_;
v___y_1344_ = v_isNeg_1355_;
v___y_1345_ = v___x_1373_;
goto v___jp_1341_;
}
else
{
v___y_1342_ = v_mag_1356_;
v___y_1343_ = v___x_1357_;
v___y_1344_ = v_isNeg_1355_;
v___y_1345_ = v_v_1364_;
goto v___jp_1341_;
}
}
else
{
v___y_1342_ = v_mag_1356_;
v___y_1343_ = v___x_1357_;
v___y_1344_ = v_isNeg_1355_;
v___y_1345_ = v_v_1364_;
goto v___jp_1341_;
}
}
}
v___jp_1375_:
{
uint64_t v___x_1377_; lean_object* v___x_1378_; uint64_t v___x_1379_; uint8_t v___x_1380_; 
v___x_1377_ = lean_int32_to_int64(v___y_1376_);
v___x_1378_ = lean_unsigned_to_nat(0u);
v___x_1379_ = lean_int64_of_nat(v___x_1378_);
v___x_1380_ = lean_int64_dec_lt(v___x_1377_, v___x_1379_);
if (v___x_1380_ == 0)
{
lean_object* v___x_1381_; 
v___x_1381_ = l_Nat_Big_ofUInt64(v___x_1377_);
v_isNeg_1355_ = v___x_1380_;
v_mag_1356_ = v___x_1381_;
goto v___jp_1354_;
}
else
{
uint64_t v___x_1382_; uint64_t v___x_1383_; lean_object* v___x_1384_; 
v___x_1382_ = 0ULL;
v___x_1383_ = lean_uint64_sub(v___x_1382_, v___x_1377_);
v___x_1384_ = l_Nat_Big_ofUInt64(v___x_1383_);
v_isNeg_1355_ = v___x_1374_;
v_mag_1356_ = v___x_1384_;
goto v___jp_1354_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_sub(lean_object* v_a_1401_, lean_object* v_b_1402_){
_start:
{
uint8_t v___y_1404_; lean_object* v___y_1405_; uint8_t v___y_1406_; lean_object* v___y_1407_; lean_object* v___y_1418_; uint8_t v___y_1419_; lean_object* v___y_1420_; lean_object* v___y_1424_; uint8_t v___y_1425_; lean_object* v_mag_1426_; lean_object* v___y_1429_; uint8_t v___y_1430_; uint8_t v_isNeg_1431_; lean_object* v_mag_1432_; uint8_t v___y_1435_; lean_object* v___y_1436_; uint8_t v___y_1437_; uint32_t v___y_1438_; uint8_t v_isNeg_1448_; lean_object* v_mag_1449_; uint8_t v___x_1467_; uint32_t v___y_1469_; 
v___x_1467_ = lean_is_scalar(v_a_1401_);
if (v___x_1467_ == 0)
{
size_t v___x_1478_; size_t v___x_1479_; size_t v___x_1480_; size_t v___x_1481_; uint8_t v___x_1482_; 
v___x_1478_ = lean_sarray_size(v_a_1401_);
v___x_1479_ = ((size_t)7ULL);
v___x_1480_ = lean_usize_land(v___x_1478_, v___x_1479_);
v___x_1481_ = ((size_t)1ULL);
v___x_1482_ = lean_usize_dec_eq(v___x_1480_, v___x_1481_);
v_isNeg_1448_ = v___x_1482_;
v_mag_1449_ = v_a_1401_;
goto v___jp_1447_;
}
else
{
size_t v___x_1483_; uint32_t v_v_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; uint8_t v___x_1487_; 
v___x_1483_ = lean_unbox(v_a_1401_);
lean_dec(v_a_1401_);
v_v_1484_ = lean_usize_to_uint32(v___x_1483_);
v___x_1485_ = l_System_Platform_numBits;
v___x_1486_ = lean_unsigned_to_nat(64u);
v___x_1487_ = lean_nat_dec_eq(v___x_1485_, v___x_1486_);
if (v___x_1487_ == 0)
{
uint32_t v___x_1488_; uint32_t v___x_1489_; uint32_t v___x_1490_; uint8_t v___x_1491_; 
v___x_1488_ = 1073741824;
v___x_1489_ = lean_uint32_land(v_v_1484_, v___x_1488_);
v___x_1490_ = 0;
v___x_1491_ = lean_uint32_dec_eq(v___x_1489_, v___x_1490_);
if (v___x_1491_ == 0)
{
uint32_t v___x_1492_; uint32_t v___x_1493_; 
v___x_1492_ = 2147483648;
v___x_1493_ = lean_uint32_lor(v_v_1484_, v___x_1492_);
v___y_1469_ = v___x_1493_;
goto v___jp_1468_;
}
else
{
v___y_1469_ = v_v_1484_;
goto v___jp_1468_;
}
}
else
{
v___y_1469_ = v_v_1484_;
goto v___jp_1468_;
}
}
v___jp_1403_:
{
uint8_t v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; 
v___x_1408_ = l_Nat_Big_cmp(v___y_1405_, v___y_1407_);
v___x_1409_ = lean_box(v___x_1408_);
v___x_1410_ = lean_obj_tag_nat(v___x_1409_);
lean_dec(v___x_1409_);
v___x_1411_ = lean_unsigned_to_nat(0u);
v___x_1412_ = lean_nat_dec_eq(v___x_1410_, v___x_1411_);
if (v___x_1412_ == 0)
{
lean_object* v___x_1413_; lean_object* v___x_1414_; 
v___x_1413_ = l_Nat_Big_sub(v___y_1405_, v___y_1407_);
lean_dec_ref(v___y_1407_);
lean_dec_ref(v___y_1405_);
v___x_1414_ = l_Nat_Big_Runtime_ofIntMag(v___y_1406_, v___x_1413_);
return v___x_1414_;
}
else
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1415_ = l_Nat_Big_sub(v___y_1407_, v___y_1405_);
lean_dec_ref(v___y_1405_);
lean_dec_ref(v___y_1407_);
v___x_1416_ = l_Nat_Big_Runtime_ofIntMag(v___y_1404_, v___x_1415_);
return v___x_1416_;
}
}
v___jp_1417_:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1421_ = l_Nat_Big_add(v___y_1418_, v___y_1420_);
lean_dec_ref(v___y_1420_);
lean_dec_ref(v___y_1418_);
v___x_1422_ = l_Nat_Big_Runtime_ofIntMag(v___y_1419_, v___x_1421_);
return v___x_1422_;
}
v___jp_1423_:
{
if (v___y_1425_ == 0)
{
uint8_t v___x_1427_; 
v___x_1427_ = 1;
v___y_1404_ = v___x_1427_;
v___y_1405_ = v___y_1424_;
v___y_1406_ = v___y_1425_;
v___y_1407_ = v_mag_1426_;
goto v___jp_1403_;
}
else
{
v___y_1418_ = v___y_1424_;
v___y_1419_ = v___y_1425_;
v___y_1420_ = v_mag_1426_;
goto v___jp_1417_;
}
}
v___jp_1428_:
{
if (v_isNeg_1431_ == 0)
{
v___y_1424_ = v___y_1429_;
v___y_1425_ = v___y_1430_;
v_mag_1426_ = v_mag_1432_;
goto v___jp_1423_;
}
else
{
if (v___y_1430_ == 0)
{
v___y_1418_ = v___y_1429_;
v___y_1419_ = v___y_1430_;
v___y_1420_ = v_mag_1432_;
goto v___jp_1417_;
}
else
{
uint8_t v___x_1433_; 
v___x_1433_ = 0;
v___y_1404_ = v___x_1433_;
v___y_1405_ = v___y_1429_;
v___y_1406_ = v___y_1430_;
v___y_1407_ = v_mag_1432_;
goto v___jp_1403_;
}
}
}
v___jp_1434_:
{
uint64_t v___x_1439_; lean_object* v___x_1440_; uint64_t v___x_1441_; uint8_t v___x_1442_; 
v___x_1439_ = lean_int32_to_int64(v___y_1438_);
v___x_1440_ = lean_unsigned_to_nat(0u);
v___x_1441_ = lean_int64_of_nat(v___x_1440_);
v___x_1442_ = lean_int64_dec_lt(v___x_1439_, v___x_1441_);
if (v___x_1442_ == 0)
{
lean_object* v___x_1443_; 
v___x_1443_ = l_Nat_Big_ofUInt64(v___x_1439_);
v___y_1424_ = v___y_1436_;
v___y_1425_ = v___y_1437_;
v_mag_1426_ = v___x_1443_;
goto v___jp_1423_;
}
else
{
uint64_t v___x_1444_; uint64_t v___x_1445_; lean_object* v___x_1446_; 
v___x_1444_ = 0ULL;
v___x_1445_ = lean_uint64_sub(v___x_1444_, v___x_1439_);
v___x_1446_ = l_Nat_Big_ofUInt64(v___x_1445_);
v___y_1429_ = v___y_1436_;
v___y_1430_ = v___y_1437_;
v_isNeg_1431_ = v___y_1435_;
v_mag_1432_ = v___x_1446_;
goto v___jp_1428_;
}
}
v___jp_1447_:
{
uint8_t v___x_1450_; 
v___x_1450_ = lean_is_scalar(v_b_1402_);
if (v___x_1450_ == 0)
{
size_t v___x_1451_; size_t v___x_1452_; size_t v___x_1453_; size_t v___x_1454_; uint8_t v___x_1455_; 
v___x_1451_ = lean_sarray_size(v_b_1402_);
v___x_1452_ = ((size_t)7ULL);
v___x_1453_ = lean_usize_land(v___x_1451_, v___x_1452_);
v___x_1454_ = ((size_t)1ULL);
v___x_1455_ = lean_usize_dec_eq(v___x_1453_, v___x_1454_);
v___y_1429_ = v_mag_1449_;
v___y_1430_ = v_isNeg_1448_;
v_isNeg_1431_ = v___x_1455_;
v_mag_1432_ = v_b_1402_;
goto v___jp_1428_;
}
else
{
size_t v___x_1456_; uint32_t v_v_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; uint8_t v___x_1460_; 
v___x_1456_ = lean_unbox(v_b_1402_);
lean_dec(v_b_1402_);
v_v_1457_ = lean_usize_to_uint32(v___x_1456_);
v___x_1458_ = l_System_Platform_numBits;
v___x_1459_ = lean_unsigned_to_nat(64u);
v___x_1460_ = lean_nat_dec_eq(v___x_1458_, v___x_1459_);
if (v___x_1460_ == 0)
{
uint32_t v___x_1461_; uint32_t v___x_1462_; uint32_t v___x_1463_; uint8_t v___x_1464_; 
v___x_1461_ = 1073741824;
v___x_1462_ = lean_uint32_land(v_v_1457_, v___x_1461_);
v___x_1463_ = 0;
v___x_1464_ = lean_uint32_dec_eq(v___x_1462_, v___x_1463_);
if (v___x_1464_ == 0)
{
uint32_t v___x_1465_; uint32_t v___x_1466_; 
v___x_1465_ = 2147483648;
v___x_1466_ = lean_uint32_lor(v_v_1457_, v___x_1465_);
v___y_1435_ = v___x_1450_;
v___y_1436_ = v_mag_1449_;
v___y_1437_ = v_isNeg_1448_;
v___y_1438_ = v___x_1466_;
goto v___jp_1434_;
}
else
{
v___y_1435_ = v___x_1450_;
v___y_1436_ = v_mag_1449_;
v___y_1437_ = v_isNeg_1448_;
v___y_1438_ = v_v_1457_;
goto v___jp_1434_;
}
}
else
{
v___y_1435_ = v___x_1450_;
v___y_1436_ = v_mag_1449_;
v___y_1437_ = v_isNeg_1448_;
v___y_1438_ = v_v_1457_;
goto v___jp_1434_;
}
}
}
v___jp_1468_:
{
uint64_t v___x_1470_; lean_object* v___x_1471_; uint64_t v___x_1472_; uint8_t v___x_1473_; 
v___x_1470_ = lean_int32_to_int64(v___y_1469_);
v___x_1471_ = lean_unsigned_to_nat(0u);
v___x_1472_ = lean_int64_of_nat(v___x_1471_);
v___x_1473_ = lean_int64_dec_lt(v___x_1470_, v___x_1472_);
if (v___x_1473_ == 0)
{
lean_object* v___x_1474_; 
v___x_1474_ = l_Nat_Big_ofUInt64(v___x_1470_);
v_isNeg_1448_ = v___x_1473_;
v_mag_1449_ = v___x_1474_;
goto v___jp_1447_;
}
else
{
uint64_t v___x_1475_; uint64_t v___x_1476_; lean_object* v___x_1477_; 
v___x_1475_ = 0ULL;
v___x_1476_ = lean_uint64_sub(v___x_1475_, v___x_1470_);
v___x_1477_ = l_Nat_Big_ofUInt64(v___x_1476_);
v_isNeg_1448_ = v___x_1467_;
v_mag_1449_ = v___x_1477_;
goto v___jp_1447_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_mul(lean_object* v_a_1494_, lean_object* v_b_1495_){
_start:
{
lean_object* v___y_1497_; lean_object* v___y_1498_; uint8_t v___y_1499_; lean_object* v___y_1503_; lean_object* v___y_1504_; lean_object* v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1511_; uint8_t v___y_1512_; lean_object* v_mag_1513_; lean_object* v___y_1515_; uint8_t v___y_1516_; uint8_t v_isNeg_1517_; lean_object* v_mag_1518_; lean_object* v___y_1520_; uint8_t v___y_1521_; uint8_t v___y_1522_; uint32_t v___y_1523_; uint8_t v_isNeg_1533_; lean_object* v_mag_1534_; uint8_t v___x_1552_; uint32_t v___y_1554_; 
v___x_1552_ = lean_is_scalar(v_a_1494_);
if (v___x_1552_ == 0)
{
size_t v___x_1563_; size_t v___x_1564_; size_t v___x_1565_; size_t v___x_1566_; uint8_t v___x_1567_; 
v___x_1563_ = lean_sarray_size(v_a_1494_);
v___x_1564_ = ((size_t)7ULL);
v___x_1565_ = lean_usize_land(v___x_1563_, v___x_1564_);
v___x_1566_ = ((size_t)1ULL);
v___x_1567_ = lean_usize_dec_eq(v___x_1565_, v___x_1566_);
v_isNeg_1533_ = v___x_1567_;
v_mag_1534_ = v_a_1494_;
goto v___jp_1532_;
}
else
{
size_t v___x_1568_; uint32_t v_v_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; uint8_t v___x_1572_; 
v___x_1568_ = lean_unbox(v_a_1494_);
lean_dec(v_a_1494_);
v_v_1569_ = lean_usize_to_uint32(v___x_1568_);
v___x_1570_ = l_System_Platform_numBits;
v___x_1571_ = lean_unsigned_to_nat(64u);
v___x_1572_ = lean_nat_dec_eq(v___x_1570_, v___x_1571_);
if (v___x_1572_ == 0)
{
uint32_t v___x_1573_; uint32_t v___x_1574_; uint32_t v___x_1575_; uint8_t v___x_1576_; 
v___x_1573_ = 1073741824;
v___x_1574_ = lean_uint32_land(v_v_1569_, v___x_1573_);
v___x_1575_ = 0;
v___x_1576_ = lean_uint32_dec_eq(v___x_1574_, v___x_1575_);
if (v___x_1576_ == 0)
{
uint32_t v___x_1577_; uint32_t v___x_1578_; 
v___x_1577_ = 2147483648;
v___x_1578_ = lean_uint32_lor(v_v_1569_, v___x_1577_);
v___y_1554_ = v___x_1578_;
goto v___jp_1553_;
}
else
{
v___y_1554_ = v_v_1569_;
goto v___jp_1553_;
}
}
else
{
v___y_1554_ = v_v_1569_;
goto v___jp_1553_;
}
}
v___jp_1496_:
{
lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1500_ = l_Nat_Big_mul(v___y_1497_, v___y_1498_);
lean_dec_ref(v___y_1498_);
lean_dec_ref(v___y_1497_);
v___x_1501_ = l_Nat_Big_Runtime_ofIntMag(v___y_1499_, v___x_1500_);
return v___x_1501_;
}
v___jp_1502_:
{
uint8_t v___x_1505_; 
v___x_1505_ = 1;
v___y_1497_ = v___y_1503_;
v___y_1498_ = v___y_1504_;
v___y_1499_ = v___x_1505_;
goto v___jp_1496_;
}
v___jp_1506_:
{
uint8_t v___x_1509_; 
v___x_1509_ = 0;
v___y_1497_ = v___y_1507_;
v___y_1498_ = v___y_1508_;
v___y_1499_ = v___x_1509_;
goto v___jp_1496_;
}
v___jp_1510_:
{
if (v___y_1512_ == 0)
{
v___y_1507_ = v___y_1511_;
v___y_1508_ = v_mag_1513_;
goto v___jp_1506_;
}
else
{
v___y_1503_ = v___y_1511_;
v___y_1504_ = v_mag_1513_;
goto v___jp_1502_;
}
}
v___jp_1514_:
{
if (v_isNeg_1517_ == 0)
{
v___y_1511_ = v___y_1515_;
v___y_1512_ = v___y_1516_;
v_mag_1513_ = v_mag_1518_;
goto v___jp_1510_;
}
else
{
if (v___y_1516_ == 0)
{
v___y_1503_ = v___y_1515_;
v___y_1504_ = v_mag_1518_;
goto v___jp_1502_;
}
else
{
v___y_1507_ = v___y_1515_;
v___y_1508_ = v_mag_1518_;
goto v___jp_1506_;
}
}
}
v___jp_1519_:
{
uint64_t v___x_1524_; lean_object* v___x_1525_; uint64_t v___x_1526_; uint8_t v___x_1527_; 
v___x_1524_ = lean_int32_to_int64(v___y_1523_);
v___x_1525_ = lean_unsigned_to_nat(0u);
v___x_1526_ = lean_int64_of_nat(v___x_1525_);
v___x_1527_ = lean_int64_dec_lt(v___x_1524_, v___x_1526_);
if (v___x_1527_ == 0)
{
lean_object* v___x_1528_; 
v___x_1528_ = l_Nat_Big_ofUInt64(v___x_1524_);
v___y_1511_ = v___y_1520_;
v___y_1512_ = v___y_1522_;
v_mag_1513_ = v___x_1528_;
goto v___jp_1510_;
}
else
{
uint64_t v___x_1529_; uint64_t v___x_1530_; lean_object* v___x_1531_; 
v___x_1529_ = 0ULL;
v___x_1530_ = lean_uint64_sub(v___x_1529_, v___x_1524_);
v___x_1531_ = l_Nat_Big_ofUInt64(v___x_1530_);
v___y_1515_ = v___y_1520_;
v___y_1516_ = v___y_1522_;
v_isNeg_1517_ = v___y_1521_;
v_mag_1518_ = v___x_1531_;
goto v___jp_1514_;
}
}
v___jp_1532_:
{
uint8_t v___x_1535_; 
v___x_1535_ = lean_is_scalar(v_b_1495_);
if (v___x_1535_ == 0)
{
size_t v___x_1536_; size_t v___x_1537_; size_t v___x_1538_; size_t v___x_1539_; uint8_t v___x_1540_; 
v___x_1536_ = lean_sarray_size(v_b_1495_);
v___x_1537_ = ((size_t)7ULL);
v___x_1538_ = lean_usize_land(v___x_1536_, v___x_1537_);
v___x_1539_ = ((size_t)1ULL);
v___x_1540_ = lean_usize_dec_eq(v___x_1538_, v___x_1539_);
v___y_1515_ = v_mag_1534_;
v___y_1516_ = v_isNeg_1533_;
v_isNeg_1517_ = v___x_1540_;
v_mag_1518_ = v_b_1495_;
goto v___jp_1514_;
}
else
{
size_t v___x_1541_; uint32_t v_v_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; uint8_t v___x_1545_; 
v___x_1541_ = lean_unbox(v_b_1495_);
lean_dec(v_b_1495_);
v_v_1542_ = lean_usize_to_uint32(v___x_1541_);
v___x_1543_ = l_System_Platform_numBits;
v___x_1544_ = lean_unsigned_to_nat(64u);
v___x_1545_ = lean_nat_dec_eq(v___x_1543_, v___x_1544_);
if (v___x_1545_ == 0)
{
uint32_t v___x_1546_; uint32_t v___x_1547_; uint32_t v___x_1548_; uint8_t v___x_1549_; 
v___x_1546_ = 1073741824;
v___x_1547_ = lean_uint32_land(v_v_1542_, v___x_1546_);
v___x_1548_ = 0;
v___x_1549_ = lean_uint32_dec_eq(v___x_1547_, v___x_1548_);
if (v___x_1549_ == 0)
{
uint32_t v___x_1550_; uint32_t v___x_1551_; 
v___x_1550_ = 2147483648;
v___x_1551_ = lean_uint32_lor(v_v_1542_, v___x_1550_);
v___y_1520_ = v_mag_1534_;
v___y_1521_ = v___x_1535_;
v___y_1522_ = v_isNeg_1533_;
v___y_1523_ = v___x_1551_;
goto v___jp_1519_;
}
else
{
v___y_1520_ = v_mag_1534_;
v___y_1521_ = v___x_1535_;
v___y_1522_ = v_isNeg_1533_;
v___y_1523_ = v_v_1542_;
goto v___jp_1519_;
}
}
else
{
v___y_1520_ = v_mag_1534_;
v___y_1521_ = v___x_1535_;
v___y_1522_ = v_isNeg_1533_;
v___y_1523_ = v_v_1542_;
goto v___jp_1519_;
}
}
}
v___jp_1553_:
{
uint64_t v___x_1555_; lean_object* v___x_1556_; uint64_t v___x_1557_; uint8_t v___x_1558_; 
v___x_1555_ = lean_int32_to_int64(v___y_1554_);
v___x_1556_ = lean_unsigned_to_nat(0u);
v___x_1557_ = lean_int64_of_nat(v___x_1556_);
v___x_1558_ = lean_int64_dec_lt(v___x_1555_, v___x_1557_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; 
v___x_1559_ = l_Nat_Big_ofUInt64(v___x_1555_);
v_isNeg_1533_ = v___x_1558_;
v_mag_1534_ = v___x_1559_;
goto v___jp_1532_;
}
else
{
uint64_t v___x_1560_; uint64_t v___x_1561_; lean_object* v___x_1562_; 
v___x_1560_ = 0ULL;
v___x_1561_ = lean_uint64_sub(v___x_1560_, v___x_1555_);
v___x_1562_ = l_Nat_Big_ofUInt64(v___x_1561_);
v_isNeg_1533_ = v___x_1552_;
v_mag_1534_ = v___x_1562_;
goto v___jp_1532_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_div(lean_object* v_a_1579_, lean_object* v_b_1580_){
_start:
{
lean_object* v___y_1582_; lean_object* v___y_1583_; uint8_t v___y_1584_; lean_object* v___y_1589_; lean_object* v___y_1590_; lean_object* v___y_1593_; lean_object* v___y_1594_; uint8_t v___y_1597_; lean_object* v___y_1598_; lean_object* v_mag_1599_; uint8_t v___y_1601_; lean_object* v___y_1602_; uint8_t v_isNeg_1603_; lean_object* v_mag_1604_; uint8_t v___y_1606_; uint8_t v___y_1607_; lean_object* v___y_1608_; uint32_t v___y_1609_; uint8_t v_isNeg_1619_; lean_object* v_mag_1620_; uint8_t v___x_1638_; uint32_t v___y_1640_; 
v___x_1638_ = lean_is_scalar(v_a_1579_);
if (v___x_1638_ == 0)
{
size_t v___x_1649_; size_t v___x_1650_; size_t v___x_1651_; size_t v___x_1652_; uint8_t v___x_1653_; 
v___x_1649_ = lean_sarray_size(v_a_1579_);
v___x_1650_ = ((size_t)7ULL);
v___x_1651_ = lean_usize_land(v___x_1649_, v___x_1650_);
v___x_1652_ = ((size_t)1ULL);
v___x_1653_ = lean_usize_dec_eq(v___x_1651_, v___x_1652_);
v_isNeg_1619_ = v___x_1653_;
v_mag_1620_ = v_a_1579_;
goto v___jp_1618_;
}
else
{
size_t v___x_1654_; uint32_t v_v_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; uint8_t v___x_1658_; 
v___x_1654_ = lean_unbox(v_a_1579_);
lean_dec(v_a_1579_);
v_v_1655_ = lean_usize_to_uint32(v___x_1654_);
v___x_1656_ = l_System_Platform_numBits;
v___x_1657_ = lean_unsigned_to_nat(64u);
v___x_1658_ = lean_nat_dec_eq(v___x_1656_, v___x_1657_);
if (v___x_1658_ == 0)
{
uint32_t v___x_1659_; uint32_t v___x_1660_; uint32_t v___x_1661_; uint8_t v___x_1662_; 
v___x_1659_ = 1073741824;
v___x_1660_ = lean_uint32_land(v_v_1655_, v___x_1659_);
v___x_1661_ = 0;
v___x_1662_ = lean_uint32_dec_eq(v___x_1660_, v___x_1661_);
if (v___x_1662_ == 0)
{
uint32_t v___x_1663_; uint32_t v___x_1664_; 
v___x_1663_ = 2147483648;
v___x_1664_ = lean_uint32_lor(v_v_1655_, v___x_1663_);
v___y_1640_ = v___x_1664_;
goto v___jp_1639_;
}
else
{
v___y_1640_ = v_v_1655_;
goto v___jp_1639_;
}
}
else
{
v___y_1640_ = v_v_1655_;
goto v___jp_1639_;
}
}
v___jp_1581_:
{
lean_object* v___x_1585_; lean_object* v_fst_1586_; lean_object* v___x_1587_; 
v___x_1585_ = l_Nat_Big_divMod(v___y_1582_, v___y_1583_);
v_fst_1586_ = lean_ctor_get(v___x_1585_, 0);
lean_inc(v_fst_1586_);
lean_dec_ref(v___x_1585_);
v___x_1587_ = l_Nat_Big_Runtime_ofIntMag(v___y_1584_, v_fst_1586_);
return v___x_1587_;
}
v___jp_1588_:
{
uint8_t v___x_1591_; 
v___x_1591_ = 1;
v___y_1582_ = v___y_1589_;
v___y_1583_ = v___y_1590_;
v___y_1584_ = v___x_1591_;
goto v___jp_1581_;
}
v___jp_1592_:
{
uint8_t v___x_1595_; 
v___x_1595_ = 0;
v___y_1582_ = v___y_1593_;
v___y_1583_ = v___y_1594_;
v___y_1584_ = v___x_1595_;
goto v___jp_1581_;
}
v___jp_1596_:
{
if (v___y_1597_ == 0)
{
v___y_1593_ = v___y_1598_;
v___y_1594_ = v_mag_1599_;
goto v___jp_1592_;
}
else
{
v___y_1589_ = v___y_1598_;
v___y_1590_ = v_mag_1599_;
goto v___jp_1588_;
}
}
v___jp_1600_:
{
if (v_isNeg_1603_ == 0)
{
v___y_1597_ = v___y_1601_;
v___y_1598_ = v___y_1602_;
v_mag_1599_ = v_mag_1604_;
goto v___jp_1596_;
}
else
{
if (v___y_1601_ == 0)
{
v___y_1589_ = v___y_1602_;
v___y_1590_ = v_mag_1604_;
goto v___jp_1588_;
}
else
{
v___y_1593_ = v___y_1602_;
v___y_1594_ = v_mag_1604_;
goto v___jp_1592_;
}
}
}
v___jp_1605_:
{
uint64_t v___x_1610_; lean_object* v___x_1611_; uint64_t v___x_1612_; uint8_t v___x_1613_; 
v___x_1610_ = lean_int32_to_int64(v___y_1609_);
v___x_1611_ = lean_unsigned_to_nat(0u);
v___x_1612_ = lean_int64_of_nat(v___x_1611_);
v___x_1613_ = lean_int64_dec_lt(v___x_1610_, v___x_1612_);
if (v___x_1613_ == 0)
{
lean_object* v___x_1614_; 
v___x_1614_ = l_Nat_Big_ofUInt64(v___x_1610_);
v___y_1597_ = v___y_1607_;
v___y_1598_ = v___y_1608_;
v_mag_1599_ = v___x_1614_;
goto v___jp_1596_;
}
else
{
uint64_t v___x_1615_; uint64_t v___x_1616_; lean_object* v___x_1617_; 
v___x_1615_ = 0ULL;
v___x_1616_ = lean_uint64_sub(v___x_1615_, v___x_1610_);
v___x_1617_ = l_Nat_Big_ofUInt64(v___x_1616_);
v___y_1601_ = v___y_1607_;
v___y_1602_ = v___y_1608_;
v_isNeg_1603_ = v___y_1606_;
v_mag_1604_ = v___x_1617_;
goto v___jp_1600_;
}
}
v___jp_1618_:
{
uint8_t v___x_1621_; 
v___x_1621_ = lean_is_scalar(v_b_1580_);
if (v___x_1621_ == 0)
{
size_t v___x_1622_; size_t v___x_1623_; size_t v___x_1624_; size_t v___x_1625_; uint8_t v___x_1626_; 
v___x_1622_ = lean_sarray_size(v_b_1580_);
v___x_1623_ = ((size_t)7ULL);
v___x_1624_ = lean_usize_land(v___x_1622_, v___x_1623_);
v___x_1625_ = ((size_t)1ULL);
v___x_1626_ = lean_usize_dec_eq(v___x_1624_, v___x_1625_);
v___y_1601_ = v_isNeg_1619_;
v___y_1602_ = v_mag_1620_;
v_isNeg_1603_ = v___x_1626_;
v_mag_1604_ = v_b_1580_;
goto v___jp_1600_;
}
else
{
size_t v___x_1627_; uint32_t v_v_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; uint8_t v___x_1631_; 
v___x_1627_ = lean_unbox(v_b_1580_);
lean_dec(v_b_1580_);
v_v_1628_ = lean_usize_to_uint32(v___x_1627_);
v___x_1629_ = l_System_Platform_numBits;
v___x_1630_ = lean_unsigned_to_nat(64u);
v___x_1631_ = lean_nat_dec_eq(v___x_1629_, v___x_1630_);
if (v___x_1631_ == 0)
{
uint32_t v___x_1632_; uint32_t v___x_1633_; uint32_t v___x_1634_; uint8_t v___x_1635_; 
v___x_1632_ = 1073741824;
v___x_1633_ = lean_uint32_land(v_v_1628_, v___x_1632_);
v___x_1634_ = 0;
v___x_1635_ = lean_uint32_dec_eq(v___x_1633_, v___x_1634_);
if (v___x_1635_ == 0)
{
uint32_t v___x_1636_; uint32_t v___x_1637_; 
v___x_1636_ = 2147483648;
v___x_1637_ = lean_uint32_lor(v_v_1628_, v___x_1636_);
v___y_1606_ = v___x_1621_;
v___y_1607_ = v_isNeg_1619_;
v___y_1608_ = v_mag_1620_;
v___y_1609_ = v___x_1637_;
goto v___jp_1605_;
}
else
{
v___y_1606_ = v___x_1621_;
v___y_1607_ = v_isNeg_1619_;
v___y_1608_ = v_mag_1620_;
v___y_1609_ = v_v_1628_;
goto v___jp_1605_;
}
}
else
{
v___y_1606_ = v___x_1621_;
v___y_1607_ = v_isNeg_1619_;
v___y_1608_ = v_mag_1620_;
v___y_1609_ = v_v_1628_;
goto v___jp_1605_;
}
}
}
v___jp_1639_:
{
uint64_t v___x_1641_; lean_object* v___x_1642_; uint64_t v___x_1643_; uint8_t v___x_1644_; 
v___x_1641_ = lean_int32_to_int64(v___y_1640_);
v___x_1642_ = lean_unsigned_to_nat(0u);
v___x_1643_ = lean_int64_of_nat(v___x_1642_);
v___x_1644_ = lean_int64_dec_lt(v___x_1641_, v___x_1643_);
if (v___x_1644_ == 0)
{
lean_object* v___x_1645_; 
v___x_1645_ = l_Nat_Big_ofUInt64(v___x_1641_);
v_isNeg_1619_ = v___x_1644_;
v_mag_1620_ = v___x_1645_;
goto v___jp_1618_;
}
else
{
uint64_t v___x_1646_; uint64_t v___x_1647_; lean_object* v___x_1648_; 
v___x_1646_ = 0ULL;
v___x_1647_ = lean_uint64_sub(v___x_1646_, v___x_1641_);
v___x_1648_ = l_Nat_Big_ofUInt64(v___x_1647_);
v_isNeg_1619_ = v___x_1638_;
v_mag_1620_ = v___x_1648_;
goto v___jp_1618_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_div_exact(lean_object* v_a_1665_, lean_object* v_b_1666_){
_start:
{
lean_object* v___x_1667_; 
v___x_1667_ = lean_bignum_int_big_div(v_a_1665_, v_b_1666_);
return v___x_1667_;
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_mod(lean_object* v_a_1668_, lean_object* v_b_1669_){
_start:
{
lean_object* v___y_1671_; uint8_t v___y_1672_; lean_object* v_mag_1673_; lean_object* v___y_1678_; uint8_t v___y_1679_; uint32_t v___y_1680_; uint8_t v_isNeg_1690_; lean_object* v_mag_1691_; uint8_t v___x_1704_; uint32_t v___y_1706_; 
v___x_1704_ = lean_is_scalar(v_a_1668_);
if (v___x_1704_ == 0)
{
size_t v___x_1715_; size_t v___x_1716_; size_t v___x_1717_; size_t v___x_1718_; uint8_t v___x_1719_; 
v___x_1715_ = lean_sarray_size(v_a_1668_);
v___x_1716_ = ((size_t)7ULL);
v___x_1717_ = lean_usize_land(v___x_1715_, v___x_1716_);
v___x_1718_ = ((size_t)1ULL);
v___x_1719_ = lean_usize_dec_eq(v___x_1717_, v___x_1718_);
v_isNeg_1690_ = v___x_1719_;
v_mag_1691_ = v_a_1668_;
goto v___jp_1689_;
}
else
{
size_t v___x_1720_; uint32_t v_v_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; uint8_t v___x_1724_; 
v___x_1720_ = lean_unbox(v_a_1668_);
lean_dec(v_a_1668_);
v_v_1721_ = lean_usize_to_uint32(v___x_1720_);
v___x_1722_ = l_System_Platform_numBits;
v___x_1723_ = lean_unsigned_to_nat(64u);
v___x_1724_ = lean_nat_dec_eq(v___x_1722_, v___x_1723_);
if (v___x_1724_ == 0)
{
uint32_t v___x_1725_; uint32_t v___x_1726_; uint32_t v___x_1727_; uint8_t v___x_1728_; 
v___x_1725_ = 1073741824;
v___x_1726_ = lean_uint32_land(v_v_1721_, v___x_1725_);
v___x_1727_ = 0;
v___x_1728_ = lean_uint32_dec_eq(v___x_1726_, v___x_1727_);
if (v___x_1728_ == 0)
{
uint32_t v___x_1729_; uint32_t v___x_1730_; 
v___x_1729_ = 2147483648;
v___x_1730_ = lean_uint32_lor(v_v_1721_, v___x_1729_);
v___y_1706_ = v___x_1730_;
goto v___jp_1705_;
}
else
{
v___y_1706_ = v_v_1721_;
goto v___jp_1705_;
}
}
else
{
v___y_1706_ = v_v_1721_;
goto v___jp_1705_;
}
}
v___jp_1670_:
{
lean_object* v___x_1674_; lean_object* v_snd_1675_; lean_object* v___x_1676_; 
v___x_1674_ = l_Nat_Big_divMod(v___y_1671_, v_mag_1673_);
v_snd_1675_ = lean_ctor_get(v___x_1674_, 1);
lean_inc(v_snd_1675_);
lean_dec_ref(v___x_1674_);
v___x_1676_ = l_Nat_Big_Runtime_ofIntMag(v___y_1672_, v_snd_1675_);
return v___x_1676_;
}
v___jp_1677_:
{
uint64_t v___x_1681_; lean_object* v___x_1682_; uint64_t v___x_1683_; uint8_t v___x_1684_; 
v___x_1681_ = lean_int32_to_int64(v___y_1680_);
v___x_1682_ = lean_unsigned_to_nat(0u);
v___x_1683_ = lean_int64_of_nat(v___x_1682_);
v___x_1684_ = lean_int64_dec_lt(v___x_1681_, v___x_1683_);
if (v___x_1684_ == 0)
{
lean_object* v___x_1685_; 
v___x_1685_ = l_Nat_Big_ofUInt64(v___x_1681_);
v___y_1671_ = v___y_1678_;
v___y_1672_ = v___y_1679_;
v_mag_1673_ = v___x_1685_;
goto v___jp_1670_;
}
else
{
uint64_t v___x_1686_; uint64_t v___x_1687_; lean_object* v___x_1688_; 
v___x_1686_ = 0ULL;
v___x_1687_ = lean_uint64_sub(v___x_1686_, v___x_1681_);
v___x_1688_ = l_Nat_Big_ofUInt64(v___x_1687_);
v___y_1671_ = v___y_1678_;
v___y_1672_ = v___y_1679_;
v_mag_1673_ = v___x_1688_;
goto v___jp_1670_;
}
}
v___jp_1689_:
{
uint8_t v___x_1692_; 
v___x_1692_ = lean_is_scalar(v_b_1669_);
if (v___x_1692_ == 0)
{
v___y_1671_ = v_mag_1691_;
v___y_1672_ = v_isNeg_1690_;
v_mag_1673_ = v_b_1669_;
goto v___jp_1670_;
}
else
{
size_t v___x_1693_; uint32_t v_v_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; uint8_t v___x_1697_; 
v___x_1693_ = lean_unbox(v_b_1669_);
lean_dec(v_b_1669_);
v_v_1694_ = lean_usize_to_uint32(v___x_1693_);
v___x_1695_ = l_System_Platform_numBits;
v___x_1696_ = lean_unsigned_to_nat(64u);
v___x_1697_ = lean_nat_dec_eq(v___x_1695_, v___x_1696_);
if (v___x_1697_ == 0)
{
uint32_t v___x_1698_; uint32_t v___x_1699_; uint32_t v___x_1700_; uint8_t v___x_1701_; 
v___x_1698_ = 1073741824;
v___x_1699_ = lean_uint32_land(v_v_1694_, v___x_1698_);
v___x_1700_ = 0;
v___x_1701_ = lean_uint32_dec_eq(v___x_1699_, v___x_1700_);
if (v___x_1701_ == 0)
{
uint32_t v___x_1702_; uint32_t v___x_1703_; 
v___x_1702_ = 2147483648;
v___x_1703_ = lean_uint32_lor(v_v_1694_, v___x_1702_);
v___y_1678_ = v_mag_1691_;
v___y_1679_ = v_isNeg_1690_;
v___y_1680_ = v___x_1703_;
goto v___jp_1677_;
}
else
{
v___y_1678_ = v_mag_1691_;
v___y_1679_ = v_isNeg_1690_;
v___y_1680_ = v_v_1694_;
goto v___jp_1677_;
}
}
else
{
v___y_1678_ = v_mag_1691_;
v___y_1679_ = v_isNeg_1690_;
v___y_1680_ = v_v_1694_;
goto v___jp_1677_;
}
}
}
v___jp_1705_:
{
uint64_t v___x_1707_; lean_object* v___x_1708_; uint64_t v___x_1709_; uint8_t v___x_1710_; 
v___x_1707_ = lean_int32_to_int64(v___y_1706_);
v___x_1708_ = lean_unsigned_to_nat(0u);
v___x_1709_ = lean_int64_of_nat(v___x_1708_);
v___x_1710_ = lean_int64_dec_lt(v___x_1707_, v___x_1709_);
if (v___x_1710_ == 0)
{
lean_object* v___x_1711_; 
v___x_1711_ = l_Nat_Big_ofUInt64(v___x_1707_);
v_isNeg_1690_ = v___x_1710_;
v_mag_1691_ = v___x_1711_;
goto v___jp_1689_;
}
else
{
uint64_t v___x_1712_; uint64_t v___x_1713_; lean_object* v___x_1714_; 
v___x_1712_ = 0ULL;
v___x_1713_ = lean_uint64_sub(v___x_1712_, v___x_1707_);
v___x_1714_ = l_Nat_Big_ofUInt64(v___x_1713_);
v_isNeg_1690_ = v___x_1704_;
v_mag_1691_ = v___x_1714_;
goto v___jp_1689_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_ediv(lean_object* v_a_1731_, lean_object* v_b_1732_){
_start:
{
lean_object* v_fst_1734_; uint8_t v___y_1735_; lean_object* v___y_1741_; uint8_t v___y_1742_; lean_object* v___y_1746_; uint8_t v___y_1749_; lean_object* v___y_1750_; uint8_t v___y_1751_; uint8_t v___y_1752_; uint8_t v___y_1754_; lean_object* v___y_1755_; uint8_t v_isNeg_1756_; lean_object* v_mag_1757_; uint8_t v___y_1771_; uint8_t v___y_1772_; lean_object* v___y_1773_; uint32_t v___y_1774_; uint8_t v_isNeg_1784_; lean_object* v_mag_1785_; uint8_t v___x_1803_; uint32_t v___y_1805_; 
v___x_1803_ = lean_is_scalar(v_a_1731_);
if (v___x_1803_ == 0)
{
size_t v___x_1814_; size_t v___x_1815_; size_t v___x_1816_; size_t v___x_1817_; uint8_t v___x_1818_; 
v___x_1814_ = lean_sarray_size(v_a_1731_);
v___x_1815_ = ((size_t)7ULL);
v___x_1816_ = lean_usize_land(v___x_1814_, v___x_1815_);
v___x_1817_ = ((size_t)1ULL);
v___x_1818_ = lean_usize_dec_eq(v___x_1816_, v___x_1817_);
v_isNeg_1784_ = v___x_1818_;
v_mag_1785_ = v_a_1731_;
goto v___jp_1783_;
}
else
{
size_t v___x_1819_; uint32_t v_v_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; uint8_t v___x_1823_; 
v___x_1819_ = lean_unbox(v_a_1731_);
lean_dec(v_a_1731_);
v_v_1820_ = lean_usize_to_uint32(v___x_1819_);
v___x_1821_ = l_System_Platform_numBits;
v___x_1822_ = lean_unsigned_to_nat(64u);
v___x_1823_ = lean_nat_dec_eq(v___x_1821_, v___x_1822_);
if (v___x_1823_ == 0)
{
uint32_t v___x_1824_; uint32_t v___x_1825_; uint32_t v___x_1826_; uint8_t v___x_1827_; 
v___x_1824_ = 1073741824;
v___x_1825_ = lean_uint32_land(v_v_1820_, v___x_1824_);
v___x_1826_ = 0;
v___x_1827_ = lean_uint32_dec_eq(v___x_1825_, v___x_1826_);
if (v___x_1827_ == 0)
{
uint32_t v___x_1828_; uint32_t v___x_1829_; 
v___x_1828_ = 2147483648;
v___x_1829_ = lean_uint32_lor(v_v_1820_, v___x_1828_);
v___y_1805_ = v___x_1829_;
goto v___jp_1804_;
}
else
{
v___y_1805_ = v_v_1820_;
goto v___jp_1804_;
}
}
else
{
v___y_1805_ = v_v_1820_;
goto v___jp_1804_;
}
}
v___jp_1733_:
{
uint64_t v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; 
v___x_1736_ = 1ULL;
v___x_1737_ = l_Nat_Big_ofUInt64(v___x_1736_);
v___x_1738_ = l_Nat_Big_add(v_fst_1734_, v___x_1737_);
lean_dec_ref(v___x_1737_);
lean_dec(v_fst_1734_);
v___x_1739_ = l_Nat_Big_Runtime_ofIntMag(v___y_1735_, v___x_1738_);
return v___x_1739_;
}
v___jp_1740_:
{
lean_object* v_fst_1743_; lean_object* v___x_1744_; 
v_fst_1743_ = lean_ctor_get(v___y_1741_, 0);
lean_inc(v_fst_1743_);
lean_dec_ref(v___y_1741_);
v___x_1744_ = l_Nat_Big_Runtime_ofIntMag(v___y_1742_, v_fst_1743_);
return v___x_1744_;
}
v___jp_1745_:
{
uint8_t v___x_1747_; 
v___x_1747_ = 1;
v___y_1741_ = v___y_1746_;
v___y_1742_ = v___x_1747_;
goto v___jp_1740_;
}
v___jp_1748_:
{
if (v___y_1751_ == 0)
{
if (v___y_1749_ == 0)
{
v___y_1741_ = v___y_1750_;
v___y_1742_ = v___y_1752_;
goto v___jp_1740_;
}
else
{
v___y_1746_ = v___y_1750_;
goto v___jp_1745_;
}
}
else
{
if (v___y_1749_ == 0)
{
v___y_1746_ = v___y_1750_;
goto v___jp_1745_;
}
else
{
v___y_1741_ = v___y_1750_;
v___y_1742_ = v___y_1752_;
goto v___jp_1740_;
}
}
}
v___jp_1753_:
{
size_t v___x_1758_; size_t v___x_1759_; size_t v___x_1760_; size_t v___x_1761_; uint8_t v___x_1762_; 
v___x_1758_ = lean_sarray_size(v_mag_1757_);
v___x_1759_ = ((size_t)3ULL);
v___x_1760_ = lean_usize_shift_right(v___x_1758_, v___x_1759_);
v___x_1761_ = ((size_t)0ULL);
v___x_1762_ = lean_usize_dec_eq(v___x_1760_, v___x_1761_);
if (v___x_1762_ == 0)
{
lean_object* v_p_1763_; 
v_p_1763_ = l_Nat_Big_divMod(v___y_1755_, v_mag_1757_);
if (v___y_1754_ == 0)
{
v___y_1749_ = v___y_1754_;
v___y_1750_ = v_p_1763_;
v___y_1751_ = v_isNeg_1756_;
v___y_1752_ = v___x_1762_;
goto v___jp_1748_;
}
else
{
lean_object* v_fst_1764_; lean_object* v_snd_1765_; size_t v___x_1766_; size_t v___x_1767_; uint8_t v___x_1768_; 
v_fst_1764_ = lean_ctor_get(v_p_1763_, 0);
v_snd_1765_ = lean_ctor_get(v_p_1763_, 1);
v___x_1766_ = lean_sarray_size(v_snd_1765_);
v___x_1767_ = lean_usize_shift_right(v___x_1766_, v___x_1759_);
v___x_1768_ = lean_usize_dec_eq(v___x_1767_, v___x_1761_);
if (v___x_1768_ == 0)
{
lean_inc(v_fst_1764_);
lean_dec_ref(v_p_1763_);
if (v_isNeg_1756_ == 0)
{
v_fst_1734_ = v_fst_1764_;
v___y_1735_ = v___y_1754_;
goto v___jp_1733_;
}
else
{
v_fst_1734_ = v_fst_1764_;
v___y_1735_ = v___x_1762_;
goto v___jp_1733_;
}
}
else
{
v___y_1749_ = v___y_1754_;
v___y_1750_ = v_p_1763_;
v___y_1751_ = v_isNeg_1756_;
v___y_1752_ = v___x_1762_;
goto v___jp_1748_;
}
}
}
else
{
lean_object* v___x_1769_; 
lean_dec_ref(v___y_1755_);
v___x_1769_ = l_Nat_Big_Runtime_ofIntMag(v_isNeg_1756_, v_mag_1757_);
return v___x_1769_;
}
}
v___jp_1770_:
{
uint64_t v___x_1775_; lean_object* v___x_1776_; uint64_t v___x_1777_; uint8_t v___x_1778_; 
v___x_1775_ = lean_int32_to_int64(v___y_1774_);
v___x_1776_ = lean_unsigned_to_nat(0u);
v___x_1777_ = lean_int64_of_nat(v___x_1776_);
v___x_1778_ = lean_int64_dec_lt(v___x_1775_, v___x_1777_);
if (v___x_1778_ == 0)
{
lean_object* v___x_1779_; 
v___x_1779_ = l_Nat_Big_ofUInt64(v___x_1775_);
v___y_1754_ = v___y_1771_;
v___y_1755_ = v___y_1773_;
v_isNeg_1756_ = v___x_1778_;
v_mag_1757_ = v___x_1779_;
goto v___jp_1753_;
}
else
{
uint64_t v___x_1780_; uint64_t v___x_1781_; lean_object* v___x_1782_; 
v___x_1780_ = 0ULL;
v___x_1781_ = lean_uint64_sub(v___x_1780_, v___x_1775_);
v___x_1782_ = l_Nat_Big_ofUInt64(v___x_1781_);
v___y_1754_ = v___y_1771_;
v___y_1755_ = v___y_1773_;
v_isNeg_1756_ = v___y_1772_;
v_mag_1757_ = v___x_1782_;
goto v___jp_1753_;
}
}
v___jp_1783_:
{
uint8_t v___x_1786_; 
v___x_1786_ = lean_is_scalar(v_b_1732_);
if (v___x_1786_ == 0)
{
size_t v___x_1787_; size_t v___x_1788_; size_t v___x_1789_; size_t v___x_1790_; uint8_t v___x_1791_; 
v___x_1787_ = lean_sarray_size(v_b_1732_);
v___x_1788_ = ((size_t)7ULL);
v___x_1789_ = lean_usize_land(v___x_1787_, v___x_1788_);
v___x_1790_ = ((size_t)1ULL);
v___x_1791_ = lean_usize_dec_eq(v___x_1789_, v___x_1790_);
v___y_1754_ = v_isNeg_1784_;
v___y_1755_ = v_mag_1785_;
v_isNeg_1756_ = v___x_1791_;
v_mag_1757_ = v_b_1732_;
goto v___jp_1753_;
}
else
{
size_t v___x_1792_; uint32_t v_v_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; uint8_t v___x_1796_; 
v___x_1792_ = lean_unbox(v_b_1732_);
lean_dec(v_b_1732_);
v_v_1793_ = lean_usize_to_uint32(v___x_1792_);
v___x_1794_ = l_System_Platform_numBits;
v___x_1795_ = lean_unsigned_to_nat(64u);
v___x_1796_ = lean_nat_dec_eq(v___x_1794_, v___x_1795_);
if (v___x_1796_ == 0)
{
uint32_t v___x_1797_; uint32_t v___x_1798_; uint32_t v___x_1799_; uint8_t v___x_1800_; 
v___x_1797_ = 1073741824;
v___x_1798_ = lean_uint32_land(v_v_1793_, v___x_1797_);
v___x_1799_ = 0;
v___x_1800_ = lean_uint32_dec_eq(v___x_1798_, v___x_1799_);
if (v___x_1800_ == 0)
{
uint32_t v___x_1801_; uint32_t v___x_1802_; 
v___x_1801_ = 2147483648;
v___x_1802_ = lean_uint32_lor(v_v_1793_, v___x_1801_);
v___y_1771_ = v_isNeg_1784_;
v___y_1772_ = v___x_1786_;
v___y_1773_ = v_mag_1785_;
v___y_1774_ = v___x_1802_;
goto v___jp_1770_;
}
else
{
v___y_1771_ = v_isNeg_1784_;
v___y_1772_ = v___x_1786_;
v___y_1773_ = v_mag_1785_;
v___y_1774_ = v_v_1793_;
goto v___jp_1770_;
}
}
else
{
v___y_1771_ = v_isNeg_1784_;
v___y_1772_ = v___x_1786_;
v___y_1773_ = v_mag_1785_;
v___y_1774_ = v_v_1793_;
goto v___jp_1770_;
}
}
}
v___jp_1804_:
{
uint64_t v___x_1806_; lean_object* v___x_1807_; uint64_t v___x_1808_; uint8_t v___x_1809_; 
v___x_1806_ = lean_int32_to_int64(v___y_1805_);
v___x_1807_ = lean_unsigned_to_nat(0u);
v___x_1808_ = lean_int64_of_nat(v___x_1807_);
v___x_1809_ = lean_int64_dec_lt(v___x_1806_, v___x_1808_);
if (v___x_1809_ == 0)
{
lean_object* v___x_1810_; 
v___x_1810_ = l_Nat_Big_ofUInt64(v___x_1806_);
v_isNeg_1784_ = v___x_1809_;
v_mag_1785_ = v___x_1810_;
goto v___jp_1783_;
}
else
{
uint64_t v___x_1811_; uint64_t v___x_1812_; lean_object* v___x_1813_; 
v___x_1811_ = 0ULL;
v___x_1812_ = lean_uint64_sub(v___x_1811_, v___x_1806_);
v___x_1813_ = l_Nat_Big_ofUInt64(v___x_1812_);
v_isNeg_1784_ = v___x_1803_;
v_mag_1785_ = v___x_1813_;
goto v___jp_1783_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_emod(lean_object* v_a_1830_, lean_object* v_b_1831_){
_start:
{
lean_object* v___y_1833_; uint8_t v___y_1834_; lean_object* v_mag_1835_; lean_object* v___y_1853_; uint8_t v___y_1854_; uint32_t v___y_1855_; uint8_t v_isNeg_1865_; lean_object* v_mag_1866_; uint8_t v___x_1879_; uint32_t v___y_1881_; 
v___x_1879_ = lean_is_scalar(v_a_1830_);
if (v___x_1879_ == 0)
{
size_t v___x_1890_; size_t v___x_1891_; size_t v___x_1892_; size_t v___x_1893_; uint8_t v___x_1894_; 
v___x_1890_ = lean_sarray_size(v_a_1830_);
v___x_1891_ = ((size_t)7ULL);
v___x_1892_ = lean_usize_land(v___x_1890_, v___x_1891_);
v___x_1893_ = ((size_t)1ULL);
v___x_1894_ = lean_usize_dec_eq(v___x_1892_, v___x_1893_);
v_isNeg_1865_ = v___x_1894_;
v_mag_1866_ = v_a_1830_;
goto v___jp_1864_;
}
else
{
size_t v___x_1895_; uint32_t v_v_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; uint8_t v___x_1899_; 
v___x_1895_ = lean_unbox(v_a_1830_);
lean_dec(v_a_1830_);
v_v_1896_ = lean_usize_to_uint32(v___x_1895_);
v___x_1897_ = l_System_Platform_numBits;
v___x_1898_ = lean_unsigned_to_nat(64u);
v___x_1899_ = lean_nat_dec_eq(v___x_1897_, v___x_1898_);
if (v___x_1899_ == 0)
{
uint32_t v___x_1900_; uint32_t v___x_1901_; uint32_t v___x_1902_; uint8_t v___x_1903_; 
v___x_1900_ = 1073741824;
v___x_1901_ = lean_uint32_land(v_v_1896_, v___x_1900_);
v___x_1902_ = 0;
v___x_1903_ = lean_uint32_dec_eq(v___x_1901_, v___x_1902_);
if (v___x_1903_ == 0)
{
uint32_t v___x_1904_; uint32_t v___x_1905_; 
v___x_1904_ = 2147483648;
v___x_1905_ = lean_uint32_lor(v_v_1896_, v___x_1904_);
v___y_1881_ = v___x_1905_;
goto v___jp_1880_;
}
else
{
v___y_1881_ = v_v_1896_;
goto v___jp_1880_;
}
}
else
{
v___y_1881_ = v_v_1896_;
goto v___jp_1880_;
}
}
v___jp_1832_:
{
size_t v___x_1836_; size_t v___x_1837_; size_t v___x_1838_; size_t v___x_1839_; uint8_t v___x_1840_; 
v___x_1836_ = lean_sarray_size(v_mag_1835_);
v___x_1837_ = ((size_t)3ULL);
v___x_1838_ = lean_usize_shift_right(v___x_1836_, v___x_1837_);
v___x_1839_ = ((size_t)0ULL);
v___x_1840_ = lean_usize_dec_eq(v___x_1838_, v___x_1839_);
if (v___x_1840_ == 0)
{
lean_object* v___x_1841_; 
lean_inc_ref(v_mag_1835_);
v___x_1841_ = l_Nat_Big_divMod(v___y_1833_, v_mag_1835_);
if (v___y_1834_ == 0)
{
lean_object* v_snd_1842_; lean_object* v___x_1843_; 
lean_dec_ref(v_mag_1835_);
v_snd_1842_ = lean_ctor_get(v___x_1841_, 1);
lean_inc(v_snd_1842_);
lean_dec_ref(v___x_1841_);
v___x_1843_ = l_Nat_Big_Runtime_ofIntMag(v___x_1840_, v_snd_1842_);
return v___x_1843_;
}
else
{
lean_object* v_snd_1844_; size_t v___x_1845_; size_t v___x_1846_; uint8_t v___x_1847_; 
v_snd_1844_ = lean_ctor_get(v___x_1841_, 1);
lean_inc(v_snd_1844_);
lean_dec_ref(v___x_1841_);
v___x_1845_ = lean_sarray_size(v_snd_1844_);
v___x_1846_ = lean_usize_shift_right(v___x_1845_, v___x_1837_);
v___x_1847_ = lean_usize_dec_eq(v___x_1846_, v___x_1839_);
if (v___x_1847_ == 0)
{
lean_object* v___x_1848_; lean_object* v___x_1849_; 
v___x_1848_ = l_Nat_Big_sub(v_mag_1835_, v_snd_1844_);
lean_dec(v_snd_1844_);
lean_dec_ref(v_mag_1835_);
v___x_1849_ = l_Nat_Big_Runtime_ofIntMag(v___x_1840_, v___x_1848_);
return v___x_1849_;
}
else
{
lean_object* v___x_1850_; 
lean_dec_ref(v_mag_1835_);
v___x_1850_ = l_Nat_Big_Runtime_ofIntMag(v___x_1840_, v_snd_1844_);
return v___x_1850_;
}
}
}
else
{
lean_object* v___x_1851_; 
lean_dec_ref(v_mag_1835_);
v___x_1851_ = l_Nat_Big_Runtime_ofIntMag(v___y_1834_, v___y_1833_);
return v___x_1851_;
}
}
v___jp_1852_:
{
uint64_t v___x_1856_; lean_object* v___x_1857_; uint64_t v___x_1858_; uint8_t v___x_1859_; 
v___x_1856_ = lean_int32_to_int64(v___y_1855_);
v___x_1857_ = lean_unsigned_to_nat(0u);
v___x_1858_ = lean_int64_of_nat(v___x_1857_);
v___x_1859_ = lean_int64_dec_lt(v___x_1856_, v___x_1858_);
if (v___x_1859_ == 0)
{
lean_object* v___x_1860_; 
v___x_1860_ = l_Nat_Big_ofUInt64(v___x_1856_);
v___y_1833_ = v___y_1853_;
v___y_1834_ = v___y_1854_;
v_mag_1835_ = v___x_1860_;
goto v___jp_1832_;
}
else
{
uint64_t v___x_1861_; uint64_t v___x_1862_; lean_object* v___x_1863_; 
v___x_1861_ = 0ULL;
v___x_1862_ = lean_uint64_sub(v___x_1861_, v___x_1856_);
v___x_1863_ = l_Nat_Big_ofUInt64(v___x_1862_);
v___y_1833_ = v___y_1853_;
v___y_1834_ = v___y_1854_;
v_mag_1835_ = v___x_1863_;
goto v___jp_1832_;
}
}
v___jp_1864_:
{
uint8_t v___x_1867_; 
v___x_1867_ = lean_is_scalar(v_b_1831_);
if (v___x_1867_ == 0)
{
v___y_1833_ = v_mag_1866_;
v___y_1834_ = v_isNeg_1865_;
v_mag_1835_ = v_b_1831_;
goto v___jp_1832_;
}
else
{
size_t v___x_1868_; uint32_t v_v_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; uint8_t v___x_1872_; 
v___x_1868_ = lean_unbox(v_b_1831_);
lean_dec(v_b_1831_);
v_v_1869_ = lean_usize_to_uint32(v___x_1868_);
v___x_1870_ = l_System_Platform_numBits;
v___x_1871_ = lean_unsigned_to_nat(64u);
v___x_1872_ = lean_nat_dec_eq(v___x_1870_, v___x_1871_);
if (v___x_1872_ == 0)
{
uint32_t v___x_1873_; uint32_t v___x_1874_; uint32_t v___x_1875_; uint8_t v___x_1876_; 
v___x_1873_ = 1073741824;
v___x_1874_ = lean_uint32_land(v_v_1869_, v___x_1873_);
v___x_1875_ = 0;
v___x_1876_ = lean_uint32_dec_eq(v___x_1874_, v___x_1875_);
if (v___x_1876_ == 0)
{
uint32_t v___x_1877_; uint32_t v___x_1878_; 
v___x_1877_ = 2147483648;
v___x_1878_ = lean_uint32_lor(v_v_1869_, v___x_1877_);
v___y_1853_ = v_mag_1866_;
v___y_1854_ = v_isNeg_1865_;
v___y_1855_ = v___x_1878_;
goto v___jp_1852_;
}
else
{
v___y_1853_ = v_mag_1866_;
v___y_1854_ = v_isNeg_1865_;
v___y_1855_ = v_v_1869_;
goto v___jp_1852_;
}
}
else
{
v___y_1853_ = v_mag_1866_;
v___y_1854_ = v_isNeg_1865_;
v___y_1855_ = v_v_1869_;
goto v___jp_1852_;
}
}
}
v___jp_1880_:
{
uint64_t v___x_1882_; lean_object* v___x_1883_; uint64_t v___x_1884_; uint8_t v___x_1885_; 
v___x_1882_ = lean_int32_to_int64(v___y_1881_);
v___x_1883_ = lean_unsigned_to_nat(0u);
v___x_1884_ = lean_int64_of_nat(v___x_1883_);
v___x_1885_ = lean_int64_dec_lt(v___x_1882_, v___x_1884_);
if (v___x_1885_ == 0)
{
lean_object* v___x_1886_; 
v___x_1886_ = l_Nat_Big_ofUInt64(v___x_1882_);
v_isNeg_1865_ = v___x_1885_;
v_mag_1866_ = v___x_1886_;
goto v___jp_1864_;
}
else
{
uint64_t v___x_1887_; uint64_t v___x_1888_; lean_object* v___x_1889_; 
v___x_1887_ = 0ULL;
v___x_1888_ = lean_uint64_sub(v___x_1887_, v___x_1882_);
v___x_1889_ = l_Nat_Big_ofUInt64(v___x_1888_);
v_isNeg_1865_ = v___x_1879_;
v_mag_1866_ = v___x_1889_;
goto v___jp_1864_;
}
}
}
}
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_intCmp(lean_object* v_a_1906_, lean_object* v_b_1907_){
_start:
{
uint8_t v___y_1909_; uint8_t v___y_1913_; lean_object* v___y_1914_; lean_object* v___y_1915_; uint8_t v___y_1926_; lean_object* v___y_1927_; lean_object* v_mag_1928_; uint8_t v___y_1931_; lean_object* v___y_1932_; uint8_t v_isNeg_1933_; lean_object* v_mag_1934_; uint8_t v___y_1937_; uint8_t v___y_1938_; lean_object* v___y_1939_; uint32_t v___y_1940_; uint8_t v_isNeg_1950_; lean_object* v_mag_1951_; uint8_t v___x_1969_; uint32_t v___y_1971_; 
v___x_1969_ = lean_is_scalar(v_a_1906_);
if (v___x_1969_ == 0)
{
size_t v___x_1980_; size_t v___x_1981_; size_t v___x_1982_; size_t v___x_1983_; uint8_t v___x_1984_; 
v___x_1980_ = lean_sarray_size(v_a_1906_);
v___x_1981_ = ((size_t)7ULL);
v___x_1982_ = lean_usize_land(v___x_1980_, v___x_1981_);
v___x_1983_ = ((size_t)1ULL);
v___x_1984_ = lean_usize_dec_eq(v___x_1982_, v___x_1983_);
lean_inc(v_a_1906_);
v_isNeg_1950_ = v___x_1984_;
v_mag_1951_ = v_a_1906_;
goto v___jp_1949_;
}
else
{
size_t v___x_1985_; uint32_t v_v_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; uint8_t v___x_1989_; 
v___x_1985_ = lean_unbox(v_a_1906_);
v_v_1986_ = lean_usize_to_uint32(v___x_1985_);
v___x_1987_ = l_System_Platform_numBits;
v___x_1988_ = lean_unsigned_to_nat(64u);
v___x_1989_ = lean_nat_dec_eq(v___x_1987_, v___x_1988_);
if (v___x_1989_ == 0)
{
uint32_t v___x_1990_; uint32_t v___x_1991_; uint32_t v___x_1992_; uint8_t v___x_1993_; 
v___x_1990_ = 1073741824;
v___x_1991_ = lean_uint32_land(v_v_1986_, v___x_1990_);
v___x_1992_ = 0;
v___x_1993_ = lean_uint32_dec_eq(v___x_1991_, v___x_1992_);
if (v___x_1993_ == 0)
{
uint32_t v___x_1994_; uint32_t v___x_1995_; 
v___x_1994_ = 2147483648;
v___x_1995_ = lean_uint32_lor(v_v_1986_, v___x_1994_);
v___y_1971_ = v___x_1995_;
goto v___jp_1970_;
}
else
{
v___y_1971_ = v_v_1986_;
goto v___jp_1970_;
}
}
else
{
v___y_1971_ = v_v_1986_;
goto v___jp_1970_;
}
}
v___jp_1908_:
{
if (v___y_1909_ == 0)
{
uint8_t v___x_1910_; 
v___x_1910_ = 2;
return v___x_1910_;
}
else
{
uint8_t v___x_1911_; 
v___x_1911_ = 0;
return v___x_1911_;
}
}
v___jp_1912_:
{
size_t v___x_1916_; size_t v___x_1917_; size_t v___x_1918_; size_t v___x_1919_; uint8_t v___x_1920_; 
v___x_1916_ = lean_sarray_size(v___y_1915_);
lean_dec_ref(v___y_1915_);
v___x_1917_ = ((size_t)3ULL);
v___x_1918_ = lean_usize_shift_right(v___x_1916_, v___x_1917_);
v___x_1919_ = ((size_t)0ULL);
v___x_1920_ = lean_usize_dec_eq(v___x_1918_, v___x_1919_);
if (v___x_1920_ == 0)
{
lean_dec_ref(v___y_1914_);
v___y_1909_ = v___y_1913_;
goto v___jp_1908_;
}
else
{
size_t v___x_1921_; size_t v___x_1922_; uint8_t v___x_1923_; 
v___x_1921_ = lean_sarray_size(v___y_1914_);
lean_dec_ref(v___y_1914_);
v___x_1922_ = lean_usize_shift_right(v___x_1921_, v___x_1917_);
v___x_1923_ = lean_usize_dec_eq(v___x_1922_, v___x_1919_);
if (v___x_1923_ == 0)
{
v___y_1909_ = v___y_1913_;
goto v___jp_1908_;
}
else
{
uint8_t v___x_1924_; 
v___x_1924_ = 1;
return v___x_1924_;
}
}
}
v___jp_1925_:
{
if (v___y_1926_ == 0)
{
uint8_t v___x_1929_; 
v___x_1929_ = l_Nat_Big_cmp(v___y_1927_, v_mag_1928_);
lean_dec_ref(v_mag_1928_);
lean_dec_ref(v___y_1927_);
return v___x_1929_;
}
else
{
v___y_1913_ = v___y_1926_;
v___y_1914_ = v_mag_1928_;
v___y_1915_ = v___y_1927_;
goto v___jp_1912_;
}
}
v___jp_1930_:
{
if (v_isNeg_1933_ == 0)
{
v___y_1926_ = v___y_1931_;
v___y_1927_ = v___y_1932_;
v_mag_1928_ = v_mag_1934_;
goto v___jp_1925_;
}
else
{
if (v___y_1931_ == 0)
{
v___y_1913_ = v___y_1931_;
v___y_1914_ = v_mag_1934_;
v___y_1915_ = v___y_1932_;
goto v___jp_1912_;
}
else
{
uint8_t v___x_1935_; 
v___x_1935_ = l_Nat_Big_cmp(v_mag_1934_, v___y_1932_);
lean_dec_ref(v___y_1932_);
lean_dec_ref(v_mag_1934_);
return v___x_1935_;
}
}
}
v___jp_1936_:
{
uint64_t v___x_1941_; lean_object* v___x_1942_; uint64_t v___x_1943_; uint8_t v___x_1944_; 
v___x_1941_ = lean_int32_to_int64(v___y_1940_);
v___x_1942_ = lean_unsigned_to_nat(0u);
v___x_1943_ = lean_int64_of_nat(v___x_1942_);
v___x_1944_ = lean_int64_dec_lt(v___x_1941_, v___x_1943_);
if (v___x_1944_ == 0)
{
lean_object* v___x_1945_; 
v___x_1945_ = l_Nat_Big_ofUInt64(v___x_1941_);
v___y_1926_ = v___y_1937_;
v___y_1927_ = v___y_1939_;
v_mag_1928_ = v___x_1945_;
goto v___jp_1925_;
}
else
{
uint64_t v___x_1946_; uint64_t v___x_1947_; lean_object* v___x_1948_; 
v___x_1946_ = 0ULL;
v___x_1947_ = lean_uint64_sub(v___x_1946_, v___x_1941_);
v___x_1948_ = l_Nat_Big_ofUInt64(v___x_1947_);
v___y_1931_ = v___y_1937_;
v___y_1932_ = v___y_1939_;
v_isNeg_1933_ = v___y_1938_;
v_mag_1934_ = v___x_1948_;
goto v___jp_1930_;
}
}
v___jp_1949_:
{
uint8_t v___x_1952_; 
v___x_1952_ = lean_is_scalar(v_b_1907_);
if (v___x_1952_ == 0)
{
size_t v___x_1953_; size_t v___x_1954_; size_t v___x_1955_; size_t v___x_1956_; uint8_t v___x_1957_; 
v___x_1953_ = lean_sarray_size(v_b_1907_);
v___x_1954_ = ((size_t)7ULL);
v___x_1955_ = lean_usize_land(v___x_1953_, v___x_1954_);
v___x_1956_ = ((size_t)1ULL);
v___x_1957_ = lean_usize_dec_eq(v___x_1955_, v___x_1956_);
lean_inc(v_b_1907_);
v___y_1931_ = v_isNeg_1950_;
v___y_1932_ = v_mag_1951_;
v_isNeg_1933_ = v___x_1957_;
v_mag_1934_ = v_b_1907_;
goto v___jp_1930_;
}
else
{
size_t v___x_1958_; uint32_t v_v_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; uint8_t v___x_1962_; 
v___x_1958_ = lean_unbox(v_b_1907_);
v_v_1959_ = lean_usize_to_uint32(v___x_1958_);
v___x_1960_ = l_System_Platform_numBits;
v___x_1961_ = lean_unsigned_to_nat(64u);
v___x_1962_ = lean_nat_dec_eq(v___x_1960_, v___x_1961_);
if (v___x_1962_ == 0)
{
uint32_t v___x_1963_; uint32_t v___x_1964_; uint32_t v___x_1965_; uint8_t v___x_1966_; 
v___x_1963_ = 1073741824;
v___x_1964_ = lean_uint32_land(v_v_1959_, v___x_1963_);
v___x_1965_ = 0;
v___x_1966_ = lean_uint32_dec_eq(v___x_1964_, v___x_1965_);
if (v___x_1966_ == 0)
{
uint32_t v___x_1967_; uint32_t v___x_1968_; 
v___x_1967_ = 2147483648;
v___x_1968_ = lean_uint32_lor(v_v_1959_, v___x_1967_);
v___y_1937_ = v_isNeg_1950_;
v___y_1938_ = v___x_1952_;
v___y_1939_ = v_mag_1951_;
v___y_1940_ = v___x_1968_;
goto v___jp_1936_;
}
else
{
v___y_1937_ = v_isNeg_1950_;
v___y_1938_ = v___x_1952_;
v___y_1939_ = v_mag_1951_;
v___y_1940_ = v_v_1959_;
goto v___jp_1936_;
}
}
else
{
v___y_1937_ = v_isNeg_1950_;
v___y_1938_ = v___x_1952_;
v___y_1939_ = v_mag_1951_;
v___y_1940_ = v_v_1959_;
goto v___jp_1936_;
}
}
}
v___jp_1970_:
{
uint64_t v___x_1972_; lean_object* v___x_1973_; uint64_t v___x_1974_; uint8_t v___x_1975_; 
v___x_1972_ = lean_int32_to_int64(v___y_1971_);
v___x_1973_ = lean_unsigned_to_nat(0u);
v___x_1974_ = lean_int64_of_nat(v___x_1973_);
v___x_1975_ = lean_int64_dec_lt(v___x_1972_, v___x_1974_);
if (v___x_1975_ == 0)
{
lean_object* v___x_1976_; 
v___x_1976_ = l_Nat_Big_ofUInt64(v___x_1972_);
v_isNeg_1950_ = v___x_1975_;
v_mag_1951_ = v___x_1976_;
goto v___jp_1949_;
}
else
{
uint64_t v___x_1977_; uint64_t v___x_1978_; lean_object* v___x_1979_; 
v___x_1977_ = 0ULL;
v___x_1978_ = lean_uint64_sub(v___x_1977_, v___x_1972_);
v___x_1979_ = l_Nat_Big_ofUInt64(v___x_1978_);
v_isNeg_1950_ = v___x_1969_;
v_mag_1951_ = v___x_1979_;
goto v___jp_1949_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intCmp___boxed(lean_object* v_a_1996_, lean_object* v_b_1997_){
_start:
{
uint8_t v_res_1998_; lean_object* v_r_1999_; 
v_res_1998_ = l_Nat_Big_Runtime_intCmp(v_a_1996_, v_b_1997_);
lean_dec(v_b_1997_);
lean_dec(v_a_1996_);
v_r_1999_ = lean_box(v_res_1998_);
return v_r_1999_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_eq(lean_object* v_a_2000_, lean_object* v_b_2001_){
_start:
{
uint8_t v___y_2003_; uint8_t v___y_2009_; lean_object* v___y_2013_; lean_object* v___y_2014_; uint8_t v___y_2015_; lean_object* v___y_2026_; uint8_t v___y_2027_; lean_object* v_mag_2028_; lean_object* v___y_2031_; uint8_t v___y_2032_; uint8_t v_isNeg_2033_; lean_object* v_mag_2034_; uint8_t v___y_2037_; lean_object* v___y_2038_; uint8_t v___y_2039_; uint32_t v___y_2040_; uint8_t v_isNeg_2050_; lean_object* v_mag_2051_; uint8_t v___x_2069_; uint32_t v___y_2071_; 
v___x_2069_ = lean_is_scalar(v_a_2000_);
if (v___x_2069_ == 0)
{
size_t v___x_2080_; size_t v___x_2081_; size_t v___x_2082_; size_t v___x_2083_; uint8_t v___x_2084_; 
v___x_2080_ = lean_sarray_size(v_a_2000_);
v___x_2081_ = ((size_t)7ULL);
v___x_2082_ = lean_usize_land(v___x_2080_, v___x_2081_);
v___x_2083_ = ((size_t)1ULL);
v___x_2084_ = lean_usize_dec_eq(v___x_2082_, v___x_2083_);
v_isNeg_2050_ = v___x_2084_;
v_mag_2051_ = v_a_2000_;
goto v___jp_2049_;
}
else
{
size_t v___x_2085_; uint32_t v_v_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; uint8_t v___x_2089_; 
v___x_2085_ = lean_unbox(v_a_2000_);
lean_dec(v_a_2000_);
v_v_2086_ = lean_usize_to_uint32(v___x_2085_);
v___x_2087_ = l_System_Platform_numBits;
v___x_2088_ = lean_unsigned_to_nat(64u);
v___x_2089_ = lean_nat_dec_eq(v___x_2087_, v___x_2088_);
if (v___x_2089_ == 0)
{
uint32_t v___x_2090_; uint32_t v___x_2091_; uint32_t v___x_2092_; uint8_t v___x_2093_; 
v___x_2090_ = 1073741824;
v___x_2091_ = lean_uint32_land(v_v_2086_, v___x_2090_);
v___x_2092_ = 0;
v___x_2093_ = lean_uint32_dec_eq(v___x_2091_, v___x_2092_);
if (v___x_2093_ == 0)
{
uint32_t v___x_2094_; uint32_t v___x_2095_; 
v___x_2094_ = 2147483648;
v___x_2095_ = lean_uint32_lor(v_v_2086_, v___x_2094_);
v___y_2071_ = v___x_2095_;
goto v___jp_2070_;
}
else
{
v___y_2071_ = v_v_2086_;
goto v___jp_2070_;
}
}
else
{
v___y_2071_ = v_v_2086_;
goto v___jp_2070_;
}
}
v___jp_2002_:
{
lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; uint8_t v___x_2007_; 
v___x_2004_ = lean_box(v___y_2003_);
v___x_2005_ = lean_obj_tag_nat(v___x_2004_);
lean_dec(v___x_2004_);
v___x_2006_ = lean_unsigned_to_nat(1u);
v___x_2007_ = lean_nat_dec_eq(v___x_2005_, v___x_2006_);
return v___x_2007_;
}
v___jp_2008_:
{
if (v___y_2009_ == 0)
{
uint8_t v___x_2010_; 
v___x_2010_ = 2;
v___y_2003_ = v___x_2010_;
goto v___jp_2002_;
}
else
{
uint8_t v___x_2011_; 
v___x_2011_ = 0;
v___y_2003_ = v___x_2011_;
goto v___jp_2002_;
}
}
v___jp_2012_:
{
size_t v___x_2016_; size_t v___x_2017_; size_t v___x_2018_; size_t v___x_2019_; uint8_t v___x_2020_; 
v___x_2016_ = lean_sarray_size(v___y_2013_);
lean_dec_ref(v___y_2013_);
v___x_2017_ = ((size_t)3ULL);
v___x_2018_ = lean_usize_shift_right(v___x_2016_, v___x_2017_);
v___x_2019_ = ((size_t)0ULL);
v___x_2020_ = lean_usize_dec_eq(v___x_2018_, v___x_2019_);
if (v___x_2020_ == 0)
{
lean_dec_ref(v___y_2014_);
v___y_2009_ = v___y_2015_;
goto v___jp_2008_;
}
else
{
size_t v___x_2021_; size_t v___x_2022_; uint8_t v___x_2023_; 
v___x_2021_ = lean_sarray_size(v___y_2014_);
lean_dec_ref(v___y_2014_);
v___x_2022_ = lean_usize_shift_right(v___x_2021_, v___x_2017_);
v___x_2023_ = lean_usize_dec_eq(v___x_2022_, v___x_2019_);
if (v___x_2023_ == 0)
{
v___y_2009_ = v___y_2015_;
goto v___jp_2008_;
}
else
{
uint8_t v___x_2024_; 
v___x_2024_ = 1;
v___y_2003_ = v___x_2024_;
goto v___jp_2002_;
}
}
}
v___jp_2025_:
{
if (v___y_2027_ == 0)
{
uint8_t v___x_2029_; 
v___x_2029_ = l_Nat_Big_cmp(v___y_2026_, v_mag_2028_);
lean_dec_ref(v_mag_2028_);
lean_dec_ref(v___y_2026_);
v___y_2003_ = v___x_2029_;
goto v___jp_2002_;
}
else
{
v___y_2013_ = v___y_2026_;
v___y_2014_ = v_mag_2028_;
v___y_2015_ = v___y_2027_;
goto v___jp_2012_;
}
}
v___jp_2030_:
{
if (v_isNeg_2033_ == 0)
{
v___y_2026_ = v___y_2031_;
v___y_2027_ = v___y_2032_;
v_mag_2028_ = v_mag_2034_;
goto v___jp_2025_;
}
else
{
if (v___y_2032_ == 0)
{
v___y_2013_ = v___y_2031_;
v___y_2014_ = v_mag_2034_;
v___y_2015_ = v___y_2032_;
goto v___jp_2012_;
}
else
{
uint8_t v___x_2035_; 
v___x_2035_ = l_Nat_Big_cmp(v_mag_2034_, v___y_2031_);
lean_dec_ref(v___y_2031_);
lean_dec_ref(v_mag_2034_);
v___y_2003_ = v___x_2035_;
goto v___jp_2002_;
}
}
}
v___jp_2036_:
{
uint64_t v___x_2041_; lean_object* v___x_2042_; uint64_t v___x_2043_; uint8_t v___x_2044_; 
v___x_2041_ = lean_int32_to_int64(v___y_2040_);
v___x_2042_ = lean_unsigned_to_nat(0u);
v___x_2043_ = lean_int64_of_nat(v___x_2042_);
v___x_2044_ = lean_int64_dec_lt(v___x_2041_, v___x_2043_);
if (v___x_2044_ == 0)
{
lean_object* v___x_2045_; 
v___x_2045_ = l_Nat_Big_ofUInt64(v___x_2041_);
v___y_2026_ = v___y_2038_;
v___y_2027_ = v___y_2039_;
v_mag_2028_ = v___x_2045_;
goto v___jp_2025_;
}
else
{
uint64_t v___x_2046_; uint64_t v___x_2047_; lean_object* v___x_2048_; 
v___x_2046_ = 0ULL;
v___x_2047_ = lean_uint64_sub(v___x_2046_, v___x_2041_);
v___x_2048_ = l_Nat_Big_ofUInt64(v___x_2047_);
v___y_2031_ = v___y_2038_;
v___y_2032_ = v___y_2039_;
v_isNeg_2033_ = v___y_2037_;
v_mag_2034_ = v___x_2048_;
goto v___jp_2030_;
}
}
v___jp_2049_:
{
uint8_t v___x_2052_; 
v___x_2052_ = lean_is_scalar(v_b_2001_);
if (v___x_2052_ == 0)
{
size_t v___x_2053_; size_t v___x_2054_; size_t v___x_2055_; size_t v___x_2056_; uint8_t v___x_2057_; 
v___x_2053_ = lean_sarray_size(v_b_2001_);
v___x_2054_ = ((size_t)7ULL);
v___x_2055_ = lean_usize_land(v___x_2053_, v___x_2054_);
v___x_2056_ = ((size_t)1ULL);
v___x_2057_ = lean_usize_dec_eq(v___x_2055_, v___x_2056_);
v___y_2031_ = v_mag_2051_;
v___y_2032_ = v_isNeg_2050_;
v_isNeg_2033_ = v___x_2057_;
v_mag_2034_ = v_b_2001_;
goto v___jp_2030_;
}
else
{
size_t v___x_2058_; uint32_t v_v_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; uint8_t v___x_2062_; 
v___x_2058_ = lean_unbox(v_b_2001_);
lean_dec(v_b_2001_);
v_v_2059_ = lean_usize_to_uint32(v___x_2058_);
v___x_2060_ = l_System_Platform_numBits;
v___x_2061_ = lean_unsigned_to_nat(64u);
v___x_2062_ = lean_nat_dec_eq(v___x_2060_, v___x_2061_);
if (v___x_2062_ == 0)
{
uint32_t v___x_2063_; uint32_t v___x_2064_; uint32_t v___x_2065_; uint8_t v___x_2066_; 
v___x_2063_ = 1073741824;
v___x_2064_ = lean_uint32_land(v_v_2059_, v___x_2063_);
v___x_2065_ = 0;
v___x_2066_ = lean_uint32_dec_eq(v___x_2064_, v___x_2065_);
if (v___x_2066_ == 0)
{
uint32_t v___x_2067_; uint32_t v___x_2068_; 
v___x_2067_ = 2147483648;
v___x_2068_ = lean_uint32_lor(v_v_2059_, v___x_2067_);
v___y_2037_ = v___x_2052_;
v___y_2038_ = v_mag_2051_;
v___y_2039_ = v_isNeg_2050_;
v___y_2040_ = v___x_2068_;
goto v___jp_2036_;
}
else
{
v___y_2037_ = v___x_2052_;
v___y_2038_ = v_mag_2051_;
v___y_2039_ = v_isNeg_2050_;
v___y_2040_ = v_v_2059_;
goto v___jp_2036_;
}
}
else
{
v___y_2037_ = v___x_2052_;
v___y_2038_ = v_mag_2051_;
v___y_2039_ = v_isNeg_2050_;
v___y_2040_ = v_v_2059_;
goto v___jp_2036_;
}
}
}
v___jp_2070_:
{
uint64_t v___x_2072_; lean_object* v___x_2073_; uint64_t v___x_2074_; uint8_t v___x_2075_; 
v___x_2072_ = lean_int32_to_int64(v___y_2071_);
v___x_2073_ = lean_unsigned_to_nat(0u);
v___x_2074_ = lean_int64_of_nat(v___x_2073_);
v___x_2075_ = lean_int64_dec_lt(v___x_2072_, v___x_2074_);
if (v___x_2075_ == 0)
{
lean_object* v___x_2076_; 
v___x_2076_ = l_Nat_Big_ofUInt64(v___x_2072_);
v_isNeg_2050_ = v___x_2075_;
v_mag_2051_ = v___x_2076_;
goto v___jp_2049_;
}
else
{
uint64_t v___x_2077_; uint64_t v___x_2078_; lean_object* v___x_2079_; 
v___x_2077_ = 0ULL;
v___x_2078_ = lean_uint64_sub(v___x_2077_, v___x_2072_);
v___x_2079_ = l_Nat_Big_ofUInt64(v___x_2078_);
v_isNeg_2050_ = v___x_2069_;
v_mag_2051_ = v___x_2079_;
goto v___jp_2049_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intEq___boxed(lean_object* v_a_2096_, lean_object* v_b_2097_){
_start:
{
uint8_t v_res_2098_; lean_object* v_r_2099_; 
v_res_2098_ = lean_bignum_int_big_eq(v_a_2096_, v_b_2097_);
v_r_2099_ = lean_box(v_res_2098_);
return v_r_2099_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_le(lean_object* v_a_2100_, lean_object* v_b_2101_){
_start:
{
uint8_t v___y_2103_; uint8_t v___y_2111_; uint8_t v___y_2115_; lean_object* v___y_2116_; lean_object* v___y_2117_; uint8_t v___y_2128_; lean_object* v___y_2129_; lean_object* v_mag_2130_; uint8_t v___y_2133_; lean_object* v___y_2134_; uint8_t v_isNeg_2135_; lean_object* v_mag_2136_; uint8_t v___y_2139_; uint8_t v___y_2140_; lean_object* v___y_2141_; uint32_t v___y_2142_; uint8_t v_isNeg_2152_; lean_object* v_mag_2153_; uint8_t v___x_2171_; uint32_t v___y_2173_; 
v___x_2171_ = lean_is_scalar(v_a_2100_);
if (v___x_2171_ == 0)
{
size_t v___x_2182_; size_t v___x_2183_; size_t v___x_2184_; size_t v___x_2185_; uint8_t v___x_2186_; 
v___x_2182_ = lean_sarray_size(v_a_2100_);
v___x_2183_ = ((size_t)7ULL);
v___x_2184_ = lean_usize_land(v___x_2182_, v___x_2183_);
v___x_2185_ = ((size_t)1ULL);
v___x_2186_ = lean_usize_dec_eq(v___x_2184_, v___x_2185_);
v_isNeg_2152_ = v___x_2186_;
v_mag_2153_ = v_a_2100_;
goto v___jp_2151_;
}
else
{
size_t v___x_2187_; uint32_t v_v_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; uint8_t v___x_2191_; 
v___x_2187_ = lean_unbox(v_a_2100_);
lean_dec(v_a_2100_);
v_v_2188_ = lean_usize_to_uint32(v___x_2187_);
v___x_2189_ = l_System_Platform_numBits;
v___x_2190_ = lean_unsigned_to_nat(64u);
v___x_2191_ = lean_nat_dec_eq(v___x_2189_, v___x_2190_);
if (v___x_2191_ == 0)
{
uint32_t v___x_2192_; uint32_t v___x_2193_; uint32_t v___x_2194_; uint8_t v___x_2195_; 
v___x_2192_ = 1073741824;
v___x_2193_ = lean_uint32_land(v_v_2188_, v___x_2192_);
v___x_2194_ = 0;
v___x_2195_ = lean_uint32_dec_eq(v___x_2193_, v___x_2194_);
if (v___x_2195_ == 0)
{
uint32_t v___x_2196_; uint32_t v___x_2197_; 
v___x_2196_ = 2147483648;
v___x_2197_ = lean_uint32_lor(v_v_2188_, v___x_2196_);
v___y_2173_ = v___x_2197_;
goto v___jp_2172_;
}
else
{
v___y_2173_ = v_v_2188_;
goto v___jp_2172_;
}
}
else
{
v___y_2173_ = v_v_2188_;
goto v___jp_2172_;
}
}
v___jp_2102_:
{
lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; uint8_t v___x_2107_; 
v___x_2104_ = lean_box(v___y_2103_);
v___x_2105_ = lean_obj_tag_nat(v___x_2104_);
lean_dec(v___x_2104_);
v___x_2106_ = lean_unsigned_to_nat(2u);
v___x_2107_ = lean_nat_dec_eq(v___x_2105_, v___x_2106_);
if (v___x_2107_ == 0)
{
uint8_t v___x_2108_; 
v___x_2108_ = 1;
return v___x_2108_;
}
else
{
uint8_t v___x_2109_; 
v___x_2109_ = 0;
return v___x_2109_;
}
}
v___jp_2110_:
{
if (v___y_2111_ == 0)
{
uint8_t v___x_2112_; 
v___x_2112_ = 2;
v___y_2103_ = v___x_2112_;
goto v___jp_2102_;
}
else
{
uint8_t v___x_2113_; 
v___x_2113_ = 0;
v___y_2103_ = v___x_2113_;
goto v___jp_2102_;
}
}
v___jp_2114_:
{
size_t v___x_2118_; size_t v___x_2119_; size_t v___x_2120_; size_t v___x_2121_; uint8_t v___x_2122_; 
v___x_2118_ = lean_sarray_size(v___y_2117_);
lean_dec_ref(v___y_2117_);
v___x_2119_ = ((size_t)3ULL);
v___x_2120_ = lean_usize_shift_right(v___x_2118_, v___x_2119_);
v___x_2121_ = ((size_t)0ULL);
v___x_2122_ = lean_usize_dec_eq(v___x_2120_, v___x_2121_);
if (v___x_2122_ == 0)
{
lean_dec_ref(v___y_2116_);
v___y_2111_ = v___y_2115_;
goto v___jp_2110_;
}
else
{
size_t v___x_2123_; size_t v___x_2124_; uint8_t v___x_2125_; 
v___x_2123_ = lean_sarray_size(v___y_2116_);
lean_dec_ref(v___y_2116_);
v___x_2124_ = lean_usize_shift_right(v___x_2123_, v___x_2119_);
v___x_2125_ = lean_usize_dec_eq(v___x_2124_, v___x_2121_);
if (v___x_2125_ == 0)
{
v___y_2111_ = v___y_2115_;
goto v___jp_2110_;
}
else
{
uint8_t v___x_2126_; 
v___x_2126_ = 1;
v___y_2103_ = v___x_2126_;
goto v___jp_2102_;
}
}
}
v___jp_2127_:
{
if (v___y_2128_ == 0)
{
uint8_t v___x_2131_; 
v___x_2131_ = l_Nat_Big_cmp(v___y_2129_, v_mag_2130_);
lean_dec_ref(v_mag_2130_);
lean_dec_ref(v___y_2129_);
v___y_2103_ = v___x_2131_;
goto v___jp_2102_;
}
else
{
v___y_2115_ = v___y_2128_;
v___y_2116_ = v_mag_2130_;
v___y_2117_ = v___y_2129_;
goto v___jp_2114_;
}
}
v___jp_2132_:
{
if (v_isNeg_2135_ == 0)
{
v___y_2128_ = v___y_2133_;
v___y_2129_ = v___y_2134_;
v_mag_2130_ = v_mag_2136_;
goto v___jp_2127_;
}
else
{
if (v___y_2133_ == 0)
{
v___y_2115_ = v___y_2133_;
v___y_2116_ = v_mag_2136_;
v___y_2117_ = v___y_2134_;
goto v___jp_2114_;
}
else
{
uint8_t v___x_2137_; 
v___x_2137_ = l_Nat_Big_cmp(v_mag_2136_, v___y_2134_);
lean_dec_ref(v___y_2134_);
lean_dec_ref(v_mag_2136_);
v___y_2103_ = v___x_2137_;
goto v___jp_2102_;
}
}
}
v___jp_2138_:
{
uint64_t v___x_2143_; lean_object* v___x_2144_; uint64_t v___x_2145_; uint8_t v___x_2146_; 
v___x_2143_ = lean_int32_to_int64(v___y_2142_);
v___x_2144_ = lean_unsigned_to_nat(0u);
v___x_2145_ = lean_int64_of_nat(v___x_2144_);
v___x_2146_ = lean_int64_dec_lt(v___x_2143_, v___x_2145_);
if (v___x_2146_ == 0)
{
lean_object* v___x_2147_; 
v___x_2147_ = l_Nat_Big_ofUInt64(v___x_2143_);
v___y_2128_ = v___y_2139_;
v___y_2129_ = v___y_2141_;
v_mag_2130_ = v___x_2147_;
goto v___jp_2127_;
}
else
{
uint64_t v___x_2148_; uint64_t v___x_2149_; lean_object* v___x_2150_; 
v___x_2148_ = 0ULL;
v___x_2149_ = lean_uint64_sub(v___x_2148_, v___x_2143_);
v___x_2150_ = l_Nat_Big_ofUInt64(v___x_2149_);
v___y_2133_ = v___y_2139_;
v___y_2134_ = v___y_2141_;
v_isNeg_2135_ = v___y_2140_;
v_mag_2136_ = v___x_2150_;
goto v___jp_2132_;
}
}
v___jp_2151_:
{
uint8_t v___x_2154_; 
v___x_2154_ = lean_is_scalar(v_b_2101_);
if (v___x_2154_ == 0)
{
size_t v___x_2155_; size_t v___x_2156_; size_t v___x_2157_; size_t v___x_2158_; uint8_t v___x_2159_; 
v___x_2155_ = lean_sarray_size(v_b_2101_);
v___x_2156_ = ((size_t)7ULL);
v___x_2157_ = lean_usize_land(v___x_2155_, v___x_2156_);
v___x_2158_ = ((size_t)1ULL);
v___x_2159_ = lean_usize_dec_eq(v___x_2157_, v___x_2158_);
v___y_2133_ = v_isNeg_2152_;
v___y_2134_ = v_mag_2153_;
v_isNeg_2135_ = v___x_2159_;
v_mag_2136_ = v_b_2101_;
goto v___jp_2132_;
}
else
{
size_t v___x_2160_; uint32_t v_v_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; uint8_t v___x_2164_; 
v___x_2160_ = lean_unbox(v_b_2101_);
lean_dec(v_b_2101_);
v_v_2161_ = lean_usize_to_uint32(v___x_2160_);
v___x_2162_ = l_System_Platform_numBits;
v___x_2163_ = lean_unsigned_to_nat(64u);
v___x_2164_ = lean_nat_dec_eq(v___x_2162_, v___x_2163_);
if (v___x_2164_ == 0)
{
uint32_t v___x_2165_; uint32_t v___x_2166_; uint32_t v___x_2167_; uint8_t v___x_2168_; 
v___x_2165_ = 1073741824;
v___x_2166_ = lean_uint32_land(v_v_2161_, v___x_2165_);
v___x_2167_ = 0;
v___x_2168_ = lean_uint32_dec_eq(v___x_2166_, v___x_2167_);
if (v___x_2168_ == 0)
{
uint32_t v___x_2169_; uint32_t v___x_2170_; 
v___x_2169_ = 2147483648;
v___x_2170_ = lean_uint32_lor(v_v_2161_, v___x_2169_);
v___y_2139_ = v_isNeg_2152_;
v___y_2140_ = v___x_2154_;
v___y_2141_ = v_mag_2153_;
v___y_2142_ = v___x_2170_;
goto v___jp_2138_;
}
else
{
v___y_2139_ = v_isNeg_2152_;
v___y_2140_ = v___x_2154_;
v___y_2141_ = v_mag_2153_;
v___y_2142_ = v_v_2161_;
goto v___jp_2138_;
}
}
else
{
v___y_2139_ = v_isNeg_2152_;
v___y_2140_ = v___x_2154_;
v___y_2141_ = v_mag_2153_;
v___y_2142_ = v_v_2161_;
goto v___jp_2138_;
}
}
}
v___jp_2172_:
{
uint64_t v___x_2174_; lean_object* v___x_2175_; uint64_t v___x_2176_; uint8_t v___x_2177_; 
v___x_2174_ = lean_int32_to_int64(v___y_2173_);
v___x_2175_ = lean_unsigned_to_nat(0u);
v___x_2176_ = lean_int64_of_nat(v___x_2175_);
v___x_2177_ = lean_int64_dec_lt(v___x_2174_, v___x_2176_);
if (v___x_2177_ == 0)
{
lean_object* v___x_2178_; 
v___x_2178_ = l_Nat_Big_ofUInt64(v___x_2174_);
v_isNeg_2152_ = v___x_2177_;
v_mag_2153_ = v___x_2178_;
goto v___jp_2151_;
}
else
{
uint64_t v___x_2179_; uint64_t v___x_2180_; lean_object* v___x_2181_; 
v___x_2179_ = 0ULL;
v___x_2180_ = lean_uint64_sub(v___x_2179_, v___x_2174_);
v___x_2181_ = l_Nat_Big_ofUInt64(v___x_2180_);
v_isNeg_2152_ = v___x_2171_;
v_mag_2153_ = v___x_2181_;
goto v___jp_2151_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intLe___boxed(lean_object* v_a_2198_, lean_object* v_b_2199_){
_start:
{
uint8_t v_res_2200_; lean_object* v_r_2201_; 
v_res_2200_ = lean_bignum_int_big_le(v_a_2198_, v_b_2199_);
v_r_2201_ = lean_box(v_res_2200_);
return v_r_2201_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_lt(lean_object* v_a_2202_, lean_object* v_b_2203_){
_start:
{
uint8_t v___y_2205_; uint8_t v___y_2211_; lean_object* v___y_2215_; lean_object* v___y_2216_; uint8_t v___y_2217_; lean_object* v___y_2228_; uint8_t v___y_2229_; lean_object* v_mag_2230_; lean_object* v___y_2233_; uint8_t v___y_2234_; uint8_t v_isNeg_2235_; lean_object* v_mag_2236_; lean_object* v___y_2239_; uint8_t v___y_2240_; uint8_t v___y_2241_; uint32_t v___y_2242_; uint8_t v_isNeg_2252_; lean_object* v_mag_2253_; uint8_t v___x_2271_; uint32_t v___y_2273_; 
v___x_2271_ = lean_is_scalar(v_a_2202_);
if (v___x_2271_ == 0)
{
size_t v___x_2282_; size_t v___x_2283_; size_t v___x_2284_; size_t v___x_2285_; uint8_t v___x_2286_; 
v___x_2282_ = lean_sarray_size(v_a_2202_);
v___x_2283_ = ((size_t)7ULL);
v___x_2284_ = lean_usize_land(v___x_2282_, v___x_2283_);
v___x_2285_ = ((size_t)1ULL);
v___x_2286_ = lean_usize_dec_eq(v___x_2284_, v___x_2285_);
v_isNeg_2252_ = v___x_2286_;
v_mag_2253_ = v_a_2202_;
goto v___jp_2251_;
}
else
{
size_t v___x_2287_; uint32_t v_v_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; uint8_t v___x_2291_; 
v___x_2287_ = lean_unbox(v_a_2202_);
lean_dec(v_a_2202_);
v_v_2288_ = lean_usize_to_uint32(v___x_2287_);
v___x_2289_ = l_System_Platform_numBits;
v___x_2290_ = lean_unsigned_to_nat(64u);
v___x_2291_ = lean_nat_dec_eq(v___x_2289_, v___x_2290_);
if (v___x_2291_ == 0)
{
uint32_t v___x_2292_; uint32_t v___x_2293_; uint32_t v___x_2294_; uint8_t v___x_2295_; 
v___x_2292_ = 1073741824;
v___x_2293_ = lean_uint32_land(v_v_2288_, v___x_2292_);
v___x_2294_ = 0;
v___x_2295_ = lean_uint32_dec_eq(v___x_2293_, v___x_2294_);
if (v___x_2295_ == 0)
{
uint32_t v___x_2296_; uint32_t v___x_2297_; 
v___x_2296_ = 2147483648;
v___x_2297_ = lean_uint32_lor(v_v_2288_, v___x_2296_);
v___y_2273_ = v___x_2297_;
goto v___jp_2272_;
}
else
{
v___y_2273_ = v_v_2288_;
goto v___jp_2272_;
}
}
else
{
v___y_2273_ = v_v_2288_;
goto v___jp_2272_;
}
}
v___jp_2204_:
{
lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; uint8_t v___x_2209_; 
v___x_2206_ = lean_box(v___y_2205_);
v___x_2207_ = lean_obj_tag_nat(v___x_2206_);
lean_dec(v___x_2206_);
v___x_2208_ = lean_unsigned_to_nat(0u);
v___x_2209_ = lean_nat_dec_eq(v___x_2207_, v___x_2208_);
return v___x_2209_;
}
v___jp_2210_:
{
if (v___y_2211_ == 0)
{
uint8_t v___x_2212_; 
v___x_2212_ = 2;
v___y_2205_ = v___x_2212_;
goto v___jp_2204_;
}
else
{
uint8_t v___x_2213_; 
v___x_2213_ = 0;
v___y_2205_ = v___x_2213_;
goto v___jp_2204_;
}
}
v___jp_2214_:
{
size_t v___x_2218_; size_t v___x_2219_; size_t v___x_2220_; size_t v___x_2221_; uint8_t v___x_2222_; 
v___x_2218_ = lean_sarray_size(v___y_2215_);
lean_dec_ref(v___y_2215_);
v___x_2219_ = ((size_t)3ULL);
v___x_2220_ = lean_usize_shift_right(v___x_2218_, v___x_2219_);
v___x_2221_ = ((size_t)0ULL);
v___x_2222_ = lean_usize_dec_eq(v___x_2220_, v___x_2221_);
if (v___x_2222_ == 0)
{
lean_dec_ref(v___y_2216_);
v___y_2211_ = v___y_2217_;
goto v___jp_2210_;
}
else
{
size_t v___x_2223_; size_t v___x_2224_; uint8_t v___x_2225_; 
v___x_2223_ = lean_sarray_size(v___y_2216_);
lean_dec_ref(v___y_2216_);
v___x_2224_ = lean_usize_shift_right(v___x_2223_, v___x_2219_);
v___x_2225_ = lean_usize_dec_eq(v___x_2224_, v___x_2221_);
if (v___x_2225_ == 0)
{
v___y_2211_ = v___y_2217_;
goto v___jp_2210_;
}
else
{
uint8_t v___x_2226_; 
v___x_2226_ = 1;
v___y_2205_ = v___x_2226_;
goto v___jp_2204_;
}
}
}
v___jp_2227_:
{
if (v___y_2229_ == 0)
{
uint8_t v___x_2231_; 
v___x_2231_ = l_Nat_Big_cmp(v___y_2228_, v_mag_2230_);
lean_dec_ref(v_mag_2230_);
lean_dec_ref(v___y_2228_);
v___y_2205_ = v___x_2231_;
goto v___jp_2204_;
}
else
{
v___y_2215_ = v___y_2228_;
v___y_2216_ = v_mag_2230_;
v___y_2217_ = v___y_2229_;
goto v___jp_2214_;
}
}
v___jp_2232_:
{
if (v_isNeg_2235_ == 0)
{
v___y_2228_ = v___y_2233_;
v___y_2229_ = v___y_2234_;
v_mag_2230_ = v_mag_2236_;
goto v___jp_2227_;
}
else
{
if (v___y_2234_ == 0)
{
v___y_2215_ = v___y_2233_;
v___y_2216_ = v_mag_2236_;
v___y_2217_ = v___y_2234_;
goto v___jp_2214_;
}
else
{
uint8_t v___x_2237_; 
v___x_2237_ = l_Nat_Big_cmp(v_mag_2236_, v___y_2233_);
lean_dec_ref(v___y_2233_);
lean_dec_ref(v_mag_2236_);
v___y_2205_ = v___x_2237_;
goto v___jp_2204_;
}
}
}
v___jp_2238_:
{
uint64_t v___x_2243_; lean_object* v___x_2244_; uint64_t v___x_2245_; uint8_t v___x_2246_; 
v___x_2243_ = lean_int32_to_int64(v___y_2242_);
v___x_2244_ = lean_unsigned_to_nat(0u);
v___x_2245_ = lean_int64_of_nat(v___x_2244_);
v___x_2246_ = lean_int64_dec_lt(v___x_2243_, v___x_2245_);
if (v___x_2246_ == 0)
{
lean_object* v___x_2247_; 
v___x_2247_ = l_Nat_Big_ofUInt64(v___x_2243_);
v___y_2228_ = v___y_2239_;
v___y_2229_ = v___y_2240_;
v_mag_2230_ = v___x_2247_;
goto v___jp_2227_;
}
else
{
uint64_t v___x_2248_; uint64_t v___x_2249_; lean_object* v___x_2250_; 
v___x_2248_ = 0ULL;
v___x_2249_ = lean_uint64_sub(v___x_2248_, v___x_2243_);
v___x_2250_ = l_Nat_Big_ofUInt64(v___x_2249_);
v___y_2233_ = v___y_2239_;
v___y_2234_ = v___y_2240_;
v_isNeg_2235_ = v___y_2241_;
v_mag_2236_ = v___x_2250_;
goto v___jp_2232_;
}
}
v___jp_2251_:
{
uint8_t v___x_2254_; 
v___x_2254_ = lean_is_scalar(v_b_2203_);
if (v___x_2254_ == 0)
{
size_t v___x_2255_; size_t v___x_2256_; size_t v___x_2257_; size_t v___x_2258_; uint8_t v___x_2259_; 
v___x_2255_ = lean_sarray_size(v_b_2203_);
v___x_2256_ = ((size_t)7ULL);
v___x_2257_ = lean_usize_land(v___x_2255_, v___x_2256_);
v___x_2258_ = ((size_t)1ULL);
v___x_2259_ = lean_usize_dec_eq(v___x_2257_, v___x_2258_);
v___y_2233_ = v_mag_2253_;
v___y_2234_ = v_isNeg_2252_;
v_isNeg_2235_ = v___x_2259_;
v_mag_2236_ = v_b_2203_;
goto v___jp_2232_;
}
else
{
size_t v___x_2260_; uint32_t v_v_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; uint8_t v___x_2264_; 
v___x_2260_ = lean_unbox(v_b_2203_);
lean_dec(v_b_2203_);
v_v_2261_ = lean_usize_to_uint32(v___x_2260_);
v___x_2262_ = l_System_Platform_numBits;
v___x_2263_ = lean_unsigned_to_nat(64u);
v___x_2264_ = lean_nat_dec_eq(v___x_2262_, v___x_2263_);
if (v___x_2264_ == 0)
{
uint32_t v___x_2265_; uint32_t v___x_2266_; uint32_t v___x_2267_; uint8_t v___x_2268_; 
v___x_2265_ = 1073741824;
v___x_2266_ = lean_uint32_land(v_v_2261_, v___x_2265_);
v___x_2267_ = 0;
v___x_2268_ = lean_uint32_dec_eq(v___x_2266_, v___x_2267_);
if (v___x_2268_ == 0)
{
uint32_t v___x_2269_; uint32_t v___x_2270_; 
v___x_2269_ = 2147483648;
v___x_2270_ = lean_uint32_lor(v_v_2261_, v___x_2269_);
v___y_2239_ = v_mag_2253_;
v___y_2240_ = v_isNeg_2252_;
v___y_2241_ = v___x_2254_;
v___y_2242_ = v___x_2270_;
goto v___jp_2238_;
}
else
{
v___y_2239_ = v_mag_2253_;
v___y_2240_ = v_isNeg_2252_;
v___y_2241_ = v___x_2254_;
v___y_2242_ = v_v_2261_;
goto v___jp_2238_;
}
}
else
{
v___y_2239_ = v_mag_2253_;
v___y_2240_ = v_isNeg_2252_;
v___y_2241_ = v___x_2254_;
v___y_2242_ = v_v_2261_;
goto v___jp_2238_;
}
}
}
v___jp_2272_:
{
uint64_t v___x_2274_; lean_object* v___x_2275_; uint64_t v___x_2276_; uint8_t v___x_2277_; 
v___x_2274_ = lean_int32_to_int64(v___y_2273_);
v___x_2275_ = lean_unsigned_to_nat(0u);
v___x_2276_ = lean_int64_of_nat(v___x_2275_);
v___x_2277_ = lean_int64_dec_lt(v___x_2274_, v___x_2276_);
if (v___x_2277_ == 0)
{
lean_object* v___x_2278_; 
v___x_2278_ = l_Nat_Big_ofUInt64(v___x_2274_);
v_isNeg_2252_ = v___x_2277_;
v_mag_2253_ = v___x_2278_;
goto v___jp_2251_;
}
else
{
uint64_t v___x_2279_; uint64_t v___x_2280_; lean_object* v___x_2281_; 
v___x_2279_ = 0ULL;
v___x_2280_ = lean_uint64_sub(v___x_2279_, v___x_2274_);
v___x_2281_ = l_Nat_Big_ofUInt64(v___x_2280_);
v_isNeg_2252_ = v___x_2271_;
v_mag_2253_ = v___x_2281_;
goto v___jp_2251_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intLt___boxed(lean_object* v_a_2298_, lean_object* v_b_2299_){
_start:
{
uint8_t v_res_2300_; lean_object* v_r_2301_; 
v_res_2300_ = lean_bignum_int_big_lt(v_a_2298_, v_b_2299_);
v_r_2301_ = lean_box(v_res_2300_);
return v_r_2301_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_nonneg(lean_object* v_a_2302_){
_start:
{
uint8_t v___x_2303_; uint32_t v___y_2305_; 
v___x_2303_ = lean_is_scalar(v_a_2302_);
if (v___x_2303_ == 0)
{
size_t v___x_2311_; size_t v___x_2312_; size_t v___x_2313_; size_t v___x_2314_; uint8_t v___x_2315_; 
v___x_2311_ = lean_sarray_size(v_a_2302_);
lean_dec(v_a_2302_);
v___x_2312_ = ((size_t)7ULL);
v___x_2313_ = lean_usize_land(v___x_2311_, v___x_2312_);
v___x_2314_ = ((size_t)1ULL);
v___x_2315_ = lean_usize_dec_eq(v___x_2313_, v___x_2314_);
if (v___x_2315_ == 0)
{
uint8_t v___x_2316_; 
v___x_2316_ = 1;
return v___x_2316_;
}
else
{
return v___x_2303_;
}
}
else
{
size_t v___x_2317_; uint32_t v_v_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; uint8_t v___x_2321_; 
v___x_2317_ = lean_unbox(v_a_2302_);
lean_dec(v_a_2302_);
v_v_2318_ = lean_usize_to_uint32(v___x_2317_);
v___x_2319_ = l_System_Platform_numBits;
v___x_2320_ = lean_unsigned_to_nat(64u);
v___x_2321_ = lean_nat_dec_eq(v___x_2319_, v___x_2320_);
if (v___x_2321_ == 0)
{
uint32_t v___x_2322_; uint32_t v___x_2323_; uint32_t v___x_2324_; uint8_t v___x_2325_; 
v___x_2322_ = 1073741824;
v___x_2323_ = lean_uint32_land(v_v_2318_, v___x_2322_);
v___x_2324_ = 0;
v___x_2325_ = lean_uint32_dec_eq(v___x_2323_, v___x_2324_);
if (v___x_2325_ == 0)
{
uint32_t v___x_2326_; uint32_t v___x_2327_; 
v___x_2326_ = 2147483648;
v___x_2327_ = lean_uint32_lor(v_v_2318_, v___x_2326_);
v___y_2305_ = v___x_2327_;
goto v___jp_2304_;
}
else
{
v___y_2305_ = v_v_2318_;
goto v___jp_2304_;
}
}
else
{
v___y_2305_ = v_v_2318_;
goto v___jp_2304_;
}
}
v___jp_2304_:
{
uint64_t v___x_2306_; lean_object* v___x_2307_; uint64_t v___x_2308_; uint8_t v___x_2309_; 
v___x_2306_ = lean_int32_to_int64(v___y_2305_);
v___x_2307_ = lean_unsigned_to_nat(0u);
v___x_2308_ = lean_int64_of_nat(v___x_2307_);
v___x_2309_ = lean_int64_dec_lt(v___x_2306_, v___x_2308_);
if (v___x_2309_ == 0)
{
return v___x_2303_;
}
else
{
uint8_t v___x_2310_; 
v___x_2310_ = 0;
return v___x_2310_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intNonneg___boxed(lean_object* v_a_2328_){
_start:
{
uint8_t v_res_2329_; lean_object* v_r_2330_; 
v_res_2329_ = lean_bignum_int_big_nonneg(v_a_2328_);
v_r_2330_ = lean_box(v_res_2329_);
return v_r_2330_;
}
}
LEAN_EXPORT uint8_t lean_bignum_uint8_of_big_nat(lean_object* v_a_2331_){
_start:
{
lean_object* v___y_2333_; uint8_t v___x_2336_; 
v___x_2336_ = lean_is_scalar(v_a_2331_);
if (v___x_2336_ == 0)
{
v___y_2333_ = v_a_2331_;
goto v___jp_2332_;
}
else
{
size_t v___x_2337_; uint64_t v___x_2338_; lean_object* v___x_2339_; 
v___x_2337_ = lean_unbox(v_a_2331_);
lean_dec(v_a_2331_);
v___x_2338_ = lean_usize_to_uint64(v___x_2337_);
v___x_2339_ = l_Nat_Big_ofUInt64(v___x_2338_);
v___y_2333_ = v___x_2339_;
goto v___jp_2332_;
}
v___jp_2332_:
{
uint64_t v___x_2334_; uint8_t v___x_2335_; 
v___x_2334_ = l_Nat_Big_low64(v___y_2333_);
lean_dec_ref(v___y_2333_);
v___x_2335_ = lean_uint64_to_uint8(v___x_2334_);
return v___x_2335_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint8OfBigNat___boxed(lean_object* v_a_2340_){
_start:
{
uint8_t v_res_2341_; lean_object* v_r_2342_; 
v_res_2341_ = lean_bignum_uint8_of_big_nat(v_a_2340_);
v_r_2342_ = lean_box(v_res_2341_);
return v_r_2342_;
}
}
LEAN_EXPORT uint16_t lean_bignum_uint16_of_big_nat(lean_object* v_a_2343_){
_start:
{
lean_object* v___y_2345_; uint8_t v___x_2348_; 
v___x_2348_ = lean_is_scalar(v_a_2343_);
if (v___x_2348_ == 0)
{
v___y_2345_ = v_a_2343_;
goto v___jp_2344_;
}
else
{
size_t v___x_2349_; uint64_t v___x_2350_; lean_object* v___x_2351_; 
v___x_2349_ = lean_unbox(v_a_2343_);
lean_dec(v_a_2343_);
v___x_2350_ = lean_usize_to_uint64(v___x_2349_);
v___x_2351_ = l_Nat_Big_ofUInt64(v___x_2350_);
v___y_2345_ = v___x_2351_;
goto v___jp_2344_;
}
v___jp_2344_:
{
uint64_t v___x_2346_; uint16_t v___x_2347_; 
v___x_2346_ = l_Nat_Big_low64(v___y_2345_);
lean_dec_ref(v___y_2345_);
v___x_2347_ = lean_uint64_to_uint16(v___x_2346_);
return v___x_2347_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint16OfBigNat___boxed(lean_object* v_a_2352_){
_start:
{
uint16_t v_res_2353_; lean_object* v_r_2354_; 
v_res_2353_ = lean_bignum_uint16_of_big_nat(v_a_2352_);
v_r_2354_ = lean_box(v_res_2353_);
return v_r_2354_;
}
}
LEAN_EXPORT uint32_t lean_bignum_uint32_of_big_nat(lean_object* v_a_2355_){
_start:
{
lean_object* v___y_2357_; uint8_t v___x_2360_; 
v___x_2360_ = lean_is_scalar(v_a_2355_);
if (v___x_2360_ == 0)
{
v___y_2357_ = v_a_2355_;
goto v___jp_2356_;
}
else
{
size_t v___x_2361_; uint64_t v___x_2362_; lean_object* v___x_2363_; 
v___x_2361_ = lean_unbox(v_a_2355_);
lean_dec(v_a_2355_);
v___x_2362_ = lean_usize_to_uint64(v___x_2361_);
v___x_2363_ = l_Nat_Big_ofUInt64(v___x_2362_);
v___y_2357_ = v___x_2363_;
goto v___jp_2356_;
}
v___jp_2356_:
{
uint64_t v___x_2358_; uint32_t v___x_2359_; 
v___x_2358_ = l_Nat_Big_low64(v___y_2357_);
lean_dec_ref(v___y_2357_);
v___x_2359_ = lean_uint64_to_uint32(v___x_2358_);
return v___x_2359_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint32OfBigNat___boxed(lean_object* v_a_2364_){
_start:
{
uint32_t v_res_2365_; lean_object* v_r_2366_; 
v_res_2365_ = lean_bignum_uint32_of_big_nat(v_a_2364_);
v_r_2366_ = lean_box_uint32(v_res_2365_);
return v_r_2366_;
}
}
LEAN_EXPORT uint64_t lean_bignum_uint64_of_big_nat(lean_object* v_a_2367_){
_start:
{
uint8_t v___x_2368_; 
v___x_2368_ = lean_is_scalar(v_a_2367_);
if (v___x_2368_ == 0)
{
uint64_t v___x_2369_; 
v___x_2369_ = l_Nat_Big_low64(v_a_2367_);
lean_dec(v_a_2367_);
return v___x_2369_;
}
else
{
size_t v___x_2370_; uint64_t v___x_2371_; lean_object* v___x_2372_; uint64_t v___x_2373_; 
v___x_2370_ = lean_unbox(v_a_2367_);
lean_dec(v_a_2367_);
v___x_2371_ = lean_usize_to_uint64(v___x_2370_);
v___x_2372_ = l_Nat_Big_ofUInt64(v___x_2371_);
v___x_2373_ = l_Nat_Big_low64(v___x_2372_);
lean_dec_ref(v___x_2372_);
return v___x_2373_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint64OfBigNat___boxed(lean_object* v_a_2374_){
_start:
{
uint64_t v_res_2375_; lean_object* v_r_2376_; 
v_res_2375_ = lean_bignum_uint64_of_big_nat(v_a_2374_);
v_r_2376_ = lean_box_uint64(v_res_2375_);
return v_r_2376_;
}
}
LEAN_EXPORT size_t lean_bignum_usize_of_big_nat(lean_object* v_a_2377_){
_start:
{
lean_object* v___y_2379_; uint8_t v___x_2382_; 
v___x_2382_ = lean_is_scalar(v_a_2377_);
if (v___x_2382_ == 0)
{
v___y_2379_ = v_a_2377_;
goto v___jp_2378_;
}
else
{
size_t v___x_2383_; uint64_t v___x_2384_; lean_object* v___x_2385_; 
v___x_2383_ = lean_unbox(v_a_2377_);
lean_dec(v_a_2377_);
v___x_2384_ = lean_usize_to_uint64(v___x_2383_);
v___x_2385_ = l_Nat_Big_ofUInt64(v___x_2384_);
v___y_2379_ = v___x_2385_;
goto v___jp_2378_;
}
v___jp_2378_:
{
uint64_t v___x_2380_; size_t v___x_2381_; 
v___x_2380_ = l_Nat_Big_low64(v___y_2379_);
lean_dec_ref(v___y_2379_);
v___x_2381_ = lean_uint64_to_usize(v___x_2380_);
return v___x_2381_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_usizeOfBigNat___boxed(lean_object* v_a_2386_){
_start:
{
size_t v_res_2387_; lean_object* v_r_2388_; 
v_res_2387_ = lean_bignum_usize_of_big_nat(v_a_2386_);
v_r_2388_ = lean_box_usize(v_res_2387_);
return v_r_2388_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_Runtime_low64Int(lean_object* v_a_2389_){
_start:
{
lean_object* v_mag_2391_; uint32_t v___y_2396_; uint8_t v___x_2406_; 
v___x_2406_ = lean_is_scalar(v_a_2389_);
if (v___x_2406_ == 0)
{
size_t v___x_2407_; size_t v___x_2408_; size_t v___x_2409_; size_t v___x_2410_; uint8_t v___x_2411_; 
v___x_2407_ = lean_sarray_size(v_a_2389_);
v___x_2408_ = ((size_t)7ULL);
v___x_2409_ = lean_usize_land(v___x_2407_, v___x_2408_);
v___x_2410_ = ((size_t)1ULL);
v___x_2411_ = lean_usize_dec_eq(v___x_2409_, v___x_2410_);
if (v___x_2411_ == 0)
{
uint64_t v___x_2412_; 
v___x_2412_ = l_Nat_Big_low64(v_a_2389_);
return v___x_2412_;
}
else
{
lean_inc(v_a_2389_);
v_mag_2391_ = v_a_2389_;
goto v___jp_2390_;
}
}
else
{
size_t v___x_2413_; uint32_t v_v_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; uint8_t v___x_2417_; 
v___x_2413_ = lean_unbox(v_a_2389_);
v_v_2414_ = lean_usize_to_uint32(v___x_2413_);
v___x_2415_ = l_System_Platform_numBits;
v___x_2416_ = lean_unsigned_to_nat(64u);
v___x_2417_ = lean_nat_dec_eq(v___x_2415_, v___x_2416_);
if (v___x_2417_ == 0)
{
uint32_t v___x_2418_; uint32_t v___x_2419_; uint32_t v___x_2420_; uint8_t v___x_2421_; 
v___x_2418_ = 1073741824;
v___x_2419_ = lean_uint32_land(v_v_2414_, v___x_2418_);
v___x_2420_ = 0;
v___x_2421_ = lean_uint32_dec_eq(v___x_2419_, v___x_2420_);
if (v___x_2421_ == 0)
{
uint32_t v___x_2422_; uint32_t v___x_2423_; 
v___x_2422_ = 2147483648;
v___x_2423_ = lean_uint32_lor(v_v_2414_, v___x_2422_);
v___y_2396_ = v___x_2423_;
goto v___jp_2395_;
}
else
{
v___y_2396_ = v_v_2414_;
goto v___jp_2395_;
}
}
else
{
v___y_2396_ = v_v_2414_;
goto v___jp_2395_;
}
}
v___jp_2390_:
{
uint64_t v___x_2392_; uint64_t v___x_2393_; uint64_t v___x_2394_; 
v___x_2392_ = 0ULL;
v___x_2393_ = l_Nat_Big_low64(v_mag_2391_);
lean_dec_ref(v_mag_2391_);
v___x_2394_ = lean_uint64_sub(v___x_2392_, v___x_2393_);
return v___x_2394_;
}
v___jp_2395_:
{
uint64_t v___x_2397_; lean_object* v___x_2398_; uint64_t v___x_2399_; uint8_t v___x_2400_; 
v___x_2397_ = lean_int32_to_int64(v___y_2396_);
v___x_2398_ = lean_unsigned_to_nat(0u);
v___x_2399_ = lean_int64_of_nat(v___x_2398_);
v___x_2400_ = lean_int64_dec_lt(v___x_2397_, v___x_2399_);
if (v___x_2400_ == 0)
{
lean_object* v___x_2401_; uint64_t v___x_2402_; 
v___x_2401_ = l_Nat_Big_ofUInt64(v___x_2397_);
v___x_2402_ = l_Nat_Big_low64(v___x_2401_);
lean_dec_ref(v___x_2401_);
return v___x_2402_;
}
else
{
uint64_t v___x_2403_; uint64_t v___x_2404_; lean_object* v___x_2405_; 
v___x_2403_ = 0ULL;
v___x_2404_ = lean_uint64_sub(v___x_2403_, v___x_2397_);
v___x_2405_ = l_Nat_Big_ofUInt64(v___x_2404_);
v_mag_2391_ = v___x_2405_;
goto v___jp_2390_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_low64Int___boxed(lean_object* v_a_2424_){
_start:
{
uint64_t v_res_2425_; lean_object* v_r_2426_; 
v_res_2425_ = l_Nat_Big_Runtime_low64Int(v_a_2424_);
lean_dec(v_a_2424_);
v_r_2426_ = lean_box_uint64(v_res_2425_);
return v_r_2426_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int8_of_big_int(lean_object* v_a_2427_){
_start:
{
lean_object* v_mag_2429_; uint32_t v___y_2435_; uint8_t v___x_2446_; 
v___x_2446_ = lean_is_scalar(v_a_2427_);
if (v___x_2446_ == 0)
{
size_t v___x_2447_; size_t v___x_2448_; size_t v___x_2449_; size_t v___x_2450_; uint8_t v___x_2451_; 
v___x_2447_ = lean_sarray_size(v_a_2427_);
v___x_2448_ = ((size_t)7ULL);
v___x_2449_ = lean_usize_land(v___x_2447_, v___x_2448_);
v___x_2450_ = ((size_t)1ULL);
v___x_2451_ = lean_usize_dec_eq(v___x_2449_, v___x_2450_);
if (v___x_2451_ == 0)
{
uint64_t v___x_2452_; uint8_t v___x_2453_; 
v___x_2452_ = l_Nat_Big_low64(v_a_2427_);
lean_dec(v_a_2427_);
v___x_2453_ = lean_uint64_to_uint8(v___x_2452_);
return v___x_2453_;
}
else
{
v_mag_2429_ = v_a_2427_;
goto v___jp_2428_;
}
}
else
{
size_t v___x_2454_; uint32_t v_v_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; uint8_t v___x_2458_; 
v___x_2454_ = lean_unbox(v_a_2427_);
lean_dec(v_a_2427_);
v_v_2455_ = lean_usize_to_uint32(v___x_2454_);
v___x_2456_ = l_System_Platform_numBits;
v___x_2457_ = lean_unsigned_to_nat(64u);
v___x_2458_ = lean_nat_dec_eq(v___x_2456_, v___x_2457_);
if (v___x_2458_ == 0)
{
uint32_t v___x_2459_; uint32_t v___x_2460_; uint32_t v___x_2461_; uint8_t v___x_2462_; 
v___x_2459_ = 1073741824;
v___x_2460_ = lean_uint32_land(v_v_2455_, v___x_2459_);
v___x_2461_ = 0;
v___x_2462_ = lean_uint32_dec_eq(v___x_2460_, v___x_2461_);
if (v___x_2462_ == 0)
{
uint32_t v___x_2463_; uint32_t v___x_2464_; 
v___x_2463_ = 2147483648;
v___x_2464_ = lean_uint32_lor(v_v_2455_, v___x_2463_);
v___y_2435_ = v___x_2464_;
goto v___jp_2434_;
}
else
{
v___y_2435_ = v_v_2455_;
goto v___jp_2434_;
}
}
else
{
v___y_2435_ = v_v_2455_;
goto v___jp_2434_;
}
}
v___jp_2428_:
{
uint64_t v___x_2430_; uint64_t v___x_2431_; uint64_t v___x_2432_; uint8_t v___x_2433_; 
v___x_2430_ = 0ULL;
v___x_2431_ = l_Nat_Big_low64(v_mag_2429_);
lean_dec_ref(v_mag_2429_);
v___x_2432_ = lean_uint64_sub(v___x_2430_, v___x_2431_);
v___x_2433_ = lean_uint64_to_uint8(v___x_2432_);
return v___x_2433_;
}
v___jp_2434_:
{
uint64_t v___x_2436_; lean_object* v___x_2437_; uint64_t v___x_2438_; uint8_t v___x_2439_; 
v___x_2436_ = lean_int32_to_int64(v___y_2435_);
v___x_2437_ = lean_unsigned_to_nat(0u);
v___x_2438_ = lean_int64_of_nat(v___x_2437_);
v___x_2439_ = lean_int64_dec_lt(v___x_2436_, v___x_2438_);
if (v___x_2439_ == 0)
{
lean_object* v___x_2440_; uint64_t v___x_2441_; uint8_t v___x_2442_; 
v___x_2440_ = l_Nat_Big_ofUInt64(v___x_2436_);
v___x_2441_ = l_Nat_Big_low64(v___x_2440_);
lean_dec_ref(v___x_2440_);
v___x_2442_ = lean_uint64_to_uint8(v___x_2441_);
return v___x_2442_;
}
else
{
uint64_t v___x_2443_; uint64_t v___x_2444_; lean_object* v___x_2445_; 
v___x_2443_ = 0ULL;
v___x_2444_ = lean_uint64_sub(v___x_2443_, v___x_2436_);
v___x_2445_ = l_Nat_Big_ofUInt64(v___x_2444_);
v_mag_2429_ = v___x_2445_;
goto v___jp_2428_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int8OfBigInt___boxed(lean_object* v_a_2465_){
_start:
{
uint8_t v_res_2466_; lean_object* v_r_2467_; 
v_res_2466_ = lean_bignum_int8_of_big_int(v_a_2465_);
v_r_2467_ = lean_box(v_res_2466_);
return v_r_2467_;
}
}
LEAN_EXPORT uint16_t lean_bignum_int16_of_big_int(lean_object* v_a_2468_){
_start:
{
lean_object* v_mag_2470_; uint32_t v___y_2476_; uint8_t v___x_2487_; 
v___x_2487_ = lean_is_scalar(v_a_2468_);
if (v___x_2487_ == 0)
{
size_t v___x_2488_; size_t v___x_2489_; size_t v___x_2490_; size_t v___x_2491_; uint8_t v___x_2492_; 
v___x_2488_ = lean_sarray_size(v_a_2468_);
v___x_2489_ = ((size_t)7ULL);
v___x_2490_ = lean_usize_land(v___x_2488_, v___x_2489_);
v___x_2491_ = ((size_t)1ULL);
v___x_2492_ = lean_usize_dec_eq(v___x_2490_, v___x_2491_);
if (v___x_2492_ == 0)
{
uint64_t v___x_2493_; uint16_t v___x_2494_; 
v___x_2493_ = l_Nat_Big_low64(v_a_2468_);
lean_dec(v_a_2468_);
v___x_2494_ = lean_uint64_to_uint16(v___x_2493_);
return v___x_2494_;
}
else
{
v_mag_2470_ = v_a_2468_;
goto v___jp_2469_;
}
}
else
{
size_t v___x_2495_; uint32_t v_v_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; uint8_t v___x_2499_; 
v___x_2495_ = lean_unbox(v_a_2468_);
lean_dec(v_a_2468_);
v_v_2496_ = lean_usize_to_uint32(v___x_2495_);
v___x_2497_ = l_System_Platform_numBits;
v___x_2498_ = lean_unsigned_to_nat(64u);
v___x_2499_ = lean_nat_dec_eq(v___x_2497_, v___x_2498_);
if (v___x_2499_ == 0)
{
uint32_t v___x_2500_; uint32_t v___x_2501_; uint32_t v___x_2502_; uint8_t v___x_2503_; 
v___x_2500_ = 1073741824;
v___x_2501_ = lean_uint32_land(v_v_2496_, v___x_2500_);
v___x_2502_ = 0;
v___x_2503_ = lean_uint32_dec_eq(v___x_2501_, v___x_2502_);
if (v___x_2503_ == 0)
{
uint32_t v___x_2504_; uint32_t v___x_2505_; 
v___x_2504_ = 2147483648;
v___x_2505_ = lean_uint32_lor(v_v_2496_, v___x_2504_);
v___y_2476_ = v___x_2505_;
goto v___jp_2475_;
}
else
{
v___y_2476_ = v_v_2496_;
goto v___jp_2475_;
}
}
else
{
v___y_2476_ = v_v_2496_;
goto v___jp_2475_;
}
}
v___jp_2469_:
{
uint64_t v___x_2471_; uint64_t v___x_2472_; uint64_t v___x_2473_; uint16_t v___x_2474_; 
v___x_2471_ = 0ULL;
v___x_2472_ = l_Nat_Big_low64(v_mag_2470_);
lean_dec_ref(v_mag_2470_);
v___x_2473_ = lean_uint64_sub(v___x_2471_, v___x_2472_);
v___x_2474_ = lean_uint64_to_uint16(v___x_2473_);
return v___x_2474_;
}
v___jp_2475_:
{
uint64_t v___x_2477_; lean_object* v___x_2478_; uint64_t v___x_2479_; uint8_t v___x_2480_; 
v___x_2477_ = lean_int32_to_int64(v___y_2476_);
v___x_2478_ = lean_unsigned_to_nat(0u);
v___x_2479_ = lean_int64_of_nat(v___x_2478_);
v___x_2480_ = lean_int64_dec_lt(v___x_2477_, v___x_2479_);
if (v___x_2480_ == 0)
{
lean_object* v___x_2481_; uint64_t v___x_2482_; uint16_t v___x_2483_; 
v___x_2481_ = l_Nat_Big_ofUInt64(v___x_2477_);
v___x_2482_ = l_Nat_Big_low64(v___x_2481_);
lean_dec_ref(v___x_2481_);
v___x_2483_ = lean_uint64_to_uint16(v___x_2482_);
return v___x_2483_;
}
else
{
uint64_t v___x_2484_; uint64_t v___x_2485_; lean_object* v___x_2486_; 
v___x_2484_ = 0ULL;
v___x_2485_ = lean_uint64_sub(v___x_2484_, v___x_2477_);
v___x_2486_ = l_Nat_Big_ofUInt64(v___x_2485_);
v_mag_2470_ = v___x_2486_;
goto v___jp_2469_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int16OfBigInt___boxed(lean_object* v_a_2506_){
_start:
{
uint16_t v_res_2507_; lean_object* v_r_2508_; 
v_res_2507_ = lean_bignum_int16_of_big_int(v_a_2506_);
v_r_2508_ = lean_box(v_res_2507_);
return v_r_2508_;
}
}
LEAN_EXPORT uint32_t lean_bignum_int32_of_big_int(lean_object* v_a_2509_){
_start:
{
lean_object* v_mag_2511_; uint32_t v___y_2517_; uint8_t v___x_2528_; 
v___x_2528_ = lean_is_scalar(v_a_2509_);
if (v___x_2528_ == 0)
{
size_t v___x_2529_; size_t v___x_2530_; size_t v___x_2531_; size_t v___x_2532_; uint8_t v___x_2533_; 
v___x_2529_ = lean_sarray_size(v_a_2509_);
v___x_2530_ = ((size_t)7ULL);
v___x_2531_ = lean_usize_land(v___x_2529_, v___x_2530_);
v___x_2532_ = ((size_t)1ULL);
v___x_2533_ = lean_usize_dec_eq(v___x_2531_, v___x_2532_);
if (v___x_2533_ == 0)
{
uint64_t v___x_2534_; uint32_t v___x_2535_; 
v___x_2534_ = l_Nat_Big_low64(v_a_2509_);
lean_dec(v_a_2509_);
v___x_2535_ = lean_uint64_to_uint32(v___x_2534_);
return v___x_2535_;
}
else
{
v_mag_2511_ = v_a_2509_;
goto v___jp_2510_;
}
}
else
{
size_t v___x_2536_; uint32_t v_v_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; uint8_t v___x_2540_; 
v___x_2536_ = lean_unbox(v_a_2509_);
lean_dec(v_a_2509_);
v_v_2537_ = lean_usize_to_uint32(v___x_2536_);
v___x_2538_ = l_System_Platform_numBits;
v___x_2539_ = lean_unsigned_to_nat(64u);
v___x_2540_ = lean_nat_dec_eq(v___x_2538_, v___x_2539_);
if (v___x_2540_ == 0)
{
uint32_t v___x_2541_; uint32_t v___x_2542_; uint32_t v___x_2543_; uint8_t v___x_2544_; 
v___x_2541_ = 1073741824;
v___x_2542_ = lean_uint32_land(v_v_2537_, v___x_2541_);
v___x_2543_ = 0;
v___x_2544_ = lean_uint32_dec_eq(v___x_2542_, v___x_2543_);
if (v___x_2544_ == 0)
{
uint32_t v___x_2545_; uint32_t v___x_2546_; 
v___x_2545_ = 2147483648;
v___x_2546_ = lean_uint32_lor(v_v_2537_, v___x_2545_);
v___y_2517_ = v___x_2546_;
goto v___jp_2516_;
}
else
{
v___y_2517_ = v_v_2537_;
goto v___jp_2516_;
}
}
else
{
v___y_2517_ = v_v_2537_;
goto v___jp_2516_;
}
}
v___jp_2510_:
{
uint64_t v___x_2512_; uint64_t v___x_2513_; uint64_t v___x_2514_; uint32_t v___x_2515_; 
v___x_2512_ = 0ULL;
v___x_2513_ = l_Nat_Big_low64(v_mag_2511_);
lean_dec_ref(v_mag_2511_);
v___x_2514_ = lean_uint64_sub(v___x_2512_, v___x_2513_);
v___x_2515_ = lean_uint64_to_uint32(v___x_2514_);
return v___x_2515_;
}
v___jp_2516_:
{
uint64_t v___x_2518_; lean_object* v___x_2519_; uint64_t v___x_2520_; uint8_t v___x_2521_; 
v___x_2518_ = lean_int32_to_int64(v___y_2517_);
v___x_2519_ = lean_unsigned_to_nat(0u);
v___x_2520_ = lean_int64_of_nat(v___x_2519_);
v___x_2521_ = lean_int64_dec_lt(v___x_2518_, v___x_2520_);
if (v___x_2521_ == 0)
{
lean_object* v___x_2522_; uint64_t v___x_2523_; uint32_t v___x_2524_; 
v___x_2522_ = l_Nat_Big_ofUInt64(v___x_2518_);
v___x_2523_ = l_Nat_Big_low64(v___x_2522_);
lean_dec_ref(v___x_2522_);
v___x_2524_ = lean_uint64_to_uint32(v___x_2523_);
return v___x_2524_;
}
else
{
uint64_t v___x_2525_; uint64_t v___x_2526_; lean_object* v___x_2527_; 
v___x_2525_ = 0ULL;
v___x_2526_ = lean_uint64_sub(v___x_2525_, v___x_2518_);
v___x_2527_ = l_Nat_Big_ofUInt64(v___x_2526_);
v_mag_2511_ = v___x_2527_;
goto v___jp_2510_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int32OfBigInt___boxed(lean_object* v_a_2547_){
_start:
{
uint32_t v_res_2548_; lean_object* v_r_2549_; 
v_res_2548_ = lean_bignum_int32_of_big_int(v_a_2547_);
v_r_2549_ = lean_box_uint32(v_res_2548_);
return v_r_2549_;
}
}
LEAN_EXPORT uint64_t lean_bignum_int64_of_big_int(lean_object* v_a_2550_){
_start:
{
lean_object* v_mag_2552_; uint32_t v___y_2557_; uint8_t v___x_2567_; 
v___x_2567_ = lean_is_scalar(v_a_2550_);
if (v___x_2567_ == 0)
{
size_t v___x_2568_; size_t v___x_2569_; size_t v___x_2570_; size_t v___x_2571_; uint8_t v___x_2572_; 
v___x_2568_ = lean_sarray_size(v_a_2550_);
v___x_2569_ = ((size_t)7ULL);
v___x_2570_ = lean_usize_land(v___x_2568_, v___x_2569_);
v___x_2571_ = ((size_t)1ULL);
v___x_2572_ = lean_usize_dec_eq(v___x_2570_, v___x_2571_);
if (v___x_2572_ == 0)
{
uint64_t v___x_2573_; 
v___x_2573_ = l_Nat_Big_low64(v_a_2550_);
lean_dec(v_a_2550_);
return v___x_2573_;
}
else
{
v_mag_2552_ = v_a_2550_;
goto v___jp_2551_;
}
}
else
{
size_t v___x_2574_; uint32_t v_v_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; uint8_t v___x_2578_; 
v___x_2574_ = lean_unbox(v_a_2550_);
lean_dec(v_a_2550_);
v_v_2575_ = lean_usize_to_uint32(v___x_2574_);
v___x_2576_ = l_System_Platform_numBits;
v___x_2577_ = lean_unsigned_to_nat(64u);
v___x_2578_ = lean_nat_dec_eq(v___x_2576_, v___x_2577_);
if (v___x_2578_ == 0)
{
uint32_t v___x_2579_; uint32_t v___x_2580_; uint32_t v___x_2581_; uint8_t v___x_2582_; 
v___x_2579_ = 1073741824;
v___x_2580_ = lean_uint32_land(v_v_2575_, v___x_2579_);
v___x_2581_ = 0;
v___x_2582_ = lean_uint32_dec_eq(v___x_2580_, v___x_2581_);
if (v___x_2582_ == 0)
{
uint32_t v___x_2583_; uint32_t v___x_2584_; 
v___x_2583_ = 2147483648;
v___x_2584_ = lean_uint32_lor(v_v_2575_, v___x_2583_);
v___y_2557_ = v___x_2584_;
goto v___jp_2556_;
}
else
{
v___y_2557_ = v_v_2575_;
goto v___jp_2556_;
}
}
else
{
v___y_2557_ = v_v_2575_;
goto v___jp_2556_;
}
}
v___jp_2551_:
{
uint64_t v___x_2553_; uint64_t v___x_2554_; uint64_t v___x_2555_; 
v___x_2553_ = 0ULL;
v___x_2554_ = l_Nat_Big_low64(v_mag_2552_);
lean_dec_ref(v_mag_2552_);
v___x_2555_ = lean_uint64_sub(v___x_2553_, v___x_2554_);
return v___x_2555_;
}
v___jp_2556_:
{
uint64_t v___x_2558_; lean_object* v___x_2559_; uint64_t v___x_2560_; uint8_t v___x_2561_; 
v___x_2558_ = lean_int32_to_int64(v___y_2557_);
v___x_2559_ = lean_unsigned_to_nat(0u);
v___x_2560_ = lean_int64_of_nat(v___x_2559_);
v___x_2561_ = lean_int64_dec_lt(v___x_2558_, v___x_2560_);
if (v___x_2561_ == 0)
{
lean_object* v___x_2562_; uint64_t v___x_2563_; 
v___x_2562_ = l_Nat_Big_ofUInt64(v___x_2558_);
v___x_2563_ = l_Nat_Big_low64(v___x_2562_);
lean_dec_ref(v___x_2562_);
return v___x_2563_;
}
else
{
uint64_t v___x_2564_; uint64_t v___x_2565_; lean_object* v___x_2566_; 
v___x_2564_ = 0ULL;
v___x_2565_ = lean_uint64_sub(v___x_2564_, v___x_2558_);
v___x_2566_ = l_Nat_Big_ofUInt64(v___x_2565_);
v_mag_2552_ = v___x_2566_;
goto v___jp_2551_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int64OfBigInt___boxed(lean_object* v_a_2585_){
_start:
{
uint64_t v_res_2586_; lean_object* v_r_2587_; 
v_res_2586_ = lean_bignum_int64_of_big_int(v_a_2585_);
v_r_2587_ = lean_box_uint64(v_res_2586_);
return v_r_2587_;
}
}
LEAN_EXPORT size_t lean_bignum_isize_of_big_int(lean_object* v_a_2588_){
_start:
{
lean_object* v_mag_2590_; uint32_t v___y_2596_; uint8_t v___x_2607_; 
v___x_2607_ = lean_is_scalar(v_a_2588_);
if (v___x_2607_ == 0)
{
size_t v___x_2608_; size_t v___x_2609_; size_t v___x_2610_; size_t v___x_2611_; uint8_t v___x_2612_; 
v___x_2608_ = lean_sarray_size(v_a_2588_);
v___x_2609_ = ((size_t)7ULL);
v___x_2610_ = lean_usize_land(v___x_2608_, v___x_2609_);
v___x_2611_ = ((size_t)1ULL);
v___x_2612_ = lean_usize_dec_eq(v___x_2610_, v___x_2611_);
if (v___x_2612_ == 0)
{
uint64_t v___x_2613_; size_t v___x_2614_; 
v___x_2613_ = l_Nat_Big_low64(v_a_2588_);
lean_dec(v_a_2588_);
v___x_2614_ = lean_uint64_to_usize(v___x_2613_);
return v___x_2614_;
}
else
{
v_mag_2590_ = v_a_2588_;
goto v___jp_2589_;
}
}
else
{
size_t v___x_2615_; uint32_t v_v_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; uint8_t v___x_2619_; 
v___x_2615_ = lean_unbox(v_a_2588_);
lean_dec(v_a_2588_);
v_v_2616_ = lean_usize_to_uint32(v___x_2615_);
v___x_2617_ = l_System_Platform_numBits;
v___x_2618_ = lean_unsigned_to_nat(64u);
v___x_2619_ = lean_nat_dec_eq(v___x_2617_, v___x_2618_);
if (v___x_2619_ == 0)
{
uint32_t v___x_2620_; uint32_t v___x_2621_; uint32_t v___x_2622_; uint8_t v___x_2623_; 
v___x_2620_ = 1073741824;
v___x_2621_ = lean_uint32_land(v_v_2616_, v___x_2620_);
v___x_2622_ = 0;
v___x_2623_ = lean_uint32_dec_eq(v___x_2621_, v___x_2622_);
if (v___x_2623_ == 0)
{
uint32_t v___x_2624_; uint32_t v___x_2625_; 
v___x_2624_ = 2147483648;
v___x_2625_ = lean_uint32_lor(v_v_2616_, v___x_2624_);
v___y_2596_ = v___x_2625_;
goto v___jp_2595_;
}
else
{
v___y_2596_ = v_v_2616_;
goto v___jp_2595_;
}
}
else
{
v___y_2596_ = v_v_2616_;
goto v___jp_2595_;
}
}
v___jp_2589_:
{
uint64_t v___x_2591_; uint64_t v___x_2592_; uint64_t v___x_2593_; size_t v___x_2594_; 
v___x_2591_ = 0ULL;
v___x_2592_ = l_Nat_Big_low64(v_mag_2590_);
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
v___x_2601_ = l_Nat_Big_ofUInt64(v___x_2597_);
v___x_2602_ = l_Nat_Big_low64(v___x_2601_);
lean_dec_ref(v___x_2601_);
v___x_2603_ = lean_uint64_to_usize(v___x_2602_);
return v___x_2603_;
}
else
{
uint64_t v___x_2604_; uint64_t v___x_2605_; lean_object* v___x_2606_; 
v___x_2604_ = 0ULL;
v___x_2605_ = lean_uint64_sub(v___x_2604_, v___x_2597_);
v___x_2606_ = l_Nat_Big_ofUInt64(v___x_2605_);
v_mag_2590_ = v___x_2606_;
goto v___jp_2589_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isizeOfBigInt___boxed(lean_object* v_a_2626_){
_start:
{
size_t v_res_2627_; lean_object* v_r_2628_; 
v_res_2627_ = lean_bignum_isize_of_big_int(v_a_2626_);
v_r_2628_ = lean_box_usize(v_res_2627_);
return v_r_2628_;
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
l_Nat_Big_Runtime_maxSmallNat = _init_l_Nat_Big_Runtime_maxSmallNat();
l_Nat_Big_Runtime_smallIntBound = _init_l_Nat_Big_Runtime_smallIntBound();
l_Nat_Big_Runtime_uintMax = _init_l_Nat_Big_Runtime_uintMax();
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
