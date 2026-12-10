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
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* l_Nat_Big_ofDecimal(lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* l_Nat_Big_sub(lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint64_t lean_uint64_log2(uint64_t);
lean_object* l_Nat_Big_shiftLeft(lean_object*, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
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
size_t v___x_75_; size_t v___x_76_; size_t v___x_77_; uint8_t v___x_78_; 
v___x_75_ = lean_sarray_size(v_m_74_);
v___x_76_ = ((size_t)2ULL);
v___x_77_ = lean_usize_shift_right(v___x_75_, v___x_76_);
v___x_78_ = lean_usize_dec_le(v___x_77_, v___x_76_);
if (v___x_78_ == 0)
{
lean_inc_ref(v_m_74_);
return v_m_74_;
}
else
{
uint64_t v_v_79_; size_t v___x_80_; size_t v___x_81_; size_t v___x_82_; uint64_t v___x_83_; uint8_t v___x_84_; 
v_v_79_ = l_Nat_Big_low64(v_m_74_);
v___x_80_ = ((size_t)1ULL);
v___x_81_ = ((size_t)18446744073709551615ULL);
v___x_82_ = lean_usize_shift_right(v___x_81_, v___x_80_);
v___x_83_ = lean_usize_to_uint64(v___x_82_);
v___x_84_ = lean_uint64_dec_le(v_v_79_, v___x_83_);
if (v___x_84_ == 0)
{
lean_inc_ref(v_m_74_);
return v_m_74_;
}
else
{
size_t v___x_85_; lean_object* v___x_86_; 
v___x_85_ = lean_uint64_to_usize(v_v_79_);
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
v___x_91_ = ((size_t)3ULL);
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
v___x_113_ = ((size_t)3ULL);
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
lean_object* v___y_134_; size_t v___x_137_; size_t v___x_138_; size_t v_n_139_; uint8_t v___x_148_; 
v___x_137_ = lean_sarray_size(v_m_132_);
v___x_138_ = ((size_t)2ULL);
v_n_139_ = lean_usize_shift_right(v___x_137_, v___x_138_);
v___x_148_ = lean_usize_dec_le(v_n_139_, v___x_138_);
if (v___x_148_ == 0)
{
goto v___jp_140_;
}
else
{
uint64_t v_v_149_; uint8_t v___y_151_; uint64_t v___y_157_; uint64_t v___y_160_; 
v_v_149_ = l_Nat_Big_low64(v_m_132_);
if (v_neg_131_ == 0)
{
lean_object* v___x_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_162_ = l_System_Platform_numBits;
v___x_163_ = lean_unsigned_to_nat(64u);
v___x_164_ = lean_nat_dec_eq(v___x_162_, v___x_163_);
if (v___x_164_ == 0)
{
uint64_t v___x_165_; 
v___x_165_ = 1073741824ULL;
v___y_160_ = v___x_165_;
goto v___jp_159_;
}
else
{
uint64_t v___x_166_; 
v___x_166_ = 2147483648ULL;
v___y_160_ = v___x_166_;
goto v___jp_159_;
}
}
else
{
lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_167_ = l_System_Platform_numBits;
v___x_168_ = lean_unsigned_to_nat(64u);
v___x_169_ = lean_nat_dec_eq(v___x_167_, v___x_168_);
if (v___x_169_ == 0)
{
uint64_t v___x_170_; 
v___x_170_ = 1073741824ULL;
v___y_157_ = v___x_170_;
goto v___jp_156_;
}
else
{
uint64_t v___x_171_; 
v___x_171_ = 2147483648ULL;
v___y_157_ = v___x_171_;
goto v___jp_156_;
}
}
v___jp_150_:
{
if (v___y_151_ == 0)
{
goto v___jp_140_;
}
else
{
lean_dec_ref(v_m_132_);
if (v_neg_131_ == 0)
{
lean_object* v___x_152_; 
v___x_152_ = lean_int64_to_int_sint(v_v_149_);
return v___x_152_;
}
else
{
uint64_t v___x_153_; uint64_t v___x_154_; lean_object* v___x_155_; 
v___x_153_ = 0ULL;
v___x_154_ = lean_uint64_sub(v___x_153_, v_v_149_);
v___x_155_ = lean_int64_to_int_sint(v___x_154_);
return v___x_155_;
}
}
}
v___jp_156_:
{
uint8_t v___x_158_; 
v___x_158_ = lean_uint64_dec_le(v_v_149_, v___y_157_);
v___y_151_ = v___x_158_;
goto v___jp_150_;
}
v___jp_159_:
{
uint8_t v___x_161_; 
v___x_161_ = lean_uint64_dec_lt(v_v_149_, v___y_160_);
v___y_151_ = v___x_161_;
goto v___jp_150_;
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
v___x_141_ = ((size_t)3ULL);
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
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofIntMag___boxed(lean_object* v_neg_172_, lean_object* v_m_173_){
_start:
{
uint8_t v_neg_boxed_174_; lean_object* v_res_175_; 
v_neg_boxed_174_ = lean_unbox(v_neg_172_);
v_res_175_ = l_Nat_Big_Runtime_ofIntMag(v_neg_boxed_174_, v_m_173_);
return v_res_175_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_ofBigInt(lean_object* v_x_176_){
_start:
{
uint8_t v_isNeg_177_; lean_object* v_mag_178_; lean_object* v___x_179_; 
v_isNeg_177_ = lean_ctor_get_uint8(v_x_176_, sizeof(void*)*1);
v_mag_178_ = lean_ctor_get(v_x_176_, 0);
lean_inc_ref(v_mag_178_);
lean_dec_ref(v_x_176_);
v___x_179_ = l_Nat_Big_Runtime_ofIntMag(v_isNeg_177_, v_mag_178_);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* lean_big_usize_to_nat(size_t v_n_180_){
_start:
{
size_t v___x_181_; size_t v___x_182_; size_t v___x_183_; uint8_t v___x_184_; 
v___x_181_ = ((size_t)1ULL);
v___x_182_ = ((size_t)18446744073709551615ULL);
v___x_183_ = lean_usize_shift_right(v___x_182_, v___x_181_);
v___x_184_ = lean_usize_dec_le(v_n_180_, v___x_183_);
if (v___x_184_ == 0)
{
uint64_t v___x_185_; lean_object* v___x_186_; 
v___x_185_ = lean_usize_to_uint64(v_n_180_);
v___x_186_ = l_Nat_Big_ofUInt64(v___x_185_);
return v___x_186_;
}
else
{
lean_object* v___x_187_; 
v___x_187_ = lean_box(v_n_180_);
return v___x_187_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigUSizeToNat___boxed(lean_object* v_n_188_){
_start:
{
size_t v_n_boxed_189_; lean_object* v_res_190_; 
v_n_boxed_189_ = lean_unbox_usize(v_n_188_);
lean_dec(v_n_188_);
v_res_190_ = lean_big_usize_to_nat(v_n_boxed_189_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* lean_big_uint64_to_nat(uint64_t v_n_191_){
_start:
{
size_t v___x_192_; size_t v___x_193_; size_t v___x_194_; uint64_t v___x_195_; uint8_t v___x_196_; 
v___x_192_ = ((size_t)1ULL);
v___x_193_ = ((size_t)18446744073709551615ULL);
v___x_194_ = lean_usize_shift_right(v___x_193_, v___x_192_);
v___x_195_ = lean_usize_to_uint64(v___x_194_);
v___x_196_ = lean_uint64_dec_le(v_n_191_, v___x_195_);
if (v___x_196_ == 0)
{
lean_object* v___x_197_; 
v___x_197_ = l_Nat_Big_ofUInt64(v_n_191_);
return v___x_197_;
}
else
{
size_t v___x_198_; lean_object* v___x_199_; 
v___x_198_ = lean_uint64_to_usize(v_n_191_);
v___x_199_ = lean_box(v___x_198_);
return v___x_199_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigUInt64ToNat___boxed(lean_object* v_n_200_){
_start:
{
uint64_t v_n_boxed_201_; lean_object* v_res_202_; 
v_n_boxed_201_ = lean_unbox_uint64(v_n_200_);
lean_dec_ref(v_n_200_);
v_res_202_ = lean_big_uint64_to_nat(v_n_boxed_201_);
return v_res_202_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_digitsFrom(lean_object* v_b_203_, lean_object* v_i_204_){
_start:
{
lean_object* v___x_205_; uint8_t v___x_206_; 
v___x_205_ = lean_byte_array_size(v_b_203_);
v___x_206_ = lean_nat_dec_lt(v_i_204_, v___x_205_);
if (v___x_206_ == 0)
{
uint8_t v___x_207_; 
lean_dec(v_i_204_);
v___x_207_ = 1;
return v___x_207_;
}
else
{
uint8_t v___x_208_; uint8_t v___x_209_; uint8_t v___x_210_; 
v___x_208_ = 48;
v___x_209_ = lean_byte_array_fget(v_b_203_, v_i_204_);
v___x_210_ = lean_uint8_dec_le(v___x_208_, v___x_209_);
if (v___x_210_ == 0)
{
lean_dec(v_i_204_);
return v___x_210_;
}
else
{
uint8_t v___x_211_; uint8_t v___x_212_; 
v___x_211_ = 57;
v___x_212_ = lean_uint8_dec_le(v___x_209_, v___x_211_);
if (v___x_212_ == 0)
{
lean_dec(v_i_204_);
return v___x_212_;
}
else
{
lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_213_ = lean_unsigned_to_nat(1u);
v___x_214_ = lean_nat_add(v_i_204_, v___x_213_);
lean_dec(v_i_204_);
v_i_204_ = v___x_214_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_digitsFrom___boxed(lean_object* v_b_216_, lean_object* v_i_217_){
_start:
{
uint8_t v_res_218_; lean_object* v_r_219_; 
v_res_218_ = l_Nat_Big_Runtime_digitsFrom(v_b_216_, v_i_217_);
lean_dec_ref(v_b_216_);
v_r_219_ = lean_box(v_res_218_);
return v_r_219_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_of_decimal(lean_object* v_s_220_){
_start:
{
lean_object* v_b_224_; lean_object* v___x_225_; lean_object* v___x_226_; uint8_t v___x_227_; 
lean_inc_ref(v_s_220_);
v_b_224_ = lean_string_to_utf8(v_s_220_);
v___x_225_ = lean_unsigned_to_nat(0u);
v___x_226_ = lean_byte_array_size(v_b_224_);
v___x_227_ = lean_nat_dec_lt(v___x_225_, v___x_226_);
if (v___x_227_ == 0)
{
lean_dec_ref(v_b_224_);
lean_dec_ref(v_s_220_);
goto v___jp_221_;
}
else
{
uint8_t v___x_228_; 
v___x_228_ = l_Nat_Big_Runtime_digitsFrom(v_b_224_, v___x_225_);
lean_dec_ref(v_b_224_);
if (v___x_228_ == 0)
{
lean_dec_ref(v_s_220_);
goto v___jp_221_;
}
else
{
lean_object* v___x_229_; size_t v___x_230_; size_t v___x_231_; size_t v___x_232_; uint8_t v___x_233_; 
v___x_229_ = l_Nat_Big_ofDecimal(v_s_220_);
v___x_230_ = lean_sarray_size(v___x_229_);
v___x_231_ = ((size_t)2ULL);
v___x_232_ = lean_usize_shift_right(v___x_230_, v___x_231_);
v___x_233_ = lean_usize_dec_le(v___x_232_, v___x_231_);
if (v___x_233_ == 0)
{
return v___x_229_;
}
else
{
uint64_t v_v_234_; size_t v___x_235_; size_t v___x_236_; size_t v___x_237_; uint64_t v___x_238_; uint8_t v___x_239_; 
v_v_234_ = l_Nat_Big_low64(v___x_229_);
v___x_235_ = ((size_t)1ULL);
v___x_236_ = ((size_t)18446744073709551615ULL);
v___x_237_ = lean_usize_shift_right(v___x_236_, v___x_235_);
v___x_238_ = lean_usize_to_uint64(v___x_237_);
v___x_239_ = lean_uint64_dec_le(v_v_234_, v___x_238_);
if (v___x_239_ == 0)
{
return v___x_229_;
}
else
{
size_t v___x_240_; lean_object* v___x_241_; 
lean_dec_ref(v___x_229_);
v___x_240_ = lean_uint64_to_usize(v_v_234_);
v___x_241_ = lean_box(v___x_240_);
return v___x_241_;
}
}
}
}
v___jp_221_:
{
lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_222_ = lean_box(0);
v___x_223_ = lean_bignum_panic_invalid_numeral(v___x_222_);
return v___x_223_;
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_of_decimal(lean_object* v_s_242_){
_start:
{
lean_object* v_b_247_; lean_object* v___x_248_; lean_object* v___x_249_; uint8_t v___y_251_; lean_object* v___y_252_; uint8_t v___x_257_; 
lean_inc_ref(v_s_242_);
v_b_247_ = lean_string_to_utf8(v_s_242_);
v___x_248_ = lean_unsigned_to_nat(0u);
v___x_249_ = lean_byte_array_size(v_b_247_);
v___x_257_ = lean_nat_dec_lt(v___x_248_, v___x_249_);
if (v___x_257_ == 0)
{
v___y_251_ = v___x_257_;
v___y_252_ = v___x_248_;
goto v___jp_250_;
}
else
{
uint8_t v___x_258_; uint8_t v___x_259_; uint8_t v___x_260_; 
v___x_258_ = lean_byte_array_fget(v_b_247_, v___x_248_);
v___x_259_ = 45;
v___x_260_ = lean_uint8_dec_eq(v___x_258_, v___x_259_);
if (v___x_260_ == 0)
{
v___y_251_ = v___x_260_;
v___y_252_ = v___x_248_;
goto v___jp_250_;
}
else
{
lean_object* v___x_261_; 
v___x_261_ = lean_unsigned_to_nat(1u);
v___y_251_ = v___x_260_;
v___y_252_ = v___x_261_;
goto v___jp_250_;
}
}
v___jp_243_:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_244_ = lean_box(0);
v___x_245_ = lean_bignum_panic_invalid_numeral(v___x_244_);
v___x_246_ = lean_nat_to_int(v___x_245_);
return v___x_246_;
}
v___jp_250_:
{
uint8_t v___x_253_; 
v___x_253_ = lean_nat_dec_lt(v___y_252_, v___x_249_);
if (v___x_253_ == 0)
{
lean_dec(v___y_252_);
lean_dec_ref(v_b_247_);
lean_dec_ref(v_s_242_);
goto v___jp_243_;
}
else
{
uint8_t v___x_254_; 
v___x_254_ = l_Nat_Big_Runtime_digitsFrom(v_b_247_, v___y_252_);
lean_dec_ref(v_b_247_);
if (v___x_254_ == 0)
{
lean_dec_ref(v_s_242_);
goto v___jp_243_;
}
else
{
lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_255_ = l_Nat_Big_ofDecimal(v_s_242_);
v___x_256_ = l_Nat_Big_Runtime_ofIntMag(v___y_251_, v___x_255_);
return v___x_256_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_to_decimal(lean_object* v_n_262_){
_start:
{
uint8_t v___x_263_; 
v___x_263_ = lean_is_scalar(v_n_262_);
if (v___x_263_ == 0)
{
lean_object* v___x_264_; 
v___x_264_ = l_Nat_Big_toDecimal(v_n_262_);
return v___x_264_;
}
else
{
size_t v___x_265_; uint64_t v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_265_ = lean_unbox(v_n_262_);
lean_dec(v_n_262_);
v___x_266_ = lean_usize_to_uint64(v___x_265_);
v___x_267_ = l_Nat_Big_ofUInt64(v___x_266_);
v___x_268_ = l_Nat_Big_toDecimal(v___x_267_);
return v___x_268_;
}
}
}
LEAN_EXPORT lean_object* lean_big_size_t_to_int(size_t v_n_269_){
_start:
{
uint8_t v___x_270_; uint64_t v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_270_ = 0;
v___x_271_ = lean_usize_to_uint64(v_n_269_);
v___x_272_ = l_Nat_Big_ofUInt64(v___x_271_);
v___x_273_ = l_Nat_Big_Runtime_ofIntMag(v___x_270_, v___x_272_);
return v___x_273_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigSizeTToInt___boxed(lean_object* v_n_274_){
_start:
{
size_t v_n_boxed_275_; lean_object* v_res_276_; 
v_n_boxed_275_ = lean_unbox_usize(v_n_274_);
lean_dec(v_n_274_);
v_res_276_ = lean_big_size_t_to_int(v_n_boxed_275_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* lean_bignum_big_int64_to_int(uint64_t v_n_277_){
_start:
{
lean_object* v___x_278_; uint64_t v___x_279_; uint8_t v___x_280_; 
v___x_278_ = lean_unsigned_to_nat(0u);
v___x_279_ = lean_int64_of_nat(v___x_278_);
v___x_280_ = lean_int64_dec_lt(v_n_277_, v___x_279_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_281_ = l_Nat_Big_ofUInt64(v_n_277_);
v___x_282_ = l_Nat_Big_Runtime_ofIntMag(v___x_280_, v___x_281_);
return v___x_282_;
}
else
{
uint64_t v___x_283_; uint64_t v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_283_ = 0ULL;
v___x_284_ = lean_uint64_sub(v___x_283_, v_n_277_);
v___x_285_ = l_Nat_Big_ofUInt64(v___x_284_);
v___x_286_ = l_Nat_Big_Runtime_ofIntMag(v___x_280_, v___x_285_);
return v___x_286_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigInt64ToInt___boxed(lean_object* v_n_287_){
_start:
{
uint64_t v_n_boxed_288_; lean_object* v_res_289_; 
v_n_boxed_288_ = lean_unbox_uint64(v_n_287_);
lean_dec_ref(v_n_287_);
v_res_289_ = lean_bignum_big_int64_to_int(v_n_boxed_288_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* lean_bignum_big_int_to_int(uint32_t v_n_290_){
_start:
{
uint64_t v___x_291_; lean_object* v___x_292_; 
v___x_291_ = lean_int32_to_int64(v_n_290_);
v___x_292_ = lean_bignum_big_int64_to_int(v___x_291_);
return v___x_292_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigIntToInt___boxed(lean_object* v_n_293_){
_start:
{
uint32_t v_n_boxed_294_; lean_object* v_res_295_; 
v_n_boxed_294_ = lean_unbox_uint32(v_n_293_);
lean_dec(v_n_293_);
v_res_295_ = lean_bignum_big_int_to_int(v_n_boxed_294_);
return v_res_295_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_succ(lean_object* v_a_296_){
_start:
{
lean_object* v___y_298_; uint8_t v___x_314_; 
v___x_314_ = lean_is_scalar(v_a_296_);
if (v___x_314_ == 0)
{
v___y_298_ = v_a_296_;
goto v___jp_297_;
}
else
{
size_t v___x_315_; uint64_t v___x_316_; lean_object* v___x_317_; 
v___x_315_ = lean_unbox(v_a_296_);
lean_dec(v_a_296_);
v___x_316_ = lean_usize_to_uint64(v___x_315_);
v___x_317_ = l_Nat_Big_ofUInt64(v___x_316_);
v___y_298_ = v___x_317_;
goto v___jp_297_;
}
v___jp_297_:
{
uint64_t v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; size_t v___x_302_; size_t v___x_303_; size_t v___x_304_; uint8_t v___x_305_; 
v___x_299_ = 1ULL;
v___x_300_ = l_Nat_Big_ofUInt64(v___x_299_);
v___x_301_ = l_Nat_Big_add(v___y_298_, v___x_300_);
lean_dec_ref(v___x_300_);
lean_dec_ref(v___y_298_);
v___x_302_ = lean_sarray_size(v___x_301_);
v___x_303_ = ((size_t)2ULL);
v___x_304_ = lean_usize_shift_right(v___x_302_, v___x_303_);
v___x_305_ = lean_usize_dec_le(v___x_304_, v___x_303_);
if (v___x_305_ == 0)
{
return v___x_301_;
}
else
{
uint64_t v_v_306_; size_t v___x_307_; size_t v___x_308_; size_t v___x_309_; uint64_t v___x_310_; uint8_t v___x_311_; 
v_v_306_ = l_Nat_Big_low64(v___x_301_);
v___x_307_ = ((size_t)1ULL);
v___x_308_ = ((size_t)18446744073709551615ULL);
v___x_309_ = lean_usize_shift_right(v___x_308_, v___x_307_);
v___x_310_ = lean_usize_to_uint64(v___x_309_);
v___x_311_ = lean_uint64_dec_le(v_v_306_, v___x_310_);
if (v___x_311_ == 0)
{
return v___x_301_;
}
else
{
size_t v___x_312_; lean_object* v___x_313_; 
lean_dec_ref(v___x_301_);
v___x_312_ = lean_uint64_to_usize(v_v_306_);
v___x_313_ = lean_box(v___x_312_);
return v___x_313_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_add(lean_object* v_a_318_, lean_object* v_b_319_){
_start:
{
lean_object* v___y_321_; lean_object* v___y_322_; lean_object* v___y_337_; uint8_t v___x_342_; 
v___x_342_ = lean_is_scalar(v_a_318_);
if (v___x_342_ == 0)
{
v___y_337_ = v_a_318_;
goto v___jp_336_;
}
else
{
size_t v___x_343_; uint64_t v___x_344_; lean_object* v___x_345_; 
v___x_343_ = lean_unbox(v_a_318_);
lean_dec(v_a_318_);
v___x_344_ = lean_usize_to_uint64(v___x_343_);
v___x_345_ = l_Nat_Big_ofUInt64(v___x_344_);
v___y_337_ = v___x_345_;
goto v___jp_336_;
}
v___jp_320_:
{
lean_object* v___x_323_; size_t v___x_324_; size_t v___x_325_; size_t v___x_326_; uint8_t v___x_327_; 
v___x_323_ = l_Nat_Big_add(v___y_321_, v___y_322_);
lean_dec_ref(v___y_322_);
lean_dec_ref(v___y_321_);
v___x_324_ = lean_sarray_size(v___x_323_);
v___x_325_ = ((size_t)2ULL);
v___x_326_ = lean_usize_shift_right(v___x_324_, v___x_325_);
v___x_327_ = lean_usize_dec_le(v___x_326_, v___x_325_);
if (v___x_327_ == 0)
{
return v___x_323_;
}
else
{
uint64_t v_v_328_; size_t v___x_329_; size_t v___x_330_; size_t v___x_331_; uint64_t v___x_332_; uint8_t v___x_333_; 
v_v_328_ = l_Nat_Big_low64(v___x_323_);
v___x_329_ = ((size_t)1ULL);
v___x_330_ = ((size_t)18446744073709551615ULL);
v___x_331_ = lean_usize_shift_right(v___x_330_, v___x_329_);
v___x_332_ = lean_usize_to_uint64(v___x_331_);
v___x_333_ = lean_uint64_dec_le(v_v_328_, v___x_332_);
if (v___x_333_ == 0)
{
return v___x_323_;
}
else
{
size_t v___x_334_; lean_object* v___x_335_; 
lean_dec_ref(v___x_323_);
v___x_334_ = lean_uint64_to_usize(v_v_328_);
v___x_335_ = lean_box(v___x_334_);
return v___x_335_;
}
}
}
v___jp_336_:
{
uint8_t v___x_338_; 
v___x_338_ = lean_is_scalar(v_b_319_);
if (v___x_338_ == 0)
{
v___y_321_ = v___y_337_;
v___y_322_ = v_b_319_;
goto v___jp_320_;
}
else
{
size_t v___x_339_; uint64_t v___x_340_; lean_object* v___x_341_; 
v___x_339_ = lean_unbox(v_b_319_);
lean_dec(v_b_319_);
v___x_340_ = lean_usize_to_uint64(v___x_339_);
v___x_341_ = l_Nat_Big_ofUInt64(v___x_340_);
v___y_321_ = v___y_337_;
v___y_322_ = v___x_341_;
goto v___jp_320_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_sub(lean_object* v_a_346_, lean_object* v_b_347_){
_start:
{
lean_object* v___y_349_; lean_object* v___y_350_; lean_object* v___y_365_; uint8_t v___x_370_; 
v___x_370_ = lean_is_scalar(v_a_346_);
if (v___x_370_ == 0)
{
v___y_365_ = v_a_346_;
goto v___jp_364_;
}
else
{
size_t v___x_371_; uint64_t v___x_372_; lean_object* v___x_373_; 
v___x_371_ = lean_unbox(v_a_346_);
lean_dec(v_a_346_);
v___x_372_ = lean_usize_to_uint64(v___x_371_);
v___x_373_ = l_Nat_Big_ofUInt64(v___x_372_);
v___y_365_ = v___x_373_;
goto v___jp_364_;
}
v___jp_348_:
{
lean_object* v___x_351_; size_t v___x_352_; size_t v___x_353_; size_t v___x_354_; uint8_t v___x_355_; 
v___x_351_ = l_Nat_Big_sub(v___y_349_, v___y_350_);
lean_dec_ref(v___y_350_);
lean_dec_ref(v___y_349_);
v___x_352_ = lean_sarray_size(v___x_351_);
v___x_353_ = ((size_t)2ULL);
v___x_354_ = lean_usize_shift_right(v___x_352_, v___x_353_);
v___x_355_ = lean_usize_dec_le(v___x_354_, v___x_353_);
if (v___x_355_ == 0)
{
return v___x_351_;
}
else
{
uint64_t v_v_356_; size_t v___x_357_; size_t v___x_358_; size_t v___x_359_; uint64_t v___x_360_; uint8_t v___x_361_; 
v_v_356_ = l_Nat_Big_low64(v___x_351_);
v___x_357_ = ((size_t)1ULL);
v___x_358_ = ((size_t)18446744073709551615ULL);
v___x_359_ = lean_usize_shift_right(v___x_358_, v___x_357_);
v___x_360_ = lean_usize_to_uint64(v___x_359_);
v___x_361_ = lean_uint64_dec_le(v_v_356_, v___x_360_);
if (v___x_361_ == 0)
{
return v___x_351_;
}
else
{
size_t v___x_362_; lean_object* v___x_363_; 
lean_dec_ref(v___x_351_);
v___x_362_ = lean_uint64_to_usize(v_v_356_);
v___x_363_ = lean_box(v___x_362_);
return v___x_363_;
}
}
}
v___jp_364_:
{
uint8_t v___x_366_; 
v___x_366_ = lean_is_scalar(v_b_347_);
if (v___x_366_ == 0)
{
v___y_349_ = v___y_365_;
v___y_350_ = v_b_347_;
goto v___jp_348_;
}
else
{
size_t v___x_367_; uint64_t v___x_368_; lean_object* v___x_369_; 
v___x_367_ = lean_unbox(v_b_347_);
lean_dec(v_b_347_);
v___x_368_ = lean_usize_to_uint64(v___x_367_);
v___x_369_ = l_Nat_Big_ofUInt64(v___x_368_);
v___y_349_ = v___y_365_;
v___y_350_ = v___x_369_;
goto v___jp_348_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_mul(lean_object* v_a_374_, lean_object* v_b_375_){
_start:
{
lean_object* v___y_377_; lean_object* v___y_378_; lean_object* v___y_393_; uint8_t v___x_398_; 
v___x_398_ = lean_is_scalar(v_a_374_);
if (v___x_398_ == 0)
{
v___y_393_ = v_a_374_;
goto v___jp_392_;
}
else
{
size_t v___x_399_; uint64_t v___x_400_; lean_object* v___x_401_; 
v___x_399_ = lean_unbox(v_a_374_);
lean_dec(v_a_374_);
v___x_400_ = lean_usize_to_uint64(v___x_399_);
v___x_401_ = l_Nat_Big_ofUInt64(v___x_400_);
v___y_393_ = v___x_401_;
goto v___jp_392_;
}
v___jp_376_:
{
lean_object* v___x_379_; size_t v___x_380_; size_t v___x_381_; size_t v___x_382_; uint8_t v___x_383_; 
v___x_379_ = l_Nat_Big_mul(v___y_377_, v___y_378_);
lean_dec_ref(v___y_378_);
lean_dec_ref(v___y_377_);
v___x_380_ = lean_sarray_size(v___x_379_);
v___x_381_ = ((size_t)2ULL);
v___x_382_ = lean_usize_shift_right(v___x_380_, v___x_381_);
v___x_383_ = lean_usize_dec_le(v___x_382_, v___x_381_);
if (v___x_383_ == 0)
{
return v___x_379_;
}
else
{
uint64_t v_v_384_; size_t v___x_385_; size_t v___x_386_; size_t v___x_387_; uint64_t v___x_388_; uint8_t v___x_389_; 
v_v_384_ = l_Nat_Big_low64(v___x_379_);
v___x_385_ = ((size_t)1ULL);
v___x_386_ = ((size_t)18446744073709551615ULL);
v___x_387_ = lean_usize_shift_right(v___x_386_, v___x_385_);
v___x_388_ = lean_usize_to_uint64(v___x_387_);
v___x_389_ = lean_uint64_dec_le(v_v_384_, v___x_388_);
if (v___x_389_ == 0)
{
return v___x_379_;
}
else
{
size_t v___x_390_; lean_object* v___x_391_; 
lean_dec_ref(v___x_379_);
v___x_390_ = lean_uint64_to_usize(v_v_384_);
v___x_391_ = lean_box(v___x_390_);
return v___x_391_;
}
}
}
v___jp_392_:
{
uint8_t v___x_394_; 
v___x_394_ = lean_is_scalar(v_b_375_);
if (v___x_394_ == 0)
{
v___y_377_ = v___y_393_;
v___y_378_ = v_b_375_;
goto v___jp_376_;
}
else
{
size_t v___x_395_; uint64_t v___x_396_; lean_object* v___x_397_; 
v___x_395_ = lean_unbox(v_b_375_);
lean_dec(v_b_375_);
v___x_396_ = lean_usize_to_uint64(v___x_395_);
v___x_397_ = l_Nat_Big_ofUInt64(v___x_396_);
v___y_377_ = v___y_393_;
v___y_378_ = v___x_397_;
goto v___jp_376_;
}
}
}
}
LEAN_EXPORT lean_object* lean_nat_overflow_mul(size_t v_a_402_, size_t v_b_403_){
_start:
{
uint64_t v___x_404_; lean_object* v___x_405_; uint64_t v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; size_t v___x_409_; size_t v___x_410_; size_t v___x_411_; uint8_t v___x_412_; 
v___x_404_ = lean_usize_to_uint64(v_a_402_);
v___x_405_ = l_Nat_Big_ofUInt64(v___x_404_);
v___x_406_ = lean_usize_to_uint64(v_b_403_);
v___x_407_ = l_Nat_Big_ofUInt64(v___x_406_);
v___x_408_ = l_Nat_Big_mul(v___x_405_, v___x_407_);
lean_dec_ref(v___x_407_);
lean_dec_ref(v___x_405_);
v___x_409_ = lean_sarray_size(v___x_408_);
v___x_410_ = ((size_t)2ULL);
v___x_411_ = lean_usize_shift_right(v___x_409_, v___x_410_);
v___x_412_ = lean_usize_dec_le(v___x_411_, v___x_410_);
if (v___x_412_ == 0)
{
return v___x_408_;
}
else
{
uint64_t v_v_413_; size_t v___x_414_; size_t v___x_415_; size_t v___x_416_; uint64_t v___x_417_; uint8_t v___x_418_; 
v_v_413_ = l_Nat_Big_low64(v___x_408_);
v___x_414_ = ((size_t)1ULL);
v___x_415_ = ((size_t)18446744073709551615ULL);
v___x_416_ = lean_usize_shift_right(v___x_415_, v___x_414_);
v___x_417_ = lean_usize_to_uint64(v___x_416_);
v___x_418_ = lean_uint64_dec_le(v_v_413_, v___x_417_);
if (v___x_418_ == 0)
{
return v___x_408_;
}
else
{
size_t v___x_419_; lean_object* v___x_420_; 
lean_dec_ref(v___x_408_);
v___x_419_ = lean_uint64_to_usize(v_v_413_);
v___x_420_ = lean_box(v___x_419_);
return v___x_420_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natOverflowMul___boxed(lean_object* v_a_421_, lean_object* v_b_422_){
_start:
{
size_t v_a_boxed_423_; size_t v_b_boxed_424_; lean_object* v_res_425_; 
v_a_boxed_423_ = lean_unbox_usize(v_a_421_);
lean_dec(v_a_421_);
v_b_boxed_424_ = lean_unbox_usize(v_b_422_);
lean_dec(v_b_422_);
v_res_425_ = lean_nat_overflow_mul(v_a_boxed_423_, v_b_boxed_424_);
return v_res_425_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_isZero(lean_object* v_n_426_){
_start:
{
uint8_t v___x_427_; 
v___x_427_ = lean_is_scalar(v_n_426_);
if (v___x_427_ == 0)
{
return v___x_427_;
}
else
{
size_t v___x_428_; size_t v___x_429_; uint8_t v___x_430_; 
v___x_428_ = lean_unbox(v_n_426_);
v___x_429_ = ((size_t)0ULL);
v___x_430_ = lean_usize_dec_eq(v___x_428_, v___x_429_);
return v___x_430_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isZero___boxed(lean_object* v_n_431_){
_start:
{
uint8_t v_res_432_; lean_object* v_r_433_; 
v_res_432_ = l_Nat_Big_Runtime_isZero(v_n_431_);
lean_dec(v_n_431_);
v_r_433_ = lean_box(v_res_432_);
return v_r_433_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_div(lean_object* v_a_434_, lean_object* v_b_435_){
_start:
{
lean_object* v___y_437_; lean_object* v___y_438_; lean_object* v___y_454_; uint8_t v___x_464_; 
v___x_464_ = lean_is_scalar(v_b_435_);
if (v___x_464_ == 0)
{
goto v___jp_459_;
}
else
{
size_t v___x_465_; size_t v___x_466_; uint8_t v___x_467_; 
v___x_465_ = lean_unbox(v_b_435_);
v___x_466_ = ((size_t)0ULL);
v___x_467_ = lean_usize_dec_eq(v___x_465_, v___x_466_);
if (v___x_467_ == 0)
{
goto v___jp_459_;
}
else
{
lean_object* v___x_468_; 
lean_dec(v_b_435_);
lean_dec(v_a_434_);
v___x_468_ = lean_box(v___x_466_);
return v___x_468_;
}
}
v___jp_436_:
{
lean_object* v___x_439_; lean_object* v_fst_440_; size_t v___x_441_; size_t v___x_442_; size_t v___x_443_; uint8_t v___x_444_; 
v___x_439_ = l_Nat_Big_divMod(v___y_437_, v___y_438_);
v_fst_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc(v_fst_440_);
lean_dec_ref(v___x_439_);
v___x_441_ = lean_sarray_size(v_fst_440_);
v___x_442_ = ((size_t)2ULL);
v___x_443_ = lean_usize_shift_right(v___x_441_, v___x_442_);
v___x_444_ = lean_usize_dec_le(v___x_443_, v___x_442_);
if (v___x_444_ == 0)
{
return v_fst_440_;
}
else
{
uint64_t v_v_445_; size_t v___x_446_; size_t v___x_447_; size_t v___x_448_; uint64_t v___x_449_; uint8_t v___x_450_; 
v_v_445_ = l_Nat_Big_low64(v_fst_440_);
v___x_446_ = ((size_t)1ULL);
v___x_447_ = ((size_t)18446744073709551615ULL);
v___x_448_ = lean_usize_shift_right(v___x_447_, v___x_446_);
v___x_449_ = lean_usize_to_uint64(v___x_448_);
v___x_450_ = lean_uint64_dec_le(v_v_445_, v___x_449_);
if (v___x_450_ == 0)
{
return v_fst_440_;
}
else
{
size_t v___x_451_; lean_object* v___x_452_; 
lean_dec(v_fst_440_);
v___x_451_ = lean_uint64_to_usize(v_v_445_);
v___x_452_ = lean_box(v___x_451_);
return v___x_452_;
}
}
}
v___jp_453_:
{
uint8_t v___x_455_; 
v___x_455_ = lean_is_scalar(v_b_435_);
if (v___x_455_ == 0)
{
v___y_437_ = v___y_454_;
v___y_438_ = v_b_435_;
goto v___jp_436_;
}
else
{
size_t v___x_456_; uint64_t v___x_457_; lean_object* v___x_458_; 
v___x_456_ = lean_unbox(v_b_435_);
lean_dec(v_b_435_);
v___x_457_ = lean_usize_to_uint64(v___x_456_);
v___x_458_ = l_Nat_Big_ofUInt64(v___x_457_);
v___y_437_ = v___y_454_;
v___y_438_ = v___x_458_;
goto v___jp_436_;
}
}
v___jp_459_:
{
uint8_t v___x_460_; 
v___x_460_ = lean_is_scalar(v_a_434_);
if (v___x_460_ == 0)
{
v___y_454_ = v_a_434_;
goto v___jp_453_;
}
else
{
size_t v___x_461_; uint64_t v___x_462_; lean_object* v___x_463_; 
v___x_461_ = lean_unbox(v_a_434_);
lean_dec(v_a_434_);
v___x_462_ = lean_usize_to_uint64(v___x_461_);
v___x_463_ = l_Nat_Big_ofUInt64(v___x_462_);
v___y_454_ = v___x_463_;
goto v___jp_453_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_div_exact(lean_object* v_a_469_, lean_object* v_b_470_){
_start:
{
lean_object* v___x_471_; 
v___x_471_ = lean_bignum_nat_big_div(v_a_469_, v_b_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_mod(lean_object* v_a_472_, lean_object* v_b_473_){
_start:
{
lean_object* v___y_475_; lean_object* v___y_476_; lean_object* v___y_492_; uint8_t v___x_502_; 
v___x_502_ = lean_is_scalar(v_b_473_);
if (v___x_502_ == 0)
{
goto v___jp_497_;
}
else
{
size_t v___x_503_; size_t v___x_504_; uint8_t v___x_505_; 
v___x_503_ = lean_unbox(v_b_473_);
v___x_504_ = ((size_t)0ULL);
v___x_505_ = lean_usize_dec_eq(v___x_503_, v___x_504_);
if (v___x_505_ == 0)
{
goto v___jp_497_;
}
else
{
lean_dec(v_b_473_);
return v_a_472_;
}
}
v___jp_474_:
{
lean_object* v___x_477_; lean_object* v_snd_478_; size_t v___x_479_; size_t v___x_480_; size_t v___x_481_; uint8_t v___x_482_; 
v___x_477_ = l_Nat_Big_divMod(v___y_475_, v___y_476_);
v_snd_478_ = lean_ctor_get(v___x_477_, 1);
lean_inc(v_snd_478_);
lean_dec_ref(v___x_477_);
v___x_479_ = lean_sarray_size(v_snd_478_);
v___x_480_ = ((size_t)2ULL);
v___x_481_ = lean_usize_shift_right(v___x_479_, v___x_480_);
v___x_482_ = lean_usize_dec_le(v___x_481_, v___x_480_);
if (v___x_482_ == 0)
{
return v_snd_478_;
}
else
{
uint64_t v_v_483_; size_t v___x_484_; size_t v___x_485_; size_t v___x_486_; uint64_t v___x_487_; uint8_t v___x_488_; 
v_v_483_ = l_Nat_Big_low64(v_snd_478_);
v___x_484_ = ((size_t)1ULL);
v___x_485_ = ((size_t)18446744073709551615ULL);
v___x_486_ = lean_usize_shift_right(v___x_485_, v___x_484_);
v___x_487_ = lean_usize_to_uint64(v___x_486_);
v___x_488_ = lean_uint64_dec_le(v_v_483_, v___x_487_);
if (v___x_488_ == 0)
{
return v_snd_478_;
}
else
{
size_t v___x_489_; lean_object* v___x_490_; 
lean_dec(v_snd_478_);
v___x_489_ = lean_uint64_to_usize(v_v_483_);
v___x_490_ = lean_box(v___x_489_);
return v___x_490_;
}
}
}
v___jp_491_:
{
uint8_t v___x_493_; 
v___x_493_ = lean_is_scalar(v_b_473_);
if (v___x_493_ == 0)
{
v___y_475_ = v___y_492_;
v___y_476_ = v_b_473_;
goto v___jp_474_;
}
else
{
size_t v___x_494_; uint64_t v___x_495_; lean_object* v___x_496_; 
v___x_494_ = lean_unbox(v_b_473_);
lean_dec(v_b_473_);
v___x_495_ = lean_usize_to_uint64(v___x_494_);
v___x_496_ = l_Nat_Big_ofUInt64(v___x_495_);
v___y_475_ = v___y_492_;
v___y_476_ = v___x_496_;
goto v___jp_474_;
}
}
v___jp_497_:
{
uint8_t v___x_498_; 
v___x_498_ = lean_is_scalar(v_a_472_);
if (v___x_498_ == 0)
{
v___y_492_ = v_a_472_;
goto v___jp_491_;
}
else
{
size_t v___x_499_; uint64_t v___x_500_; lean_object* v___x_501_; 
v___x_499_ = lean_unbox(v_a_472_);
lean_dec(v_a_472_);
v___x_500_ = lean_usize_to_uint64(v___x_499_);
v___x_501_ = l_Nat_Big_ofUInt64(v___x_500_);
v___y_492_ = v___x_501_;
goto v___jp_491_;
}
}
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_eq(lean_object* v_a_506_, lean_object* v_b_507_){
_start:
{
lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_517_; uint8_t v___x_522_; 
v___x_522_ = lean_is_scalar(v_a_506_);
if (v___x_522_ == 0)
{
v___y_517_ = v_a_506_;
goto v___jp_516_;
}
else
{
size_t v___x_523_; uint64_t v___x_524_; lean_object* v___x_525_; 
v___x_523_ = lean_unbox(v_a_506_);
lean_dec(v_a_506_);
v___x_524_ = lean_usize_to_uint64(v___x_523_);
v___x_525_ = l_Nat_Big_ofUInt64(v___x_524_);
v___y_517_ = v___x_525_;
goto v___jp_516_;
}
v___jp_508_:
{
uint8_t v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; uint8_t v___x_515_; 
v___x_511_ = l_Nat_Big_cmp(v___y_509_, v___y_510_);
lean_dec_ref(v___y_510_);
lean_dec_ref(v___y_509_);
v___x_512_ = lean_box(v___x_511_);
v___x_513_ = lean_obj_tag_nat(v___x_512_);
lean_dec(v___x_512_);
v___x_514_ = lean_unsigned_to_nat(1u);
v___x_515_ = lean_nat_dec_eq(v___x_513_, v___x_514_);
return v___x_515_;
}
v___jp_516_:
{
uint8_t v___x_518_; 
v___x_518_ = lean_is_scalar(v_b_507_);
if (v___x_518_ == 0)
{
v___y_509_ = v___y_517_;
v___y_510_ = v_b_507_;
goto v___jp_508_;
}
else
{
size_t v___x_519_; uint64_t v___x_520_; lean_object* v___x_521_; 
v___x_519_ = lean_unbox(v_b_507_);
lean_dec(v_b_507_);
v___x_520_ = lean_usize_to_uint64(v___x_519_);
v___x_521_ = l_Nat_Big_ofUInt64(v___x_520_);
v___y_509_ = v___y_517_;
v___y_510_ = v___x_521_;
goto v___jp_508_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natEq___boxed(lean_object* v_a_526_, lean_object* v_b_527_){
_start:
{
uint8_t v_res_528_; lean_object* v_r_529_; 
v_res_528_ = lean_bignum_nat_big_eq(v_a_526_, v_b_527_);
v_r_529_ = lean_box(v_res_528_);
return v_r_529_;
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_le(lean_object* v_a_530_, lean_object* v_b_531_){
_start:
{
lean_object* v___y_533_; lean_object* v___y_534_; lean_object* v___y_543_; uint8_t v___x_548_; 
v___x_548_ = lean_is_scalar(v_a_530_);
if (v___x_548_ == 0)
{
v___y_543_ = v_a_530_;
goto v___jp_542_;
}
else
{
size_t v___x_549_; uint64_t v___x_550_; lean_object* v___x_551_; 
v___x_549_ = lean_unbox(v_a_530_);
lean_dec(v_a_530_);
v___x_550_ = lean_usize_to_uint64(v___x_549_);
v___x_551_ = l_Nat_Big_ofUInt64(v___x_550_);
v___y_543_ = v___x_551_;
goto v___jp_542_;
}
v___jp_532_:
{
uint8_t v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_535_ = l_Nat_Big_cmp(v___y_533_, v___y_534_);
lean_dec_ref(v___y_534_);
lean_dec_ref(v___y_533_);
v___x_536_ = lean_box(v___x_535_);
v___x_537_ = lean_obj_tag_nat(v___x_536_);
lean_dec(v___x_536_);
v___x_538_ = lean_unsigned_to_nat(2u);
v___x_539_ = lean_nat_dec_eq(v___x_537_, v___x_538_);
if (v___x_539_ == 0)
{
uint8_t v___x_540_; 
v___x_540_ = 1;
return v___x_540_;
}
else
{
uint8_t v___x_541_; 
v___x_541_ = 0;
return v___x_541_;
}
}
v___jp_542_:
{
uint8_t v___x_544_; 
v___x_544_ = lean_is_scalar(v_b_531_);
if (v___x_544_ == 0)
{
v___y_533_ = v___y_543_;
v___y_534_ = v_b_531_;
goto v___jp_532_;
}
else
{
size_t v___x_545_; uint64_t v___x_546_; lean_object* v___x_547_; 
v___x_545_ = lean_unbox(v_b_531_);
lean_dec(v_b_531_);
v___x_546_ = lean_usize_to_uint64(v___x_545_);
v___x_547_ = l_Nat_Big_ofUInt64(v___x_546_);
v___y_533_ = v___y_543_;
v___y_534_ = v___x_547_;
goto v___jp_532_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natLe___boxed(lean_object* v_a_552_, lean_object* v_b_553_){
_start:
{
uint8_t v_res_554_; lean_object* v_r_555_; 
v_res_554_ = lean_bignum_nat_big_le(v_a_552_, v_b_553_);
v_r_555_ = lean_box(v_res_554_);
return v_r_555_;
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_lt(lean_object* v_a_556_, lean_object* v_b_557_){
_start:
{
lean_object* v___y_559_; lean_object* v___y_560_; lean_object* v___y_567_; uint8_t v___x_572_; 
v___x_572_ = lean_is_scalar(v_a_556_);
if (v___x_572_ == 0)
{
v___y_567_ = v_a_556_;
goto v___jp_566_;
}
else
{
size_t v___x_573_; uint64_t v___x_574_; lean_object* v___x_575_; 
v___x_573_ = lean_unbox(v_a_556_);
lean_dec(v_a_556_);
v___x_574_ = lean_usize_to_uint64(v___x_573_);
v___x_575_ = l_Nat_Big_ofUInt64(v___x_574_);
v___y_567_ = v___x_575_;
goto v___jp_566_;
}
v___jp_558_:
{
uint8_t v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v___x_561_ = l_Nat_Big_cmp(v___y_559_, v___y_560_);
lean_dec_ref(v___y_560_);
lean_dec_ref(v___y_559_);
v___x_562_ = lean_box(v___x_561_);
v___x_563_ = lean_obj_tag_nat(v___x_562_);
lean_dec(v___x_562_);
v___x_564_ = lean_unsigned_to_nat(0u);
v___x_565_ = lean_nat_dec_eq(v___x_563_, v___x_564_);
return v___x_565_;
}
v___jp_566_:
{
uint8_t v___x_568_; 
v___x_568_ = lean_is_scalar(v_b_557_);
if (v___x_568_ == 0)
{
v___y_559_ = v___y_567_;
v___y_560_ = v_b_557_;
goto v___jp_558_;
}
else
{
size_t v___x_569_; uint64_t v___x_570_; lean_object* v___x_571_; 
v___x_569_ = lean_unbox(v_b_557_);
lean_dec(v_b_557_);
v___x_570_ = lean_usize_to_uint64(v___x_569_);
v___x_571_ = l_Nat_Big_ofUInt64(v___x_570_);
v___y_559_ = v___y_567_;
v___y_560_ = v___x_571_;
goto v___jp_558_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natLt___boxed(lean_object* v_a_576_, lean_object* v_b_577_){
_start:
{
uint8_t v_res_578_; lean_object* v_r_579_; 
v_res_578_ = lean_bignum_nat_big_lt(v_a_576_, v_b_577_);
v_r_579_ = lean_box(v_res_578_);
return v_r_579_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_land(lean_object* v_a_580_, lean_object* v_b_581_){
_start:
{
lean_object* v___y_583_; lean_object* v___y_584_; lean_object* v___y_599_; uint8_t v___x_604_; 
v___x_604_ = lean_is_scalar(v_a_580_);
if (v___x_604_ == 0)
{
v___y_599_ = v_a_580_;
goto v___jp_598_;
}
else
{
size_t v___x_605_; uint64_t v___x_606_; lean_object* v___x_607_; 
v___x_605_ = lean_unbox(v_a_580_);
lean_dec(v_a_580_);
v___x_606_ = lean_usize_to_uint64(v___x_605_);
v___x_607_ = l_Nat_Big_ofUInt64(v___x_606_);
v___y_599_ = v___x_607_;
goto v___jp_598_;
}
v___jp_582_:
{
lean_object* v___x_585_; size_t v___x_586_; size_t v___x_587_; size_t v___x_588_; uint8_t v___x_589_; 
v___x_585_ = l_Nat_Big_land(v___y_583_, v___y_584_);
lean_dec_ref(v___y_584_);
lean_dec_ref(v___y_583_);
v___x_586_ = lean_sarray_size(v___x_585_);
v___x_587_ = ((size_t)2ULL);
v___x_588_ = lean_usize_shift_right(v___x_586_, v___x_587_);
v___x_589_ = lean_usize_dec_le(v___x_588_, v___x_587_);
if (v___x_589_ == 0)
{
return v___x_585_;
}
else
{
uint64_t v_v_590_; size_t v___x_591_; size_t v___x_592_; size_t v___x_593_; uint64_t v___x_594_; uint8_t v___x_595_; 
v_v_590_ = l_Nat_Big_low64(v___x_585_);
v___x_591_ = ((size_t)1ULL);
v___x_592_ = ((size_t)18446744073709551615ULL);
v___x_593_ = lean_usize_shift_right(v___x_592_, v___x_591_);
v___x_594_ = lean_usize_to_uint64(v___x_593_);
v___x_595_ = lean_uint64_dec_le(v_v_590_, v___x_594_);
if (v___x_595_ == 0)
{
return v___x_585_;
}
else
{
size_t v___x_596_; lean_object* v___x_597_; 
lean_dec_ref(v___x_585_);
v___x_596_ = lean_uint64_to_usize(v_v_590_);
v___x_597_ = lean_box(v___x_596_);
return v___x_597_;
}
}
}
v___jp_598_:
{
uint8_t v___x_600_; 
v___x_600_ = lean_is_scalar(v_b_581_);
if (v___x_600_ == 0)
{
v___y_583_ = v___y_599_;
v___y_584_ = v_b_581_;
goto v___jp_582_;
}
else
{
size_t v___x_601_; uint64_t v___x_602_; lean_object* v___x_603_; 
v___x_601_ = lean_unbox(v_b_581_);
lean_dec(v_b_581_);
v___x_602_ = lean_usize_to_uint64(v___x_601_);
v___x_603_ = l_Nat_Big_ofUInt64(v___x_602_);
v___y_583_ = v___y_599_;
v___y_584_ = v___x_603_;
goto v___jp_582_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_lor(lean_object* v_a_608_, lean_object* v_b_609_){
_start:
{
lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_627_; uint8_t v___x_632_; 
v___x_632_ = lean_is_scalar(v_a_608_);
if (v___x_632_ == 0)
{
v___y_627_ = v_a_608_;
goto v___jp_626_;
}
else
{
size_t v___x_633_; uint64_t v___x_634_; lean_object* v___x_635_; 
v___x_633_ = lean_unbox(v_a_608_);
lean_dec(v_a_608_);
v___x_634_ = lean_usize_to_uint64(v___x_633_);
v___x_635_ = l_Nat_Big_ofUInt64(v___x_634_);
v___y_627_ = v___x_635_;
goto v___jp_626_;
}
v___jp_610_:
{
lean_object* v___x_613_; size_t v___x_614_; size_t v___x_615_; size_t v___x_616_; uint8_t v___x_617_; 
v___x_613_ = l_Nat_Big_lor(v___y_611_, v___y_612_);
lean_dec_ref(v___y_612_);
lean_dec_ref(v___y_611_);
v___x_614_ = lean_sarray_size(v___x_613_);
v___x_615_ = ((size_t)2ULL);
v___x_616_ = lean_usize_shift_right(v___x_614_, v___x_615_);
v___x_617_ = lean_usize_dec_le(v___x_616_, v___x_615_);
if (v___x_617_ == 0)
{
return v___x_613_;
}
else
{
uint64_t v_v_618_; size_t v___x_619_; size_t v___x_620_; size_t v___x_621_; uint64_t v___x_622_; uint8_t v___x_623_; 
v_v_618_ = l_Nat_Big_low64(v___x_613_);
v___x_619_ = ((size_t)1ULL);
v___x_620_ = ((size_t)18446744073709551615ULL);
v___x_621_ = lean_usize_shift_right(v___x_620_, v___x_619_);
v___x_622_ = lean_usize_to_uint64(v___x_621_);
v___x_623_ = lean_uint64_dec_le(v_v_618_, v___x_622_);
if (v___x_623_ == 0)
{
return v___x_613_;
}
else
{
size_t v___x_624_; lean_object* v___x_625_; 
lean_dec_ref(v___x_613_);
v___x_624_ = lean_uint64_to_usize(v_v_618_);
v___x_625_ = lean_box(v___x_624_);
return v___x_625_;
}
}
}
v___jp_626_:
{
uint8_t v___x_628_; 
v___x_628_ = lean_is_scalar(v_b_609_);
if (v___x_628_ == 0)
{
v___y_611_ = v___y_627_;
v___y_612_ = v_b_609_;
goto v___jp_610_;
}
else
{
size_t v___x_629_; uint64_t v___x_630_; lean_object* v___x_631_; 
v___x_629_ = lean_unbox(v_b_609_);
lean_dec(v_b_609_);
v___x_630_ = lean_usize_to_uint64(v___x_629_);
v___x_631_ = l_Nat_Big_ofUInt64(v___x_630_);
v___y_611_ = v___y_627_;
v___y_612_ = v___x_631_;
goto v___jp_610_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_xor(lean_object* v_a_636_, lean_object* v_b_637_){
_start:
{
lean_object* v___y_639_; lean_object* v___y_640_; lean_object* v___y_655_; uint8_t v___x_660_; 
v___x_660_ = lean_is_scalar(v_a_636_);
if (v___x_660_ == 0)
{
v___y_655_ = v_a_636_;
goto v___jp_654_;
}
else
{
size_t v___x_661_; uint64_t v___x_662_; lean_object* v___x_663_; 
v___x_661_ = lean_unbox(v_a_636_);
lean_dec(v_a_636_);
v___x_662_ = lean_usize_to_uint64(v___x_661_);
v___x_663_ = l_Nat_Big_ofUInt64(v___x_662_);
v___y_655_ = v___x_663_;
goto v___jp_654_;
}
v___jp_638_:
{
lean_object* v___x_641_; size_t v___x_642_; size_t v___x_643_; size_t v___x_644_; uint8_t v___x_645_; 
v___x_641_ = l_Nat_Big_xor(v___y_639_, v___y_640_);
lean_dec_ref(v___y_640_);
lean_dec_ref(v___y_639_);
v___x_642_ = lean_sarray_size(v___x_641_);
v___x_643_ = ((size_t)2ULL);
v___x_644_ = lean_usize_shift_right(v___x_642_, v___x_643_);
v___x_645_ = lean_usize_dec_le(v___x_644_, v___x_643_);
if (v___x_645_ == 0)
{
return v___x_641_;
}
else
{
uint64_t v_v_646_; size_t v___x_647_; size_t v___x_648_; size_t v___x_649_; uint64_t v___x_650_; uint8_t v___x_651_; 
v_v_646_ = l_Nat_Big_low64(v___x_641_);
v___x_647_ = ((size_t)1ULL);
v___x_648_ = ((size_t)18446744073709551615ULL);
v___x_649_ = lean_usize_shift_right(v___x_648_, v___x_647_);
v___x_650_ = lean_usize_to_uint64(v___x_649_);
v___x_651_ = lean_uint64_dec_le(v_v_646_, v___x_650_);
if (v___x_651_ == 0)
{
return v___x_641_;
}
else
{
size_t v___x_652_; lean_object* v___x_653_; 
lean_dec_ref(v___x_641_);
v___x_652_ = lean_uint64_to_usize(v_v_646_);
v___x_653_ = lean_box(v___x_652_);
return v___x_653_;
}
}
}
v___jp_654_:
{
uint8_t v___x_656_; 
v___x_656_ = lean_is_scalar(v_b_637_);
if (v___x_656_ == 0)
{
v___y_639_ = v___y_655_;
v___y_640_ = v_b_637_;
goto v___jp_638_;
}
else
{
size_t v___x_657_; uint64_t v___x_658_; lean_object* v___x_659_; 
v___x_657_ = lean_unbox(v_b_637_);
lean_dec(v_b_637_);
v___x_658_ = lean_usize_to_uint64(v___x_657_);
v___x_659_ = l_Nat_Big_ofUInt64(v___x_658_);
v___y_639_ = v___y_655_;
v___y_640_ = v___x_659_;
goto v___jp_638_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftl(lean_object* v_a_664_, lean_object* v_b_665_){
_start:
{
lean_object* v___y_670_; uint8_t v___y_686_; uint8_t v___x_695_; 
v___x_695_ = lean_is_scalar(v_a_664_);
if (v___x_695_ == 0)
{
v___y_686_ = v___x_695_;
goto v___jp_685_;
}
else
{
size_t v___x_696_; size_t v___x_697_; uint8_t v___x_698_; 
v___x_696_ = lean_unbox(v_a_664_);
v___x_697_ = ((size_t)0ULL);
v___x_698_ = lean_usize_dec_eq(v___x_696_, v___x_697_);
if (v___x_698_ == 0)
{
v___y_686_ = v___x_698_;
goto v___jp_685_;
}
else
{
lean_object* v___x_699_; 
lean_dec(v_b_665_);
lean_dec(v_a_664_);
v___x_699_ = lean_box(v___x_697_);
return v___x_699_;
}
}
v___jp_666_:
{
uint8_t v___x_667_; lean_object* v___x_668_; 
v___x_667_ = 0;
v___x_668_ = lean_bignum_panic_exponent_too_big(v___x_667_);
return v___x_668_;
}
v___jp_669_:
{
size_t v___x_671_; lean_object* v___x_672_; size_t v___x_673_; size_t v___x_674_; size_t v___x_675_; uint8_t v___x_676_; 
v___x_671_ = lean_unbox(v_b_665_);
lean_dec(v_b_665_);
v___x_672_ = l_Nat_Big_shiftLeft(v___y_670_, v___x_671_);
lean_dec_ref(v___y_670_);
v___x_673_ = lean_sarray_size(v___x_672_);
v___x_674_ = ((size_t)2ULL);
v___x_675_ = lean_usize_shift_right(v___x_673_, v___x_674_);
v___x_676_ = lean_usize_dec_le(v___x_675_, v___x_674_);
if (v___x_676_ == 0)
{
return v___x_672_;
}
else
{
uint64_t v_v_677_; size_t v___x_678_; size_t v___x_679_; size_t v___x_680_; uint64_t v___x_681_; uint8_t v___x_682_; 
v_v_677_ = l_Nat_Big_low64(v___x_672_);
v___x_678_ = ((size_t)1ULL);
v___x_679_ = ((size_t)18446744073709551615ULL);
v___x_680_ = lean_usize_shift_right(v___x_679_, v___x_678_);
v___x_681_ = lean_usize_to_uint64(v___x_680_);
v___x_682_ = lean_uint64_dec_le(v_v_677_, v___x_681_);
if (v___x_682_ == 0)
{
return v___x_672_;
}
else
{
size_t v___x_683_; lean_object* v___x_684_; 
lean_dec_ref(v___x_672_);
v___x_683_ = lean_uint64_to_usize(v_v_677_);
v___x_684_ = lean_box(v___x_683_);
return v___x_684_;
}
}
}
v___jp_685_:
{
uint8_t v___x_687_; 
v___x_687_ = lean_is_scalar(v_b_665_);
if (v___x_687_ == 0)
{
lean_dec(v_b_665_);
lean_dec(v_a_664_);
goto v___jp_666_;
}
else
{
if (v___y_686_ == 0)
{
size_t v___x_688_; size_t v___x_689_; uint8_t v___x_690_; 
v___x_688_ = ((size_t)4294967295ULL);
v___x_689_ = lean_unbox(v_b_665_);
v___x_690_ = lean_usize_dec_lt(v___x_688_, v___x_689_);
if (v___x_690_ == 0)
{
uint8_t v___x_691_; 
v___x_691_ = lean_is_scalar(v_a_664_);
if (v___x_691_ == 0)
{
v___y_670_ = v_a_664_;
goto v___jp_669_;
}
else
{
size_t v___x_692_; uint64_t v___x_693_; lean_object* v___x_694_; 
v___x_692_ = lean_unbox(v_a_664_);
lean_dec(v_a_664_);
v___x_693_ = lean_usize_to_uint64(v___x_692_);
v___x_694_ = l_Nat_Big_ofUInt64(v___x_693_);
v___y_670_ = v___x_694_;
goto v___jp_669_;
}
}
else
{
lean_dec(v_b_665_);
lean_dec(v_a_664_);
goto v___jp_666_;
}
}
else
{
lean_dec(v_b_665_);
lean_dec(v_a_664_);
goto v___jp_666_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftr(lean_object* v_a_700_, lean_object* v_b_701_){
_start:
{
lean_object* v___y_703_; uint8_t v___x_718_; 
v___x_718_ = lean_is_scalar(v_b_701_);
if (v___x_718_ == 0)
{
size_t v___x_719_; lean_object* v___x_720_; 
lean_dec(v_b_701_);
lean_dec(v_a_700_);
v___x_719_ = ((size_t)0ULL);
v___x_720_ = lean_box(v___x_719_);
return v___x_720_;
}
else
{
uint8_t v___x_721_; 
v___x_721_ = lean_is_scalar(v_a_700_);
if (v___x_721_ == 0)
{
v___y_703_ = v_a_700_;
goto v___jp_702_;
}
else
{
size_t v___x_722_; uint64_t v___x_723_; lean_object* v___x_724_; 
v___x_722_ = lean_unbox(v_a_700_);
lean_dec(v_a_700_);
v___x_723_ = lean_usize_to_uint64(v___x_722_);
v___x_724_ = l_Nat_Big_ofUInt64(v___x_723_);
v___y_703_ = v___x_724_;
goto v___jp_702_;
}
}
v___jp_702_:
{
size_t v___x_704_; lean_object* v___x_705_; size_t v___x_706_; size_t v___x_707_; size_t v___x_708_; uint8_t v___x_709_; 
v___x_704_ = lean_unbox(v_b_701_);
lean_dec(v_b_701_);
v___x_705_ = l_Nat_Big_shiftRight(v___y_703_, v___x_704_);
lean_dec_ref(v___y_703_);
v___x_706_ = lean_sarray_size(v___x_705_);
v___x_707_ = ((size_t)2ULL);
v___x_708_ = lean_usize_shift_right(v___x_706_, v___x_707_);
v___x_709_ = lean_usize_dec_le(v___x_708_, v___x_707_);
if (v___x_709_ == 0)
{
return v___x_705_;
}
else
{
uint64_t v_v_710_; size_t v___x_711_; size_t v___x_712_; size_t v___x_713_; uint64_t v___x_714_; uint8_t v___x_715_; 
v_v_710_ = l_Nat_Big_low64(v___x_705_);
v___x_711_ = ((size_t)1ULL);
v___x_712_ = ((size_t)18446744073709551615ULL);
v___x_713_ = lean_usize_shift_right(v___x_712_, v___x_711_);
v___x_714_ = lean_usize_to_uint64(v___x_713_);
v___x_715_ = lean_uint64_dec_le(v_v_710_, v___x_714_);
if (v___x_715_ == 0)
{
return v___x_705_;
}
else
{
size_t v___x_716_; lean_object* v___x_717_; 
lean_dec_ref(v___x_705_);
v___x_716_ = lean_uint64_to_usize(v_v_710_);
v___x_717_ = lean_box(v___x_716_);
return v___x_717_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_pow(lean_object* v_a_725_, lean_object* v_b_726_){
_start:
{
uint8_t v___x_735_; 
v___x_735_ = lean_is_scalar(v_b_726_);
if (v___x_735_ == 0)
{
lean_dec(v_b_726_);
goto v___jp_730_;
}
else
{
size_t v___x_736_; size_t v___x_737_; size_t v___y_739_; size_t v___y_740_; lean_object* v___y_757_; lean_object* v___y_772_; uint8_t v___x_787_; 
v___x_736_ = ((size_t)4294967295ULL);
v___x_737_ = lean_unbox(v_b_726_);
lean_dec(v_b_726_);
v___x_787_ = lean_usize_dec_lt(v___x_736_, v___x_737_);
if (v___x_787_ == 0)
{
uint8_t v___x_788_; 
v___x_788_ = lean_is_scalar(v_a_725_);
if (v___x_788_ == 0)
{
v___y_772_ = v_a_725_;
goto v___jp_771_;
}
else
{
size_t v___x_789_; uint64_t v___x_790_; lean_object* v___x_791_; 
v___x_789_ = lean_unbox(v_a_725_);
lean_dec(v_a_725_);
v___x_790_ = lean_usize_to_uint64(v___x_789_);
v___x_791_ = l_Nat_Big_ofUInt64(v___x_790_);
v___y_772_ = v___x_791_;
goto v___jp_771_;
}
}
else
{
goto v___jp_730_;
}
v___jp_738_:
{
uint64_t v___x_741_; lean_object* v___x_742_; size_t v___x_743_; lean_object* v___x_744_; size_t v___x_745_; size_t v___x_746_; uint8_t v___x_747_; 
v___x_741_ = 1ULL;
v___x_742_ = l_Nat_Big_ofUInt64(v___x_741_);
v___x_743_ = lean_usize_mul(v___y_740_, v___x_737_);
v___x_744_ = l_Nat_Big_shiftLeft(v___x_742_, v___x_743_);
lean_dec_ref(v___x_742_);
v___x_745_ = lean_sarray_size(v___x_744_);
v___x_746_ = lean_usize_shift_right(v___x_745_, v___y_739_);
v___x_747_ = lean_usize_dec_le(v___x_746_, v___y_739_);
if (v___x_747_ == 0)
{
return v___x_744_;
}
else
{
uint64_t v_v_748_; size_t v___x_749_; size_t v___x_750_; size_t v___x_751_; uint64_t v___x_752_; uint8_t v___x_753_; 
v_v_748_ = l_Nat_Big_low64(v___x_744_);
v___x_749_ = ((size_t)1ULL);
v___x_750_ = ((size_t)18446744073709551615ULL);
v___x_751_ = lean_usize_shift_right(v___x_750_, v___x_749_);
v___x_752_ = lean_usize_to_uint64(v___x_751_);
v___x_753_ = lean_uint64_dec_le(v_v_748_, v___x_752_);
if (v___x_753_ == 0)
{
return v___x_744_;
}
else
{
size_t v___x_754_; lean_object* v___x_755_; 
lean_dec_ref(v___x_744_);
v___x_754_ = lean_uint64_to_usize(v_v_748_);
v___x_755_ = lean_box(v___x_754_);
return v___x_755_;
}
}
}
v___jp_756_:
{
lean_object* v___x_758_; size_t v___x_759_; size_t v___x_760_; size_t v___x_761_; uint8_t v___x_762_; 
v___x_758_ = l_Nat_Big_pow(v___y_757_, v___x_737_);
v___x_759_ = lean_sarray_size(v___x_758_);
v___x_760_ = ((size_t)2ULL);
v___x_761_ = lean_usize_shift_right(v___x_759_, v___x_760_);
v___x_762_ = lean_usize_dec_le(v___x_761_, v___x_760_);
if (v___x_762_ == 0)
{
return v___x_758_;
}
else
{
uint64_t v_v_763_; size_t v___x_764_; size_t v___x_765_; size_t v___x_766_; uint64_t v___x_767_; uint8_t v___x_768_; 
v_v_763_ = l_Nat_Big_low64(v___x_758_);
v___x_764_ = ((size_t)1ULL);
v___x_765_ = ((size_t)18446744073709551615ULL);
v___x_766_ = lean_usize_shift_right(v___x_765_, v___x_764_);
v___x_767_ = lean_usize_to_uint64(v___x_766_);
v___x_768_ = lean_uint64_dec_le(v_v_763_, v___x_767_);
if (v___x_768_ == 0)
{
return v___x_758_;
}
else
{
size_t v___x_769_; lean_object* v___x_770_; 
lean_dec_ref(v___x_758_);
v___x_769_ = lean_uint64_to_usize(v_v_763_);
v___x_770_ = lean_box(v___x_769_);
return v___x_770_;
}
}
}
v___jp_771_:
{
size_t v___x_773_; size_t v___x_774_; size_t v___x_775_; size_t v___x_776_; uint8_t v___x_777_; 
v___x_773_ = lean_sarray_size(v___y_772_);
v___x_774_ = ((size_t)2ULL);
v___x_775_ = lean_usize_shift_right(v___x_773_, v___x_774_);
v___x_776_ = ((size_t)0ULL);
v___x_777_ = lean_usize_dec_eq(v___x_775_, v___x_776_);
if (v___x_777_ == 0)
{
size_t v___x_778_; size_t v___x_779_; uint8_t v___x_780_; 
v___x_778_ = l_Nat_Big_trailingZeros(v___y_772_);
v___x_779_ = l_Nat_Big_log2(v___y_772_);
v___x_780_ = lean_usize_dec_eq(v___x_778_, v___x_779_);
if (v___x_780_ == 0)
{
v___y_757_ = v___y_772_;
goto v___jp_756_;
}
else
{
uint8_t v___x_781_; 
lean_dec_ref(v___y_772_);
v___x_781_ = lean_usize_dec_eq(v___x_779_, v___x_776_);
if (v___x_781_ == 0)
{
size_t v___x_782_; size_t v___x_783_; uint8_t v___x_784_; 
v___x_782_ = ((size_t)18446744073709551615ULL);
v___x_783_ = lean_usize_div(v___x_782_, v___x_779_);
v___x_784_ = lean_usize_dec_lt(v___x_783_, v___x_737_);
if (v___x_784_ == 0)
{
v___y_739_ = v___x_774_;
v___y_740_ = v___x_779_;
goto v___jp_738_;
}
else
{
uint8_t v___x_785_; lean_object* v___x_786_; 
v___x_785_ = 1;
v___x_786_ = lean_bignum_panic_exponent_too_big(v___x_785_);
return v___x_786_;
}
}
else
{
v___y_739_ = v___x_774_;
v___y_740_ = v___x_779_;
goto v___jp_738_;
}
}
}
else
{
v___y_757_ = v___y_772_;
goto v___jp_756_;
}
}
}
v___jp_727_:
{
uint8_t v___x_728_; lean_object* v___x_729_; 
v___x_728_ = 1;
v___x_729_ = lean_bignum_panic_exponent_too_big(v___x_728_);
return v___x_729_;
}
v___jp_730_:
{
uint8_t v___x_731_; 
v___x_731_ = lean_is_scalar(v_a_725_);
if (v___x_731_ == 0)
{
lean_dec(v_a_725_);
goto v___jp_727_;
}
else
{
size_t v___x_732_; size_t v___x_733_; uint8_t v___x_734_; 
v___x_732_ = lean_unbox(v_a_725_);
v___x_733_ = ((size_t)1ULL);
v___x_734_ = lean_usize_dec_le(v___x_732_, v___x_733_);
if (v___x_734_ == 0)
{
lean_dec(v_a_725_);
goto v___jp_727_;
}
else
{
return v_a_725_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_powmod(lean_object* v_b_792_, lean_object* v_e_793_, lean_object* v_m_794_){
_start:
{
lean_object* v___y_796_; lean_object* v___y_797_; lean_object* v___y_798_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_820_; uint8_t v___x_837_; 
v___x_837_ = lean_is_scalar(v_m_794_);
if (v___x_837_ == 0)
{
goto v___jp_830_;
}
else
{
size_t v___x_838_; size_t v___x_839_; uint8_t v___x_840_; 
v___x_838_ = lean_unbox(v_m_794_);
v___x_839_ = ((size_t)0ULL);
v___x_840_ = lean_usize_dec_eq(v___x_838_, v___x_839_);
if (v___x_840_ == 0)
{
goto v___jp_830_;
}
else
{
lean_object* v___x_841_; 
lean_dec(v_m_794_);
v___x_841_ = lean_bignum_nat_pow(v_b_792_, v_e_793_);
return v___x_841_;
}
}
v___jp_795_:
{
lean_object* v___x_799_; size_t v___x_800_; size_t v___x_801_; size_t v___x_802_; uint8_t v___x_803_; 
v___x_799_ = l_Nat_Big_powMod(v___y_797_, v___y_796_, v___y_798_);
lean_dec_ref(v___y_796_);
v___x_800_ = lean_sarray_size(v___x_799_);
v___x_801_ = ((size_t)2ULL);
v___x_802_ = lean_usize_shift_right(v___x_800_, v___x_801_);
v___x_803_ = lean_usize_dec_le(v___x_802_, v___x_801_);
if (v___x_803_ == 0)
{
return v___x_799_;
}
else
{
uint64_t v_v_804_; size_t v___x_805_; size_t v___x_806_; size_t v___x_807_; uint64_t v___x_808_; uint8_t v___x_809_; 
v_v_804_ = l_Nat_Big_low64(v___x_799_);
v___x_805_ = ((size_t)1ULL);
v___x_806_ = ((size_t)18446744073709551615ULL);
v___x_807_ = lean_usize_shift_right(v___x_806_, v___x_805_);
v___x_808_ = lean_usize_to_uint64(v___x_807_);
v___x_809_ = lean_uint64_dec_le(v_v_804_, v___x_808_);
if (v___x_809_ == 0)
{
return v___x_799_;
}
else
{
size_t v___x_810_; lean_object* v___x_811_; 
lean_dec_ref(v___x_799_);
v___x_810_ = lean_uint64_to_usize(v_v_804_);
v___x_811_ = lean_box(v___x_810_);
return v___x_811_;
}
}
}
v___jp_812_:
{
uint8_t v___x_815_; 
v___x_815_ = lean_is_scalar(v_m_794_);
if (v___x_815_ == 0)
{
v___y_796_ = v___y_814_;
v___y_797_ = v___y_813_;
v___y_798_ = v_m_794_;
goto v___jp_795_;
}
else
{
size_t v___x_816_; uint64_t v___x_817_; lean_object* v___x_818_; 
v___x_816_ = lean_unbox(v_m_794_);
lean_dec(v_m_794_);
v___x_817_ = lean_usize_to_uint64(v___x_816_);
v___x_818_ = l_Nat_Big_ofUInt64(v___x_817_);
v___y_796_ = v___y_814_;
v___y_797_ = v___y_813_;
v___y_798_ = v___x_818_;
goto v___jp_795_;
}
}
v___jp_819_:
{
uint8_t v___x_821_; 
v___x_821_ = lean_is_scalar(v_e_793_);
if (v___x_821_ == 0)
{
v___y_813_ = v___y_820_;
v___y_814_ = v_e_793_;
goto v___jp_812_;
}
else
{
size_t v___x_822_; uint64_t v___x_823_; lean_object* v___x_824_; 
v___x_822_ = lean_unbox(v_e_793_);
lean_dec(v_e_793_);
v___x_823_ = lean_usize_to_uint64(v___x_822_);
v___x_824_ = l_Nat_Big_ofUInt64(v___x_823_);
v___y_813_ = v___y_820_;
v___y_814_ = v___x_824_;
goto v___jp_812_;
}
}
v___jp_825_:
{
uint8_t v___x_826_; 
v___x_826_ = lean_is_scalar(v_b_792_);
if (v___x_826_ == 0)
{
v___y_820_ = v_b_792_;
goto v___jp_819_;
}
else
{
size_t v___x_827_; uint64_t v___x_828_; lean_object* v___x_829_; 
v___x_827_ = lean_unbox(v_b_792_);
lean_dec(v_b_792_);
v___x_828_ = lean_usize_to_uint64(v___x_827_);
v___x_829_ = l_Nat_Big_ofUInt64(v___x_828_);
v___y_820_ = v___x_829_;
goto v___jp_819_;
}
}
v___jp_830_:
{
uint8_t v___x_831_; 
v___x_831_ = lean_is_scalar(v_m_794_);
if (v___x_831_ == 0)
{
goto v___jp_825_;
}
else
{
size_t v___x_832_; size_t v___x_833_; uint8_t v___x_834_; 
v___x_832_ = lean_unbox(v_m_794_);
v___x_833_ = ((size_t)1ULL);
v___x_834_ = lean_usize_dec_eq(v___x_832_, v___x_833_);
if (v___x_834_ == 0)
{
goto v___jp_825_;
}
else
{
size_t v___x_835_; lean_object* v___x_836_; 
lean_dec(v_m_794_);
lean_dec(v_e_793_);
lean_dec(v_b_792_);
v___x_835_ = ((size_t)0ULL);
v___x_836_ = lean_box(v___x_835_);
return v___x_836_;
}
}
}
}
}
LEAN_EXPORT size_t l_Nat_Big_Runtime_gcdUSize(size_t v_a_842_, size_t v_b_843_){
_start:
{
size_t v___x_844_; uint8_t v___x_845_; 
v___x_844_ = ((size_t)0ULL);
v___x_845_ = lean_usize_dec_eq(v_b_843_, v___x_844_);
if (v___x_845_ == 0)
{
size_t v___x_846_; 
v___x_846_ = lean_usize_mod(v_a_842_, v_b_843_);
v_a_842_ = v_b_843_;
v_b_843_ = v___x_846_;
goto _start;
}
else
{
return v_a_842_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_gcdUSize___boxed(lean_object* v_a_848_, lean_object* v_b_849_){
_start:
{
size_t v_a_boxed_850_; size_t v_b_boxed_851_; size_t v_res_852_; lean_object* v_r_853_; 
v_a_boxed_850_ = lean_unbox_usize(v_a_848_);
lean_dec(v_a_848_);
v_b_boxed_851_ = lean_unbox_usize(v_b_849_);
lean_dec(v_b_849_);
v_res_852_ = l_Nat_Big_Runtime_gcdUSize(v_a_boxed_850_, v_b_boxed_851_);
v_r_853_ = lean_box_usize(v_res_852_);
return v_r_853_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_gcd(lean_object* v_a_854_, lean_object* v_b_855_){
_start:
{
lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_873_; uint8_t v___x_883_; 
v___x_883_ = lean_is_scalar(v_a_854_);
if (v___x_883_ == 0)
{
goto v___jp_878_;
}
else
{
uint8_t v___x_884_; 
v___x_884_ = lean_is_scalar(v_b_855_);
if (v___x_884_ == 0)
{
goto v___jp_878_;
}
else
{
size_t v___x_885_; size_t v___x_886_; size_t v___x_887_; lean_object* v___x_888_; 
v___x_885_ = lean_unbox(v_a_854_);
lean_dec(v_a_854_);
v___x_886_ = lean_unbox(v_b_855_);
lean_dec(v_b_855_);
v___x_887_ = l_Nat_Big_Runtime_gcdUSize(v___x_885_, v___x_886_);
v___x_888_ = lean_box(v___x_887_);
return v___x_888_;
}
}
v___jp_856_:
{
lean_object* v___x_859_; size_t v___x_860_; size_t v___x_861_; size_t v___x_862_; uint8_t v___x_863_; 
v___x_859_ = l_Nat_Big_gcd(v___y_857_, v___y_858_);
v___x_860_ = lean_sarray_size(v___x_859_);
v___x_861_ = ((size_t)2ULL);
v___x_862_ = lean_usize_shift_right(v___x_860_, v___x_861_);
v___x_863_ = lean_usize_dec_le(v___x_862_, v___x_861_);
if (v___x_863_ == 0)
{
return v___x_859_;
}
else
{
uint64_t v_v_864_; size_t v___x_865_; size_t v___x_866_; size_t v___x_867_; uint64_t v___x_868_; uint8_t v___x_869_; 
v_v_864_ = l_Nat_Big_low64(v___x_859_);
v___x_865_ = ((size_t)1ULL);
v___x_866_ = ((size_t)18446744073709551615ULL);
v___x_867_ = lean_usize_shift_right(v___x_866_, v___x_865_);
v___x_868_ = lean_usize_to_uint64(v___x_867_);
v___x_869_ = lean_uint64_dec_le(v_v_864_, v___x_868_);
if (v___x_869_ == 0)
{
return v___x_859_;
}
else
{
size_t v___x_870_; lean_object* v___x_871_; 
lean_dec_ref(v___x_859_);
v___x_870_ = lean_uint64_to_usize(v_v_864_);
v___x_871_ = lean_box(v___x_870_);
return v___x_871_;
}
}
}
v___jp_872_:
{
uint8_t v___x_874_; 
v___x_874_ = lean_is_scalar(v_b_855_);
if (v___x_874_ == 0)
{
v___y_857_ = v___y_873_;
v___y_858_ = v_b_855_;
goto v___jp_856_;
}
else
{
size_t v___x_875_; uint64_t v___x_876_; lean_object* v___x_877_; 
v___x_875_ = lean_unbox(v_b_855_);
lean_dec(v_b_855_);
v___x_876_ = lean_usize_to_uint64(v___x_875_);
v___x_877_ = l_Nat_Big_ofUInt64(v___x_876_);
v___y_857_ = v___y_873_;
v___y_858_ = v___x_877_;
goto v___jp_856_;
}
}
v___jp_878_:
{
uint8_t v___x_879_; 
v___x_879_ = lean_is_scalar(v_a_854_);
if (v___x_879_ == 0)
{
v___y_873_ = v_a_854_;
goto v___jp_872_;
}
else
{
size_t v___x_880_; uint64_t v___x_881_; lean_object* v___x_882_; 
v___x_880_ = lean_unbox(v_a_854_);
lean_dec(v_a_854_);
v___x_881_ = lean_usize_to_uint64(v___x_880_);
v___x_882_ = l_Nat_Big_ofUInt64(v___x_881_);
v___y_873_ = v___x_882_;
goto v___jp_872_;
}
}
}
}
LEAN_EXPORT size_t l_Nat_Big_Runtime_log2USize(size_t v_n_889_){
_start:
{
uint64_t v___x_890_; uint64_t v___x_891_; size_t v___x_892_; 
v___x_890_ = lean_usize_to_uint64(v_n_889_);
v___x_891_ = lean_uint64_log2(v___x_890_);
v___x_892_ = lean_uint64_to_usize(v___x_891_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_log2USize___boxed(lean_object* v_n_893_){
_start:
{
size_t v_n_boxed_894_; size_t v_res_895_; lean_object* v_r_896_; 
v_n_boxed_894_ = lean_unbox_usize(v_n_893_);
lean_dec(v_n_893_);
v_res_895_ = l_Nat_Big_Runtime_log2USize(v_n_boxed_894_);
v_r_896_ = lean_box_usize(v_res_895_);
return v_r_896_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_log2(lean_object* v_a_897_){
_start:
{
uint8_t v___x_898_; 
v___x_898_ = lean_is_scalar(v_a_897_);
if (v___x_898_ == 0)
{
size_t v___x_899_; lean_object* v___x_900_; 
v___x_899_ = l_Nat_Big_log2(v_a_897_);
lean_dec(v_a_897_);
v___x_900_ = lean_usize_to_nat(v___x_899_);
return v___x_900_;
}
else
{
size_t v___x_901_; size_t v___x_902_; lean_object* v___x_903_; 
v___x_901_ = lean_unbox(v_a_897_);
lean_dec(v_a_897_);
v___x_902_ = l_Nat_Big_Runtime_log2USize(v___x_901_);
v___x_903_ = lean_box(v___x_902_);
return v___x_903_;
}
}
}
LEAN_EXPORT size_t lean_bignum_nat_size_in_bytes(lean_object* v_a_904_){
_start:
{
uint8_t v___x_905_; 
v___x_905_ = lean_is_scalar(v_a_904_);
if (v___x_905_ == 0)
{
size_t v___x_906_; 
v___x_906_ = lean_sarray_size(v_a_904_);
lean_dec(v_a_904_);
return v___x_906_;
}
else
{
lean_object* v___x_907_; lean_object* v___x_908_; uint8_t v___x_909_; 
lean_dec(v_a_904_);
v___x_907_ = l_System_Platform_numBits;
v___x_908_ = lean_unsigned_to_nat(64u);
v___x_909_ = lean_nat_dec_eq(v___x_907_, v___x_908_);
if (v___x_909_ == 0)
{
size_t v___x_910_; 
v___x_910_ = ((size_t)4ULL);
return v___x_910_;
}
else
{
size_t v___x_911_; 
v___x_911_ = ((size_t)8ULL);
return v___x_911_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natSizeInBytes___boxed(lean_object* v_a_912_){
_start:
{
size_t v_res_913_; lean_object* v_r_914_; 
v_res_913_ = lean_bignum_nat_size_in_bytes(v_a_912_);
v_r_914_ = lean_box_usize(v_res_913_);
return v_r_914_;
}
}
LEAN_EXPORT size_t l_Nat_Big_Runtime_trailingZerosUSize(size_t v_n_915_){
_start:
{
size_t v___x_916_; size_t v___x_917_; size_t v___x_918_; size_t v___x_919_; 
v___x_916_ = ((size_t)0ULL);
v___x_917_ = lean_usize_sub(v___x_916_, v_n_915_);
v___x_918_ = lean_usize_land(v_n_915_, v___x_917_);
v___x_919_ = l_Nat_Big_Runtime_log2USize(v___x_918_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_trailingZerosUSize___boxed(lean_object* v_n_920_){
_start:
{
size_t v_n_boxed_921_; size_t v_res_922_; lean_object* v_r_923_; 
v_n_boxed_921_ = lean_unbox_usize(v_n_920_);
lean_dec(v_n_920_);
v_res_922_ = l_Nat_Big_Runtime_trailingZerosUSize(v_n_boxed_921_);
v_r_923_ = lean_box_usize(v_res_922_);
return v_r_923_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_trailing_zeros(lean_object* v_a_924_){
_start:
{
uint8_t v___x_925_; 
v___x_925_ = lean_is_scalar(v_a_924_);
if (v___x_925_ == 0)
{
size_t v___x_926_; lean_object* v___x_927_; 
v___x_926_ = l_Nat_Big_trailingZeros(v_a_924_);
lean_dec(v_a_924_);
v___x_927_ = lean_usize_to_nat(v___x_926_);
return v___x_927_;
}
else
{
size_t v___x_928_; size_t v___x_929_; size_t v___x_930_; size_t v___x_931_; size_t v___x_932_; lean_object* v___x_933_; 
v___x_928_ = lean_unbox(v_a_924_);
lean_dec(v_a_924_);
v___x_929_ = ((size_t)0ULL);
v___x_930_ = lean_usize_sub(v___x_929_, v___x_928_);
v___x_931_ = lean_usize_land(v___x_928_, v___x_930_);
v___x_932_ = l_Nat_Big_Runtime_log2USize(v___x_931_);
v___x_933_ = lean_box(v___x_932_);
return v___x_933_;
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_trailing_zeros(lean_object* v_a_934_){
_start:
{
uint32_t v___y_936_; uint8_t v___x_944_; 
v___x_944_ = lean_is_scalar(v_a_934_);
if (v___x_944_ == 0)
{
size_t v___x_945_; lean_object* v___x_946_; 
v___x_945_ = l_Nat_Big_trailingZeros(v_a_934_);
lean_dec(v_a_934_);
v___x_946_ = lean_usize_to_nat(v___x_945_);
return v___x_946_;
}
else
{
size_t v___x_947_; uint32_t v_v_948_; lean_object* v___x_949_; lean_object* v___x_950_; uint8_t v___x_951_; 
v___x_947_ = lean_unbox(v_a_934_);
lean_dec(v_a_934_);
v_v_948_ = lean_usize_to_uint32(v___x_947_);
v___x_949_ = l_System_Platform_numBits;
v___x_950_ = lean_unsigned_to_nat(64u);
v___x_951_ = lean_nat_dec_eq(v___x_949_, v___x_950_);
if (v___x_951_ == 0)
{
uint32_t v___x_952_; uint32_t v___x_953_; uint32_t v___x_954_; uint8_t v___x_955_; 
v___x_952_ = 1073741824;
v___x_953_ = lean_uint32_land(v_v_948_, v___x_952_);
v___x_954_ = 0;
v___x_955_ = lean_uint32_dec_eq(v___x_953_, v___x_954_);
if (v___x_955_ == 0)
{
uint32_t v___x_956_; uint32_t v___x_957_; 
v___x_956_ = 2147483648;
v___x_957_ = lean_uint32_lor(v_v_948_, v___x_956_);
v___y_936_ = v___x_957_;
goto v___jp_935_;
}
else
{
v___y_936_ = v_v_948_;
goto v___jp_935_;
}
}
else
{
v___y_936_ = v_v_948_;
goto v___jp_935_;
}
}
v___jp_935_:
{
uint64_t v_v_937_; uint64_t v___x_938_; uint64_t v___x_939_; uint64_t v___x_940_; uint64_t v___x_941_; size_t v___x_942_; lean_object* v___x_943_; 
v_v_937_ = lean_int32_to_int64(v___y_936_);
v___x_938_ = 0ULL;
v___x_939_ = lean_uint64_sub(v___x_938_, v_v_937_);
v___x_940_ = lean_uint64_land(v_v_937_, v___x_939_);
v___x_941_ = lean_uint64_log2(v___x_940_);
v___x_942_ = lean_uint64_to_usize(v___x_941_);
v___x_943_ = lean_box(v___x_942_);
return v___x_943_;
}
}
}
LEAN_EXPORT lean_object* lean_big_int_to_nat(lean_object* v_a_958_){
_start:
{
size_t v___x_959_; size_t v___x_960_; size_t v___x_961_; uint8_t v___x_962_; 
v___x_959_ = lean_sarray_size(v_a_958_);
v___x_960_ = ((size_t)2ULL);
v___x_961_ = lean_usize_shift_right(v___x_959_, v___x_960_);
v___x_962_ = lean_usize_dec_le(v___x_961_, v___x_960_);
if (v___x_962_ == 0)
{
return v_a_958_;
}
else
{
uint64_t v_v_963_; size_t v___x_964_; size_t v___x_965_; size_t v___x_966_; uint64_t v___x_967_; uint8_t v___x_968_; 
v_v_963_ = l_Nat_Big_low64(v_a_958_);
v___x_964_ = ((size_t)1ULL);
v___x_965_ = ((size_t)18446744073709551615ULL);
v___x_966_ = lean_usize_shift_right(v___x_965_, v___x_964_);
v___x_967_ = lean_usize_to_uint64(v___x_966_);
v___x_968_ = lean_uint64_dec_le(v_v_963_, v___x_967_);
if (v___x_968_ == 0)
{
return v_a_958_;
}
else
{
size_t v___x_969_; lean_object* v___x_970_; 
lean_dec(v_a_958_);
v___x_969_ = lean_uint64_to_usize(v_v_963_);
v___x_970_ = lean_box(v___x_969_);
return v___x_970_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intBinop(lean_object* v_f_971_, lean_object* v_a_972_, lean_object* v_b_973_){
_start:
{
lean_object* v___y_975_; uint8_t v___y_976_; uint8_t v_isNeg_977_; lean_object* v_mag_978_; lean_object* v___y_986_; uint8_t v___y_987_; uint8_t v___y_988_; uint32_t v___y_989_; uint8_t v_isNeg_999_; lean_object* v_mag_1000_; uint8_t v___x_1018_; uint32_t v___y_1020_; 
v___x_1018_ = lean_is_scalar(v_a_972_);
if (v___x_1018_ == 0)
{
size_t v___x_1029_; size_t v___x_1030_; size_t v___x_1031_; size_t v___x_1032_; uint8_t v___x_1033_; 
v___x_1029_ = lean_sarray_size(v_a_972_);
v___x_1030_ = ((size_t)3ULL);
v___x_1031_ = lean_usize_land(v___x_1029_, v___x_1030_);
v___x_1032_ = ((size_t)1ULL);
v___x_1033_ = lean_usize_dec_eq(v___x_1031_, v___x_1032_);
lean_inc(v_a_972_);
v_isNeg_999_ = v___x_1033_;
v_mag_1000_ = v_a_972_;
goto v___jp_998_;
}
else
{
size_t v___x_1034_; uint32_t v_v_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; uint8_t v___x_1038_; 
v___x_1034_ = lean_unbox(v_a_972_);
v_v_1035_ = lean_usize_to_uint32(v___x_1034_);
v___x_1036_ = l_System_Platform_numBits;
v___x_1037_ = lean_unsigned_to_nat(64u);
v___x_1038_ = lean_nat_dec_eq(v___x_1036_, v___x_1037_);
if (v___x_1038_ == 0)
{
uint32_t v___x_1039_; uint32_t v___x_1040_; uint32_t v___x_1041_; uint8_t v___x_1042_; 
v___x_1039_ = 1073741824;
v___x_1040_ = lean_uint32_land(v_v_1035_, v___x_1039_);
v___x_1041_ = 0;
v___x_1042_ = lean_uint32_dec_eq(v___x_1040_, v___x_1041_);
if (v___x_1042_ == 0)
{
uint32_t v___x_1043_; uint32_t v___x_1044_; 
v___x_1043_ = 2147483648;
v___x_1044_ = lean_uint32_lor(v_v_1035_, v___x_1043_);
v___y_1020_ = v___x_1044_;
goto v___jp_1019_;
}
else
{
v___y_1020_ = v_v_1035_;
goto v___jp_1019_;
}
}
else
{
v___y_1020_ = v_v_1035_;
goto v___jp_1019_;
}
}
v___jp_974_:
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; uint8_t v_isNeg_982_; lean_object* v_mag_983_; lean_object* v___x_984_; 
v___x_979_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_979_, 0, v___y_975_);
lean_ctor_set_uint8(v___x_979_, sizeof(void*)*1, v___y_976_);
v___x_980_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_980_, 0, v_mag_978_);
lean_ctor_set_uint8(v___x_980_, sizeof(void*)*1, v_isNeg_977_);
v___x_981_ = lean_apply_2(v_f_971_, v___x_979_, v___x_980_);
v_isNeg_982_ = lean_ctor_get_uint8(v___x_981_, sizeof(void*)*1);
v_mag_983_ = lean_ctor_get(v___x_981_, 0);
lean_inc_ref(v_mag_983_);
lean_dec_ref(v___x_981_);
v___x_984_ = l_Nat_Big_Runtime_ofIntMag(v_isNeg_982_, v_mag_983_);
return v___x_984_;
}
v___jp_985_:
{
uint64_t v___x_990_; lean_object* v___x_991_; uint64_t v___x_992_; uint8_t v___x_993_; 
v___x_990_ = lean_int32_to_int64(v___y_989_);
v___x_991_ = lean_unsigned_to_nat(0u);
v___x_992_ = lean_int64_of_nat(v___x_991_);
v___x_993_ = lean_int64_dec_lt(v___x_990_, v___x_992_);
if (v___x_993_ == 0)
{
lean_object* v___x_994_; 
v___x_994_ = l_Nat_Big_ofUInt64(v___x_990_);
v___y_975_ = v___y_986_;
v___y_976_ = v___y_988_;
v_isNeg_977_ = v___x_993_;
v_mag_978_ = v___x_994_;
goto v___jp_974_;
}
else
{
uint64_t v___x_995_; uint64_t v___x_996_; lean_object* v___x_997_; 
v___x_995_ = 0ULL;
v___x_996_ = lean_uint64_sub(v___x_995_, v___x_990_);
v___x_997_ = l_Nat_Big_ofUInt64(v___x_996_);
v___y_975_ = v___y_986_;
v___y_976_ = v___y_988_;
v_isNeg_977_ = v___y_987_;
v_mag_978_ = v___x_997_;
goto v___jp_974_;
}
}
v___jp_998_:
{
uint8_t v___x_1001_; 
v___x_1001_ = lean_is_scalar(v_b_973_);
if (v___x_1001_ == 0)
{
size_t v___x_1002_; size_t v___x_1003_; size_t v___x_1004_; size_t v___x_1005_; uint8_t v___x_1006_; 
v___x_1002_ = lean_sarray_size(v_b_973_);
v___x_1003_ = ((size_t)3ULL);
v___x_1004_ = lean_usize_land(v___x_1002_, v___x_1003_);
v___x_1005_ = ((size_t)1ULL);
v___x_1006_ = lean_usize_dec_eq(v___x_1004_, v___x_1005_);
lean_inc(v_b_973_);
v___y_975_ = v_mag_1000_;
v___y_976_ = v_isNeg_999_;
v_isNeg_977_ = v___x_1006_;
v_mag_978_ = v_b_973_;
goto v___jp_974_;
}
else
{
size_t v___x_1007_; uint32_t v_v_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; uint8_t v___x_1011_; 
v___x_1007_ = lean_unbox(v_b_973_);
v_v_1008_ = lean_usize_to_uint32(v___x_1007_);
v___x_1009_ = l_System_Platform_numBits;
v___x_1010_ = lean_unsigned_to_nat(64u);
v___x_1011_ = lean_nat_dec_eq(v___x_1009_, v___x_1010_);
if (v___x_1011_ == 0)
{
uint32_t v___x_1012_; uint32_t v___x_1013_; uint32_t v___x_1014_; uint8_t v___x_1015_; 
v___x_1012_ = 1073741824;
v___x_1013_ = lean_uint32_land(v_v_1008_, v___x_1012_);
v___x_1014_ = 0;
v___x_1015_ = lean_uint32_dec_eq(v___x_1013_, v___x_1014_);
if (v___x_1015_ == 0)
{
uint32_t v___x_1016_; uint32_t v___x_1017_; 
v___x_1016_ = 2147483648;
v___x_1017_ = lean_uint32_lor(v_v_1008_, v___x_1016_);
v___y_986_ = v_mag_1000_;
v___y_987_ = v___x_1001_;
v___y_988_ = v_isNeg_999_;
v___y_989_ = v___x_1017_;
goto v___jp_985_;
}
else
{
v___y_986_ = v_mag_1000_;
v___y_987_ = v___x_1001_;
v___y_988_ = v_isNeg_999_;
v___y_989_ = v_v_1008_;
goto v___jp_985_;
}
}
else
{
v___y_986_ = v_mag_1000_;
v___y_987_ = v___x_1001_;
v___y_988_ = v_isNeg_999_;
v___y_989_ = v_v_1008_;
goto v___jp_985_;
}
}
}
v___jp_1019_:
{
uint64_t v___x_1021_; lean_object* v___x_1022_; uint64_t v___x_1023_; uint8_t v___x_1024_; 
v___x_1021_ = lean_int32_to_int64(v___y_1020_);
v___x_1022_ = lean_unsigned_to_nat(0u);
v___x_1023_ = lean_int64_of_nat(v___x_1022_);
v___x_1024_ = lean_int64_dec_lt(v___x_1021_, v___x_1023_);
if (v___x_1024_ == 0)
{
lean_object* v___x_1025_; 
v___x_1025_ = l_Nat_Big_ofUInt64(v___x_1021_);
v_isNeg_999_ = v___x_1024_;
v_mag_1000_ = v___x_1025_;
goto v___jp_998_;
}
else
{
uint64_t v___x_1026_; uint64_t v___x_1027_; lean_object* v___x_1028_; 
v___x_1026_ = 0ULL;
v___x_1027_ = lean_uint64_sub(v___x_1026_, v___x_1021_);
v___x_1028_ = l_Nat_Big_ofUInt64(v___x_1027_);
v_isNeg_999_ = v___x_1018_;
v_mag_1000_ = v___x_1028_;
goto v___jp_998_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intBinop___boxed(lean_object* v_f_1045_, lean_object* v_a_1046_, lean_object* v_b_1047_){
_start:
{
lean_object* v_res_1048_; 
v_res_1048_ = l_Nat_Big_Runtime_intBinop(v_f_1045_, v_a_1046_, v_b_1047_);
lean_dec(v_b_1047_);
lean_dec(v_a_1046_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_neg(lean_object* v_a_1049_){
_start:
{
lean_object* v_mag_1051_; lean_object* v_mag_1055_; uint32_t v___y_1059_; uint8_t v___x_1068_; 
v___x_1068_ = lean_is_scalar(v_a_1049_);
if (v___x_1068_ == 0)
{
size_t v___x_1069_; size_t v___x_1070_; size_t v___x_1071_; size_t v___x_1072_; uint8_t v___x_1073_; 
v___x_1069_ = lean_sarray_size(v_a_1049_);
v___x_1070_ = ((size_t)3ULL);
v___x_1071_ = lean_usize_land(v___x_1069_, v___x_1070_);
v___x_1072_ = ((size_t)1ULL);
v___x_1073_ = lean_usize_dec_eq(v___x_1071_, v___x_1072_);
if (v___x_1073_ == 0)
{
v_mag_1051_ = v_a_1049_;
goto v___jp_1050_;
}
else
{
v_mag_1055_ = v_a_1049_;
goto v___jp_1054_;
}
}
else
{
size_t v___x_1074_; uint32_t v_v_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; uint8_t v___x_1078_; 
v___x_1074_ = lean_unbox(v_a_1049_);
lean_dec(v_a_1049_);
v_v_1075_ = lean_usize_to_uint32(v___x_1074_);
v___x_1076_ = l_System_Platform_numBits;
v___x_1077_ = lean_unsigned_to_nat(64u);
v___x_1078_ = lean_nat_dec_eq(v___x_1076_, v___x_1077_);
if (v___x_1078_ == 0)
{
uint32_t v___x_1079_; uint32_t v___x_1080_; uint32_t v___x_1081_; uint8_t v___x_1082_; 
v___x_1079_ = 1073741824;
v___x_1080_ = lean_uint32_land(v_v_1075_, v___x_1079_);
v___x_1081_ = 0;
v___x_1082_ = lean_uint32_dec_eq(v___x_1080_, v___x_1081_);
if (v___x_1082_ == 0)
{
uint32_t v___x_1083_; uint32_t v___x_1084_; 
v___x_1083_ = 2147483648;
v___x_1084_ = lean_uint32_lor(v_v_1075_, v___x_1083_);
v___y_1059_ = v___x_1084_;
goto v___jp_1058_;
}
else
{
v___y_1059_ = v_v_1075_;
goto v___jp_1058_;
}
}
else
{
v___y_1059_ = v_v_1075_;
goto v___jp_1058_;
}
}
v___jp_1050_:
{
uint8_t v___x_1052_; lean_object* v___x_1053_; 
v___x_1052_ = 1;
v___x_1053_ = l_Nat_Big_Runtime_ofIntMag(v___x_1052_, v_mag_1051_);
return v___x_1053_;
}
v___jp_1054_:
{
uint8_t v___x_1056_; lean_object* v___x_1057_; 
v___x_1056_ = 0;
v___x_1057_ = l_Nat_Big_Runtime_ofIntMag(v___x_1056_, v_mag_1055_);
return v___x_1057_;
}
v___jp_1058_:
{
uint64_t v___x_1060_; lean_object* v___x_1061_; uint64_t v___x_1062_; uint8_t v___x_1063_; 
v___x_1060_ = lean_int32_to_int64(v___y_1059_);
v___x_1061_ = lean_unsigned_to_nat(0u);
v___x_1062_ = lean_int64_of_nat(v___x_1061_);
v___x_1063_ = lean_int64_dec_lt(v___x_1060_, v___x_1062_);
if (v___x_1063_ == 0)
{
lean_object* v___x_1064_; 
v___x_1064_ = l_Nat_Big_ofUInt64(v___x_1060_);
v_mag_1051_ = v___x_1064_;
goto v___jp_1050_;
}
else
{
uint64_t v___x_1065_; uint64_t v___x_1066_; lean_object* v___x_1067_; 
v___x_1065_ = 0ULL;
v___x_1066_ = lean_uint64_sub(v___x_1065_, v___x_1060_);
v___x_1067_ = l_Nat_Big_ofUInt64(v___x_1066_);
v_mag_1055_ = v___x_1067_;
goto v___jp_1054_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_add(lean_object* v_a_1085_, lean_object* v_b_1086_){
_start:
{
lean_object* v___y_1088_; uint8_t v___y_1089_; uint8_t v___y_1090_; lean_object* v___y_1091_; lean_object* v___y_1102_; uint8_t v___y_1103_; lean_object* v___y_1104_; lean_object* v___y_1108_; uint8_t v___y_1109_; uint8_t v_isNeg_1110_; lean_object* v_mag_1111_; lean_object* v___y_1113_; uint8_t v___y_1114_; uint8_t v_isNeg_1115_; lean_object* v_mag_1116_; lean_object* v___y_1118_; uint8_t v___y_1119_; uint8_t v___y_1120_; uint32_t v___y_1121_; uint8_t v_isNeg_1131_; lean_object* v_mag_1132_; uint8_t v___x_1150_; uint32_t v___y_1152_; 
v___x_1150_ = lean_is_scalar(v_a_1085_);
if (v___x_1150_ == 0)
{
size_t v___x_1161_; size_t v___x_1162_; size_t v___x_1163_; size_t v___x_1164_; uint8_t v___x_1165_; 
v___x_1161_ = lean_sarray_size(v_a_1085_);
v___x_1162_ = ((size_t)3ULL);
v___x_1163_ = lean_usize_land(v___x_1161_, v___x_1162_);
v___x_1164_ = ((size_t)1ULL);
v___x_1165_ = lean_usize_dec_eq(v___x_1163_, v___x_1164_);
v_isNeg_1131_ = v___x_1165_;
v_mag_1132_ = v_a_1085_;
goto v___jp_1130_;
}
else
{
size_t v___x_1166_; uint32_t v_v_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; uint8_t v___x_1170_; 
v___x_1166_ = lean_unbox(v_a_1085_);
lean_dec(v_a_1085_);
v_v_1167_ = lean_usize_to_uint32(v___x_1166_);
v___x_1168_ = l_System_Platform_numBits;
v___x_1169_ = lean_unsigned_to_nat(64u);
v___x_1170_ = lean_nat_dec_eq(v___x_1168_, v___x_1169_);
if (v___x_1170_ == 0)
{
uint32_t v___x_1171_; uint32_t v___x_1172_; uint32_t v___x_1173_; uint8_t v___x_1174_; 
v___x_1171_ = 1073741824;
v___x_1172_ = lean_uint32_land(v_v_1167_, v___x_1171_);
v___x_1173_ = 0;
v___x_1174_ = lean_uint32_dec_eq(v___x_1172_, v___x_1173_);
if (v___x_1174_ == 0)
{
uint32_t v___x_1175_; uint32_t v___x_1176_; 
v___x_1175_ = 2147483648;
v___x_1176_ = lean_uint32_lor(v_v_1167_, v___x_1175_);
v___y_1152_ = v___x_1176_;
goto v___jp_1151_;
}
else
{
v___y_1152_ = v_v_1167_;
goto v___jp_1151_;
}
}
else
{
v___y_1152_ = v_v_1167_;
goto v___jp_1151_;
}
}
v___jp_1087_:
{
uint8_t v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; uint8_t v___x_1096_; 
v___x_1092_ = l_Nat_Big_cmp(v___y_1088_, v___y_1091_);
v___x_1093_ = lean_box(v___x_1092_);
v___x_1094_ = lean_obj_tag_nat(v___x_1093_);
lean_dec(v___x_1093_);
v___x_1095_ = lean_unsigned_to_nat(0u);
v___x_1096_ = lean_nat_dec_eq(v___x_1094_, v___x_1095_);
if (v___x_1096_ == 0)
{
lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1097_ = l_Nat_Big_sub(v___y_1088_, v___y_1091_);
lean_dec_ref(v___y_1091_);
lean_dec_ref(v___y_1088_);
v___x_1098_ = l_Nat_Big_Runtime_ofIntMag(v___y_1090_, v___x_1097_);
return v___x_1098_;
}
else
{
lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1099_ = l_Nat_Big_sub(v___y_1091_, v___y_1088_);
lean_dec_ref(v___y_1088_);
lean_dec_ref(v___y_1091_);
v___x_1100_ = l_Nat_Big_Runtime_ofIntMag(v___y_1089_, v___x_1099_);
return v___x_1100_;
}
}
v___jp_1101_:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; 
v___x_1105_ = l_Nat_Big_add(v___y_1102_, v___y_1104_);
lean_dec_ref(v___y_1104_);
lean_dec_ref(v___y_1102_);
v___x_1106_ = l_Nat_Big_Runtime_ofIntMag(v___y_1103_, v___x_1105_);
return v___x_1106_;
}
v___jp_1107_:
{
if (v___y_1109_ == 0)
{
v___y_1102_ = v___y_1108_;
v___y_1103_ = v___y_1109_;
v___y_1104_ = v_mag_1111_;
goto v___jp_1101_;
}
else
{
v___y_1088_ = v___y_1108_;
v___y_1089_ = v_isNeg_1110_;
v___y_1090_ = v___y_1109_;
v___y_1091_ = v_mag_1111_;
goto v___jp_1087_;
}
}
v___jp_1112_:
{
if (v_isNeg_1115_ == 0)
{
v___y_1108_ = v___y_1113_;
v___y_1109_ = v___y_1114_;
v_isNeg_1110_ = v_isNeg_1115_;
v_mag_1111_ = v_mag_1116_;
goto v___jp_1107_;
}
else
{
if (v___y_1114_ == 0)
{
v___y_1088_ = v___y_1113_;
v___y_1089_ = v_isNeg_1115_;
v___y_1090_ = v___y_1114_;
v___y_1091_ = v_mag_1116_;
goto v___jp_1087_;
}
else
{
v___y_1102_ = v___y_1113_;
v___y_1103_ = v___y_1114_;
v___y_1104_ = v_mag_1116_;
goto v___jp_1101_;
}
}
}
v___jp_1117_:
{
uint64_t v___x_1122_; lean_object* v___x_1123_; uint64_t v___x_1124_; uint8_t v___x_1125_; 
v___x_1122_ = lean_int32_to_int64(v___y_1121_);
v___x_1123_ = lean_unsigned_to_nat(0u);
v___x_1124_ = lean_int64_of_nat(v___x_1123_);
v___x_1125_ = lean_int64_dec_lt(v___x_1122_, v___x_1124_);
if (v___x_1125_ == 0)
{
lean_object* v___x_1126_; 
v___x_1126_ = l_Nat_Big_ofUInt64(v___x_1122_);
v___y_1108_ = v___y_1118_;
v___y_1109_ = v___y_1119_;
v_isNeg_1110_ = v___x_1125_;
v_mag_1111_ = v___x_1126_;
goto v___jp_1107_;
}
else
{
uint64_t v___x_1127_; uint64_t v___x_1128_; lean_object* v___x_1129_; 
v___x_1127_ = 0ULL;
v___x_1128_ = lean_uint64_sub(v___x_1127_, v___x_1122_);
v___x_1129_ = l_Nat_Big_ofUInt64(v___x_1128_);
v___y_1113_ = v___y_1118_;
v___y_1114_ = v___y_1119_;
v_isNeg_1115_ = v___y_1120_;
v_mag_1116_ = v___x_1129_;
goto v___jp_1112_;
}
}
v___jp_1130_:
{
uint8_t v___x_1133_; 
v___x_1133_ = lean_is_scalar(v_b_1086_);
if (v___x_1133_ == 0)
{
size_t v___x_1134_; size_t v___x_1135_; size_t v___x_1136_; size_t v___x_1137_; uint8_t v___x_1138_; 
v___x_1134_ = lean_sarray_size(v_b_1086_);
v___x_1135_ = ((size_t)3ULL);
v___x_1136_ = lean_usize_land(v___x_1134_, v___x_1135_);
v___x_1137_ = ((size_t)1ULL);
v___x_1138_ = lean_usize_dec_eq(v___x_1136_, v___x_1137_);
v___y_1113_ = v_mag_1132_;
v___y_1114_ = v_isNeg_1131_;
v_isNeg_1115_ = v___x_1138_;
v_mag_1116_ = v_b_1086_;
goto v___jp_1112_;
}
else
{
size_t v___x_1139_; uint32_t v_v_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; uint8_t v___x_1143_; 
v___x_1139_ = lean_unbox(v_b_1086_);
lean_dec(v_b_1086_);
v_v_1140_ = lean_usize_to_uint32(v___x_1139_);
v___x_1141_ = l_System_Platform_numBits;
v___x_1142_ = lean_unsigned_to_nat(64u);
v___x_1143_ = lean_nat_dec_eq(v___x_1141_, v___x_1142_);
if (v___x_1143_ == 0)
{
uint32_t v___x_1144_; uint32_t v___x_1145_; uint32_t v___x_1146_; uint8_t v___x_1147_; 
v___x_1144_ = 1073741824;
v___x_1145_ = lean_uint32_land(v_v_1140_, v___x_1144_);
v___x_1146_ = 0;
v___x_1147_ = lean_uint32_dec_eq(v___x_1145_, v___x_1146_);
if (v___x_1147_ == 0)
{
uint32_t v___x_1148_; uint32_t v___x_1149_; 
v___x_1148_ = 2147483648;
v___x_1149_ = lean_uint32_lor(v_v_1140_, v___x_1148_);
v___y_1118_ = v_mag_1132_;
v___y_1119_ = v_isNeg_1131_;
v___y_1120_ = v___x_1133_;
v___y_1121_ = v___x_1149_;
goto v___jp_1117_;
}
else
{
v___y_1118_ = v_mag_1132_;
v___y_1119_ = v_isNeg_1131_;
v___y_1120_ = v___x_1133_;
v___y_1121_ = v_v_1140_;
goto v___jp_1117_;
}
}
else
{
v___y_1118_ = v_mag_1132_;
v___y_1119_ = v_isNeg_1131_;
v___y_1120_ = v___x_1133_;
v___y_1121_ = v_v_1140_;
goto v___jp_1117_;
}
}
}
v___jp_1151_:
{
uint64_t v___x_1153_; lean_object* v___x_1154_; uint64_t v___x_1155_; uint8_t v___x_1156_; 
v___x_1153_ = lean_int32_to_int64(v___y_1152_);
v___x_1154_ = lean_unsigned_to_nat(0u);
v___x_1155_ = lean_int64_of_nat(v___x_1154_);
v___x_1156_ = lean_int64_dec_lt(v___x_1153_, v___x_1155_);
if (v___x_1156_ == 0)
{
lean_object* v___x_1157_; 
v___x_1157_ = l_Nat_Big_ofUInt64(v___x_1153_);
v_isNeg_1131_ = v___x_1156_;
v_mag_1132_ = v___x_1157_;
goto v___jp_1130_;
}
else
{
uint64_t v___x_1158_; uint64_t v___x_1159_; lean_object* v___x_1160_; 
v___x_1158_ = 0ULL;
v___x_1159_ = lean_uint64_sub(v___x_1158_, v___x_1153_);
v___x_1160_ = l_Nat_Big_ofUInt64(v___x_1159_);
v_isNeg_1131_ = v___x_1150_;
v_mag_1132_ = v___x_1160_;
goto v___jp_1130_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_sub(lean_object* v_a_1177_, lean_object* v_b_1178_){
_start:
{
uint8_t v___y_1180_; lean_object* v___y_1181_; uint8_t v___y_1182_; lean_object* v___y_1183_; lean_object* v___y_1194_; uint8_t v___y_1195_; lean_object* v___y_1196_; lean_object* v___y_1200_; uint8_t v___y_1201_; lean_object* v_mag_1202_; lean_object* v___y_1205_; uint8_t v___y_1206_; uint8_t v_isNeg_1207_; lean_object* v_mag_1208_; lean_object* v___y_1211_; uint8_t v___y_1212_; uint8_t v___y_1213_; uint32_t v___y_1214_; uint8_t v_isNeg_1224_; lean_object* v_mag_1225_; uint8_t v___x_1243_; uint32_t v___y_1245_; 
v___x_1243_ = lean_is_scalar(v_a_1177_);
if (v___x_1243_ == 0)
{
size_t v___x_1254_; size_t v___x_1255_; size_t v___x_1256_; size_t v___x_1257_; uint8_t v___x_1258_; 
v___x_1254_ = lean_sarray_size(v_a_1177_);
v___x_1255_ = ((size_t)3ULL);
v___x_1256_ = lean_usize_land(v___x_1254_, v___x_1255_);
v___x_1257_ = ((size_t)1ULL);
v___x_1258_ = lean_usize_dec_eq(v___x_1256_, v___x_1257_);
v_isNeg_1224_ = v___x_1258_;
v_mag_1225_ = v_a_1177_;
goto v___jp_1223_;
}
else
{
size_t v___x_1259_; uint32_t v_v_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; uint8_t v___x_1263_; 
v___x_1259_ = lean_unbox(v_a_1177_);
lean_dec(v_a_1177_);
v_v_1260_ = lean_usize_to_uint32(v___x_1259_);
v___x_1261_ = l_System_Platform_numBits;
v___x_1262_ = lean_unsigned_to_nat(64u);
v___x_1263_ = lean_nat_dec_eq(v___x_1261_, v___x_1262_);
if (v___x_1263_ == 0)
{
uint32_t v___x_1264_; uint32_t v___x_1265_; uint32_t v___x_1266_; uint8_t v___x_1267_; 
v___x_1264_ = 1073741824;
v___x_1265_ = lean_uint32_land(v_v_1260_, v___x_1264_);
v___x_1266_ = 0;
v___x_1267_ = lean_uint32_dec_eq(v___x_1265_, v___x_1266_);
if (v___x_1267_ == 0)
{
uint32_t v___x_1268_; uint32_t v___x_1269_; 
v___x_1268_ = 2147483648;
v___x_1269_ = lean_uint32_lor(v_v_1260_, v___x_1268_);
v___y_1245_ = v___x_1269_;
goto v___jp_1244_;
}
else
{
v___y_1245_ = v_v_1260_;
goto v___jp_1244_;
}
}
else
{
v___y_1245_ = v_v_1260_;
goto v___jp_1244_;
}
}
v___jp_1179_:
{
uint8_t v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; uint8_t v___x_1188_; 
v___x_1184_ = l_Nat_Big_cmp(v___y_1181_, v___y_1183_);
v___x_1185_ = lean_box(v___x_1184_);
v___x_1186_ = lean_obj_tag_nat(v___x_1185_);
lean_dec(v___x_1185_);
v___x_1187_ = lean_unsigned_to_nat(0u);
v___x_1188_ = lean_nat_dec_eq(v___x_1186_, v___x_1187_);
if (v___x_1188_ == 0)
{
lean_object* v___x_1189_; lean_object* v___x_1190_; 
v___x_1189_ = l_Nat_Big_sub(v___y_1181_, v___y_1183_);
lean_dec_ref(v___y_1183_);
lean_dec_ref(v___y_1181_);
v___x_1190_ = l_Nat_Big_Runtime_ofIntMag(v___y_1182_, v___x_1189_);
return v___x_1190_;
}
else
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = l_Nat_Big_sub(v___y_1183_, v___y_1181_);
lean_dec_ref(v___y_1181_);
lean_dec_ref(v___y_1183_);
v___x_1192_ = l_Nat_Big_Runtime_ofIntMag(v___y_1180_, v___x_1191_);
return v___x_1192_;
}
}
v___jp_1193_:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; 
v___x_1197_ = l_Nat_Big_add(v___y_1194_, v___y_1196_);
lean_dec_ref(v___y_1196_);
lean_dec_ref(v___y_1194_);
v___x_1198_ = l_Nat_Big_Runtime_ofIntMag(v___y_1195_, v___x_1197_);
return v___x_1198_;
}
v___jp_1199_:
{
if (v___y_1201_ == 0)
{
uint8_t v___x_1203_; 
v___x_1203_ = 1;
v___y_1180_ = v___x_1203_;
v___y_1181_ = v___y_1200_;
v___y_1182_ = v___y_1201_;
v___y_1183_ = v_mag_1202_;
goto v___jp_1179_;
}
else
{
v___y_1194_ = v___y_1200_;
v___y_1195_ = v___y_1201_;
v___y_1196_ = v_mag_1202_;
goto v___jp_1193_;
}
}
v___jp_1204_:
{
if (v_isNeg_1207_ == 0)
{
v___y_1200_ = v___y_1205_;
v___y_1201_ = v___y_1206_;
v_mag_1202_ = v_mag_1208_;
goto v___jp_1199_;
}
else
{
if (v___y_1206_ == 0)
{
v___y_1194_ = v___y_1205_;
v___y_1195_ = v___y_1206_;
v___y_1196_ = v_mag_1208_;
goto v___jp_1193_;
}
else
{
uint8_t v___x_1209_; 
v___x_1209_ = 0;
v___y_1180_ = v___x_1209_;
v___y_1181_ = v___y_1205_;
v___y_1182_ = v___y_1206_;
v___y_1183_ = v_mag_1208_;
goto v___jp_1179_;
}
}
}
v___jp_1210_:
{
uint64_t v___x_1215_; lean_object* v___x_1216_; uint64_t v___x_1217_; uint8_t v___x_1218_; 
v___x_1215_ = lean_int32_to_int64(v___y_1214_);
v___x_1216_ = lean_unsigned_to_nat(0u);
v___x_1217_ = lean_int64_of_nat(v___x_1216_);
v___x_1218_ = lean_int64_dec_lt(v___x_1215_, v___x_1217_);
if (v___x_1218_ == 0)
{
lean_object* v___x_1219_; 
v___x_1219_ = l_Nat_Big_ofUInt64(v___x_1215_);
v___y_1200_ = v___y_1211_;
v___y_1201_ = v___y_1213_;
v_mag_1202_ = v___x_1219_;
goto v___jp_1199_;
}
else
{
uint64_t v___x_1220_; uint64_t v___x_1221_; lean_object* v___x_1222_; 
v___x_1220_ = 0ULL;
v___x_1221_ = lean_uint64_sub(v___x_1220_, v___x_1215_);
v___x_1222_ = l_Nat_Big_ofUInt64(v___x_1221_);
v___y_1205_ = v___y_1211_;
v___y_1206_ = v___y_1213_;
v_isNeg_1207_ = v___y_1212_;
v_mag_1208_ = v___x_1222_;
goto v___jp_1204_;
}
}
v___jp_1223_:
{
uint8_t v___x_1226_; 
v___x_1226_ = lean_is_scalar(v_b_1178_);
if (v___x_1226_ == 0)
{
size_t v___x_1227_; size_t v___x_1228_; size_t v___x_1229_; size_t v___x_1230_; uint8_t v___x_1231_; 
v___x_1227_ = lean_sarray_size(v_b_1178_);
v___x_1228_ = ((size_t)3ULL);
v___x_1229_ = lean_usize_land(v___x_1227_, v___x_1228_);
v___x_1230_ = ((size_t)1ULL);
v___x_1231_ = lean_usize_dec_eq(v___x_1229_, v___x_1230_);
v___y_1205_ = v_mag_1225_;
v___y_1206_ = v_isNeg_1224_;
v_isNeg_1207_ = v___x_1231_;
v_mag_1208_ = v_b_1178_;
goto v___jp_1204_;
}
else
{
size_t v___x_1232_; uint32_t v_v_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; uint8_t v___x_1236_; 
v___x_1232_ = lean_unbox(v_b_1178_);
lean_dec(v_b_1178_);
v_v_1233_ = lean_usize_to_uint32(v___x_1232_);
v___x_1234_ = l_System_Platform_numBits;
v___x_1235_ = lean_unsigned_to_nat(64u);
v___x_1236_ = lean_nat_dec_eq(v___x_1234_, v___x_1235_);
if (v___x_1236_ == 0)
{
uint32_t v___x_1237_; uint32_t v___x_1238_; uint32_t v___x_1239_; uint8_t v___x_1240_; 
v___x_1237_ = 1073741824;
v___x_1238_ = lean_uint32_land(v_v_1233_, v___x_1237_);
v___x_1239_ = 0;
v___x_1240_ = lean_uint32_dec_eq(v___x_1238_, v___x_1239_);
if (v___x_1240_ == 0)
{
uint32_t v___x_1241_; uint32_t v___x_1242_; 
v___x_1241_ = 2147483648;
v___x_1242_ = lean_uint32_lor(v_v_1233_, v___x_1241_);
v___y_1211_ = v_mag_1225_;
v___y_1212_ = v___x_1226_;
v___y_1213_ = v_isNeg_1224_;
v___y_1214_ = v___x_1242_;
goto v___jp_1210_;
}
else
{
v___y_1211_ = v_mag_1225_;
v___y_1212_ = v___x_1226_;
v___y_1213_ = v_isNeg_1224_;
v___y_1214_ = v_v_1233_;
goto v___jp_1210_;
}
}
else
{
v___y_1211_ = v_mag_1225_;
v___y_1212_ = v___x_1226_;
v___y_1213_ = v_isNeg_1224_;
v___y_1214_ = v_v_1233_;
goto v___jp_1210_;
}
}
}
v___jp_1244_:
{
uint64_t v___x_1246_; lean_object* v___x_1247_; uint64_t v___x_1248_; uint8_t v___x_1249_; 
v___x_1246_ = lean_int32_to_int64(v___y_1245_);
v___x_1247_ = lean_unsigned_to_nat(0u);
v___x_1248_ = lean_int64_of_nat(v___x_1247_);
v___x_1249_ = lean_int64_dec_lt(v___x_1246_, v___x_1248_);
if (v___x_1249_ == 0)
{
lean_object* v___x_1250_; 
v___x_1250_ = l_Nat_Big_ofUInt64(v___x_1246_);
v_isNeg_1224_ = v___x_1249_;
v_mag_1225_ = v___x_1250_;
goto v___jp_1223_;
}
else
{
uint64_t v___x_1251_; uint64_t v___x_1252_; lean_object* v___x_1253_; 
v___x_1251_ = 0ULL;
v___x_1252_ = lean_uint64_sub(v___x_1251_, v___x_1246_);
v___x_1253_ = l_Nat_Big_ofUInt64(v___x_1252_);
v_isNeg_1224_ = v___x_1243_;
v_mag_1225_ = v___x_1253_;
goto v___jp_1223_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_mul(lean_object* v_a_1270_, lean_object* v_b_1271_){
_start:
{
lean_object* v___y_1273_; lean_object* v___y_1274_; uint8_t v___y_1275_; lean_object* v___y_1279_; lean_object* v___y_1280_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1287_; uint8_t v___y_1288_; lean_object* v_mag_1289_; lean_object* v___y_1291_; uint8_t v___y_1292_; uint8_t v_isNeg_1293_; lean_object* v_mag_1294_; lean_object* v___y_1296_; uint8_t v___y_1297_; uint8_t v___y_1298_; uint32_t v___y_1299_; uint8_t v_isNeg_1309_; lean_object* v_mag_1310_; uint8_t v___x_1328_; uint32_t v___y_1330_; 
v___x_1328_ = lean_is_scalar(v_a_1270_);
if (v___x_1328_ == 0)
{
size_t v___x_1339_; size_t v___x_1340_; size_t v___x_1341_; size_t v___x_1342_; uint8_t v___x_1343_; 
v___x_1339_ = lean_sarray_size(v_a_1270_);
v___x_1340_ = ((size_t)3ULL);
v___x_1341_ = lean_usize_land(v___x_1339_, v___x_1340_);
v___x_1342_ = ((size_t)1ULL);
v___x_1343_ = lean_usize_dec_eq(v___x_1341_, v___x_1342_);
v_isNeg_1309_ = v___x_1343_;
v_mag_1310_ = v_a_1270_;
goto v___jp_1308_;
}
else
{
size_t v___x_1344_; uint32_t v_v_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; uint8_t v___x_1348_; 
v___x_1344_ = lean_unbox(v_a_1270_);
lean_dec(v_a_1270_);
v_v_1345_ = lean_usize_to_uint32(v___x_1344_);
v___x_1346_ = l_System_Platform_numBits;
v___x_1347_ = lean_unsigned_to_nat(64u);
v___x_1348_ = lean_nat_dec_eq(v___x_1346_, v___x_1347_);
if (v___x_1348_ == 0)
{
uint32_t v___x_1349_; uint32_t v___x_1350_; uint32_t v___x_1351_; uint8_t v___x_1352_; 
v___x_1349_ = 1073741824;
v___x_1350_ = lean_uint32_land(v_v_1345_, v___x_1349_);
v___x_1351_ = 0;
v___x_1352_ = lean_uint32_dec_eq(v___x_1350_, v___x_1351_);
if (v___x_1352_ == 0)
{
uint32_t v___x_1353_; uint32_t v___x_1354_; 
v___x_1353_ = 2147483648;
v___x_1354_ = lean_uint32_lor(v_v_1345_, v___x_1353_);
v___y_1330_ = v___x_1354_;
goto v___jp_1329_;
}
else
{
v___y_1330_ = v_v_1345_;
goto v___jp_1329_;
}
}
else
{
v___y_1330_ = v_v_1345_;
goto v___jp_1329_;
}
}
v___jp_1272_:
{
lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1276_ = l_Nat_Big_mul(v___y_1273_, v___y_1274_);
lean_dec_ref(v___y_1274_);
lean_dec_ref(v___y_1273_);
v___x_1277_ = l_Nat_Big_Runtime_ofIntMag(v___y_1275_, v___x_1276_);
return v___x_1277_;
}
v___jp_1278_:
{
uint8_t v___x_1281_; 
v___x_1281_ = 1;
v___y_1273_ = v___y_1279_;
v___y_1274_ = v___y_1280_;
v___y_1275_ = v___x_1281_;
goto v___jp_1272_;
}
v___jp_1282_:
{
uint8_t v___x_1285_; 
v___x_1285_ = 0;
v___y_1273_ = v___y_1283_;
v___y_1274_ = v___y_1284_;
v___y_1275_ = v___x_1285_;
goto v___jp_1272_;
}
v___jp_1286_:
{
if (v___y_1288_ == 0)
{
v___y_1283_ = v___y_1287_;
v___y_1284_ = v_mag_1289_;
goto v___jp_1282_;
}
else
{
v___y_1279_ = v___y_1287_;
v___y_1280_ = v_mag_1289_;
goto v___jp_1278_;
}
}
v___jp_1290_:
{
if (v_isNeg_1293_ == 0)
{
v___y_1287_ = v___y_1291_;
v___y_1288_ = v___y_1292_;
v_mag_1289_ = v_mag_1294_;
goto v___jp_1286_;
}
else
{
if (v___y_1292_ == 0)
{
v___y_1279_ = v___y_1291_;
v___y_1280_ = v_mag_1294_;
goto v___jp_1278_;
}
else
{
v___y_1283_ = v___y_1291_;
v___y_1284_ = v_mag_1294_;
goto v___jp_1282_;
}
}
}
v___jp_1295_:
{
uint64_t v___x_1300_; lean_object* v___x_1301_; uint64_t v___x_1302_; uint8_t v___x_1303_; 
v___x_1300_ = lean_int32_to_int64(v___y_1299_);
v___x_1301_ = lean_unsigned_to_nat(0u);
v___x_1302_ = lean_int64_of_nat(v___x_1301_);
v___x_1303_ = lean_int64_dec_lt(v___x_1300_, v___x_1302_);
if (v___x_1303_ == 0)
{
lean_object* v___x_1304_; 
v___x_1304_ = l_Nat_Big_ofUInt64(v___x_1300_);
v___y_1287_ = v___y_1296_;
v___y_1288_ = v___y_1298_;
v_mag_1289_ = v___x_1304_;
goto v___jp_1286_;
}
else
{
uint64_t v___x_1305_; uint64_t v___x_1306_; lean_object* v___x_1307_; 
v___x_1305_ = 0ULL;
v___x_1306_ = lean_uint64_sub(v___x_1305_, v___x_1300_);
v___x_1307_ = l_Nat_Big_ofUInt64(v___x_1306_);
v___y_1291_ = v___y_1296_;
v___y_1292_ = v___y_1298_;
v_isNeg_1293_ = v___y_1297_;
v_mag_1294_ = v___x_1307_;
goto v___jp_1290_;
}
}
v___jp_1308_:
{
uint8_t v___x_1311_; 
v___x_1311_ = lean_is_scalar(v_b_1271_);
if (v___x_1311_ == 0)
{
size_t v___x_1312_; size_t v___x_1313_; size_t v___x_1314_; size_t v___x_1315_; uint8_t v___x_1316_; 
v___x_1312_ = lean_sarray_size(v_b_1271_);
v___x_1313_ = ((size_t)3ULL);
v___x_1314_ = lean_usize_land(v___x_1312_, v___x_1313_);
v___x_1315_ = ((size_t)1ULL);
v___x_1316_ = lean_usize_dec_eq(v___x_1314_, v___x_1315_);
v___y_1291_ = v_mag_1310_;
v___y_1292_ = v_isNeg_1309_;
v_isNeg_1293_ = v___x_1316_;
v_mag_1294_ = v_b_1271_;
goto v___jp_1290_;
}
else
{
size_t v___x_1317_; uint32_t v_v_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; uint8_t v___x_1321_; 
v___x_1317_ = lean_unbox(v_b_1271_);
lean_dec(v_b_1271_);
v_v_1318_ = lean_usize_to_uint32(v___x_1317_);
v___x_1319_ = l_System_Platform_numBits;
v___x_1320_ = lean_unsigned_to_nat(64u);
v___x_1321_ = lean_nat_dec_eq(v___x_1319_, v___x_1320_);
if (v___x_1321_ == 0)
{
uint32_t v___x_1322_; uint32_t v___x_1323_; uint32_t v___x_1324_; uint8_t v___x_1325_; 
v___x_1322_ = 1073741824;
v___x_1323_ = lean_uint32_land(v_v_1318_, v___x_1322_);
v___x_1324_ = 0;
v___x_1325_ = lean_uint32_dec_eq(v___x_1323_, v___x_1324_);
if (v___x_1325_ == 0)
{
uint32_t v___x_1326_; uint32_t v___x_1327_; 
v___x_1326_ = 2147483648;
v___x_1327_ = lean_uint32_lor(v_v_1318_, v___x_1326_);
v___y_1296_ = v_mag_1310_;
v___y_1297_ = v___x_1311_;
v___y_1298_ = v_isNeg_1309_;
v___y_1299_ = v___x_1327_;
goto v___jp_1295_;
}
else
{
v___y_1296_ = v_mag_1310_;
v___y_1297_ = v___x_1311_;
v___y_1298_ = v_isNeg_1309_;
v___y_1299_ = v_v_1318_;
goto v___jp_1295_;
}
}
else
{
v___y_1296_ = v_mag_1310_;
v___y_1297_ = v___x_1311_;
v___y_1298_ = v_isNeg_1309_;
v___y_1299_ = v_v_1318_;
goto v___jp_1295_;
}
}
}
v___jp_1329_:
{
uint64_t v___x_1331_; lean_object* v___x_1332_; uint64_t v___x_1333_; uint8_t v___x_1334_; 
v___x_1331_ = lean_int32_to_int64(v___y_1330_);
v___x_1332_ = lean_unsigned_to_nat(0u);
v___x_1333_ = lean_int64_of_nat(v___x_1332_);
v___x_1334_ = lean_int64_dec_lt(v___x_1331_, v___x_1333_);
if (v___x_1334_ == 0)
{
lean_object* v___x_1335_; 
v___x_1335_ = l_Nat_Big_ofUInt64(v___x_1331_);
v_isNeg_1309_ = v___x_1334_;
v_mag_1310_ = v___x_1335_;
goto v___jp_1308_;
}
else
{
uint64_t v___x_1336_; uint64_t v___x_1337_; lean_object* v___x_1338_; 
v___x_1336_ = 0ULL;
v___x_1337_ = lean_uint64_sub(v___x_1336_, v___x_1331_);
v___x_1338_ = l_Nat_Big_ofUInt64(v___x_1337_);
v_isNeg_1309_ = v___x_1328_;
v_mag_1310_ = v___x_1338_;
goto v___jp_1308_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_div(lean_object* v_a_1355_, lean_object* v_b_1356_){
_start:
{
lean_object* v___y_1358_; lean_object* v___y_1359_; uint8_t v___y_1360_; lean_object* v___y_1365_; lean_object* v___y_1366_; lean_object* v___y_1369_; lean_object* v___y_1370_; lean_object* v___y_1373_; uint8_t v___y_1374_; lean_object* v_mag_1375_; lean_object* v___y_1377_; uint8_t v___y_1378_; uint8_t v_isNeg_1379_; lean_object* v_mag_1380_; lean_object* v___y_1382_; uint8_t v___y_1383_; uint8_t v___y_1384_; uint32_t v___y_1385_; uint8_t v_isNeg_1395_; lean_object* v_mag_1396_; uint8_t v___x_1414_; uint32_t v___y_1416_; 
v___x_1414_ = lean_is_scalar(v_a_1355_);
if (v___x_1414_ == 0)
{
size_t v___x_1425_; size_t v___x_1426_; size_t v___x_1427_; size_t v___x_1428_; uint8_t v___x_1429_; 
v___x_1425_ = lean_sarray_size(v_a_1355_);
v___x_1426_ = ((size_t)3ULL);
v___x_1427_ = lean_usize_land(v___x_1425_, v___x_1426_);
v___x_1428_ = ((size_t)1ULL);
v___x_1429_ = lean_usize_dec_eq(v___x_1427_, v___x_1428_);
v_isNeg_1395_ = v___x_1429_;
v_mag_1396_ = v_a_1355_;
goto v___jp_1394_;
}
else
{
size_t v___x_1430_; uint32_t v_v_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; uint8_t v___x_1434_; 
v___x_1430_ = lean_unbox(v_a_1355_);
lean_dec(v_a_1355_);
v_v_1431_ = lean_usize_to_uint32(v___x_1430_);
v___x_1432_ = l_System_Platform_numBits;
v___x_1433_ = lean_unsigned_to_nat(64u);
v___x_1434_ = lean_nat_dec_eq(v___x_1432_, v___x_1433_);
if (v___x_1434_ == 0)
{
uint32_t v___x_1435_; uint32_t v___x_1436_; uint32_t v___x_1437_; uint8_t v___x_1438_; 
v___x_1435_ = 1073741824;
v___x_1436_ = lean_uint32_land(v_v_1431_, v___x_1435_);
v___x_1437_ = 0;
v___x_1438_ = lean_uint32_dec_eq(v___x_1436_, v___x_1437_);
if (v___x_1438_ == 0)
{
uint32_t v___x_1439_; uint32_t v___x_1440_; 
v___x_1439_ = 2147483648;
v___x_1440_ = lean_uint32_lor(v_v_1431_, v___x_1439_);
v___y_1416_ = v___x_1440_;
goto v___jp_1415_;
}
else
{
v___y_1416_ = v_v_1431_;
goto v___jp_1415_;
}
}
else
{
v___y_1416_ = v_v_1431_;
goto v___jp_1415_;
}
}
v___jp_1357_:
{
lean_object* v___x_1361_; lean_object* v_fst_1362_; lean_object* v___x_1363_; 
v___x_1361_ = l_Nat_Big_divMod(v___y_1359_, v___y_1358_);
v_fst_1362_ = lean_ctor_get(v___x_1361_, 0);
lean_inc(v_fst_1362_);
lean_dec_ref(v___x_1361_);
v___x_1363_ = l_Nat_Big_Runtime_ofIntMag(v___y_1360_, v_fst_1362_);
return v___x_1363_;
}
v___jp_1364_:
{
uint8_t v___x_1367_; 
v___x_1367_ = 1;
v___y_1358_ = v___y_1365_;
v___y_1359_ = v___y_1366_;
v___y_1360_ = v___x_1367_;
goto v___jp_1357_;
}
v___jp_1368_:
{
uint8_t v___x_1371_; 
v___x_1371_ = 0;
v___y_1358_ = v___y_1369_;
v___y_1359_ = v___y_1370_;
v___y_1360_ = v___x_1371_;
goto v___jp_1357_;
}
v___jp_1372_:
{
if (v___y_1374_ == 0)
{
v___y_1369_ = v_mag_1375_;
v___y_1370_ = v___y_1373_;
goto v___jp_1368_;
}
else
{
v___y_1365_ = v_mag_1375_;
v___y_1366_ = v___y_1373_;
goto v___jp_1364_;
}
}
v___jp_1376_:
{
if (v_isNeg_1379_ == 0)
{
v___y_1373_ = v___y_1377_;
v___y_1374_ = v___y_1378_;
v_mag_1375_ = v_mag_1380_;
goto v___jp_1372_;
}
else
{
if (v___y_1378_ == 0)
{
v___y_1365_ = v_mag_1380_;
v___y_1366_ = v___y_1377_;
goto v___jp_1364_;
}
else
{
v___y_1369_ = v_mag_1380_;
v___y_1370_ = v___y_1377_;
goto v___jp_1368_;
}
}
}
v___jp_1381_:
{
uint64_t v___x_1386_; lean_object* v___x_1387_; uint64_t v___x_1388_; uint8_t v___x_1389_; 
v___x_1386_ = lean_int32_to_int64(v___y_1385_);
v___x_1387_ = lean_unsigned_to_nat(0u);
v___x_1388_ = lean_int64_of_nat(v___x_1387_);
v___x_1389_ = lean_int64_dec_lt(v___x_1386_, v___x_1388_);
if (v___x_1389_ == 0)
{
lean_object* v___x_1390_; 
v___x_1390_ = l_Nat_Big_ofUInt64(v___x_1386_);
v___y_1373_ = v___y_1382_;
v___y_1374_ = v___y_1384_;
v_mag_1375_ = v___x_1390_;
goto v___jp_1372_;
}
else
{
uint64_t v___x_1391_; uint64_t v___x_1392_; lean_object* v___x_1393_; 
v___x_1391_ = 0ULL;
v___x_1392_ = lean_uint64_sub(v___x_1391_, v___x_1386_);
v___x_1393_ = l_Nat_Big_ofUInt64(v___x_1392_);
v___y_1377_ = v___y_1382_;
v___y_1378_ = v___y_1384_;
v_isNeg_1379_ = v___y_1383_;
v_mag_1380_ = v___x_1393_;
goto v___jp_1376_;
}
}
v___jp_1394_:
{
uint8_t v___x_1397_; 
v___x_1397_ = lean_is_scalar(v_b_1356_);
if (v___x_1397_ == 0)
{
size_t v___x_1398_; size_t v___x_1399_; size_t v___x_1400_; size_t v___x_1401_; uint8_t v___x_1402_; 
v___x_1398_ = lean_sarray_size(v_b_1356_);
v___x_1399_ = ((size_t)3ULL);
v___x_1400_ = lean_usize_land(v___x_1398_, v___x_1399_);
v___x_1401_ = ((size_t)1ULL);
v___x_1402_ = lean_usize_dec_eq(v___x_1400_, v___x_1401_);
v___y_1377_ = v_mag_1396_;
v___y_1378_ = v_isNeg_1395_;
v_isNeg_1379_ = v___x_1402_;
v_mag_1380_ = v_b_1356_;
goto v___jp_1376_;
}
else
{
size_t v___x_1403_; uint32_t v_v_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; uint8_t v___x_1407_; 
v___x_1403_ = lean_unbox(v_b_1356_);
lean_dec(v_b_1356_);
v_v_1404_ = lean_usize_to_uint32(v___x_1403_);
v___x_1405_ = l_System_Platform_numBits;
v___x_1406_ = lean_unsigned_to_nat(64u);
v___x_1407_ = lean_nat_dec_eq(v___x_1405_, v___x_1406_);
if (v___x_1407_ == 0)
{
uint32_t v___x_1408_; uint32_t v___x_1409_; uint32_t v___x_1410_; uint8_t v___x_1411_; 
v___x_1408_ = 1073741824;
v___x_1409_ = lean_uint32_land(v_v_1404_, v___x_1408_);
v___x_1410_ = 0;
v___x_1411_ = lean_uint32_dec_eq(v___x_1409_, v___x_1410_);
if (v___x_1411_ == 0)
{
uint32_t v___x_1412_; uint32_t v___x_1413_; 
v___x_1412_ = 2147483648;
v___x_1413_ = lean_uint32_lor(v_v_1404_, v___x_1412_);
v___y_1382_ = v_mag_1396_;
v___y_1383_ = v___x_1397_;
v___y_1384_ = v_isNeg_1395_;
v___y_1385_ = v___x_1413_;
goto v___jp_1381_;
}
else
{
v___y_1382_ = v_mag_1396_;
v___y_1383_ = v___x_1397_;
v___y_1384_ = v_isNeg_1395_;
v___y_1385_ = v_v_1404_;
goto v___jp_1381_;
}
}
else
{
v___y_1382_ = v_mag_1396_;
v___y_1383_ = v___x_1397_;
v___y_1384_ = v_isNeg_1395_;
v___y_1385_ = v_v_1404_;
goto v___jp_1381_;
}
}
}
v___jp_1415_:
{
uint64_t v___x_1417_; lean_object* v___x_1418_; uint64_t v___x_1419_; uint8_t v___x_1420_; 
v___x_1417_ = lean_int32_to_int64(v___y_1416_);
v___x_1418_ = lean_unsigned_to_nat(0u);
v___x_1419_ = lean_int64_of_nat(v___x_1418_);
v___x_1420_ = lean_int64_dec_lt(v___x_1417_, v___x_1419_);
if (v___x_1420_ == 0)
{
lean_object* v___x_1421_; 
v___x_1421_ = l_Nat_Big_ofUInt64(v___x_1417_);
v_isNeg_1395_ = v___x_1420_;
v_mag_1396_ = v___x_1421_;
goto v___jp_1394_;
}
else
{
uint64_t v___x_1422_; uint64_t v___x_1423_; lean_object* v___x_1424_; 
v___x_1422_ = 0ULL;
v___x_1423_ = lean_uint64_sub(v___x_1422_, v___x_1417_);
v___x_1424_ = l_Nat_Big_ofUInt64(v___x_1423_);
v_isNeg_1395_ = v___x_1414_;
v_mag_1396_ = v___x_1424_;
goto v___jp_1394_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_div_exact(lean_object* v_a_1441_, lean_object* v_b_1442_){
_start:
{
lean_object* v___x_1443_; 
v___x_1443_ = lean_bignum_int_big_div(v_a_1441_, v_b_1442_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_mod(lean_object* v_a_1444_, lean_object* v_b_1445_){
_start:
{
uint8_t v___y_1447_; lean_object* v___y_1448_; lean_object* v_mag_1449_; uint8_t v___y_1454_; lean_object* v___y_1455_; uint32_t v___y_1456_; uint8_t v_isNeg_1466_; lean_object* v_mag_1467_; uint8_t v___x_1480_; uint32_t v___y_1482_; 
v___x_1480_ = lean_is_scalar(v_a_1444_);
if (v___x_1480_ == 0)
{
size_t v___x_1491_; size_t v___x_1492_; size_t v___x_1493_; size_t v___x_1494_; uint8_t v___x_1495_; 
v___x_1491_ = lean_sarray_size(v_a_1444_);
v___x_1492_ = ((size_t)3ULL);
v___x_1493_ = lean_usize_land(v___x_1491_, v___x_1492_);
v___x_1494_ = ((size_t)1ULL);
v___x_1495_ = lean_usize_dec_eq(v___x_1493_, v___x_1494_);
v_isNeg_1466_ = v___x_1495_;
v_mag_1467_ = v_a_1444_;
goto v___jp_1465_;
}
else
{
size_t v___x_1496_; uint32_t v_v_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; uint8_t v___x_1500_; 
v___x_1496_ = lean_unbox(v_a_1444_);
lean_dec(v_a_1444_);
v_v_1497_ = lean_usize_to_uint32(v___x_1496_);
v___x_1498_ = l_System_Platform_numBits;
v___x_1499_ = lean_unsigned_to_nat(64u);
v___x_1500_ = lean_nat_dec_eq(v___x_1498_, v___x_1499_);
if (v___x_1500_ == 0)
{
uint32_t v___x_1501_; uint32_t v___x_1502_; uint32_t v___x_1503_; uint8_t v___x_1504_; 
v___x_1501_ = 1073741824;
v___x_1502_ = lean_uint32_land(v_v_1497_, v___x_1501_);
v___x_1503_ = 0;
v___x_1504_ = lean_uint32_dec_eq(v___x_1502_, v___x_1503_);
if (v___x_1504_ == 0)
{
uint32_t v___x_1505_; uint32_t v___x_1506_; 
v___x_1505_ = 2147483648;
v___x_1506_ = lean_uint32_lor(v_v_1497_, v___x_1505_);
v___y_1482_ = v___x_1506_;
goto v___jp_1481_;
}
else
{
v___y_1482_ = v_v_1497_;
goto v___jp_1481_;
}
}
else
{
v___y_1482_ = v_v_1497_;
goto v___jp_1481_;
}
}
v___jp_1446_:
{
lean_object* v___x_1450_; lean_object* v_snd_1451_; lean_object* v___x_1452_; 
v___x_1450_ = l_Nat_Big_divMod(v___y_1448_, v_mag_1449_);
v_snd_1451_ = lean_ctor_get(v___x_1450_, 1);
lean_inc(v_snd_1451_);
lean_dec_ref(v___x_1450_);
v___x_1452_ = l_Nat_Big_Runtime_ofIntMag(v___y_1447_, v_snd_1451_);
return v___x_1452_;
}
v___jp_1453_:
{
uint64_t v___x_1457_; lean_object* v___x_1458_; uint64_t v___x_1459_; uint8_t v___x_1460_; 
v___x_1457_ = lean_int32_to_int64(v___y_1456_);
v___x_1458_ = lean_unsigned_to_nat(0u);
v___x_1459_ = lean_int64_of_nat(v___x_1458_);
v___x_1460_ = lean_int64_dec_lt(v___x_1457_, v___x_1459_);
if (v___x_1460_ == 0)
{
lean_object* v___x_1461_; 
v___x_1461_ = l_Nat_Big_ofUInt64(v___x_1457_);
v___y_1447_ = v___y_1454_;
v___y_1448_ = v___y_1455_;
v_mag_1449_ = v___x_1461_;
goto v___jp_1446_;
}
else
{
uint64_t v___x_1462_; uint64_t v___x_1463_; lean_object* v___x_1464_; 
v___x_1462_ = 0ULL;
v___x_1463_ = lean_uint64_sub(v___x_1462_, v___x_1457_);
v___x_1464_ = l_Nat_Big_ofUInt64(v___x_1463_);
v___y_1447_ = v___y_1454_;
v___y_1448_ = v___y_1455_;
v_mag_1449_ = v___x_1464_;
goto v___jp_1446_;
}
}
v___jp_1465_:
{
uint8_t v___x_1468_; 
v___x_1468_ = lean_is_scalar(v_b_1445_);
if (v___x_1468_ == 0)
{
v___y_1447_ = v_isNeg_1466_;
v___y_1448_ = v_mag_1467_;
v_mag_1449_ = v_b_1445_;
goto v___jp_1446_;
}
else
{
size_t v___x_1469_; uint32_t v_v_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; 
v___x_1469_ = lean_unbox(v_b_1445_);
lean_dec(v_b_1445_);
v_v_1470_ = lean_usize_to_uint32(v___x_1469_);
v___x_1471_ = l_System_Platform_numBits;
v___x_1472_ = lean_unsigned_to_nat(64u);
v___x_1473_ = lean_nat_dec_eq(v___x_1471_, v___x_1472_);
if (v___x_1473_ == 0)
{
uint32_t v___x_1474_; uint32_t v___x_1475_; uint32_t v___x_1476_; uint8_t v___x_1477_; 
v___x_1474_ = 1073741824;
v___x_1475_ = lean_uint32_land(v_v_1470_, v___x_1474_);
v___x_1476_ = 0;
v___x_1477_ = lean_uint32_dec_eq(v___x_1475_, v___x_1476_);
if (v___x_1477_ == 0)
{
uint32_t v___x_1478_; uint32_t v___x_1479_; 
v___x_1478_ = 2147483648;
v___x_1479_ = lean_uint32_lor(v_v_1470_, v___x_1478_);
v___y_1454_ = v_isNeg_1466_;
v___y_1455_ = v_mag_1467_;
v___y_1456_ = v___x_1479_;
goto v___jp_1453_;
}
else
{
v___y_1454_ = v_isNeg_1466_;
v___y_1455_ = v_mag_1467_;
v___y_1456_ = v_v_1470_;
goto v___jp_1453_;
}
}
else
{
v___y_1454_ = v_isNeg_1466_;
v___y_1455_ = v_mag_1467_;
v___y_1456_ = v_v_1470_;
goto v___jp_1453_;
}
}
}
v___jp_1481_:
{
uint64_t v___x_1483_; lean_object* v___x_1484_; uint64_t v___x_1485_; uint8_t v___x_1486_; 
v___x_1483_ = lean_int32_to_int64(v___y_1482_);
v___x_1484_ = lean_unsigned_to_nat(0u);
v___x_1485_ = lean_int64_of_nat(v___x_1484_);
v___x_1486_ = lean_int64_dec_lt(v___x_1483_, v___x_1485_);
if (v___x_1486_ == 0)
{
lean_object* v___x_1487_; 
v___x_1487_ = l_Nat_Big_ofUInt64(v___x_1483_);
v_isNeg_1466_ = v___x_1486_;
v_mag_1467_ = v___x_1487_;
goto v___jp_1465_;
}
else
{
uint64_t v___x_1488_; uint64_t v___x_1489_; lean_object* v___x_1490_; 
v___x_1488_ = 0ULL;
v___x_1489_ = lean_uint64_sub(v___x_1488_, v___x_1483_);
v___x_1490_ = l_Nat_Big_ofUInt64(v___x_1489_);
v_isNeg_1466_ = v___x_1480_;
v_mag_1467_ = v___x_1490_;
goto v___jp_1465_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_ediv(lean_object* v_a_1507_, lean_object* v_b_1508_){
_start:
{
lean_object* v_fst_1510_; uint8_t v___y_1511_; lean_object* v___y_1517_; uint8_t v___y_1518_; lean_object* v___y_1522_; lean_object* v___y_1525_; uint8_t v___y_1526_; uint8_t v___y_1527_; uint8_t v___y_1528_; lean_object* v___y_1530_; uint8_t v___y_1531_; uint8_t v_isNeg_1532_; lean_object* v_mag_1533_; lean_object* v___y_1547_; uint8_t v___y_1548_; uint8_t v___y_1549_; uint32_t v___y_1550_; uint8_t v_isNeg_1560_; lean_object* v_mag_1561_; uint8_t v___x_1579_; uint32_t v___y_1581_; 
v___x_1579_ = lean_is_scalar(v_a_1507_);
if (v___x_1579_ == 0)
{
size_t v___x_1590_; size_t v___x_1591_; size_t v___x_1592_; size_t v___x_1593_; uint8_t v___x_1594_; 
v___x_1590_ = lean_sarray_size(v_a_1507_);
v___x_1591_ = ((size_t)3ULL);
v___x_1592_ = lean_usize_land(v___x_1590_, v___x_1591_);
v___x_1593_ = ((size_t)1ULL);
v___x_1594_ = lean_usize_dec_eq(v___x_1592_, v___x_1593_);
v_isNeg_1560_ = v___x_1594_;
v_mag_1561_ = v_a_1507_;
goto v___jp_1559_;
}
else
{
size_t v___x_1595_; uint32_t v_v_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; uint8_t v___x_1599_; 
v___x_1595_ = lean_unbox(v_a_1507_);
lean_dec(v_a_1507_);
v_v_1596_ = lean_usize_to_uint32(v___x_1595_);
v___x_1597_ = l_System_Platform_numBits;
v___x_1598_ = lean_unsigned_to_nat(64u);
v___x_1599_ = lean_nat_dec_eq(v___x_1597_, v___x_1598_);
if (v___x_1599_ == 0)
{
uint32_t v___x_1600_; uint32_t v___x_1601_; uint32_t v___x_1602_; uint8_t v___x_1603_; 
v___x_1600_ = 1073741824;
v___x_1601_ = lean_uint32_land(v_v_1596_, v___x_1600_);
v___x_1602_ = 0;
v___x_1603_ = lean_uint32_dec_eq(v___x_1601_, v___x_1602_);
if (v___x_1603_ == 0)
{
uint32_t v___x_1604_; uint32_t v___x_1605_; 
v___x_1604_ = 2147483648;
v___x_1605_ = lean_uint32_lor(v_v_1596_, v___x_1604_);
v___y_1581_ = v___x_1605_;
goto v___jp_1580_;
}
else
{
v___y_1581_ = v_v_1596_;
goto v___jp_1580_;
}
}
else
{
v___y_1581_ = v_v_1596_;
goto v___jp_1580_;
}
}
v___jp_1509_:
{
uint64_t v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1512_ = 1ULL;
v___x_1513_ = l_Nat_Big_ofUInt64(v___x_1512_);
v___x_1514_ = l_Nat_Big_add(v_fst_1510_, v___x_1513_);
lean_dec_ref(v___x_1513_);
lean_dec(v_fst_1510_);
v___x_1515_ = l_Nat_Big_Runtime_ofIntMag(v___y_1511_, v___x_1514_);
return v___x_1515_;
}
v___jp_1516_:
{
lean_object* v_fst_1519_; lean_object* v___x_1520_; 
v_fst_1519_ = lean_ctor_get(v___y_1517_, 0);
lean_inc(v_fst_1519_);
lean_dec_ref(v___y_1517_);
v___x_1520_ = l_Nat_Big_Runtime_ofIntMag(v___y_1518_, v_fst_1519_);
return v___x_1520_;
}
v___jp_1521_:
{
uint8_t v___x_1523_; 
v___x_1523_ = 1;
v___y_1517_ = v___y_1522_;
v___y_1518_ = v___x_1523_;
goto v___jp_1516_;
}
v___jp_1524_:
{
if (v___y_1526_ == 0)
{
if (v___y_1527_ == 0)
{
v___y_1517_ = v___y_1525_;
v___y_1518_ = v___y_1528_;
goto v___jp_1516_;
}
else
{
v___y_1522_ = v___y_1525_;
goto v___jp_1521_;
}
}
else
{
if (v___y_1527_ == 0)
{
v___y_1522_ = v___y_1525_;
goto v___jp_1521_;
}
else
{
v___y_1517_ = v___y_1525_;
v___y_1518_ = v___y_1528_;
goto v___jp_1516_;
}
}
}
v___jp_1529_:
{
size_t v___x_1534_; size_t v___x_1535_; size_t v___x_1536_; size_t v___x_1537_; uint8_t v___x_1538_; 
v___x_1534_ = lean_sarray_size(v_mag_1533_);
v___x_1535_ = ((size_t)2ULL);
v___x_1536_ = lean_usize_shift_right(v___x_1534_, v___x_1535_);
v___x_1537_ = ((size_t)0ULL);
v___x_1538_ = lean_usize_dec_eq(v___x_1536_, v___x_1537_);
if (v___x_1538_ == 0)
{
lean_object* v_p_1539_; 
v_p_1539_ = l_Nat_Big_divMod(v___y_1530_, v_mag_1533_);
if (v___y_1531_ == 0)
{
v___y_1525_ = v_p_1539_;
v___y_1526_ = v_isNeg_1532_;
v___y_1527_ = v___y_1531_;
v___y_1528_ = v___x_1538_;
goto v___jp_1524_;
}
else
{
lean_object* v_fst_1540_; lean_object* v_snd_1541_; size_t v___x_1542_; size_t v___x_1543_; uint8_t v___x_1544_; 
v_fst_1540_ = lean_ctor_get(v_p_1539_, 0);
v_snd_1541_ = lean_ctor_get(v_p_1539_, 1);
v___x_1542_ = lean_sarray_size(v_snd_1541_);
v___x_1543_ = lean_usize_shift_right(v___x_1542_, v___x_1535_);
v___x_1544_ = lean_usize_dec_eq(v___x_1543_, v___x_1537_);
if (v___x_1544_ == 0)
{
lean_inc(v_fst_1540_);
lean_dec_ref(v_p_1539_);
if (v_isNeg_1532_ == 0)
{
v_fst_1510_ = v_fst_1540_;
v___y_1511_ = v___y_1531_;
goto v___jp_1509_;
}
else
{
v_fst_1510_ = v_fst_1540_;
v___y_1511_ = v___x_1538_;
goto v___jp_1509_;
}
}
else
{
v___y_1525_ = v_p_1539_;
v___y_1526_ = v_isNeg_1532_;
v___y_1527_ = v___y_1531_;
v___y_1528_ = v___x_1538_;
goto v___jp_1524_;
}
}
}
else
{
lean_object* v___x_1545_; 
lean_dec_ref(v___y_1530_);
v___x_1545_ = l_Nat_Big_Runtime_ofIntMag(v_isNeg_1532_, v_mag_1533_);
return v___x_1545_;
}
}
v___jp_1546_:
{
uint64_t v___x_1551_; lean_object* v___x_1552_; uint64_t v___x_1553_; uint8_t v___x_1554_; 
v___x_1551_ = lean_int32_to_int64(v___y_1550_);
v___x_1552_ = lean_unsigned_to_nat(0u);
v___x_1553_ = lean_int64_of_nat(v___x_1552_);
v___x_1554_ = lean_int64_dec_lt(v___x_1551_, v___x_1553_);
if (v___x_1554_ == 0)
{
lean_object* v___x_1555_; 
v___x_1555_ = l_Nat_Big_ofUInt64(v___x_1551_);
v___y_1530_ = v___y_1547_;
v___y_1531_ = v___y_1549_;
v_isNeg_1532_ = v___x_1554_;
v_mag_1533_ = v___x_1555_;
goto v___jp_1529_;
}
else
{
uint64_t v___x_1556_; uint64_t v___x_1557_; lean_object* v___x_1558_; 
v___x_1556_ = 0ULL;
v___x_1557_ = lean_uint64_sub(v___x_1556_, v___x_1551_);
v___x_1558_ = l_Nat_Big_ofUInt64(v___x_1557_);
v___y_1530_ = v___y_1547_;
v___y_1531_ = v___y_1549_;
v_isNeg_1532_ = v___y_1548_;
v_mag_1533_ = v___x_1558_;
goto v___jp_1529_;
}
}
v___jp_1559_:
{
uint8_t v___x_1562_; 
v___x_1562_ = lean_is_scalar(v_b_1508_);
if (v___x_1562_ == 0)
{
size_t v___x_1563_; size_t v___x_1564_; size_t v___x_1565_; size_t v___x_1566_; uint8_t v___x_1567_; 
v___x_1563_ = lean_sarray_size(v_b_1508_);
v___x_1564_ = ((size_t)3ULL);
v___x_1565_ = lean_usize_land(v___x_1563_, v___x_1564_);
v___x_1566_ = ((size_t)1ULL);
v___x_1567_ = lean_usize_dec_eq(v___x_1565_, v___x_1566_);
v___y_1530_ = v_mag_1561_;
v___y_1531_ = v_isNeg_1560_;
v_isNeg_1532_ = v___x_1567_;
v_mag_1533_ = v_b_1508_;
goto v___jp_1529_;
}
else
{
size_t v___x_1568_; uint32_t v_v_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; uint8_t v___x_1572_; 
v___x_1568_ = lean_unbox(v_b_1508_);
lean_dec(v_b_1508_);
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
v___y_1547_ = v_mag_1561_;
v___y_1548_ = v___x_1562_;
v___y_1549_ = v_isNeg_1560_;
v___y_1550_ = v___x_1578_;
goto v___jp_1546_;
}
else
{
v___y_1547_ = v_mag_1561_;
v___y_1548_ = v___x_1562_;
v___y_1549_ = v_isNeg_1560_;
v___y_1550_ = v_v_1569_;
goto v___jp_1546_;
}
}
else
{
v___y_1547_ = v_mag_1561_;
v___y_1548_ = v___x_1562_;
v___y_1549_ = v_isNeg_1560_;
v___y_1550_ = v_v_1569_;
goto v___jp_1546_;
}
}
}
v___jp_1580_:
{
uint64_t v___x_1582_; lean_object* v___x_1583_; uint64_t v___x_1584_; uint8_t v___x_1585_; 
v___x_1582_ = lean_int32_to_int64(v___y_1581_);
v___x_1583_ = lean_unsigned_to_nat(0u);
v___x_1584_ = lean_int64_of_nat(v___x_1583_);
v___x_1585_ = lean_int64_dec_lt(v___x_1582_, v___x_1584_);
if (v___x_1585_ == 0)
{
lean_object* v___x_1586_; 
v___x_1586_ = l_Nat_Big_ofUInt64(v___x_1582_);
v_isNeg_1560_ = v___x_1585_;
v_mag_1561_ = v___x_1586_;
goto v___jp_1559_;
}
else
{
uint64_t v___x_1587_; uint64_t v___x_1588_; lean_object* v___x_1589_; 
v___x_1587_ = 0ULL;
v___x_1588_ = lean_uint64_sub(v___x_1587_, v___x_1582_);
v___x_1589_ = l_Nat_Big_ofUInt64(v___x_1588_);
v_isNeg_1560_ = v___x_1579_;
v_mag_1561_ = v___x_1589_;
goto v___jp_1559_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_emod(lean_object* v_a_1606_, lean_object* v_b_1607_){
_start:
{
lean_object* v___y_1609_; uint8_t v___y_1610_; lean_object* v_mag_1611_; lean_object* v___y_1629_; uint8_t v___y_1630_; uint32_t v___y_1631_; uint8_t v_isNeg_1641_; lean_object* v_mag_1642_; uint8_t v___x_1655_; uint32_t v___y_1657_; 
v___x_1655_ = lean_is_scalar(v_a_1606_);
if (v___x_1655_ == 0)
{
size_t v___x_1666_; size_t v___x_1667_; size_t v___x_1668_; size_t v___x_1669_; uint8_t v___x_1670_; 
v___x_1666_ = lean_sarray_size(v_a_1606_);
v___x_1667_ = ((size_t)3ULL);
v___x_1668_ = lean_usize_land(v___x_1666_, v___x_1667_);
v___x_1669_ = ((size_t)1ULL);
v___x_1670_ = lean_usize_dec_eq(v___x_1668_, v___x_1669_);
v_isNeg_1641_ = v___x_1670_;
v_mag_1642_ = v_a_1606_;
goto v___jp_1640_;
}
else
{
size_t v___x_1671_; uint32_t v_v_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; uint8_t v___x_1675_; 
v___x_1671_ = lean_unbox(v_a_1606_);
lean_dec(v_a_1606_);
v_v_1672_ = lean_usize_to_uint32(v___x_1671_);
v___x_1673_ = l_System_Platform_numBits;
v___x_1674_ = lean_unsigned_to_nat(64u);
v___x_1675_ = lean_nat_dec_eq(v___x_1673_, v___x_1674_);
if (v___x_1675_ == 0)
{
uint32_t v___x_1676_; uint32_t v___x_1677_; uint32_t v___x_1678_; uint8_t v___x_1679_; 
v___x_1676_ = 1073741824;
v___x_1677_ = lean_uint32_land(v_v_1672_, v___x_1676_);
v___x_1678_ = 0;
v___x_1679_ = lean_uint32_dec_eq(v___x_1677_, v___x_1678_);
if (v___x_1679_ == 0)
{
uint32_t v___x_1680_; uint32_t v___x_1681_; 
v___x_1680_ = 2147483648;
v___x_1681_ = lean_uint32_lor(v_v_1672_, v___x_1680_);
v___y_1657_ = v___x_1681_;
goto v___jp_1656_;
}
else
{
v___y_1657_ = v_v_1672_;
goto v___jp_1656_;
}
}
else
{
v___y_1657_ = v_v_1672_;
goto v___jp_1656_;
}
}
v___jp_1608_:
{
size_t v___x_1612_; size_t v___x_1613_; size_t v___x_1614_; size_t v___x_1615_; uint8_t v___x_1616_; 
v___x_1612_ = lean_sarray_size(v_mag_1611_);
v___x_1613_ = ((size_t)2ULL);
v___x_1614_ = lean_usize_shift_right(v___x_1612_, v___x_1613_);
v___x_1615_ = ((size_t)0ULL);
v___x_1616_ = lean_usize_dec_eq(v___x_1614_, v___x_1615_);
if (v___x_1616_ == 0)
{
lean_object* v___x_1617_; 
lean_inc_ref(v_mag_1611_);
v___x_1617_ = l_Nat_Big_divMod(v___y_1609_, v_mag_1611_);
if (v___y_1610_ == 0)
{
lean_object* v_snd_1618_; lean_object* v___x_1619_; 
lean_dec_ref(v_mag_1611_);
v_snd_1618_ = lean_ctor_get(v___x_1617_, 1);
lean_inc(v_snd_1618_);
lean_dec_ref(v___x_1617_);
v___x_1619_ = l_Nat_Big_Runtime_ofIntMag(v___x_1616_, v_snd_1618_);
return v___x_1619_;
}
else
{
lean_object* v_snd_1620_; size_t v___x_1621_; size_t v___x_1622_; uint8_t v___x_1623_; 
v_snd_1620_ = lean_ctor_get(v___x_1617_, 1);
lean_inc(v_snd_1620_);
lean_dec_ref(v___x_1617_);
v___x_1621_ = lean_sarray_size(v_snd_1620_);
v___x_1622_ = lean_usize_shift_right(v___x_1621_, v___x_1613_);
v___x_1623_ = lean_usize_dec_eq(v___x_1622_, v___x_1615_);
if (v___x_1623_ == 0)
{
lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1624_ = l_Nat_Big_sub(v_mag_1611_, v_snd_1620_);
lean_dec(v_snd_1620_);
lean_dec_ref(v_mag_1611_);
v___x_1625_ = l_Nat_Big_Runtime_ofIntMag(v___x_1616_, v___x_1624_);
return v___x_1625_;
}
else
{
lean_object* v___x_1626_; 
lean_dec_ref(v_mag_1611_);
v___x_1626_ = l_Nat_Big_Runtime_ofIntMag(v___x_1616_, v_snd_1620_);
return v___x_1626_;
}
}
}
else
{
lean_object* v___x_1627_; 
lean_dec_ref(v_mag_1611_);
v___x_1627_ = l_Nat_Big_Runtime_ofIntMag(v___y_1610_, v___y_1609_);
return v___x_1627_;
}
}
v___jp_1628_:
{
uint64_t v___x_1632_; lean_object* v___x_1633_; uint64_t v___x_1634_; uint8_t v___x_1635_; 
v___x_1632_ = lean_int32_to_int64(v___y_1631_);
v___x_1633_ = lean_unsigned_to_nat(0u);
v___x_1634_ = lean_int64_of_nat(v___x_1633_);
v___x_1635_ = lean_int64_dec_lt(v___x_1632_, v___x_1634_);
if (v___x_1635_ == 0)
{
lean_object* v___x_1636_; 
v___x_1636_ = l_Nat_Big_ofUInt64(v___x_1632_);
v___y_1609_ = v___y_1629_;
v___y_1610_ = v___y_1630_;
v_mag_1611_ = v___x_1636_;
goto v___jp_1608_;
}
else
{
uint64_t v___x_1637_; uint64_t v___x_1638_; lean_object* v___x_1639_; 
v___x_1637_ = 0ULL;
v___x_1638_ = lean_uint64_sub(v___x_1637_, v___x_1632_);
v___x_1639_ = l_Nat_Big_ofUInt64(v___x_1638_);
v___y_1609_ = v___y_1629_;
v___y_1610_ = v___y_1630_;
v_mag_1611_ = v___x_1639_;
goto v___jp_1608_;
}
}
v___jp_1640_:
{
uint8_t v___x_1643_; 
v___x_1643_ = lean_is_scalar(v_b_1607_);
if (v___x_1643_ == 0)
{
v___y_1609_ = v_mag_1642_;
v___y_1610_ = v_isNeg_1641_;
v_mag_1611_ = v_b_1607_;
goto v___jp_1608_;
}
else
{
size_t v___x_1644_; uint32_t v_v_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
v___x_1644_ = lean_unbox(v_b_1607_);
lean_dec(v_b_1607_);
v_v_1645_ = lean_usize_to_uint32(v___x_1644_);
v___x_1646_ = l_System_Platform_numBits;
v___x_1647_ = lean_unsigned_to_nat(64u);
v___x_1648_ = lean_nat_dec_eq(v___x_1646_, v___x_1647_);
if (v___x_1648_ == 0)
{
uint32_t v___x_1649_; uint32_t v___x_1650_; uint32_t v___x_1651_; uint8_t v___x_1652_; 
v___x_1649_ = 1073741824;
v___x_1650_ = lean_uint32_land(v_v_1645_, v___x_1649_);
v___x_1651_ = 0;
v___x_1652_ = lean_uint32_dec_eq(v___x_1650_, v___x_1651_);
if (v___x_1652_ == 0)
{
uint32_t v___x_1653_; uint32_t v___x_1654_; 
v___x_1653_ = 2147483648;
v___x_1654_ = lean_uint32_lor(v_v_1645_, v___x_1653_);
v___y_1629_ = v_mag_1642_;
v___y_1630_ = v_isNeg_1641_;
v___y_1631_ = v___x_1654_;
goto v___jp_1628_;
}
else
{
v___y_1629_ = v_mag_1642_;
v___y_1630_ = v_isNeg_1641_;
v___y_1631_ = v_v_1645_;
goto v___jp_1628_;
}
}
else
{
v___y_1629_ = v_mag_1642_;
v___y_1630_ = v_isNeg_1641_;
v___y_1631_ = v_v_1645_;
goto v___jp_1628_;
}
}
}
v___jp_1656_:
{
uint64_t v___x_1658_; lean_object* v___x_1659_; uint64_t v___x_1660_; uint8_t v___x_1661_; 
v___x_1658_ = lean_int32_to_int64(v___y_1657_);
v___x_1659_ = lean_unsigned_to_nat(0u);
v___x_1660_ = lean_int64_of_nat(v___x_1659_);
v___x_1661_ = lean_int64_dec_lt(v___x_1658_, v___x_1660_);
if (v___x_1661_ == 0)
{
lean_object* v___x_1662_; 
v___x_1662_ = l_Nat_Big_ofUInt64(v___x_1658_);
v_isNeg_1641_ = v___x_1661_;
v_mag_1642_ = v___x_1662_;
goto v___jp_1640_;
}
else
{
uint64_t v___x_1663_; uint64_t v___x_1664_; lean_object* v___x_1665_; 
v___x_1663_ = 0ULL;
v___x_1664_ = lean_uint64_sub(v___x_1663_, v___x_1658_);
v___x_1665_ = l_Nat_Big_ofUInt64(v___x_1664_);
v_isNeg_1641_ = v___x_1655_;
v_mag_1642_ = v___x_1665_;
goto v___jp_1640_;
}
}
}
}
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_intCmp(lean_object* v_a_1682_, lean_object* v_b_1683_){
_start:
{
uint8_t v___y_1685_; uint8_t v___y_1689_; lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1702_; uint8_t v___y_1703_; lean_object* v_mag_1704_; lean_object* v___y_1707_; uint8_t v___y_1708_; uint8_t v_isNeg_1709_; lean_object* v_mag_1710_; uint8_t v___y_1713_; lean_object* v___y_1714_; uint8_t v___y_1715_; uint32_t v___y_1716_; uint8_t v_isNeg_1726_; lean_object* v_mag_1727_; uint8_t v___x_1745_; uint32_t v___y_1747_; 
v___x_1745_ = lean_is_scalar(v_a_1682_);
if (v___x_1745_ == 0)
{
size_t v___x_1756_; size_t v___x_1757_; size_t v___x_1758_; size_t v___x_1759_; uint8_t v___x_1760_; 
v___x_1756_ = lean_sarray_size(v_a_1682_);
v___x_1757_ = ((size_t)3ULL);
v___x_1758_ = lean_usize_land(v___x_1756_, v___x_1757_);
v___x_1759_ = ((size_t)1ULL);
v___x_1760_ = lean_usize_dec_eq(v___x_1758_, v___x_1759_);
lean_inc(v_a_1682_);
v_isNeg_1726_ = v___x_1760_;
v_mag_1727_ = v_a_1682_;
goto v___jp_1725_;
}
else
{
size_t v___x_1761_; uint32_t v_v_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; uint8_t v___x_1765_; 
v___x_1761_ = lean_unbox(v_a_1682_);
v_v_1762_ = lean_usize_to_uint32(v___x_1761_);
v___x_1763_ = l_System_Platform_numBits;
v___x_1764_ = lean_unsigned_to_nat(64u);
v___x_1765_ = lean_nat_dec_eq(v___x_1763_, v___x_1764_);
if (v___x_1765_ == 0)
{
uint32_t v___x_1766_; uint32_t v___x_1767_; uint32_t v___x_1768_; uint8_t v___x_1769_; 
v___x_1766_ = 1073741824;
v___x_1767_ = lean_uint32_land(v_v_1762_, v___x_1766_);
v___x_1768_ = 0;
v___x_1769_ = lean_uint32_dec_eq(v___x_1767_, v___x_1768_);
if (v___x_1769_ == 0)
{
uint32_t v___x_1770_; uint32_t v___x_1771_; 
v___x_1770_ = 2147483648;
v___x_1771_ = lean_uint32_lor(v_v_1762_, v___x_1770_);
v___y_1747_ = v___x_1771_;
goto v___jp_1746_;
}
else
{
v___y_1747_ = v_v_1762_;
goto v___jp_1746_;
}
}
else
{
v___y_1747_ = v_v_1762_;
goto v___jp_1746_;
}
}
v___jp_1684_:
{
if (v___y_1685_ == 0)
{
uint8_t v___x_1686_; 
v___x_1686_ = 2;
return v___x_1686_;
}
else
{
uint8_t v___x_1687_; 
v___x_1687_ = 0;
return v___x_1687_;
}
}
v___jp_1688_:
{
size_t v___x_1692_; size_t v___x_1693_; size_t v___x_1694_; size_t v___x_1695_; uint8_t v___x_1696_; 
v___x_1692_ = lean_sarray_size(v___y_1690_);
lean_dec_ref(v___y_1690_);
v___x_1693_ = ((size_t)2ULL);
v___x_1694_ = lean_usize_shift_right(v___x_1692_, v___x_1693_);
v___x_1695_ = ((size_t)0ULL);
v___x_1696_ = lean_usize_dec_eq(v___x_1694_, v___x_1695_);
if (v___x_1696_ == 0)
{
lean_dec_ref(v___y_1691_);
v___y_1685_ = v___y_1689_;
goto v___jp_1684_;
}
else
{
size_t v___x_1697_; size_t v___x_1698_; uint8_t v___x_1699_; 
v___x_1697_ = lean_sarray_size(v___y_1691_);
lean_dec_ref(v___y_1691_);
v___x_1698_ = lean_usize_shift_right(v___x_1697_, v___x_1693_);
v___x_1699_ = lean_usize_dec_eq(v___x_1698_, v___x_1695_);
if (v___x_1699_ == 0)
{
v___y_1685_ = v___y_1689_;
goto v___jp_1684_;
}
else
{
uint8_t v___x_1700_; 
v___x_1700_ = 1;
return v___x_1700_;
}
}
}
v___jp_1701_:
{
if (v___y_1703_ == 0)
{
uint8_t v___x_1705_; 
v___x_1705_ = l_Nat_Big_cmp(v___y_1702_, v_mag_1704_);
lean_dec_ref(v_mag_1704_);
lean_dec_ref(v___y_1702_);
return v___x_1705_;
}
else
{
v___y_1689_ = v___y_1703_;
v___y_1690_ = v___y_1702_;
v___y_1691_ = v_mag_1704_;
goto v___jp_1688_;
}
}
v___jp_1706_:
{
if (v_isNeg_1709_ == 0)
{
v___y_1702_ = v___y_1707_;
v___y_1703_ = v___y_1708_;
v_mag_1704_ = v_mag_1710_;
goto v___jp_1701_;
}
else
{
if (v___y_1708_ == 0)
{
v___y_1689_ = v___y_1708_;
v___y_1690_ = v___y_1707_;
v___y_1691_ = v_mag_1710_;
goto v___jp_1688_;
}
else
{
uint8_t v___x_1711_; 
v___x_1711_ = l_Nat_Big_cmp(v_mag_1710_, v___y_1707_);
lean_dec_ref(v___y_1707_);
lean_dec_ref(v_mag_1710_);
return v___x_1711_;
}
}
}
v___jp_1712_:
{
uint64_t v___x_1717_; lean_object* v___x_1718_; uint64_t v___x_1719_; uint8_t v___x_1720_; 
v___x_1717_ = lean_int32_to_int64(v___y_1716_);
v___x_1718_ = lean_unsigned_to_nat(0u);
v___x_1719_ = lean_int64_of_nat(v___x_1718_);
v___x_1720_ = lean_int64_dec_lt(v___x_1717_, v___x_1719_);
if (v___x_1720_ == 0)
{
lean_object* v___x_1721_; 
v___x_1721_ = l_Nat_Big_ofUInt64(v___x_1717_);
v___y_1702_ = v___y_1714_;
v___y_1703_ = v___y_1713_;
v_mag_1704_ = v___x_1721_;
goto v___jp_1701_;
}
else
{
uint64_t v___x_1722_; uint64_t v___x_1723_; lean_object* v___x_1724_; 
v___x_1722_ = 0ULL;
v___x_1723_ = lean_uint64_sub(v___x_1722_, v___x_1717_);
v___x_1724_ = l_Nat_Big_ofUInt64(v___x_1723_);
v___y_1707_ = v___y_1714_;
v___y_1708_ = v___y_1713_;
v_isNeg_1709_ = v___y_1715_;
v_mag_1710_ = v___x_1724_;
goto v___jp_1706_;
}
}
v___jp_1725_:
{
uint8_t v___x_1728_; 
v___x_1728_ = lean_is_scalar(v_b_1683_);
if (v___x_1728_ == 0)
{
size_t v___x_1729_; size_t v___x_1730_; size_t v___x_1731_; size_t v___x_1732_; uint8_t v___x_1733_; 
v___x_1729_ = lean_sarray_size(v_b_1683_);
v___x_1730_ = ((size_t)3ULL);
v___x_1731_ = lean_usize_land(v___x_1729_, v___x_1730_);
v___x_1732_ = ((size_t)1ULL);
v___x_1733_ = lean_usize_dec_eq(v___x_1731_, v___x_1732_);
lean_inc(v_b_1683_);
v___y_1707_ = v_mag_1727_;
v___y_1708_ = v_isNeg_1726_;
v_isNeg_1709_ = v___x_1733_;
v_mag_1710_ = v_b_1683_;
goto v___jp_1706_;
}
else
{
size_t v___x_1734_; uint32_t v_v_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; uint8_t v___x_1738_; 
v___x_1734_ = lean_unbox(v_b_1683_);
v_v_1735_ = lean_usize_to_uint32(v___x_1734_);
v___x_1736_ = l_System_Platform_numBits;
v___x_1737_ = lean_unsigned_to_nat(64u);
v___x_1738_ = lean_nat_dec_eq(v___x_1736_, v___x_1737_);
if (v___x_1738_ == 0)
{
uint32_t v___x_1739_; uint32_t v___x_1740_; uint32_t v___x_1741_; uint8_t v___x_1742_; 
v___x_1739_ = 1073741824;
v___x_1740_ = lean_uint32_land(v_v_1735_, v___x_1739_);
v___x_1741_ = 0;
v___x_1742_ = lean_uint32_dec_eq(v___x_1740_, v___x_1741_);
if (v___x_1742_ == 0)
{
uint32_t v___x_1743_; uint32_t v___x_1744_; 
v___x_1743_ = 2147483648;
v___x_1744_ = lean_uint32_lor(v_v_1735_, v___x_1743_);
v___y_1713_ = v_isNeg_1726_;
v___y_1714_ = v_mag_1727_;
v___y_1715_ = v___x_1728_;
v___y_1716_ = v___x_1744_;
goto v___jp_1712_;
}
else
{
v___y_1713_ = v_isNeg_1726_;
v___y_1714_ = v_mag_1727_;
v___y_1715_ = v___x_1728_;
v___y_1716_ = v_v_1735_;
goto v___jp_1712_;
}
}
else
{
v___y_1713_ = v_isNeg_1726_;
v___y_1714_ = v_mag_1727_;
v___y_1715_ = v___x_1728_;
v___y_1716_ = v_v_1735_;
goto v___jp_1712_;
}
}
}
v___jp_1746_:
{
uint64_t v___x_1748_; lean_object* v___x_1749_; uint64_t v___x_1750_; uint8_t v___x_1751_; 
v___x_1748_ = lean_int32_to_int64(v___y_1747_);
v___x_1749_ = lean_unsigned_to_nat(0u);
v___x_1750_ = lean_int64_of_nat(v___x_1749_);
v___x_1751_ = lean_int64_dec_lt(v___x_1748_, v___x_1750_);
if (v___x_1751_ == 0)
{
lean_object* v___x_1752_; 
v___x_1752_ = l_Nat_Big_ofUInt64(v___x_1748_);
v_isNeg_1726_ = v___x_1751_;
v_mag_1727_ = v___x_1752_;
goto v___jp_1725_;
}
else
{
uint64_t v___x_1753_; uint64_t v___x_1754_; lean_object* v___x_1755_; 
v___x_1753_ = 0ULL;
v___x_1754_ = lean_uint64_sub(v___x_1753_, v___x_1748_);
v___x_1755_ = l_Nat_Big_ofUInt64(v___x_1754_);
v_isNeg_1726_ = v___x_1745_;
v_mag_1727_ = v___x_1755_;
goto v___jp_1725_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intCmp___boxed(lean_object* v_a_1772_, lean_object* v_b_1773_){
_start:
{
uint8_t v_res_1774_; lean_object* v_r_1775_; 
v_res_1774_ = l_Nat_Big_Runtime_intCmp(v_a_1772_, v_b_1773_);
lean_dec(v_b_1773_);
lean_dec(v_a_1772_);
v_r_1775_ = lean_box(v_res_1774_);
return v_r_1775_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_eq(lean_object* v_a_1776_, lean_object* v_b_1777_){
_start:
{
uint8_t v___y_1779_; uint8_t v___y_1785_; lean_object* v___y_1789_; lean_object* v___y_1790_; uint8_t v___y_1791_; lean_object* v___y_1802_; uint8_t v___y_1803_; lean_object* v_mag_1804_; lean_object* v___y_1807_; uint8_t v___y_1808_; uint8_t v_isNeg_1809_; lean_object* v_mag_1810_; lean_object* v___y_1813_; uint8_t v___y_1814_; uint8_t v___y_1815_; uint32_t v___y_1816_; uint8_t v_isNeg_1826_; lean_object* v_mag_1827_; uint8_t v___x_1845_; uint32_t v___y_1847_; 
v___x_1845_ = lean_is_scalar(v_a_1776_);
if (v___x_1845_ == 0)
{
size_t v___x_1856_; size_t v___x_1857_; size_t v___x_1858_; size_t v___x_1859_; uint8_t v___x_1860_; 
v___x_1856_ = lean_sarray_size(v_a_1776_);
v___x_1857_ = ((size_t)3ULL);
v___x_1858_ = lean_usize_land(v___x_1856_, v___x_1857_);
v___x_1859_ = ((size_t)1ULL);
v___x_1860_ = lean_usize_dec_eq(v___x_1858_, v___x_1859_);
v_isNeg_1826_ = v___x_1860_;
v_mag_1827_ = v_a_1776_;
goto v___jp_1825_;
}
else
{
size_t v___x_1861_; uint32_t v_v_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; uint8_t v___x_1865_; 
v___x_1861_ = lean_unbox(v_a_1776_);
lean_dec(v_a_1776_);
v_v_1862_ = lean_usize_to_uint32(v___x_1861_);
v___x_1863_ = l_System_Platform_numBits;
v___x_1864_ = lean_unsigned_to_nat(64u);
v___x_1865_ = lean_nat_dec_eq(v___x_1863_, v___x_1864_);
if (v___x_1865_ == 0)
{
uint32_t v___x_1866_; uint32_t v___x_1867_; uint32_t v___x_1868_; uint8_t v___x_1869_; 
v___x_1866_ = 1073741824;
v___x_1867_ = lean_uint32_land(v_v_1862_, v___x_1866_);
v___x_1868_ = 0;
v___x_1869_ = lean_uint32_dec_eq(v___x_1867_, v___x_1868_);
if (v___x_1869_ == 0)
{
uint32_t v___x_1870_; uint32_t v___x_1871_; 
v___x_1870_ = 2147483648;
v___x_1871_ = lean_uint32_lor(v_v_1862_, v___x_1870_);
v___y_1847_ = v___x_1871_;
goto v___jp_1846_;
}
else
{
v___y_1847_ = v_v_1862_;
goto v___jp_1846_;
}
}
else
{
v___y_1847_ = v_v_1862_;
goto v___jp_1846_;
}
}
v___jp_1778_:
{
lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; uint8_t v___x_1783_; 
v___x_1780_ = lean_box(v___y_1779_);
v___x_1781_ = lean_obj_tag_nat(v___x_1780_);
lean_dec(v___x_1780_);
v___x_1782_ = lean_unsigned_to_nat(1u);
v___x_1783_ = lean_nat_dec_eq(v___x_1781_, v___x_1782_);
return v___x_1783_;
}
v___jp_1784_:
{
if (v___y_1785_ == 0)
{
uint8_t v___x_1786_; 
v___x_1786_ = 2;
v___y_1779_ = v___x_1786_;
goto v___jp_1778_;
}
else
{
uint8_t v___x_1787_; 
v___x_1787_ = 0;
v___y_1779_ = v___x_1787_;
goto v___jp_1778_;
}
}
v___jp_1788_:
{
size_t v___x_1792_; size_t v___x_1793_; size_t v___x_1794_; size_t v___x_1795_; uint8_t v___x_1796_; 
v___x_1792_ = lean_sarray_size(v___y_1790_);
lean_dec_ref(v___y_1790_);
v___x_1793_ = ((size_t)2ULL);
v___x_1794_ = lean_usize_shift_right(v___x_1792_, v___x_1793_);
v___x_1795_ = ((size_t)0ULL);
v___x_1796_ = lean_usize_dec_eq(v___x_1794_, v___x_1795_);
if (v___x_1796_ == 0)
{
lean_dec_ref(v___y_1789_);
v___y_1785_ = v___y_1791_;
goto v___jp_1784_;
}
else
{
size_t v___x_1797_; size_t v___x_1798_; uint8_t v___x_1799_; 
v___x_1797_ = lean_sarray_size(v___y_1789_);
lean_dec_ref(v___y_1789_);
v___x_1798_ = lean_usize_shift_right(v___x_1797_, v___x_1793_);
v___x_1799_ = lean_usize_dec_eq(v___x_1798_, v___x_1795_);
if (v___x_1799_ == 0)
{
v___y_1785_ = v___y_1791_;
goto v___jp_1784_;
}
else
{
uint8_t v___x_1800_; 
v___x_1800_ = 1;
v___y_1779_ = v___x_1800_;
goto v___jp_1778_;
}
}
}
v___jp_1801_:
{
if (v___y_1803_ == 0)
{
uint8_t v___x_1805_; 
v___x_1805_ = l_Nat_Big_cmp(v___y_1802_, v_mag_1804_);
lean_dec_ref(v_mag_1804_);
lean_dec_ref(v___y_1802_);
v___y_1779_ = v___x_1805_;
goto v___jp_1778_;
}
else
{
v___y_1789_ = v_mag_1804_;
v___y_1790_ = v___y_1802_;
v___y_1791_ = v___y_1803_;
goto v___jp_1788_;
}
}
v___jp_1806_:
{
if (v_isNeg_1809_ == 0)
{
v___y_1802_ = v___y_1807_;
v___y_1803_ = v___y_1808_;
v_mag_1804_ = v_mag_1810_;
goto v___jp_1801_;
}
else
{
if (v___y_1808_ == 0)
{
v___y_1789_ = v_mag_1810_;
v___y_1790_ = v___y_1807_;
v___y_1791_ = v___y_1808_;
goto v___jp_1788_;
}
else
{
uint8_t v___x_1811_; 
v___x_1811_ = l_Nat_Big_cmp(v_mag_1810_, v___y_1807_);
lean_dec_ref(v___y_1807_);
lean_dec_ref(v_mag_1810_);
v___y_1779_ = v___x_1811_;
goto v___jp_1778_;
}
}
}
v___jp_1812_:
{
uint64_t v___x_1817_; lean_object* v___x_1818_; uint64_t v___x_1819_; uint8_t v___x_1820_; 
v___x_1817_ = lean_int32_to_int64(v___y_1816_);
v___x_1818_ = lean_unsigned_to_nat(0u);
v___x_1819_ = lean_int64_of_nat(v___x_1818_);
v___x_1820_ = lean_int64_dec_lt(v___x_1817_, v___x_1819_);
if (v___x_1820_ == 0)
{
lean_object* v___x_1821_; 
v___x_1821_ = l_Nat_Big_ofUInt64(v___x_1817_);
v___y_1802_ = v___y_1813_;
v___y_1803_ = v___y_1815_;
v_mag_1804_ = v___x_1821_;
goto v___jp_1801_;
}
else
{
uint64_t v___x_1822_; uint64_t v___x_1823_; lean_object* v___x_1824_; 
v___x_1822_ = 0ULL;
v___x_1823_ = lean_uint64_sub(v___x_1822_, v___x_1817_);
v___x_1824_ = l_Nat_Big_ofUInt64(v___x_1823_);
v___y_1807_ = v___y_1813_;
v___y_1808_ = v___y_1815_;
v_isNeg_1809_ = v___y_1814_;
v_mag_1810_ = v___x_1824_;
goto v___jp_1806_;
}
}
v___jp_1825_:
{
uint8_t v___x_1828_; 
v___x_1828_ = lean_is_scalar(v_b_1777_);
if (v___x_1828_ == 0)
{
size_t v___x_1829_; size_t v___x_1830_; size_t v___x_1831_; size_t v___x_1832_; uint8_t v___x_1833_; 
v___x_1829_ = lean_sarray_size(v_b_1777_);
v___x_1830_ = ((size_t)3ULL);
v___x_1831_ = lean_usize_land(v___x_1829_, v___x_1830_);
v___x_1832_ = ((size_t)1ULL);
v___x_1833_ = lean_usize_dec_eq(v___x_1831_, v___x_1832_);
v___y_1807_ = v_mag_1827_;
v___y_1808_ = v_isNeg_1826_;
v_isNeg_1809_ = v___x_1833_;
v_mag_1810_ = v_b_1777_;
goto v___jp_1806_;
}
else
{
size_t v___x_1834_; uint32_t v_v_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; uint8_t v___x_1838_; 
v___x_1834_ = lean_unbox(v_b_1777_);
lean_dec(v_b_1777_);
v_v_1835_ = lean_usize_to_uint32(v___x_1834_);
v___x_1836_ = l_System_Platform_numBits;
v___x_1837_ = lean_unsigned_to_nat(64u);
v___x_1838_ = lean_nat_dec_eq(v___x_1836_, v___x_1837_);
if (v___x_1838_ == 0)
{
uint32_t v___x_1839_; uint32_t v___x_1840_; uint32_t v___x_1841_; uint8_t v___x_1842_; 
v___x_1839_ = 1073741824;
v___x_1840_ = lean_uint32_land(v_v_1835_, v___x_1839_);
v___x_1841_ = 0;
v___x_1842_ = lean_uint32_dec_eq(v___x_1840_, v___x_1841_);
if (v___x_1842_ == 0)
{
uint32_t v___x_1843_; uint32_t v___x_1844_; 
v___x_1843_ = 2147483648;
v___x_1844_ = lean_uint32_lor(v_v_1835_, v___x_1843_);
v___y_1813_ = v_mag_1827_;
v___y_1814_ = v___x_1828_;
v___y_1815_ = v_isNeg_1826_;
v___y_1816_ = v___x_1844_;
goto v___jp_1812_;
}
else
{
v___y_1813_ = v_mag_1827_;
v___y_1814_ = v___x_1828_;
v___y_1815_ = v_isNeg_1826_;
v___y_1816_ = v_v_1835_;
goto v___jp_1812_;
}
}
else
{
v___y_1813_ = v_mag_1827_;
v___y_1814_ = v___x_1828_;
v___y_1815_ = v_isNeg_1826_;
v___y_1816_ = v_v_1835_;
goto v___jp_1812_;
}
}
}
v___jp_1846_:
{
uint64_t v___x_1848_; lean_object* v___x_1849_; uint64_t v___x_1850_; uint8_t v___x_1851_; 
v___x_1848_ = lean_int32_to_int64(v___y_1847_);
v___x_1849_ = lean_unsigned_to_nat(0u);
v___x_1850_ = lean_int64_of_nat(v___x_1849_);
v___x_1851_ = lean_int64_dec_lt(v___x_1848_, v___x_1850_);
if (v___x_1851_ == 0)
{
lean_object* v___x_1852_; 
v___x_1852_ = l_Nat_Big_ofUInt64(v___x_1848_);
v_isNeg_1826_ = v___x_1851_;
v_mag_1827_ = v___x_1852_;
goto v___jp_1825_;
}
else
{
uint64_t v___x_1853_; uint64_t v___x_1854_; lean_object* v___x_1855_; 
v___x_1853_ = 0ULL;
v___x_1854_ = lean_uint64_sub(v___x_1853_, v___x_1848_);
v___x_1855_ = l_Nat_Big_ofUInt64(v___x_1854_);
v_isNeg_1826_ = v___x_1845_;
v_mag_1827_ = v___x_1855_;
goto v___jp_1825_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intEq___boxed(lean_object* v_a_1872_, lean_object* v_b_1873_){
_start:
{
uint8_t v_res_1874_; lean_object* v_r_1875_; 
v_res_1874_ = lean_bignum_int_big_eq(v_a_1872_, v_b_1873_);
v_r_1875_ = lean_box(v_res_1874_);
return v_r_1875_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_le(lean_object* v_a_1876_, lean_object* v_b_1877_){
_start:
{
uint8_t v___y_1879_; uint8_t v___y_1887_; lean_object* v___y_1891_; uint8_t v___y_1892_; lean_object* v___y_1893_; lean_object* v___y_1904_; uint8_t v___y_1905_; lean_object* v_mag_1906_; lean_object* v___y_1909_; uint8_t v___y_1910_; uint8_t v_isNeg_1911_; lean_object* v_mag_1912_; uint8_t v___y_1915_; lean_object* v___y_1916_; uint8_t v___y_1917_; uint32_t v___y_1918_; uint8_t v_isNeg_1928_; lean_object* v_mag_1929_; uint8_t v___x_1947_; uint32_t v___y_1949_; 
v___x_1947_ = lean_is_scalar(v_a_1876_);
if (v___x_1947_ == 0)
{
size_t v___x_1958_; size_t v___x_1959_; size_t v___x_1960_; size_t v___x_1961_; uint8_t v___x_1962_; 
v___x_1958_ = lean_sarray_size(v_a_1876_);
v___x_1959_ = ((size_t)3ULL);
v___x_1960_ = lean_usize_land(v___x_1958_, v___x_1959_);
v___x_1961_ = ((size_t)1ULL);
v___x_1962_ = lean_usize_dec_eq(v___x_1960_, v___x_1961_);
v_isNeg_1928_ = v___x_1962_;
v_mag_1929_ = v_a_1876_;
goto v___jp_1927_;
}
else
{
size_t v___x_1963_; uint32_t v_v_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; 
v___x_1963_ = lean_unbox(v_a_1876_);
lean_dec(v_a_1876_);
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
v___y_1949_ = v___x_1973_;
goto v___jp_1948_;
}
else
{
v___y_1949_ = v_v_1964_;
goto v___jp_1948_;
}
}
else
{
v___y_1949_ = v_v_1964_;
goto v___jp_1948_;
}
}
v___jp_1878_:
{
lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; uint8_t v___x_1883_; 
v___x_1880_ = lean_box(v___y_1879_);
v___x_1881_ = lean_obj_tag_nat(v___x_1880_);
lean_dec(v___x_1880_);
v___x_1882_ = lean_unsigned_to_nat(2u);
v___x_1883_ = lean_nat_dec_eq(v___x_1881_, v___x_1882_);
if (v___x_1883_ == 0)
{
uint8_t v___x_1884_; 
v___x_1884_ = 1;
return v___x_1884_;
}
else
{
uint8_t v___x_1885_; 
v___x_1885_ = 0;
return v___x_1885_;
}
}
v___jp_1886_:
{
if (v___y_1887_ == 0)
{
uint8_t v___x_1888_; 
v___x_1888_ = 2;
v___y_1879_ = v___x_1888_;
goto v___jp_1878_;
}
else
{
uint8_t v___x_1889_; 
v___x_1889_ = 0;
v___y_1879_ = v___x_1889_;
goto v___jp_1878_;
}
}
v___jp_1890_:
{
size_t v___x_1894_; size_t v___x_1895_; size_t v___x_1896_; size_t v___x_1897_; uint8_t v___x_1898_; 
v___x_1894_ = lean_sarray_size(v___y_1891_);
lean_dec_ref(v___y_1891_);
v___x_1895_ = ((size_t)2ULL);
v___x_1896_ = lean_usize_shift_right(v___x_1894_, v___x_1895_);
v___x_1897_ = ((size_t)0ULL);
v___x_1898_ = lean_usize_dec_eq(v___x_1896_, v___x_1897_);
if (v___x_1898_ == 0)
{
lean_dec_ref(v___y_1893_);
v___y_1887_ = v___y_1892_;
goto v___jp_1886_;
}
else
{
size_t v___x_1899_; size_t v___x_1900_; uint8_t v___x_1901_; 
v___x_1899_ = lean_sarray_size(v___y_1893_);
lean_dec_ref(v___y_1893_);
v___x_1900_ = lean_usize_shift_right(v___x_1899_, v___x_1895_);
v___x_1901_ = lean_usize_dec_eq(v___x_1900_, v___x_1897_);
if (v___x_1901_ == 0)
{
v___y_1887_ = v___y_1892_;
goto v___jp_1886_;
}
else
{
uint8_t v___x_1902_; 
v___x_1902_ = 1;
v___y_1879_ = v___x_1902_;
goto v___jp_1878_;
}
}
}
v___jp_1903_:
{
if (v___y_1905_ == 0)
{
uint8_t v___x_1907_; 
v___x_1907_ = l_Nat_Big_cmp(v___y_1904_, v_mag_1906_);
lean_dec_ref(v_mag_1906_);
lean_dec_ref(v___y_1904_);
v___y_1879_ = v___x_1907_;
goto v___jp_1878_;
}
else
{
v___y_1891_ = v___y_1904_;
v___y_1892_ = v___y_1905_;
v___y_1893_ = v_mag_1906_;
goto v___jp_1890_;
}
}
v___jp_1908_:
{
if (v_isNeg_1911_ == 0)
{
v___y_1904_ = v___y_1909_;
v___y_1905_ = v___y_1910_;
v_mag_1906_ = v_mag_1912_;
goto v___jp_1903_;
}
else
{
if (v___y_1910_ == 0)
{
v___y_1891_ = v___y_1909_;
v___y_1892_ = v___y_1910_;
v___y_1893_ = v_mag_1912_;
goto v___jp_1890_;
}
else
{
uint8_t v___x_1913_; 
v___x_1913_ = l_Nat_Big_cmp(v_mag_1912_, v___y_1909_);
lean_dec_ref(v___y_1909_);
lean_dec_ref(v_mag_1912_);
v___y_1879_ = v___x_1913_;
goto v___jp_1878_;
}
}
}
v___jp_1914_:
{
uint64_t v___x_1919_; lean_object* v___x_1920_; uint64_t v___x_1921_; uint8_t v___x_1922_; 
v___x_1919_ = lean_int32_to_int64(v___y_1918_);
v___x_1920_ = lean_unsigned_to_nat(0u);
v___x_1921_ = lean_int64_of_nat(v___x_1920_);
v___x_1922_ = lean_int64_dec_lt(v___x_1919_, v___x_1921_);
if (v___x_1922_ == 0)
{
lean_object* v___x_1923_; 
v___x_1923_ = l_Nat_Big_ofUInt64(v___x_1919_);
v___y_1904_ = v___y_1916_;
v___y_1905_ = v___y_1917_;
v_mag_1906_ = v___x_1923_;
goto v___jp_1903_;
}
else
{
uint64_t v___x_1924_; uint64_t v___x_1925_; lean_object* v___x_1926_; 
v___x_1924_ = 0ULL;
v___x_1925_ = lean_uint64_sub(v___x_1924_, v___x_1919_);
v___x_1926_ = l_Nat_Big_ofUInt64(v___x_1925_);
v___y_1909_ = v___y_1916_;
v___y_1910_ = v___y_1917_;
v_isNeg_1911_ = v___y_1915_;
v_mag_1912_ = v___x_1926_;
goto v___jp_1908_;
}
}
v___jp_1927_:
{
uint8_t v___x_1930_; 
v___x_1930_ = lean_is_scalar(v_b_1877_);
if (v___x_1930_ == 0)
{
size_t v___x_1931_; size_t v___x_1932_; size_t v___x_1933_; size_t v___x_1934_; uint8_t v___x_1935_; 
v___x_1931_ = lean_sarray_size(v_b_1877_);
v___x_1932_ = ((size_t)3ULL);
v___x_1933_ = lean_usize_land(v___x_1931_, v___x_1932_);
v___x_1934_ = ((size_t)1ULL);
v___x_1935_ = lean_usize_dec_eq(v___x_1933_, v___x_1934_);
v___y_1909_ = v_mag_1929_;
v___y_1910_ = v_isNeg_1928_;
v_isNeg_1911_ = v___x_1935_;
v_mag_1912_ = v_b_1877_;
goto v___jp_1908_;
}
else
{
size_t v___x_1936_; uint32_t v_v_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; uint8_t v___x_1940_; 
v___x_1936_ = lean_unbox(v_b_1877_);
lean_dec(v_b_1877_);
v_v_1937_ = lean_usize_to_uint32(v___x_1936_);
v___x_1938_ = l_System_Platform_numBits;
v___x_1939_ = lean_unsigned_to_nat(64u);
v___x_1940_ = lean_nat_dec_eq(v___x_1938_, v___x_1939_);
if (v___x_1940_ == 0)
{
uint32_t v___x_1941_; uint32_t v___x_1942_; uint32_t v___x_1943_; uint8_t v___x_1944_; 
v___x_1941_ = 1073741824;
v___x_1942_ = lean_uint32_land(v_v_1937_, v___x_1941_);
v___x_1943_ = 0;
v___x_1944_ = lean_uint32_dec_eq(v___x_1942_, v___x_1943_);
if (v___x_1944_ == 0)
{
uint32_t v___x_1945_; uint32_t v___x_1946_; 
v___x_1945_ = 2147483648;
v___x_1946_ = lean_uint32_lor(v_v_1937_, v___x_1945_);
v___y_1915_ = v___x_1930_;
v___y_1916_ = v_mag_1929_;
v___y_1917_ = v_isNeg_1928_;
v___y_1918_ = v___x_1946_;
goto v___jp_1914_;
}
else
{
v___y_1915_ = v___x_1930_;
v___y_1916_ = v_mag_1929_;
v___y_1917_ = v_isNeg_1928_;
v___y_1918_ = v_v_1937_;
goto v___jp_1914_;
}
}
else
{
v___y_1915_ = v___x_1930_;
v___y_1916_ = v_mag_1929_;
v___y_1917_ = v_isNeg_1928_;
v___y_1918_ = v_v_1937_;
goto v___jp_1914_;
}
}
}
v___jp_1948_:
{
uint64_t v___x_1950_; lean_object* v___x_1951_; uint64_t v___x_1952_; uint8_t v___x_1953_; 
v___x_1950_ = lean_int32_to_int64(v___y_1949_);
v___x_1951_ = lean_unsigned_to_nat(0u);
v___x_1952_ = lean_int64_of_nat(v___x_1951_);
v___x_1953_ = lean_int64_dec_lt(v___x_1950_, v___x_1952_);
if (v___x_1953_ == 0)
{
lean_object* v___x_1954_; 
v___x_1954_ = l_Nat_Big_ofUInt64(v___x_1950_);
v_isNeg_1928_ = v___x_1953_;
v_mag_1929_ = v___x_1954_;
goto v___jp_1927_;
}
else
{
uint64_t v___x_1955_; uint64_t v___x_1956_; lean_object* v___x_1957_; 
v___x_1955_ = 0ULL;
v___x_1956_ = lean_uint64_sub(v___x_1955_, v___x_1950_);
v___x_1957_ = l_Nat_Big_ofUInt64(v___x_1956_);
v_isNeg_1928_ = v___x_1947_;
v_mag_1929_ = v___x_1957_;
goto v___jp_1927_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intLe___boxed(lean_object* v_a_1974_, lean_object* v_b_1975_){
_start:
{
uint8_t v_res_1976_; lean_object* v_r_1977_; 
v_res_1976_ = lean_bignum_int_big_le(v_a_1974_, v_b_1975_);
v_r_1977_ = lean_box(v_res_1976_);
return v_r_1977_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_lt(lean_object* v_a_1978_, lean_object* v_b_1979_){
_start:
{
uint8_t v___y_1981_; uint8_t v___y_1987_; lean_object* v___y_1991_; uint8_t v___y_1992_; lean_object* v___y_1993_; uint8_t v___y_2004_; lean_object* v___y_2005_; lean_object* v_mag_2006_; uint8_t v___y_2009_; lean_object* v___y_2010_; uint8_t v_isNeg_2011_; lean_object* v_mag_2012_; uint8_t v___y_2015_; uint8_t v___y_2016_; lean_object* v___y_2017_; uint32_t v___y_2018_; uint8_t v_isNeg_2028_; lean_object* v_mag_2029_; uint8_t v___x_2047_; uint32_t v___y_2049_; 
v___x_2047_ = lean_is_scalar(v_a_1978_);
if (v___x_2047_ == 0)
{
size_t v___x_2058_; size_t v___x_2059_; size_t v___x_2060_; size_t v___x_2061_; uint8_t v___x_2062_; 
v___x_2058_ = lean_sarray_size(v_a_1978_);
v___x_2059_ = ((size_t)3ULL);
v___x_2060_ = lean_usize_land(v___x_2058_, v___x_2059_);
v___x_2061_ = ((size_t)1ULL);
v___x_2062_ = lean_usize_dec_eq(v___x_2060_, v___x_2061_);
v_isNeg_2028_ = v___x_2062_;
v_mag_2029_ = v_a_1978_;
goto v___jp_2027_;
}
else
{
size_t v___x_2063_; uint32_t v_v_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; uint8_t v___x_2067_; 
v___x_2063_ = lean_unbox(v_a_1978_);
lean_dec(v_a_1978_);
v_v_2064_ = lean_usize_to_uint32(v___x_2063_);
v___x_2065_ = l_System_Platform_numBits;
v___x_2066_ = lean_unsigned_to_nat(64u);
v___x_2067_ = lean_nat_dec_eq(v___x_2065_, v___x_2066_);
if (v___x_2067_ == 0)
{
uint32_t v___x_2068_; uint32_t v___x_2069_; uint32_t v___x_2070_; uint8_t v___x_2071_; 
v___x_2068_ = 1073741824;
v___x_2069_ = lean_uint32_land(v_v_2064_, v___x_2068_);
v___x_2070_ = 0;
v___x_2071_ = lean_uint32_dec_eq(v___x_2069_, v___x_2070_);
if (v___x_2071_ == 0)
{
uint32_t v___x_2072_; uint32_t v___x_2073_; 
v___x_2072_ = 2147483648;
v___x_2073_ = lean_uint32_lor(v_v_2064_, v___x_2072_);
v___y_2049_ = v___x_2073_;
goto v___jp_2048_;
}
else
{
v___y_2049_ = v_v_2064_;
goto v___jp_2048_;
}
}
else
{
v___y_2049_ = v_v_2064_;
goto v___jp_2048_;
}
}
v___jp_1980_:
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; uint8_t v___x_1985_; 
v___x_1982_ = lean_box(v___y_1981_);
v___x_1983_ = lean_obj_tag_nat(v___x_1982_);
lean_dec(v___x_1982_);
v___x_1984_ = lean_unsigned_to_nat(0u);
v___x_1985_ = lean_nat_dec_eq(v___x_1983_, v___x_1984_);
return v___x_1985_;
}
v___jp_1986_:
{
if (v___y_1987_ == 0)
{
uint8_t v___x_1988_; 
v___x_1988_ = 2;
v___y_1981_ = v___x_1988_;
goto v___jp_1980_;
}
else
{
uint8_t v___x_1989_; 
v___x_1989_ = 0;
v___y_1981_ = v___x_1989_;
goto v___jp_1980_;
}
}
v___jp_1990_:
{
size_t v___x_1994_; size_t v___x_1995_; size_t v___x_1996_; size_t v___x_1997_; uint8_t v___x_1998_; 
v___x_1994_ = lean_sarray_size(v___y_1993_);
lean_dec_ref(v___y_1993_);
v___x_1995_ = ((size_t)2ULL);
v___x_1996_ = lean_usize_shift_right(v___x_1994_, v___x_1995_);
v___x_1997_ = ((size_t)0ULL);
v___x_1998_ = lean_usize_dec_eq(v___x_1996_, v___x_1997_);
if (v___x_1998_ == 0)
{
lean_dec_ref(v___y_1991_);
v___y_1987_ = v___y_1992_;
goto v___jp_1986_;
}
else
{
size_t v___x_1999_; size_t v___x_2000_; uint8_t v___x_2001_; 
v___x_1999_ = lean_sarray_size(v___y_1991_);
lean_dec_ref(v___y_1991_);
v___x_2000_ = lean_usize_shift_right(v___x_1999_, v___x_1995_);
v___x_2001_ = lean_usize_dec_eq(v___x_2000_, v___x_1997_);
if (v___x_2001_ == 0)
{
v___y_1987_ = v___y_1992_;
goto v___jp_1986_;
}
else
{
uint8_t v___x_2002_; 
v___x_2002_ = 1;
v___y_1981_ = v___x_2002_;
goto v___jp_1980_;
}
}
}
v___jp_2003_:
{
if (v___y_2004_ == 0)
{
uint8_t v___x_2007_; 
v___x_2007_ = l_Nat_Big_cmp(v___y_2005_, v_mag_2006_);
lean_dec_ref(v_mag_2006_);
lean_dec_ref(v___y_2005_);
v___y_1981_ = v___x_2007_;
goto v___jp_1980_;
}
else
{
v___y_1991_ = v_mag_2006_;
v___y_1992_ = v___y_2004_;
v___y_1993_ = v___y_2005_;
goto v___jp_1990_;
}
}
v___jp_2008_:
{
if (v_isNeg_2011_ == 0)
{
v___y_2004_ = v___y_2009_;
v___y_2005_ = v___y_2010_;
v_mag_2006_ = v_mag_2012_;
goto v___jp_2003_;
}
else
{
if (v___y_2009_ == 0)
{
v___y_1991_ = v_mag_2012_;
v___y_1992_ = v___y_2009_;
v___y_1993_ = v___y_2010_;
goto v___jp_1990_;
}
else
{
uint8_t v___x_2013_; 
v___x_2013_ = l_Nat_Big_cmp(v_mag_2012_, v___y_2010_);
lean_dec_ref(v___y_2010_);
lean_dec_ref(v_mag_2012_);
v___y_1981_ = v___x_2013_;
goto v___jp_1980_;
}
}
}
v___jp_2014_:
{
uint64_t v___x_2019_; lean_object* v___x_2020_; uint64_t v___x_2021_; uint8_t v___x_2022_; 
v___x_2019_ = lean_int32_to_int64(v___y_2018_);
v___x_2020_ = lean_unsigned_to_nat(0u);
v___x_2021_ = lean_int64_of_nat(v___x_2020_);
v___x_2022_ = lean_int64_dec_lt(v___x_2019_, v___x_2021_);
if (v___x_2022_ == 0)
{
lean_object* v___x_2023_; 
v___x_2023_ = l_Nat_Big_ofUInt64(v___x_2019_);
v___y_2004_ = v___y_2016_;
v___y_2005_ = v___y_2017_;
v_mag_2006_ = v___x_2023_;
goto v___jp_2003_;
}
else
{
uint64_t v___x_2024_; uint64_t v___x_2025_; lean_object* v___x_2026_; 
v___x_2024_ = 0ULL;
v___x_2025_ = lean_uint64_sub(v___x_2024_, v___x_2019_);
v___x_2026_ = l_Nat_Big_ofUInt64(v___x_2025_);
v___y_2009_ = v___y_2016_;
v___y_2010_ = v___y_2017_;
v_isNeg_2011_ = v___y_2015_;
v_mag_2012_ = v___x_2026_;
goto v___jp_2008_;
}
}
v___jp_2027_:
{
uint8_t v___x_2030_; 
v___x_2030_ = lean_is_scalar(v_b_1979_);
if (v___x_2030_ == 0)
{
size_t v___x_2031_; size_t v___x_2032_; size_t v___x_2033_; size_t v___x_2034_; uint8_t v___x_2035_; 
v___x_2031_ = lean_sarray_size(v_b_1979_);
v___x_2032_ = ((size_t)3ULL);
v___x_2033_ = lean_usize_land(v___x_2031_, v___x_2032_);
v___x_2034_ = ((size_t)1ULL);
v___x_2035_ = lean_usize_dec_eq(v___x_2033_, v___x_2034_);
v___y_2009_ = v_isNeg_2028_;
v___y_2010_ = v_mag_2029_;
v_isNeg_2011_ = v___x_2035_;
v_mag_2012_ = v_b_1979_;
goto v___jp_2008_;
}
else
{
size_t v___x_2036_; uint32_t v_v_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; uint8_t v___x_2040_; 
v___x_2036_ = lean_unbox(v_b_1979_);
lean_dec(v_b_1979_);
v_v_2037_ = lean_usize_to_uint32(v___x_2036_);
v___x_2038_ = l_System_Platform_numBits;
v___x_2039_ = lean_unsigned_to_nat(64u);
v___x_2040_ = lean_nat_dec_eq(v___x_2038_, v___x_2039_);
if (v___x_2040_ == 0)
{
uint32_t v___x_2041_; uint32_t v___x_2042_; uint32_t v___x_2043_; uint8_t v___x_2044_; 
v___x_2041_ = 1073741824;
v___x_2042_ = lean_uint32_land(v_v_2037_, v___x_2041_);
v___x_2043_ = 0;
v___x_2044_ = lean_uint32_dec_eq(v___x_2042_, v___x_2043_);
if (v___x_2044_ == 0)
{
uint32_t v___x_2045_; uint32_t v___x_2046_; 
v___x_2045_ = 2147483648;
v___x_2046_ = lean_uint32_lor(v_v_2037_, v___x_2045_);
v___y_2015_ = v___x_2030_;
v___y_2016_ = v_isNeg_2028_;
v___y_2017_ = v_mag_2029_;
v___y_2018_ = v___x_2046_;
goto v___jp_2014_;
}
else
{
v___y_2015_ = v___x_2030_;
v___y_2016_ = v_isNeg_2028_;
v___y_2017_ = v_mag_2029_;
v___y_2018_ = v_v_2037_;
goto v___jp_2014_;
}
}
else
{
v___y_2015_ = v___x_2030_;
v___y_2016_ = v_isNeg_2028_;
v___y_2017_ = v_mag_2029_;
v___y_2018_ = v_v_2037_;
goto v___jp_2014_;
}
}
}
v___jp_2048_:
{
uint64_t v___x_2050_; lean_object* v___x_2051_; uint64_t v___x_2052_; uint8_t v___x_2053_; 
v___x_2050_ = lean_int32_to_int64(v___y_2049_);
v___x_2051_ = lean_unsigned_to_nat(0u);
v___x_2052_ = lean_int64_of_nat(v___x_2051_);
v___x_2053_ = lean_int64_dec_lt(v___x_2050_, v___x_2052_);
if (v___x_2053_ == 0)
{
lean_object* v___x_2054_; 
v___x_2054_ = l_Nat_Big_ofUInt64(v___x_2050_);
v_isNeg_2028_ = v___x_2053_;
v_mag_2029_ = v___x_2054_;
goto v___jp_2027_;
}
else
{
uint64_t v___x_2055_; uint64_t v___x_2056_; lean_object* v___x_2057_; 
v___x_2055_ = 0ULL;
v___x_2056_ = lean_uint64_sub(v___x_2055_, v___x_2050_);
v___x_2057_ = l_Nat_Big_ofUInt64(v___x_2056_);
v_isNeg_2028_ = v___x_2047_;
v_mag_2029_ = v___x_2057_;
goto v___jp_2027_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intLt___boxed(lean_object* v_a_2074_, lean_object* v_b_2075_){
_start:
{
uint8_t v_res_2076_; lean_object* v_r_2077_; 
v_res_2076_ = lean_bignum_int_big_lt(v_a_2074_, v_b_2075_);
v_r_2077_ = lean_box(v_res_2076_);
return v_r_2077_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_nonneg(lean_object* v_a_2078_){
_start:
{
uint8_t v___x_2079_; uint32_t v___y_2081_; 
v___x_2079_ = lean_is_scalar(v_a_2078_);
if (v___x_2079_ == 0)
{
size_t v___x_2087_; size_t v___x_2088_; size_t v___x_2089_; size_t v___x_2090_; uint8_t v___x_2091_; 
v___x_2087_ = lean_sarray_size(v_a_2078_);
lean_dec(v_a_2078_);
v___x_2088_ = ((size_t)3ULL);
v___x_2089_ = lean_usize_land(v___x_2087_, v___x_2088_);
v___x_2090_ = ((size_t)1ULL);
v___x_2091_ = lean_usize_dec_eq(v___x_2089_, v___x_2090_);
if (v___x_2091_ == 0)
{
uint8_t v___x_2092_; 
v___x_2092_ = 1;
return v___x_2092_;
}
else
{
return v___x_2079_;
}
}
else
{
size_t v___x_2093_; uint32_t v_v_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; uint8_t v___x_2097_; 
v___x_2093_ = lean_unbox(v_a_2078_);
lean_dec(v_a_2078_);
v_v_2094_ = lean_usize_to_uint32(v___x_2093_);
v___x_2095_ = l_System_Platform_numBits;
v___x_2096_ = lean_unsigned_to_nat(64u);
v___x_2097_ = lean_nat_dec_eq(v___x_2095_, v___x_2096_);
if (v___x_2097_ == 0)
{
uint32_t v___x_2098_; uint32_t v___x_2099_; uint32_t v___x_2100_; uint8_t v___x_2101_; 
v___x_2098_ = 1073741824;
v___x_2099_ = lean_uint32_land(v_v_2094_, v___x_2098_);
v___x_2100_ = 0;
v___x_2101_ = lean_uint32_dec_eq(v___x_2099_, v___x_2100_);
if (v___x_2101_ == 0)
{
uint32_t v___x_2102_; uint32_t v___x_2103_; 
v___x_2102_ = 2147483648;
v___x_2103_ = lean_uint32_lor(v_v_2094_, v___x_2102_);
v___y_2081_ = v___x_2103_;
goto v___jp_2080_;
}
else
{
v___y_2081_ = v_v_2094_;
goto v___jp_2080_;
}
}
else
{
v___y_2081_ = v_v_2094_;
goto v___jp_2080_;
}
}
v___jp_2080_:
{
uint64_t v___x_2082_; lean_object* v___x_2083_; uint64_t v___x_2084_; uint8_t v___x_2085_; 
v___x_2082_ = lean_int32_to_int64(v___y_2081_);
v___x_2083_ = lean_unsigned_to_nat(0u);
v___x_2084_ = lean_int64_of_nat(v___x_2083_);
v___x_2085_ = lean_int64_dec_lt(v___x_2082_, v___x_2084_);
if (v___x_2085_ == 0)
{
return v___x_2079_;
}
else
{
uint8_t v___x_2086_; 
v___x_2086_ = 0;
return v___x_2086_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intNonneg___boxed(lean_object* v_a_2104_){
_start:
{
uint8_t v_res_2105_; lean_object* v_r_2106_; 
v_res_2105_ = lean_bignum_int_big_nonneg(v_a_2104_);
v_r_2106_ = lean_box(v_res_2105_);
return v_r_2106_;
}
}
LEAN_EXPORT uint8_t lean_bignum_uint8_of_big_nat(lean_object* v_a_2107_){
_start:
{
lean_object* v___y_2109_; uint8_t v___x_2112_; 
v___x_2112_ = lean_is_scalar(v_a_2107_);
if (v___x_2112_ == 0)
{
v___y_2109_ = v_a_2107_;
goto v___jp_2108_;
}
else
{
size_t v___x_2113_; uint64_t v___x_2114_; lean_object* v___x_2115_; 
v___x_2113_ = lean_unbox(v_a_2107_);
lean_dec(v_a_2107_);
v___x_2114_ = lean_usize_to_uint64(v___x_2113_);
v___x_2115_ = l_Nat_Big_ofUInt64(v___x_2114_);
v___y_2109_ = v___x_2115_;
goto v___jp_2108_;
}
v___jp_2108_:
{
uint64_t v___x_2110_; uint8_t v___x_2111_; 
v___x_2110_ = l_Nat_Big_low64(v___y_2109_);
lean_dec_ref(v___y_2109_);
v___x_2111_ = lean_uint64_to_uint8(v___x_2110_);
return v___x_2111_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint8OfBigNat___boxed(lean_object* v_a_2116_){
_start:
{
uint8_t v_res_2117_; lean_object* v_r_2118_; 
v_res_2117_ = lean_bignum_uint8_of_big_nat(v_a_2116_);
v_r_2118_ = lean_box(v_res_2117_);
return v_r_2118_;
}
}
LEAN_EXPORT uint16_t lean_bignum_uint16_of_big_nat(lean_object* v_a_2119_){
_start:
{
lean_object* v___y_2121_; uint8_t v___x_2124_; 
v___x_2124_ = lean_is_scalar(v_a_2119_);
if (v___x_2124_ == 0)
{
v___y_2121_ = v_a_2119_;
goto v___jp_2120_;
}
else
{
size_t v___x_2125_; uint64_t v___x_2126_; lean_object* v___x_2127_; 
v___x_2125_ = lean_unbox(v_a_2119_);
lean_dec(v_a_2119_);
v___x_2126_ = lean_usize_to_uint64(v___x_2125_);
v___x_2127_ = l_Nat_Big_ofUInt64(v___x_2126_);
v___y_2121_ = v___x_2127_;
goto v___jp_2120_;
}
v___jp_2120_:
{
uint64_t v___x_2122_; uint16_t v___x_2123_; 
v___x_2122_ = l_Nat_Big_low64(v___y_2121_);
lean_dec_ref(v___y_2121_);
v___x_2123_ = lean_uint64_to_uint16(v___x_2122_);
return v___x_2123_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint16OfBigNat___boxed(lean_object* v_a_2128_){
_start:
{
uint16_t v_res_2129_; lean_object* v_r_2130_; 
v_res_2129_ = lean_bignum_uint16_of_big_nat(v_a_2128_);
v_r_2130_ = lean_box(v_res_2129_);
return v_r_2130_;
}
}
LEAN_EXPORT uint32_t lean_bignum_uint32_of_big_nat(lean_object* v_a_2131_){
_start:
{
lean_object* v___y_2133_; uint8_t v___x_2136_; 
v___x_2136_ = lean_is_scalar(v_a_2131_);
if (v___x_2136_ == 0)
{
v___y_2133_ = v_a_2131_;
goto v___jp_2132_;
}
else
{
size_t v___x_2137_; uint64_t v___x_2138_; lean_object* v___x_2139_; 
v___x_2137_ = lean_unbox(v_a_2131_);
lean_dec(v_a_2131_);
v___x_2138_ = lean_usize_to_uint64(v___x_2137_);
v___x_2139_ = l_Nat_Big_ofUInt64(v___x_2138_);
v___y_2133_ = v___x_2139_;
goto v___jp_2132_;
}
v___jp_2132_:
{
uint64_t v___x_2134_; uint32_t v___x_2135_; 
v___x_2134_ = l_Nat_Big_low64(v___y_2133_);
lean_dec_ref(v___y_2133_);
v___x_2135_ = lean_uint64_to_uint32(v___x_2134_);
return v___x_2135_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint32OfBigNat___boxed(lean_object* v_a_2140_){
_start:
{
uint32_t v_res_2141_; lean_object* v_r_2142_; 
v_res_2141_ = lean_bignum_uint32_of_big_nat(v_a_2140_);
v_r_2142_ = lean_box_uint32(v_res_2141_);
return v_r_2142_;
}
}
LEAN_EXPORT uint64_t lean_bignum_uint64_of_big_nat(lean_object* v_a_2143_){
_start:
{
uint8_t v___x_2144_; 
v___x_2144_ = lean_is_scalar(v_a_2143_);
if (v___x_2144_ == 0)
{
uint64_t v___x_2145_; 
v___x_2145_ = l_Nat_Big_low64(v_a_2143_);
lean_dec(v_a_2143_);
return v___x_2145_;
}
else
{
size_t v___x_2146_; uint64_t v___x_2147_; lean_object* v___x_2148_; uint64_t v___x_2149_; 
v___x_2146_ = lean_unbox(v_a_2143_);
lean_dec(v_a_2143_);
v___x_2147_ = lean_usize_to_uint64(v___x_2146_);
v___x_2148_ = l_Nat_Big_ofUInt64(v___x_2147_);
v___x_2149_ = l_Nat_Big_low64(v___x_2148_);
lean_dec_ref(v___x_2148_);
return v___x_2149_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint64OfBigNat___boxed(lean_object* v_a_2150_){
_start:
{
uint64_t v_res_2151_; lean_object* v_r_2152_; 
v_res_2151_ = lean_bignum_uint64_of_big_nat(v_a_2150_);
v_r_2152_ = lean_box_uint64(v_res_2151_);
return v_r_2152_;
}
}
LEAN_EXPORT size_t lean_bignum_usize_of_big_nat(lean_object* v_a_2153_){
_start:
{
lean_object* v___y_2155_; uint8_t v___x_2158_; 
v___x_2158_ = lean_is_scalar(v_a_2153_);
if (v___x_2158_ == 0)
{
v___y_2155_ = v_a_2153_;
goto v___jp_2154_;
}
else
{
size_t v___x_2159_; uint64_t v___x_2160_; lean_object* v___x_2161_; 
v___x_2159_ = lean_unbox(v_a_2153_);
lean_dec(v_a_2153_);
v___x_2160_ = lean_usize_to_uint64(v___x_2159_);
v___x_2161_ = l_Nat_Big_ofUInt64(v___x_2160_);
v___y_2155_ = v___x_2161_;
goto v___jp_2154_;
}
v___jp_2154_:
{
uint64_t v___x_2156_; size_t v___x_2157_; 
v___x_2156_ = l_Nat_Big_low64(v___y_2155_);
lean_dec_ref(v___y_2155_);
v___x_2157_ = lean_uint64_to_usize(v___x_2156_);
return v___x_2157_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_usizeOfBigNat___boxed(lean_object* v_a_2162_){
_start:
{
size_t v_res_2163_; lean_object* v_r_2164_; 
v_res_2163_ = lean_bignum_usize_of_big_nat(v_a_2162_);
v_r_2164_ = lean_box_usize(v_res_2163_);
return v_r_2164_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_Runtime_low64Int(lean_object* v_a_2165_){
_start:
{
lean_object* v_mag_2167_; uint32_t v___y_2172_; uint8_t v___x_2182_; 
v___x_2182_ = lean_is_scalar(v_a_2165_);
if (v___x_2182_ == 0)
{
size_t v___x_2183_; size_t v___x_2184_; size_t v___x_2185_; size_t v___x_2186_; uint8_t v___x_2187_; 
v___x_2183_ = lean_sarray_size(v_a_2165_);
v___x_2184_ = ((size_t)3ULL);
v___x_2185_ = lean_usize_land(v___x_2183_, v___x_2184_);
v___x_2186_ = ((size_t)1ULL);
v___x_2187_ = lean_usize_dec_eq(v___x_2185_, v___x_2186_);
if (v___x_2187_ == 0)
{
uint64_t v___x_2188_; 
v___x_2188_ = l_Nat_Big_low64(v_a_2165_);
return v___x_2188_;
}
else
{
lean_inc(v_a_2165_);
v_mag_2167_ = v_a_2165_;
goto v___jp_2166_;
}
}
else
{
size_t v___x_2189_; uint32_t v_v_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; uint8_t v___x_2193_; 
v___x_2189_ = lean_unbox(v_a_2165_);
v_v_2190_ = lean_usize_to_uint32(v___x_2189_);
v___x_2191_ = l_System_Platform_numBits;
v___x_2192_ = lean_unsigned_to_nat(64u);
v___x_2193_ = lean_nat_dec_eq(v___x_2191_, v___x_2192_);
if (v___x_2193_ == 0)
{
uint32_t v___x_2194_; uint32_t v___x_2195_; uint32_t v___x_2196_; uint8_t v___x_2197_; 
v___x_2194_ = 1073741824;
v___x_2195_ = lean_uint32_land(v_v_2190_, v___x_2194_);
v___x_2196_ = 0;
v___x_2197_ = lean_uint32_dec_eq(v___x_2195_, v___x_2196_);
if (v___x_2197_ == 0)
{
uint32_t v___x_2198_; uint32_t v___x_2199_; 
v___x_2198_ = 2147483648;
v___x_2199_ = lean_uint32_lor(v_v_2190_, v___x_2198_);
v___y_2172_ = v___x_2199_;
goto v___jp_2171_;
}
else
{
v___y_2172_ = v_v_2190_;
goto v___jp_2171_;
}
}
else
{
v___y_2172_ = v_v_2190_;
goto v___jp_2171_;
}
}
v___jp_2166_:
{
uint64_t v___x_2168_; uint64_t v___x_2169_; uint64_t v___x_2170_; 
v___x_2168_ = 0ULL;
v___x_2169_ = l_Nat_Big_low64(v_mag_2167_);
lean_dec_ref(v_mag_2167_);
v___x_2170_ = lean_uint64_sub(v___x_2168_, v___x_2169_);
return v___x_2170_;
}
v___jp_2171_:
{
uint64_t v___x_2173_; lean_object* v___x_2174_; uint64_t v___x_2175_; uint8_t v___x_2176_; 
v___x_2173_ = lean_int32_to_int64(v___y_2172_);
v___x_2174_ = lean_unsigned_to_nat(0u);
v___x_2175_ = lean_int64_of_nat(v___x_2174_);
v___x_2176_ = lean_int64_dec_lt(v___x_2173_, v___x_2175_);
if (v___x_2176_ == 0)
{
lean_object* v___x_2177_; uint64_t v___x_2178_; 
v___x_2177_ = l_Nat_Big_ofUInt64(v___x_2173_);
v___x_2178_ = l_Nat_Big_low64(v___x_2177_);
lean_dec_ref(v___x_2177_);
return v___x_2178_;
}
else
{
uint64_t v___x_2179_; uint64_t v___x_2180_; lean_object* v___x_2181_; 
v___x_2179_ = 0ULL;
v___x_2180_ = lean_uint64_sub(v___x_2179_, v___x_2173_);
v___x_2181_ = l_Nat_Big_ofUInt64(v___x_2180_);
v_mag_2167_ = v___x_2181_;
goto v___jp_2166_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_low64Int___boxed(lean_object* v_a_2200_){
_start:
{
uint64_t v_res_2201_; lean_object* v_r_2202_; 
v_res_2201_ = l_Nat_Big_Runtime_low64Int(v_a_2200_);
lean_dec(v_a_2200_);
v_r_2202_ = lean_box_uint64(v_res_2201_);
return v_r_2202_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int8_of_big_int(lean_object* v_a_2203_){
_start:
{
lean_object* v_mag_2205_; uint32_t v___y_2211_; uint8_t v___x_2222_; 
v___x_2222_ = lean_is_scalar(v_a_2203_);
if (v___x_2222_ == 0)
{
size_t v___x_2223_; size_t v___x_2224_; size_t v___x_2225_; size_t v___x_2226_; uint8_t v___x_2227_; 
v___x_2223_ = lean_sarray_size(v_a_2203_);
v___x_2224_ = ((size_t)3ULL);
v___x_2225_ = lean_usize_land(v___x_2223_, v___x_2224_);
v___x_2226_ = ((size_t)1ULL);
v___x_2227_ = lean_usize_dec_eq(v___x_2225_, v___x_2226_);
if (v___x_2227_ == 0)
{
uint64_t v___x_2228_; uint8_t v___x_2229_; 
v___x_2228_ = l_Nat_Big_low64(v_a_2203_);
lean_dec(v_a_2203_);
v___x_2229_ = lean_uint64_to_uint8(v___x_2228_);
return v___x_2229_;
}
else
{
v_mag_2205_ = v_a_2203_;
goto v___jp_2204_;
}
}
else
{
size_t v___x_2230_; uint32_t v_v_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; uint8_t v___x_2234_; 
v___x_2230_ = lean_unbox(v_a_2203_);
lean_dec(v_a_2203_);
v_v_2231_ = lean_usize_to_uint32(v___x_2230_);
v___x_2232_ = l_System_Platform_numBits;
v___x_2233_ = lean_unsigned_to_nat(64u);
v___x_2234_ = lean_nat_dec_eq(v___x_2232_, v___x_2233_);
if (v___x_2234_ == 0)
{
uint32_t v___x_2235_; uint32_t v___x_2236_; uint32_t v___x_2237_; uint8_t v___x_2238_; 
v___x_2235_ = 1073741824;
v___x_2236_ = lean_uint32_land(v_v_2231_, v___x_2235_);
v___x_2237_ = 0;
v___x_2238_ = lean_uint32_dec_eq(v___x_2236_, v___x_2237_);
if (v___x_2238_ == 0)
{
uint32_t v___x_2239_; uint32_t v___x_2240_; 
v___x_2239_ = 2147483648;
v___x_2240_ = lean_uint32_lor(v_v_2231_, v___x_2239_);
v___y_2211_ = v___x_2240_;
goto v___jp_2210_;
}
else
{
v___y_2211_ = v_v_2231_;
goto v___jp_2210_;
}
}
else
{
v___y_2211_ = v_v_2231_;
goto v___jp_2210_;
}
}
v___jp_2204_:
{
uint64_t v___x_2206_; uint64_t v___x_2207_; uint64_t v___x_2208_; uint8_t v___x_2209_; 
v___x_2206_ = 0ULL;
v___x_2207_ = l_Nat_Big_low64(v_mag_2205_);
lean_dec_ref(v_mag_2205_);
v___x_2208_ = lean_uint64_sub(v___x_2206_, v___x_2207_);
v___x_2209_ = lean_uint64_to_uint8(v___x_2208_);
return v___x_2209_;
}
v___jp_2210_:
{
uint64_t v___x_2212_; lean_object* v___x_2213_; uint64_t v___x_2214_; uint8_t v___x_2215_; 
v___x_2212_ = lean_int32_to_int64(v___y_2211_);
v___x_2213_ = lean_unsigned_to_nat(0u);
v___x_2214_ = lean_int64_of_nat(v___x_2213_);
v___x_2215_ = lean_int64_dec_lt(v___x_2212_, v___x_2214_);
if (v___x_2215_ == 0)
{
lean_object* v___x_2216_; uint64_t v___x_2217_; uint8_t v___x_2218_; 
v___x_2216_ = l_Nat_Big_ofUInt64(v___x_2212_);
v___x_2217_ = l_Nat_Big_low64(v___x_2216_);
lean_dec_ref(v___x_2216_);
v___x_2218_ = lean_uint64_to_uint8(v___x_2217_);
return v___x_2218_;
}
else
{
uint64_t v___x_2219_; uint64_t v___x_2220_; lean_object* v___x_2221_; 
v___x_2219_ = 0ULL;
v___x_2220_ = lean_uint64_sub(v___x_2219_, v___x_2212_);
v___x_2221_ = l_Nat_Big_ofUInt64(v___x_2220_);
v_mag_2205_ = v___x_2221_;
goto v___jp_2204_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int8OfBigInt___boxed(lean_object* v_a_2241_){
_start:
{
uint8_t v_res_2242_; lean_object* v_r_2243_; 
v_res_2242_ = lean_bignum_int8_of_big_int(v_a_2241_);
v_r_2243_ = lean_box(v_res_2242_);
return v_r_2243_;
}
}
LEAN_EXPORT uint16_t lean_bignum_int16_of_big_int(lean_object* v_a_2244_){
_start:
{
lean_object* v_mag_2246_; uint32_t v___y_2252_; uint8_t v___x_2263_; 
v___x_2263_ = lean_is_scalar(v_a_2244_);
if (v___x_2263_ == 0)
{
size_t v___x_2264_; size_t v___x_2265_; size_t v___x_2266_; size_t v___x_2267_; uint8_t v___x_2268_; 
v___x_2264_ = lean_sarray_size(v_a_2244_);
v___x_2265_ = ((size_t)3ULL);
v___x_2266_ = lean_usize_land(v___x_2264_, v___x_2265_);
v___x_2267_ = ((size_t)1ULL);
v___x_2268_ = lean_usize_dec_eq(v___x_2266_, v___x_2267_);
if (v___x_2268_ == 0)
{
uint64_t v___x_2269_; uint16_t v___x_2270_; 
v___x_2269_ = l_Nat_Big_low64(v_a_2244_);
lean_dec(v_a_2244_);
v___x_2270_ = lean_uint64_to_uint16(v___x_2269_);
return v___x_2270_;
}
else
{
v_mag_2246_ = v_a_2244_;
goto v___jp_2245_;
}
}
else
{
size_t v___x_2271_; uint32_t v_v_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; uint8_t v___x_2275_; 
v___x_2271_ = lean_unbox(v_a_2244_);
lean_dec(v_a_2244_);
v_v_2272_ = lean_usize_to_uint32(v___x_2271_);
v___x_2273_ = l_System_Platform_numBits;
v___x_2274_ = lean_unsigned_to_nat(64u);
v___x_2275_ = lean_nat_dec_eq(v___x_2273_, v___x_2274_);
if (v___x_2275_ == 0)
{
uint32_t v___x_2276_; uint32_t v___x_2277_; uint32_t v___x_2278_; uint8_t v___x_2279_; 
v___x_2276_ = 1073741824;
v___x_2277_ = lean_uint32_land(v_v_2272_, v___x_2276_);
v___x_2278_ = 0;
v___x_2279_ = lean_uint32_dec_eq(v___x_2277_, v___x_2278_);
if (v___x_2279_ == 0)
{
uint32_t v___x_2280_; uint32_t v___x_2281_; 
v___x_2280_ = 2147483648;
v___x_2281_ = lean_uint32_lor(v_v_2272_, v___x_2280_);
v___y_2252_ = v___x_2281_;
goto v___jp_2251_;
}
else
{
v___y_2252_ = v_v_2272_;
goto v___jp_2251_;
}
}
else
{
v___y_2252_ = v_v_2272_;
goto v___jp_2251_;
}
}
v___jp_2245_:
{
uint64_t v___x_2247_; uint64_t v___x_2248_; uint64_t v___x_2249_; uint16_t v___x_2250_; 
v___x_2247_ = 0ULL;
v___x_2248_ = l_Nat_Big_low64(v_mag_2246_);
lean_dec_ref(v_mag_2246_);
v___x_2249_ = lean_uint64_sub(v___x_2247_, v___x_2248_);
v___x_2250_ = lean_uint64_to_uint16(v___x_2249_);
return v___x_2250_;
}
v___jp_2251_:
{
uint64_t v___x_2253_; lean_object* v___x_2254_; uint64_t v___x_2255_; uint8_t v___x_2256_; 
v___x_2253_ = lean_int32_to_int64(v___y_2252_);
v___x_2254_ = lean_unsigned_to_nat(0u);
v___x_2255_ = lean_int64_of_nat(v___x_2254_);
v___x_2256_ = lean_int64_dec_lt(v___x_2253_, v___x_2255_);
if (v___x_2256_ == 0)
{
lean_object* v___x_2257_; uint64_t v___x_2258_; uint16_t v___x_2259_; 
v___x_2257_ = l_Nat_Big_ofUInt64(v___x_2253_);
v___x_2258_ = l_Nat_Big_low64(v___x_2257_);
lean_dec_ref(v___x_2257_);
v___x_2259_ = lean_uint64_to_uint16(v___x_2258_);
return v___x_2259_;
}
else
{
uint64_t v___x_2260_; uint64_t v___x_2261_; lean_object* v___x_2262_; 
v___x_2260_ = 0ULL;
v___x_2261_ = lean_uint64_sub(v___x_2260_, v___x_2253_);
v___x_2262_ = l_Nat_Big_ofUInt64(v___x_2261_);
v_mag_2246_ = v___x_2262_;
goto v___jp_2245_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int16OfBigInt___boxed(lean_object* v_a_2282_){
_start:
{
uint16_t v_res_2283_; lean_object* v_r_2284_; 
v_res_2283_ = lean_bignum_int16_of_big_int(v_a_2282_);
v_r_2284_ = lean_box(v_res_2283_);
return v_r_2284_;
}
}
LEAN_EXPORT uint32_t lean_bignum_int32_of_big_int(lean_object* v_a_2285_){
_start:
{
lean_object* v_mag_2287_; uint32_t v___y_2293_; uint8_t v___x_2304_; 
v___x_2304_ = lean_is_scalar(v_a_2285_);
if (v___x_2304_ == 0)
{
size_t v___x_2305_; size_t v___x_2306_; size_t v___x_2307_; size_t v___x_2308_; uint8_t v___x_2309_; 
v___x_2305_ = lean_sarray_size(v_a_2285_);
v___x_2306_ = ((size_t)3ULL);
v___x_2307_ = lean_usize_land(v___x_2305_, v___x_2306_);
v___x_2308_ = ((size_t)1ULL);
v___x_2309_ = lean_usize_dec_eq(v___x_2307_, v___x_2308_);
if (v___x_2309_ == 0)
{
uint64_t v___x_2310_; uint32_t v___x_2311_; 
v___x_2310_ = l_Nat_Big_low64(v_a_2285_);
lean_dec(v_a_2285_);
v___x_2311_ = lean_uint64_to_uint32(v___x_2310_);
return v___x_2311_;
}
else
{
v_mag_2287_ = v_a_2285_;
goto v___jp_2286_;
}
}
else
{
size_t v___x_2312_; uint32_t v_v_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; uint8_t v___x_2316_; 
v___x_2312_ = lean_unbox(v_a_2285_);
lean_dec(v_a_2285_);
v_v_2313_ = lean_usize_to_uint32(v___x_2312_);
v___x_2314_ = l_System_Platform_numBits;
v___x_2315_ = lean_unsigned_to_nat(64u);
v___x_2316_ = lean_nat_dec_eq(v___x_2314_, v___x_2315_);
if (v___x_2316_ == 0)
{
uint32_t v___x_2317_; uint32_t v___x_2318_; uint32_t v___x_2319_; uint8_t v___x_2320_; 
v___x_2317_ = 1073741824;
v___x_2318_ = lean_uint32_land(v_v_2313_, v___x_2317_);
v___x_2319_ = 0;
v___x_2320_ = lean_uint32_dec_eq(v___x_2318_, v___x_2319_);
if (v___x_2320_ == 0)
{
uint32_t v___x_2321_; uint32_t v___x_2322_; 
v___x_2321_ = 2147483648;
v___x_2322_ = lean_uint32_lor(v_v_2313_, v___x_2321_);
v___y_2293_ = v___x_2322_;
goto v___jp_2292_;
}
else
{
v___y_2293_ = v_v_2313_;
goto v___jp_2292_;
}
}
else
{
v___y_2293_ = v_v_2313_;
goto v___jp_2292_;
}
}
v___jp_2286_:
{
uint64_t v___x_2288_; uint64_t v___x_2289_; uint64_t v___x_2290_; uint32_t v___x_2291_; 
v___x_2288_ = 0ULL;
v___x_2289_ = l_Nat_Big_low64(v_mag_2287_);
lean_dec_ref(v_mag_2287_);
v___x_2290_ = lean_uint64_sub(v___x_2288_, v___x_2289_);
v___x_2291_ = lean_uint64_to_uint32(v___x_2290_);
return v___x_2291_;
}
v___jp_2292_:
{
uint64_t v___x_2294_; lean_object* v___x_2295_; uint64_t v___x_2296_; uint8_t v___x_2297_; 
v___x_2294_ = lean_int32_to_int64(v___y_2293_);
v___x_2295_ = lean_unsigned_to_nat(0u);
v___x_2296_ = lean_int64_of_nat(v___x_2295_);
v___x_2297_ = lean_int64_dec_lt(v___x_2294_, v___x_2296_);
if (v___x_2297_ == 0)
{
lean_object* v___x_2298_; uint64_t v___x_2299_; uint32_t v___x_2300_; 
v___x_2298_ = l_Nat_Big_ofUInt64(v___x_2294_);
v___x_2299_ = l_Nat_Big_low64(v___x_2298_);
lean_dec_ref(v___x_2298_);
v___x_2300_ = lean_uint64_to_uint32(v___x_2299_);
return v___x_2300_;
}
else
{
uint64_t v___x_2301_; uint64_t v___x_2302_; lean_object* v___x_2303_; 
v___x_2301_ = 0ULL;
v___x_2302_ = lean_uint64_sub(v___x_2301_, v___x_2294_);
v___x_2303_ = l_Nat_Big_ofUInt64(v___x_2302_);
v_mag_2287_ = v___x_2303_;
goto v___jp_2286_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int32OfBigInt___boxed(lean_object* v_a_2323_){
_start:
{
uint32_t v_res_2324_; lean_object* v_r_2325_; 
v_res_2324_ = lean_bignum_int32_of_big_int(v_a_2323_);
v_r_2325_ = lean_box_uint32(v_res_2324_);
return v_r_2325_;
}
}
LEAN_EXPORT uint64_t lean_bignum_int64_of_big_int(lean_object* v_a_2326_){
_start:
{
lean_object* v_mag_2328_; uint32_t v___y_2333_; uint8_t v___x_2343_; 
v___x_2343_ = lean_is_scalar(v_a_2326_);
if (v___x_2343_ == 0)
{
size_t v___x_2344_; size_t v___x_2345_; size_t v___x_2346_; size_t v___x_2347_; uint8_t v___x_2348_; 
v___x_2344_ = lean_sarray_size(v_a_2326_);
v___x_2345_ = ((size_t)3ULL);
v___x_2346_ = lean_usize_land(v___x_2344_, v___x_2345_);
v___x_2347_ = ((size_t)1ULL);
v___x_2348_ = lean_usize_dec_eq(v___x_2346_, v___x_2347_);
if (v___x_2348_ == 0)
{
uint64_t v___x_2349_; 
v___x_2349_ = l_Nat_Big_low64(v_a_2326_);
lean_dec(v_a_2326_);
return v___x_2349_;
}
else
{
v_mag_2328_ = v_a_2326_;
goto v___jp_2327_;
}
}
else
{
size_t v___x_2350_; uint32_t v_v_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; uint8_t v___x_2354_; 
v___x_2350_ = lean_unbox(v_a_2326_);
lean_dec(v_a_2326_);
v_v_2351_ = lean_usize_to_uint32(v___x_2350_);
v___x_2352_ = l_System_Platform_numBits;
v___x_2353_ = lean_unsigned_to_nat(64u);
v___x_2354_ = lean_nat_dec_eq(v___x_2352_, v___x_2353_);
if (v___x_2354_ == 0)
{
uint32_t v___x_2355_; uint32_t v___x_2356_; uint32_t v___x_2357_; uint8_t v___x_2358_; 
v___x_2355_ = 1073741824;
v___x_2356_ = lean_uint32_land(v_v_2351_, v___x_2355_);
v___x_2357_ = 0;
v___x_2358_ = lean_uint32_dec_eq(v___x_2356_, v___x_2357_);
if (v___x_2358_ == 0)
{
uint32_t v___x_2359_; uint32_t v___x_2360_; 
v___x_2359_ = 2147483648;
v___x_2360_ = lean_uint32_lor(v_v_2351_, v___x_2359_);
v___y_2333_ = v___x_2360_;
goto v___jp_2332_;
}
else
{
v___y_2333_ = v_v_2351_;
goto v___jp_2332_;
}
}
else
{
v___y_2333_ = v_v_2351_;
goto v___jp_2332_;
}
}
v___jp_2327_:
{
uint64_t v___x_2329_; uint64_t v___x_2330_; uint64_t v___x_2331_; 
v___x_2329_ = 0ULL;
v___x_2330_ = l_Nat_Big_low64(v_mag_2328_);
lean_dec_ref(v_mag_2328_);
v___x_2331_ = lean_uint64_sub(v___x_2329_, v___x_2330_);
return v___x_2331_;
}
v___jp_2332_:
{
uint64_t v___x_2334_; lean_object* v___x_2335_; uint64_t v___x_2336_; uint8_t v___x_2337_; 
v___x_2334_ = lean_int32_to_int64(v___y_2333_);
v___x_2335_ = lean_unsigned_to_nat(0u);
v___x_2336_ = lean_int64_of_nat(v___x_2335_);
v___x_2337_ = lean_int64_dec_lt(v___x_2334_, v___x_2336_);
if (v___x_2337_ == 0)
{
lean_object* v___x_2338_; uint64_t v___x_2339_; 
v___x_2338_ = l_Nat_Big_ofUInt64(v___x_2334_);
v___x_2339_ = l_Nat_Big_low64(v___x_2338_);
lean_dec_ref(v___x_2338_);
return v___x_2339_;
}
else
{
uint64_t v___x_2340_; uint64_t v___x_2341_; lean_object* v___x_2342_; 
v___x_2340_ = 0ULL;
v___x_2341_ = lean_uint64_sub(v___x_2340_, v___x_2334_);
v___x_2342_ = l_Nat_Big_ofUInt64(v___x_2341_);
v_mag_2328_ = v___x_2342_;
goto v___jp_2327_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int64OfBigInt___boxed(lean_object* v_a_2361_){
_start:
{
uint64_t v_res_2362_; lean_object* v_r_2363_; 
v_res_2362_ = lean_bignum_int64_of_big_int(v_a_2361_);
v_r_2363_ = lean_box_uint64(v_res_2362_);
return v_r_2363_;
}
}
LEAN_EXPORT size_t lean_bignum_isize_of_big_int(lean_object* v_a_2364_){
_start:
{
lean_object* v_mag_2366_; uint32_t v___y_2372_; uint8_t v___x_2383_; 
v___x_2383_ = lean_is_scalar(v_a_2364_);
if (v___x_2383_ == 0)
{
size_t v___x_2384_; size_t v___x_2385_; size_t v___x_2386_; size_t v___x_2387_; uint8_t v___x_2388_; 
v___x_2384_ = lean_sarray_size(v_a_2364_);
v___x_2385_ = ((size_t)3ULL);
v___x_2386_ = lean_usize_land(v___x_2384_, v___x_2385_);
v___x_2387_ = ((size_t)1ULL);
v___x_2388_ = lean_usize_dec_eq(v___x_2386_, v___x_2387_);
if (v___x_2388_ == 0)
{
uint64_t v___x_2389_; size_t v___x_2390_; 
v___x_2389_ = l_Nat_Big_low64(v_a_2364_);
lean_dec(v_a_2364_);
v___x_2390_ = lean_uint64_to_usize(v___x_2389_);
return v___x_2390_;
}
else
{
v_mag_2366_ = v_a_2364_;
goto v___jp_2365_;
}
}
else
{
size_t v___x_2391_; uint32_t v_v_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; uint8_t v___x_2395_; 
v___x_2391_ = lean_unbox(v_a_2364_);
lean_dec(v_a_2364_);
v_v_2392_ = lean_usize_to_uint32(v___x_2391_);
v___x_2393_ = l_System_Platform_numBits;
v___x_2394_ = lean_unsigned_to_nat(64u);
v___x_2395_ = lean_nat_dec_eq(v___x_2393_, v___x_2394_);
if (v___x_2395_ == 0)
{
uint32_t v___x_2396_; uint32_t v___x_2397_; uint32_t v___x_2398_; uint8_t v___x_2399_; 
v___x_2396_ = 1073741824;
v___x_2397_ = lean_uint32_land(v_v_2392_, v___x_2396_);
v___x_2398_ = 0;
v___x_2399_ = lean_uint32_dec_eq(v___x_2397_, v___x_2398_);
if (v___x_2399_ == 0)
{
uint32_t v___x_2400_; uint32_t v___x_2401_; 
v___x_2400_ = 2147483648;
v___x_2401_ = lean_uint32_lor(v_v_2392_, v___x_2400_);
v___y_2372_ = v___x_2401_;
goto v___jp_2371_;
}
else
{
v___y_2372_ = v_v_2392_;
goto v___jp_2371_;
}
}
else
{
v___y_2372_ = v_v_2392_;
goto v___jp_2371_;
}
}
v___jp_2365_:
{
uint64_t v___x_2367_; uint64_t v___x_2368_; uint64_t v___x_2369_; size_t v___x_2370_; 
v___x_2367_ = 0ULL;
v___x_2368_ = l_Nat_Big_low64(v_mag_2366_);
lean_dec_ref(v_mag_2366_);
v___x_2369_ = lean_uint64_sub(v___x_2367_, v___x_2368_);
v___x_2370_ = lean_uint64_to_usize(v___x_2369_);
return v___x_2370_;
}
v___jp_2371_:
{
uint64_t v___x_2373_; lean_object* v___x_2374_; uint64_t v___x_2375_; uint8_t v___x_2376_; 
v___x_2373_ = lean_int32_to_int64(v___y_2372_);
v___x_2374_ = lean_unsigned_to_nat(0u);
v___x_2375_ = lean_int64_of_nat(v___x_2374_);
v___x_2376_ = lean_int64_dec_lt(v___x_2373_, v___x_2375_);
if (v___x_2376_ == 0)
{
lean_object* v___x_2377_; uint64_t v___x_2378_; size_t v___x_2379_; 
v___x_2377_ = l_Nat_Big_ofUInt64(v___x_2373_);
v___x_2378_ = l_Nat_Big_low64(v___x_2377_);
lean_dec_ref(v___x_2377_);
v___x_2379_ = lean_uint64_to_usize(v___x_2378_);
return v___x_2379_;
}
else
{
uint64_t v___x_2380_; uint64_t v___x_2381_; lean_object* v___x_2382_; 
v___x_2380_ = 0ULL;
v___x_2381_ = lean_uint64_sub(v___x_2380_, v___x_2373_);
v___x_2382_ = l_Nat_Big_ofUInt64(v___x_2381_);
v_mag_2366_ = v___x_2382_;
goto v___jp_2365_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isizeOfBigInt___boxed(lean_object* v_a_2402_){
_start:
{
size_t v_res_2403_; lean_object* v_r_2404_; 
v_res_2403_ = lean_bignum_isize_of_big_int(v_a_2402_);
v_r_2404_ = lean_box_usize(v_res_2403_);
return v_r_2404_;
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
