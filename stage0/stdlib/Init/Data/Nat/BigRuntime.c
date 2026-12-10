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
lean_inc_ref(v_s_221_);
v_b_225_ = lean_string_to_utf8(v_s_221_);
v___x_226_ = lean_unsigned_to_nat(0u);
v___x_227_ = lean_byte_array_size(v_b_225_);
v___x_228_ = lean_nat_dec_lt(v___x_226_, v___x_227_);
if (v___x_228_ == 0)
{
lean_dec_ref(v_b_225_);
lean_dec_ref(v_s_221_);
goto v___jp_222_;
}
else
{
uint8_t v___x_229_; 
v___x_229_ = l_Nat_Big_Runtime_digitsFrom(v_b_225_, v___x_226_);
lean_dec_ref(v_b_225_);
if (v___x_229_ == 0)
{
lean_dec_ref(v_s_221_);
goto v___jp_222_;
}
else
{
lean_object* v___x_230_; size_t v___x_231_; size_t v___x_232_; size_t v___x_233_; size_t v___x_234_; uint8_t v___x_235_; 
v___x_230_ = l_Nat_Big_ofDecimal(v_s_221_);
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
lean_object* v_b_248_; lean_object* v___x_249_; lean_object* v___x_250_; uint8_t v___y_252_; lean_object* v___y_253_; uint8_t v___x_258_; 
lean_inc_ref(v_s_243_);
v_b_248_ = lean_string_to_utf8(v_s_243_);
v___x_249_ = lean_unsigned_to_nat(0u);
v___x_250_ = lean_byte_array_size(v_b_248_);
v___x_258_ = lean_nat_dec_lt(v___x_249_, v___x_250_);
if (v___x_258_ == 0)
{
v___y_252_ = v___x_258_;
v___y_253_ = v___x_249_;
goto v___jp_251_;
}
else
{
uint8_t v___x_259_; uint8_t v___x_260_; uint8_t v___x_261_; 
v___x_259_ = lean_byte_array_fget(v_b_248_, v___x_249_);
v___x_260_ = 45;
v___x_261_ = lean_uint8_dec_eq(v___x_259_, v___x_260_);
if (v___x_261_ == 0)
{
v___y_252_ = v___x_261_;
v___y_253_ = v___x_249_;
goto v___jp_251_;
}
else
{
lean_object* v___x_262_; 
v___x_262_ = lean_unsigned_to_nat(1u);
v___y_252_ = v___x_261_;
v___y_253_ = v___x_262_;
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
lean_dec_ref(v_s_243_);
goto v___jp_244_;
}
else
{
uint8_t v___x_255_; 
v___x_255_ = l_Nat_Big_Runtime_digitsFrom(v_b_248_, v___y_253_);
lean_dec_ref(v_b_248_);
if (v___x_255_ == 0)
{
lean_dec_ref(v_s_243_);
goto v___jp_244_;
}
else
{
lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_256_ = l_Nat_Big_ofDecimal(v_s_243_);
v___x_257_ = l_Nat_Big_Runtime_ofIntMag(v___y_252_, v___x_256_);
return v___x_257_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_to_decimal(lean_object* v_n_263_){
_start:
{
uint8_t v___x_264_; 
v___x_264_ = lean_is_scalar(v_n_263_);
if (v___x_264_ == 0)
{
lean_object* v___x_265_; 
v___x_265_ = l_Nat_Big_toDecimal(v_n_263_);
return v___x_265_;
}
else
{
size_t v___x_266_; uint64_t v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_266_ = lean_unbox(v_n_263_);
lean_dec(v_n_263_);
v___x_267_ = lean_usize_to_uint64(v___x_266_);
v___x_268_ = l_Nat_Big_ofUInt64(v___x_267_);
v___x_269_ = l_Nat_Big_toDecimal(v___x_268_);
return v___x_269_;
}
}
}
LEAN_EXPORT lean_object* lean_big_size_t_to_int(size_t v_n_270_){
_start:
{
uint8_t v___x_271_; uint64_t v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_271_ = 0;
v___x_272_ = lean_usize_to_uint64(v_n_270_);
v___x_273_ = l_Nat_Big_ofUInt64(v___x_272_);
v___x_274_ = l_Nat_Big_Runtime_ofIntMag(v___x_271_, v___x_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigSizeTToInt___boxed(lean_object* v_n_275_){
_start:
{
size_t v_n_boxed_276_; lean_object* v_res_277_; 
v_n_boxed_276_ = lean_unbox_usize(v_n_275_);
lean_dec(v_n_275_);
v_res_277_ = lean_big_size_t_to_int(v_n_boxed_276_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* lean_bignum_big_int64_to_int(uint64_t v_n_278_){
_start:
{
lean_object* v___x_279_; uint64_t v___x_280_; uint8_t v___x_281_; 
v___x_279_ = lean_unsigned_to_nat(0u);
v___x_280_ = lean_int64_of_nat(v___x_279_);
v___x_281_ = lean_int64_dec_lt(v_n_278_, v___x_280_);
if (v___x_281_ == 0)
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = l_Nat_Big_ofUInt64(v_n_278_);
v___x_283_ = l_Nat_Big_Runtime_ofIntMag(v___x_281_, v___x_282_);
return v___x_283_;
}
else
{
uint64_t v___x_284_; uint64_t v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_284_ = 0ULL;
v___x_285_ = lean_uint64_sub(v___x_284_, v_n_278_);
v___x_286_ = l_Nat_Big_ofUInt64(v___x_285_);
v___x_287_ = l_Nat_Big_Runtime_ofIntMag(v___x_281_, v___x_286_);
return v___x_287_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigInt64ToInt___boxed(lean_object* v_n_288_){
_start:
{
uint64_t v_n_boxed_289_; lean_object* v_res_290_; 
v_n_boxed_289_ = lean_unbox_uint64(v_n_288_);
lean_dec_ref(v_n_288_);
v_res_290_ = lean_bignum_big_int64_to_int(v_n_boxed_289_);
return v_res_290_;
}
}
LEAN_EXPORT lean_object* lean_bignum_big_int_to_int(uint32_t v_n_291_){
_start:
{
uint64_t v___x_292_; lean_object* v___x_293_; 
v___x_292_ = lean_int32_to_int64(v_n_291_);
v___x_293_ = lean_bignum_big_int64_to_int(v___x_292_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_bigIntToInt___boxed(lean_object* v_n_294_){
_start:
{
uint32_t v_n_boxed_295_; lean_object* v_res_296_; 
v_n_boxed_295_ = lean_unbox_uint32(v_n_294_);
lean_dec(v_n_294_);
v_res_296_ = lean_bignum_big_int_to_int(v_n_boxed_295_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_succ(lean_object* v_a_297_){
_start:
{
lean_object* v___y_299_; uint8_t v___x_315_; 
v___x_315_ = lean_is_scalar(v_a_297_);
if (v___x_315_ == 0)
{
v___y_299_ = v_a_297_;
goto v___jp_298_;
}
else
{
size_t v___x_316_; uint64_t v___x_317_; lean_object* v___x_318_; 
v___x_316_ = lean_unbox(v_a_297_);
lean_dec(v_a_297_);
v___x_317_ = lean_usize_to_uint64(v___x_316_);
v___x_318_ = l_Nat_Big_ofUInt64(v___x_317_);
v___y_299_ = v___x_318_;
goto v___jp_298_;
}
v___jp_298_:
{
uint64_t v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; size_t v___x_303_; size_t v___x_304_; size_t v___x_305_; size_t v___x_306_; uint8_t v___x_307_; 
v___x_300_ = 1ULL;
v___x_301_ = l_Nat_Big_ofUInt64(v___x_300_);
v___x_302_ = l_Nat_Big_add(v___y_299_, v___x_301_);
lean_dec_ref(v___x_301_);
lean_dec_ref(v___y_299_);
v___x_303_ = lean_sarray_size(v___x_302_);
v___x_304_ = ((size_t)3ULL);
v___x_305_ = lean_usize_shift_right(v___x_303_, v___x_304_);
v___x_306_ = ((size_t)1ULL);
v___x_307_ = lean_usize_dec_le(v___x_305_, v___x_306_);
if (v___x_307_ == 0)
{
return v___x_302_;
}
else
{
uint64_t v_v_308_; size_t v___x_309_; size_t v___x_310_; uint64_t v___x_311_; uint8_t v___x_312_; 
v_v_308_ = l_Nat_Big_low64(v___x_302_);
v___x_309_ = ((size_t)18446744073709551615ULL);
v___x_310_ = lean_usize_shift_right(v___x_309_, v___x_306_);
v___x_311_ = lean_usize_to_uint64(v___x_310_);
v___x_312_ = lean_uint64_dec_le(v_v_308_, v___x_311_);
if (v___x_312_ == 0)
{
return v___x_302_;
}
else
{
size_t v___x_313_; lean_object* v___x_314_; 
lean_dec_ref(v___x_302_);
v___x_313_ = lean_uint64_to_usize(v_v_308_);
v___x_314_ = lean_box(v___x_313_);
return v___x_314_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_add(lean_object* v_a_319_, lean_object* v_b_320_){
_start:
{
lean_object* v___y_322_; lean_object* v___y_323_; lean_object* v___y_338_; uint8_t v___x_343_; 
v___x_343_ = lean_is_scalar(v_a_319_);
if (v___x_343_ == 0)
{
v___y_338_ = v_a_319_;
goto v___jp_337_;
}
else
{
size_t v___x_344_; uint64_t v___x_345_; lean_object* v___x_346_; 
v___x_344_ = lean_unbox(v_a_319_);
lean_dec(v_a_319_);
v___x_345_ = lean_usize_to_uint64(v___x_344_);
v___x_346_ = l_Nat_Big_ofUInt64(v___x_345_);
v___y_338_ = v___x_346_;
goto v___jp_337_;
}
v___jp_321_:
{
lean_object* v___x_324_; size_t v___x_325_; size_t v___x_326_; size_t v___x_327_; size_t v___x_328_; uint8_t v___x_329_; 
v___x_324_ = l_Nat_Big_add(v___y_322_, v___y_323_);
lean_dec_ref(v___y_323_);
lean_dec_ref(v___y_322_);
v___x_325_ = lean_sarray_size(v___x_324_);
v___x_326_ = ((size_t)3ULL);
v___x_327_ = lean_usize_shift_right(v___x_325_, v___x_326_);
v___x_328_ = ((size_t)1ULL);
v___x_329_ = lean_usize_dec_le(v___x_327_, v___x_328_);
if (v___x_329_ == 0)
{
return v___x_324_;
}
else
{
uint64_t v_v_330_; size_t v___x_331_; size_t v___x_332_; uint64_t v___x_333_; uint8_t v___x_334_; 
v_v_330_ = l_Nat_Big_low64(v___x_324_);
v___x_331_ = ((size_t)18446744073709551615ULL);
v___x_332_ = lean_usize_shift_right(v___x_331_, v___x_328_);
v___x_333_ = lean_usize_to_uint64(v___x_332_);
v___x_334_ = lean_uint64_dec_le(v_v_330_, v___x_333_);
if (v___x_334_ == 0)
{
return v___x_324_;
}
else
{
size_t v___x_335_; lean_object* v___x_336_; 
lean_dec_ref(v___x_324_);
v___x_335_ = lean_uint64_to_usize(v_v_330_);
v___x_336_ = lean_box(v___x_335_);
return v___x_336_;
}
}
}
v___jp_337_:
{
uint8_t v___x_339_; 
v___x_339_ = lean_is_scalar(v_b_320_);
if (v___x_339_ == 0)
{
v___y_322_ = v___y_338_;
v___y_323_ = v_b_320_;
goto v___jp_321_;
}
else
{
size_t v___x_340_; uint64_t v___x_341_; lean_object* v___x_342_; 
v___x_340_ = lean_unbox(v_b_320_);
lean_dec(v_b_320_);
v___x_341_ = lean_usize_to_uint64(v___x_340_);
v___x_342_ = l_Nat_Big_ofUInt64(v___x_341_);
v___y_322_ = v___y_338_;
v___y_323_ = v___x_342_;
goto v___jp_321_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_sub(lean_object* v_a_347_, lean_object* v_b_348_){
_start:
{
lean_object* v___y_350_; lean_object* v___y_351_; lean_object* v___y_366_; uint8_t v___x_371_; 
v___x_371_ = lean_is_scalar(v_a_347_);
if (v___x_371_ == 0)
{
v___y_366_ = v_a_347_;
goto v___jp_365_;
}
else
{
size_t v___x_372_; uint64_t v___x_373_; lean_object* v___x_374_; 
v___x_372_ = lean_unbox(v_a_347_);
lean_dec(v_a_347_);
v___x_373_ = lean_usize_to_uint64(v___x_372_);
v___x_374_ = l_Nat_Big_ofUInt64(v___x_373_);
v___y_366_ = v___x_374_;
goto v___jp_365_;
}
v___jp_349_:
{
lean_object* v___x_352_; size_t v___x_353_; size_t v___x_354_; size_t v___x_355_; size_t v___x_356_; uint8_t v___x_357_; 
v___x_352_ = l_Nat_Big_sub(v___y_350_, v___y_351_);
lean_dec_ref(v___y_351_);
lean_dec_ref(v___y_350_);
v___x_353_ = lean_sarray_size(v___x_352_);
v___x_354_ = ((size_t)3ULL);
v___x_355_ = lean_usize_shift_right(v___x_353_, v___x_354_);
v___x_356_ = ((size_t)1ULL);
v___x_357_ = lean_usize_dec_le(v___x_355_, v___x_356_);
if (v___x_357_ == 0)
{
return v___x_352_;
}
else
{
uint64_t v_v_358_; size_t v___x_359_; size_t v___x_360_; uint64_t v___x_361_; uint8_t v___x_362_; 
v_v_358_ = l_Nat_Big_low64(v___x_352_);
v___x_359_ = ((size_t)18446744073709551615ULL);
v___x_360_ = lean_usize_shift_right(v___x_359_, v___x_356_);
v___x_361_ = lean_usize_to_uint64(v___x_360_);
v___x_362_ = lean_uint64_dec_le(v_v_358_, v___x_361_);
if (v___x_362_ == 0)
{
return v___x_352_;
}
else
{
size_t v___x_363_; lean_object* v___x_364_; 
lean_dec_ref(v___x_352_);
v___x_363_ = lean_uint64_to_usize(v_v_358_);
v___x_364_ = lean_box(v___x_363_);
return v___x_364_;
}
}
}
v___jp_365_:
{
uint8_t v___x_367_; 
v___x_367_ = lean_is_scalar(v_b_348_);
if (v___x_367_ == 0)
{
v___y_350_ = v___y_366_;
v___y_351_ = v_b_348_;
goto v___jp_349_;
}
else
{
size_t v___x_368_; uint64_t v___x_369_; lean_object* v___x_370_; 
v___x_368_ = lean_unbox(v_b_348_);
lean_dec(v_b_348_);
v___x_369_ = lean_usize_to_uint64(v___x_368_);
v___x_370_ = l_Nat_Big_ofUInt64(v___x_369_);
v___y_350_ = v___y_366_;
v___y_351_ = v___x_370_;
goto v___jp_349_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_mul(lean_object* v_a_375_, lean_object* v_b_376_){
_start:
{
lean_object* v___y_378_; lean_object* v___y_379_; lean_object* v___y_394_; uint8_t v___x_399_; 
v___x_399_ = lean_is_scalar(v_a_375_);
if (v___x_399_ == 0)
{
v___y_394_ = v_a_375_;
goto v___jp_393_;
}
else
{
size_t v___x_400_; uint64_t v___x_401_; lean_object* v___x_402_; 
v___x_400_ = lean_unbox(v_a_375_);
lean_dec(v_a_375_);
v___x_401_ = lean_usize_to_uint64(v___x_400_);
v___x_402_ = l_Nat_Big_ofUInt64(v___x_401_);
v___y_394_ = v___x_402_;
goto v___jp_393_;
}
v___jp_377_:
{
lean_object* v___x_380_; size_t v___x_381_; size_t v___x_382_; size_t v___x_383_; size_t v___x_384_; uint8_t v___x_385_; 
v___x_380_ = l_Nat_Big_mul(v___y_378_, v___y_379_);
lean_dec_ref(v___y_379_);
lean_dec_ref(v___y_378_);
v___x_381_ = lean_sarray_size(v___x_380_);
v___x_382_ = ((size_t)3ULL);
v___x_383_ = lean_usize_shift_right(v___x_381_, v___x_382_);
v___x_384_ = ((size_t)1ULL);
v___x_385_ = lean_usize_dec_le(v___x_383_, v___x_384_);
if (v___x_385_ == 0)
{
return v___x_380_;
}
else
{
uint64_t v_v_386_; size_t v___x_387_; size_t v___x_388_; uint64_t v___x_389_; uint8_t v___x_390_; 
v_v_386_ = l_Nat_Big_low64(v___x_380_);
v___x_387_ = ((size_t)18446744073709551615ULL);
v___x_388_ = lean_usize_shift_right(v___x_387_, v___x_384_);
v___x_389_ = lean_usize_to_uint64(v___x_388_);
v___x_390_ = lean_uint64_dec_le(v_v_386_, v___x_389_);
if (v___x_390_ == 0)
{
return v___x_380_;
}
else
{
size_t v___x_391_; lean_object* v___x_392_; 
lean_dec_ref(v___x_380_);
v___x_391_ = lean_uint64_to_usize(v_v_386_);
v___x_392_ = lean_box(v___x_391_);
return v___x_392_;
}
}
}
v___jp_393_:
{
uint8_t v___x_395_; 
v___x_395_ = lean_is_scalar(v_b_376_);
if (v___x_395_ == 0)
{
v___y_378_ = v___y_394_;
v___y_379_ = v_b_376_;
goto v___jp_377_;
}
else
{
size_t v___x_396_; uint64_t v___x_397_; lean_object* v___x_398_; 
v___x_396_ = lean_unbox(v_b_376_);
lean_dec(v_b_376_);
v___x_397_ = lean_usize_to_uint64(v___x_396_);
v___x_398_ = l_Nat_Big_ofUInt64(v___x_397_);
v___y_378_ = v___y_394_;
v___y_379_ = v___x_398_;
goto v___jp_377_;
}
}
}
}
LEAN_EXPORT lean_object* lean_nat_overflow_mul(size_t v_a_403_, size_t v_b_404_){
_start:
{
uint64_t v___x_405_; lean_object* v___x_406_; uint64_t v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; size_t v___x_410_; size_t v___x_411_; size_t v___x_412_; size_t v___x_413_; uint8_t v___x_414_; 
v___x_405_ = lean_usize_to_uint64(v_a_403_);
v___x_406_ = l_Nat_Big_ofUInt64(v___x_405_);
v___x_407_ = lean_usize_to_uint64(v_b_404_);
v___x_408_ = l_Nat_Big_ofUInt64(v___x_407_);
v___x_409_ = l_Nat_Big_mul(v___x_406_, v___x_408_);
lean_dec_ref(v___x_408_);
lean_dec_ref(v___x_406_);
v___x_410_ = lean_sarray_size(v___x_409_);
v___x_411_ = ((size_t)3ULL);
v___x_412_ = lean_usize_shift_right(v___x_410_, v___x_411_);
v___x_413_ = ((size_t)1ULL);
v___x_414_ = lean_usize_dec_le(v___x_412_, v___x_413_);
if (v___x_414_ == 0)
{
return v___x_409_;
}
else
{
uint64_t v_v_415_; size_t v___x_416_; size_t v___x_417_; uint64_t v___x_418_; uint8_t v___x_419_; 
v_v_415_ = l_Nat_Big_low64(v___x_409_);
v___x_416_ = ((size_t)18446744073709551615ULL);
v___x_417_ = lean_usize_shift_right(v___x_416_, v___x_413_);
v___x_418_ = lean_usize_to_uint64(v___x_417_);
v___x_419_ = lean_uint64_dec_le(v_v_415_, v___x_418_);
if (v___x_419_ == 0)
{
return v___x_409_;
}
else
{
size_t v___x_420_; lean_object* v___x_421_; 
lean_dec_ref(v___x_409_);
v___x_420_ = lean_uint64_to_usize(v_v_415_);
v___x_421_ = lean_box(v___x_420_);
return v___x_421_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natOverflowMul___boxed(lean_object* v_a_422_, lean_object* v_b_423_){
_start:
{
size_t v_a_boxed_424_; size_t v_b_boxed_425_; lean_object* v_res_426_; 
v_a_boxed_424_ = lean_unbox_usize(v_a_422_);
lean_dec(v_a_422_);
v_b_boxed_425_ = lean_unbox_usize(v_b_423_);
lean_dec(v_b_423_);
v_res_426_ = lean_nat_overflow_mul(v_a_boxed_424_, v_b_boxed_425_);
return v_res_426_;
}
}
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_isZero(lean_object* v_n_427_){
_start:
{
uint8_t v___x_428_; 
v___x_428_ = lean_is_scalar(v_n_427_);
if (v___x_428_ == 0)
{
return v___x_428_;
}
else
{
size_t v___x_429_; size_t v___x_430_; uint8_t v___x_431_; 
v___x_429_ = lean_unbox(v_n_427_);
v___x_430_ = ((size_t)0ULL);
v___x_431_ = lean_usize_dec_eq(v___x_429_, v___x_430_);
return v___x_431_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isZero___boxed(lean_object* v_n_432_){
_start:
{
uint8_t v_res_433_; lean_object* v_r_434_; 
v_res_433_ = l_Nat_Big_Runtime_isZero(v_n_432_);
lean_dec(v_n_432_);
v_r_434_ = lean_box(v_res_433_);
return v_r_434_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_div(lean_object* v_a_435_, lean_object* v_b_436_){
_start:
{
lean_object* v___y_438_; lean_object* v___y_439_; lean_object* v___y_455_; uint8_t v___x_465_; 
v___x_465_ = lean_is_scalar(v_b_436_);
if (v___x_465_ == 0)
{
goto v___jp_460_;
}
else
{
size_t v___x_466_; size_t v___x_467_; uint8_t v___x_468_; 
v___x_466_ = lean_unbox(v_b_436_);
v___x_467_ = ((size_t)0ULL);
v___x_468_ = lean_usize_dec_eq(v___x_466_, v___x_467_);
if (v___x_468_ == 0)
{
goto v___jp_460_;
}
else
{
lean_object* v___x_469_; 
lean_dec(v_b_436_);
lean_dec(v_a_435_);
v___x_469_ = lean_box(v___x_467_);
return v___x_469_;
}
}
v___jp_437_:
{
lean_object* v___x_440_; lean_object* v_fst_441_; size_t v___x_442_; size_t v___x_443_; size_t v___x_444_; size_t v___x_445_; uint8_t v___x_446_; 
v___x_440_ = l_Nat_Big_divMod(v___y_438_, v___y_439_);
v_fst_441_ = lean_ctor_get(v___x_440_, 0);
lean_inc(v_fst_441_);
lean_dec_ref(v___x_440_);
v___x_442_ = lean_sarray_size(v_fst_441_);
v___x_443_ = ((size_t)3ULL);
v___x_444_ = lean_usize_shift_right(v___x_442_, v___x_443_);
v___x_445_ = ((size_t)1ULL);
v___x_446_ = lean_usize_dec_le(v___x_444_, v___x_445_);
if (v___x_446_ == 0)
{
return v_fst_441_;
}
else
{
uint64_t v_v_447_; size_t v___x_448_; size_t v___x_449_; uint64_t v___x_450_; uint8_t v___x_451_; 
v_v_447_ = l_Nat_Big_low64(v_fst_441_);
v___x_448_ = ((size_t)18446744073709551615ULL);
v___x_449_ = lean_usize_shift_right(v___x_448_, v___x_445_);
v___x_450_ = lean_usize_to_uint64(v___x_449_);
v___x_451_ = lean_uint64_dec_le(v_v_447_, v___x_450_);
if (v___x_451_ == 0)
{
return v_fst_441_;
}
else
{
size_t v___x_452_; lean_object* v___x_453_; 
lean_dec(v_fst_441_);
v___x_452_ = lean_uint64_to_usize(v_v_447_);
v___x_453_ = lean_box(v___x_452_);
return v___x_453_;
}
}
}
v___jp_454_:
{
uint8_t v___x_456_; 
v___x_456_ = lean_is_scalar(v_b_436_);
if (v___x_456_ == 0)
{
v___y_438_ = v___y_455_;
v___y_439_ = v_b_436_;
goto v___jp_437_;
}
else
{
size_t v___x_457_; uint64_t v___x_458_; lean_object* v___x_459_; 
v___x_457_ = lean_unbox(v_b_436_);
lean_dec(v_b_436_);
v___x_458_ = lean_usize_to_uint64(v___x_457_);
v___x_459_ = l_Nat_Big_ofUInt64(v___x_458_);
v___y_438_ = v___y_455_;
v___y_439_ = v___x_459_;
goto v___jp_437_;
}
}
v___jp_460_:
{
uint8_t v___x_461_; 
v___x_461_ = lean_is_scalar(v_a_435_);
if (v___x_461_ == 0)
{
v___y_455_ = v_a_435_;
goto v___jp_454_;
}
else
{
size_t v___x_462_; uint64_t v___x_463_; lean_object* v___x_464_; 
v___x_462_ = lean_unbox(v_a_435_);
lean_dec(v_a_435_);
v___x_463_ = lean_usize_to_uint64(v___x_462_);
v___x_464_ = l_Nat_Big_ofUInt64(v___x_463_);
v___y_455_ = v___x_464_;
goto v___jp_454_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_div_exact(lean_object* v_a_470_, lean_object* v_b_471_){
_start:
{
lean_object* v___x_472_; 
v___x_472_ = lean_bignum_nat_big_div(v_a_470_, v_b_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_mod(lean_object* v_a_473_, lean_object* v_b_474_){
_start:
{
lean_object* v___y_476_; lean_object* v___y_477_; lean_object* v___y_493_; uint8_t v___x_503_; 
v___x_503_ = lean_is_scalar(v_b_474_);
if (v___x_503_ == 0)
{
goto v___jp_498_;
}
else
{
size_t v___x_504_; size_t v___x_505_; uint8_t v___x_506_; 
v___x_504_ = lean_unbox(v_b_474_);
v___x_505_ = ((size_t)0ULL);
v___x_506_ = lean_usize_dec_eq(v___x_504_, v___x_505_);
if (v___x_506_ == 0)
{
goto v___jp_498_;
}
else
{
lean_dec(v_b_474_);
return v_a_473_;
}
}
v___jp_475_:
{
lean_object* v___x_478_; lean_object* v_snd_479_; size_t v___x_480_; size_t v___x_481_; size_t v___x_482_; size_t v___x_483_; uint8_t v___x_484_; 
v___x_478_ = l_Nat_Big_divMod(v___y_476_, v___y_477_);
v_snd_479_ = lean_ctor_get(v___x_478_, 1);
lean_inc(v_snd_479_);
lean_dec_ref(v___x_478_);
v___x_480_ = lean_sarray_size(v_snd_479_);
v___x_481_ = ((size_t)3ULL);
v___x_482_ = lean_usize_shift_right(v___x_480_, v___x_481_);
v___x_483_ = ((size_t)1ULL);
v___x_484_ = lean_usize_dec_le(v___x_482_, v___x_483_);
if (v___x_484_ == 0)
{
return v_snd_479_;
}
else
{
uint64_t v_v_485_; size_t v___x_486_; size_t v___x_487_; uint64_t v___x_488_; uint8_t v___x_489_; 
v_v_485_ = l_Nat_Big_low64(v_snd_479_);
v___x_486_ = ((size_t)18446744073709551615ULL);
v___x_487_ = lean_usize_shift_right(v___x_486_, v___x_483_);
v___x_488_ = lean_usize_to_uint64(v___x_487_);
v___x_489_ = lean_uint64_dec_le(v_v_485_, v___x_488_);
if (v___x_489_ == 0)
{
return v_snd_479_;
}
else
{
size_t v___x_490_; lean_object* v___x_491_; 
lean_dec(v_snd_479_);
v___x_490_ = lean_uint64_to_usize(v_v_485_);
v___x_491_ = lean_box(v___x_490_);
return v___x_491_;
}
}
}
v___jp_492_:
{
uint8_t v___x_494_; 
v___x_494_ = lean_is_scalar(v_b_474_);
if (v___x_494_ == 0)
{
v___y_476_ = v___y_493_;
v___y_477_ = v_b_474_;
goto v___jp_475_;
}
else
{
size_t v___x_495_; uint64_t v___x_496_; lean_object* v___x_497_; 
v___x_495_ = lean_unbox(v_b_474_);
lean_dec(v_b_474_);
v___x_496_ = lean_usize_to_uint64(v___x_495_);
v___x_497_ = l_Nat_Big_ofUInt64(v___x_496_);
v___y_476_ = v___y_493_;
v___y_477_ = v___x_497_;
goto v___jp_475_;
}
}
v___jp_498_:
{
uint8_t v___x_499_; 
v___x_499_ = lean_is_scalar(v_a_473_);
if (v___x_499_ == 0)
{
v___y_493_ = v_a_473_;
goto v___jp_492_;
}
else
{
size_t v___x_500_; uint64_t v___x_501_; lean_object* v___x_502_; 
v___x_500_ = lean_unbox(v_a_473_);
lean_dec(v_a_473_);
v___x_501_ = lean_usize_to_uint64(v___x_500_);
v___x_502_ = l_Nat_Big_ofUInt64(v___x_501_);
v___y_493_ = v___x_502_;
goto v___jp_492_;
}
}
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_eq(lean_object* v_a_507_, lean_object* v_b_508_){
_start:
{
lean_object* v___y_510_; lean_object* v___y_511_; lean_object* v___y_518_; uint8_t v___x_523_; 
v___x_523_ = lean_is_scalar(v_a_507_);
if (v___x_523_ == 0)
{
v___y_518_ = v_a_507_;
goto v___jp_517_;
}
else
{
size_t v___x_524_; uint64_t v___x_525_; lean_object* v___x_526_; 
v___x_524_ = lean_unbox(v_a_507_);
lean_dec(v_a_507_);
v___x_525_ = lean_usize_to_uint64(v___x_524_);
v___x_526_ = l_Nat_Big_ofUInt64(v___x_525_);
v___y_518_ = v___x_526_;
goto v___jp_517_;
}
v___jp_509_:
{
uint8_t v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; uint8_t v___x_516_; 
v___x_512_ = l_Nat_Big_cmp(v___y_510_, v___y_511_);
lean_dec_ref(v___y_511_);
lean_dec_ref(v___y_510_);
v___x_513_ = lean_box(v___x_512_);
v___x_514_ = lean_obj_tag_nat(v___x_513_);
lean_dec(v___x_513_);
v___x_515_ = lean_unsigned_to_nat(1u);
v___x_516_ = lean_nat_dec_eq(v___x_514_, v___x_515_);
return v___x_516_;
}
v___jp_517_:
{
uint8_t v___x_519_; 
v___x_519_ = lean_is_scalar(v_b_508_);
if (v___x_519_ == 0)
{
v___y_510_ = v___y_518_;
v___y_511_ = v_b_508_;
goto v___jp_509_;
}
else
{
size_t v___x_520_; uint64_t v___x_521_; lean_object* v___x_522_; 
v___x_520_ = lean_unbox(v_b_508_);
lean_dec(v_b_508_);
v___x_521_ = lean_usize_to_uint64(v___x_520_);
v___x_522_ = l_Nat_Big_ofUInt64(v___x_521_);
v___y_510_ = v___y_518_;
v___y_511_ = v___x_522_;
goto v___jp_509_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natEq___boxed(lean_object* v_a_527_, lean_object* v_b_528_){
_start:
{
uint8_t v_res_529_; lean_object* v_r_530_; 
v_res_529_ = lean_bignum_nat_big_eq(v_a_527_, v_b_528_);
v_r_530_ = lean_box(v_res_529_);
return v_r_530_;
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_le(lean_object* v_a_531_, lean_object* v_b_532_){
_start:
{
lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___y_544_; uint8_t v___x_549_; 
v___x_549_ = lean_is_scalar(v_a_531_);
if (v___x_549_ == 0)
{
v___y_544_ = v_a_531_;
goto v___jp_543_;
}
else
{
size_t v___x_550_; uint64_t v___x_551_; lean_object* v___x_552_; 
v___x_550_ = lean_unbox(v_a_531_);
lean_dec(v_a_531_);
v___x_551_ = lean_usize_to_uint64(v___x_550_);
v___x_552_ = l_Nat_Big_ofUInt64(v___x_551_);
v___y_544_ = v___x_552_;
goto v___jp_543_;
}
v___jp_533_:
{
uint8_t v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; uint8_t v___x_540_; 
v___x_536_ = l_Nat_Big_cmp(v___y_534_, v___y_535_);
lean_dec_ref(v___y_535_);
lean_dec_ref(v___y_534_);
v___x_537_ = lean_box(v___x_536_);
v___x_538_ = lean_obj_tag_nat(v___x_537_);
lean_dec(v___x_537_);
v___x_539_ = lean_unsigned_to_nat(2u);
v___x_540_ = lean_nat_dec_eq(v___x_538_, v___x_539_);
if (v___x_540_ == 0)
{
uint8_t v___x_541_; 
v___x_541_ = 1;
return v___x_541_;
}
else
{
uint8_t v___x_542_; 
v___x_542_ = 0;
return v___x_542_;
}
}
v___jp_543_:
{
uint8_t v___x_545_; 
v___x_545_ = lean_is_scalar(v_b_532_);
if (v___x_545_ == 0)
{
v___y_534_ = v___y_544_;
v___y_535_ = v_b_532_;
goto v___jp_533_;
}
else
{
size_t v___x_546_; uint64_t v___x_547_; lean_object* v___x_548_; 
v___x_546_ = lean_unbox(v_b_532_);
lean_dec(v_b_532_);
v___x_547_ = lean_usize_to_uint64(v___x_546_);
v___x_548_ = l_Nat_Big_ofUInt64(v___x_547_);
v___y_534_ = v___y_544_;
v___y_535_ = v___x_548_;
goto v___jp_533_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natLe___boxed(lean_object* v_a_553_, lean_object* v_b_554_){
_start:
{
uint8_t v_res_555_; lean_object* v_r_556_; 
v_res_555_ = lean_bignum_nat_big_le(v_a_553_, v_b_554_);
v_r_556_ = lean_box(v_res_555_);
return v_r_556_;
}
}
LEAN_EXPORT uint8_t lean_bignum_nat_big_lt(lean_object* v_a_557_, lean_object* v_b_558_){
_start:
{
lean_object* v___y_560_; lean_object* v___y_561_; lean_object* v___y_568_; uint8_t v___x_573_; 
v___x_573_ = lean_is_scalar(v_a_557_);
if (v___x_573_ == 0)
{
v___y_568_ = v_a_557_;
goto v___jp_567_;
}
else
{
size_t v___x_574_; uint64_t v___x_575_; lean_object* v___x_576_; 
v___x_574_ = lean_unbox(v_a_557_);
lean_dec(v_a_557_);
v___x_575_ = lean_usize_to_uint64(v___x_574_);
v___x_576_ = l_Nat_Big_ofUInt64(v___x_575_);
v___y_568_ = v___x_576_;
goto v___jp_567_;
}
v___jp_559_:
{
uint8_t v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; uint8_t v___x_566_; 
v___x_562_ = l_Nat_Big_cmp(v___y_560_, v___y_561_);
lean_dec_ref(v___y_561_);
lean_dec_ref(v___y_560_);
v___x_563_ = lean_box(v___x_562_);
v___x_564_ = lean_obj_tag_nat(v___x_563_);
lean_dec(v___x_563_);
v___x_565_ = lean_unsigned_to_nat(0u);
v___x_566_ = lean_nat_dec_eq(v___x_564_, v___x_565_);
return v___x_566_;
}
v___jp_567_:
{
uint8_t v___x_569_; 
v___x_569_ = lean_is_scalar(v_b_558_);
if (v___x_569_ == 0)
{
v___y_560_ = v___y_568_;
v___y_561_ = v_b_558_;
goto v___jp_559_;
}
else
{
size_t v___x_570_; uint64_t v___x_571_; lean_object* v___x_572_; 
v___x_570_ = lean_unbox(v_b_558_);
lean_dec(v_b_558_);
v___x_571_ = lean_usize_to_uint64(v___x_570_);
v___x_572_ = l_Nat_Big_ofUInt64(v___x_571_);
v___y_560_ = v___y_568_;
v___y_561_ = v___x_572_;
goto v___jp_559_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natLt___boxed(lean_object* v_a_577_, lean_object* v_b_578_){
_start:
{
uint8_t v_res_579_; lean_object* v_r_580_; 
v_res_579_ = lean_bignum_nat_big_lt(v_a_577_, v_b_578_);
v_r_580_ = lean_box(v_res_579_);
return v_r_580_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_land(lean_object* v_a_581_, lean_object* v_b_582_){
_start:
{
lean_object* v___y_584_; lean_object* v___y_585_; lean_object* v___y_600_; uint8_t v___x_605_; 
v___x_605_ = lean_is_scalar(v_a_581_);
if (v___x_605_ == 0)
{
v___y_600_ = v_a_581_;
goto v___jp_599_;
}
else
{
size_t v___x_606_; uint64_t v___x_607_; lean_object* v___x_608_; 
v___x_606_ = lean_unbox(v_a_581_);
lean_dec(v_a_581_);
v___x_607_ = lean_usize_to_uint64(v___x_606_);
v___x_608_ = l_Nat_Big_ofUInt64(v___x_607_);
v___y_600_ = v___x_608_;
goto v___jp_599_;
}
v___jp_583_:
{
lean_object* v___x_586_; size_t v___x_587_; size_t v___x_588_; size_t v___x_589_; size_t v___x_590_; uint8_t v___x_591_; 
v___x_586_ = l_Nat_Big_land(v___y_584_, v___y_585_);
lean_dec_ref(v___y_585_);
lean_dec_ref(v___y_584_);
v___x_587_ = lean_sarray_size(v___x_586_);
v___x_588_ = ((size_t)3ULL);
v___x_589_ = lean_usize_shift_right(v___x_587_, v___x_588_);
v___x_590_ = ((size_t)1ULL);
v___x_591_ = lean_usize_dec_le(v___x_589_, v___x_590_);
if (v___x_591_ == 0)
{
return v___x_586_;
}
else
{
uint64_t v_v_592_; size_t v___x_593_; size_t v___x_594_; uint64_t v___x_595_; uint8_t v___x_596_; 
v_v_592_ = l_Nat_Big_low64(v___x_586_);
v___x_593_ = ((size_t)18446744073709551615ULL);
v___x_594_ = lean_usize_shift_right(v___x_593_, v___x_590_);
v___x_595_ = lean_usize_to_uint64(v___x_594_);
v___x_596_ = lean_uint64_dec_le(v_v_592_, v___x_595_);
if (v___x_596_ == 0)
{
return v___x_586_;
}
else
{
size_t v___x_597_; lean_object* v___x_598_; 
lean_dec_ref(v___x_586_);
v___x_597_ = lean_uint64_to_usize(v_v_592_);
v___x_598_ = lean_box(v___x_597_);
return v___x_598_;
}
}
}
v___jp_599_:
{
uint8_t v___x_601_; 
v___x_601_ = lean_is_scalar(v_b_582_);
if (v___x_601_ == 0)
{
v___y_584_ = v___y_600_;
v___y_585_ = v_b_582_;
goto v___jp_583_;
}
else
{
size_t v___x_602_; uint64_t v___x_603_; lean_object* v___x_604_; 
v___x_602_ = lean_unbox(v_b_582_);
lean_dec(v_b_582_);
v___x_603_ = lean_usize_to_uint64(v___x_602_);
v___x_604_ = l_Nat_Big_ofUInt64(v___x_603_);
v___y_584_ = v___y_600_;
v___y_585_ = v___x_604_;
goto v___jp_583_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_lor(lean_object* v_a_609_, lean_object* v_b_610_){
_start:
{
lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_628_; uint8_t v___x_633_; 
v___x_633_ = lean_is_scalar(v_a_609_);
if (v___x_633_ == 0)
{
v___y_628_ = v_a_609_;
goto v___jp_627_;
}
else
{
size_t v___x_634_; uint64_t v___x_635_; lean_object* v___x_636_; 
v___x_634_ = lean_unbox(v_a_609_);
lean_dec(v_a_609_);
v___x_635_ = lean_usize_to_uint64(v___x_634_);
v___x_636_ = l_Nat_Big_ofUInt64(v___x_635_);
v___y_628_ = v___x_636_;
goto v___jp_627_;
}
v___jp_611_:
{
lean_object* v___x_614_; size_t v___x_615_; size_t v___x_616_; size_t v___x_617_; size_t v___x_618_; uint8_t v___x_619_; 
v___x_614_ = l_Nat_Big_lor(v___y_612_, v___y_613_);
lean_dec_ref(v___y_613_);
lean_dec_ref(v___y_612_);
v___x_615_ = lean_sarray_size(v___x_614_);
v___x_616_ = ((size_t)3ULL);
v___x_617_ = lean_usize_shift_right(v___x_615_, v___x_616_);
v___x_618_ = ((size_t)1ULL);
v___x_619_ = lean_usize_dec_le(v___x_617_, v___x_618_);
if (v___x_619_ == 0)
{
return v___x_614_;
}
else
{
uint64_t v_v_620_; size_t v___x_621_; size_t v___x_622_; uint64_t v___x_623_; uint8_t v___x_624_; 
v_v_620_ = l_Nat_Big_low64(v___x_614_);
v___x_621_ = ((size_t)18446744073709551615ULL);
v___x_622_ = lean_usize_shift_right(v___x_621_, v___x_618_);
v___x_623_ = lean_usize_to_uint64(v___x_622_);
v___x_624_ = lean_uint64_dec_le(v_v_620_, v___x_623_);
if (v___x_624_ == 0)
{
return v___x_614_;
}
else
{
size_t v___x_625_; lean_object* v___x_626_; 
lean_dec_ref(v___x_614_);
v___x_625_ = lean_uint64_to_usize(v_v_620_);
v___x_626_ = lean_box(v___x_625_);
return v___x_626_;
}
}
}
v___jp_627_:
{
uint8_t v___x_629_; 
v___x_629_ = lean_is_scalar(v_b_610_);
if (v___x_629_ == 0)
{
v___y_612_ = v___y_628_;
v___y_613_ = v_b_610_;
goto v___jp_611_;
}
else
{
size_t v___x_630_; uint64_t v___x_631_; lean_object* v___x_632_; 
v___x_630_ = lean_unbox(v_b_610_);
lean_dec(v_b_610_);
v___x_631_ = lean_usize_to_uint64(v___x_630_);
v___x_632_ = l_Nat_Big_ofUInt64(v___x_631_);
v___y_612_ = v___y_628_;
v___y_613_ = v___x_632_;
goto v___jp_611_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_xor(lean_object* v_a_637_, lean_object* v_b_638_){
_start:
{
lean_object* v___y_640_; lean_object* v___y_641_; lean_object* v___y_656_; uint8_t v___x_661_; 
v___x_661_ = lean_is_scalar(v_a_637_);
if (v___x_661_ == 0)
{
v___y_656_ = v_a_637_;
goto v___jp_655_;
}
else
{
size_t v___x_662_; uint64_t v___x_663_; lean_object* v___x_664_; 
v___x_662_ = lean_unbox(v_a_637_);
lean_dec(v_a_637_);
v___x_663_ = lean_usize_to_uint64(v___x_662_);
v___x_664_ = l_Nat_Big_ofUInt64(v___x_663_);
v___y_656_ = v___x_664_;
goto v___jp_655_;
}
v___jp_639_:
{
lean_object* v___x_642_; size_t v___x_643_; size_t v___x_644_; size_t v___x_645_; size_t v___x_646_; uint8_t v___x_647_; 
v___x_642_ = l_Nat_Big_xor(v___y_640_, v___y_641_);
lean_dec_ref(v___y_641_);
lean_dec_ref(v___y_640_);
v___x_643_ = lean_sarray_size(v___x_642_);
v___x_644_ = ((size_t)3ULL);
v___x_645_ = lean_usize_shift_right(v___x_643_, v___x_644_);
v___x_646_ = ((size_t)1ULL);
v___x_647_ = lean_usize_dec_le(v___x_645_, v___x_646_);
if (v___x_647_ == 0)
{
return v___x_642_;
}
else
{
uint64_t v_v_648_; size_t v___x_649_; size_t v___x_650_; uint64_t v___x_651_; uint8_t v___x_652_; 
v_v_648_ = l_Nat_Big_low64(v___x_642_);
v___x_649_ = ((size_t)18446744073709551615ULL);
v___x_650_ = lean_usize_shift_right(v___x_649_, v___x_646_);
v___x_651_ = lean_usize_to_uint64(v___x_650_);
v___x_652_ = lean_uint64_dec_le(v_v_648_, v___x_651_);
if (v___x_652_ == 0)
{
return v___x_642_;
}
else
{
size_t v___x_653_; lean_object* v___x_654_; 
lean_dec_ref(v___x_642_);
v___x_653_ = lean_uint64_to_usize(v_v_648_);
v___x_654_ = lean_box(v___x_653_);
return v___x_654_;
}
}
}
v___jp_655_:
{
uint8_t v___x_657_; 
v___x_657_ = lean_is_scalar(v_b_638_);
if (v___x_657_ == 0)
{
v___y_640_ = v___y_656_;
v___y_641_ = v_b_638_;
goto v___jp_639_;
}
else
{
size_t v___x_658_; uint64_t v___x_659_; lean_object* v___x_660_; 
v___x_658_ = lean_unbox(v_b_638_);
lean_dec(v_b_638_);
v___x_659_ = lean_usize_to_uint64(v___x_658_);
v___x_660_ = l_Nat_Big_ofUInt64(v___x_659_);
v___y_640_ = v___y_656_;
v___y_641_ = v___x_660_;
goto v___jp_639_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftl(lean_object* v_a_665_, lean_object* v_b_666_){
_start:
{
lean_object* v___y_671_; uint8_t v___y_687_; uint8_t v___x_696_; 
v___x_696_ = lean_is_scalar(v_a_665_);
if (v___x_696_ == 0)
{
v___y_687_ = v___x_696_;
goto v___jp_686_;
}
else
{
size_t v___x_697_; size_t v___x_698_; uint8_t v___x_699_; 
v___x_697_ = lean_unbox(v_a_665_);
v___x_698_ = ((size_t)0ULL);
v___x_699_ = lean_usize_dec_eq(v___x_697_, v___x_698_);
if (v___x_699_ == 0)
{
v___y_687_ = v___x_699_;
goto v___jp_686_;
}
else
{
lean_object* v___x_700_; 
lean_dec(v_b_666_);
lean_dec(v_a_665_);
v___x_700_ = lean_box(v___x_698_);
return v___x_700_;
}
}
v___jp_667_:
{
uint8_t v___x_668_; lean_object* v___x_669_; 
v___x_668_ = 0;
v___x_669_ = lean_bignum_panic_exponent_too_big(v___x_668_);
return v___x_669_;
}
v___jp_670_:
{
size_t v___x_672_; lean_object* v___x_673_; size_t v___x_674_; size_t v___x_675_; size_t v___x_676_; size_t v___x_677_; uint8_t v___x_678_; 
v___x_672_ = lean_unbox(v_b_666_);
lean_dec(v_b_666_);
v___x_673_ = l_Nat_Big_shiftLeft(v___y_671_, v___x_672_);
lean_dec_ref(v___y_671_);
v___x_674_ = lean_sarray_size(v___x_673_);
v___x_675_ = ((size_t)3ULL);
v___x_676_ = lean_usize_shift_right(v___x_674_, v___x_675_);
v___x_677_ = ((size_t)1ULL);
v___x_678_ = lean_usize_dec_le(v___x_676_, v___x_677_);
if (v___x_678_ == 0)
{
return v___x_673_;
}
else
{
uint64_t v_v_679_; size_t v___x_680_; size_t v___x_681_; uint64_t v___x_682_; uint8_t v___x_683_; 
v_v_679_ = l_Nat_Big_low64(v___x_673_);
v___x_680_ = ((size_t)18446744073709551615ULL);
v___x_681_ = lean_usize_shift_right(v___x_680_, v___x_677_);
v___x_682_ = lean_usize_to_uint64(v___x_681_);
v___x_683_ = lean_uint64_dec_le(v_v_679_, v___x_682_);
if (v___x_683_ == 0)
{
return v___x_673_;
}
else
{
size_t v___x_684_; lean_object* v___x_685_; 
lean_dec_ref(v___x_673_);
v___x_684_ = lean_uint64_to_usize(v_v_679_);
v___x_685_ = lean_box(v___x_684_);
return v___x_685_;
}
}
}
v___jp_686_:
{
uint8_t v___x_688_; 
v___x_688_ = lean_is_scalar(v_b_666_);
if (v___x_688_ == 0)
{
lean_dec(v_b_666_);
lean_dec(v_a_665_);
goto v___jp_667_;
}
else
{
if (v___y_687_ == 0)
{
size_t v___x_689_; size_t v___x_690_; uint8_t v___x_691_; 
v___x_689_ = ((size_t)4294967295ULL);
v___x_690_ = lean_unbox(v_b_666_);
v___x_691_ = lean_usize_dec_lt(v___x_689_, v___x_690_);
if (v___x_691_ == 0)
{
uint8_t v___x_692_; 
v___x_692_ = lean_is_scalar(v_a_665_);
if (v___x_692_ == 0)
{
v___y_671_ = v_a_665_;
goto v___jp_670_;
}
else
{
size_t v___x_693_; uint64_t v___x_694_; lean_object* v___x_695_; 
v___x_693_ = lean_unbox(v_a_665_);
lean_dec(v_a_665_);
v___x_694_ = lean_usize_to_uint64(v___x_693_);
v___x_695_ = l_Nat_Big_ofUInt64(v___x_694_);
v___y_671_ = v___x_695_;
goto v___jp_670_;
}
}
else
{
lean_dec(v_b_666_);
lean_dec(v_a_665_);
goto v___jp_667_;
}
}
else
{
lean_dec(v_b_666_);
lean_dec(v_a_665_);
goto v___jp_667_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_big_shiftr(lean_object* v_a_701_, lean_object* v_b_702_){
_start:
{
lean_object* v___y_704_; uint8_t v___x_719_; 
v___x_719_ = lean_is_scalar(v_b_702_);
if (v___x_719_ == 0)
{
size_t v___x_720_; lean_object* v___x_721_; 
lean_dec(v_b_702_);
lean_dec(v_a_701_);
v___x_720_ = ((size_t)0ULL);
v___x_721_ = lean_box(v___x_720_);
return v___x_721_;
}
else
{
uint8_t v___x_722_; 
v___x_722_ = lean_is_scalar(v_a_701_);
if (v___x_722_ == 0)
{
v___y_704_ = v_a_701_;
goto v___jp_703_;
}
else
{
size_t v___x_723_; uint64_t v___x_724_; lean_object* v___x_725_; 
v___x_723_ = lean_unbox(v_a_701_);
lean_dec(v_a_701_);
v___x_724_ = lean_usize_to_uint64(v___x_723_);
v___x_725_ = l_Nat_Big_ofUInt64(v___x_724_);
v___y_704_ = v___x_725_;
goto v___jp_703_;
}
}
v___jp_703_:
{
size_t v___x_705_; lean_object* v___x_706_; size_t v___x_707_; size_t v___x_708_; size_t v___x_709_; size_t v___x_710_; uint8_t v___x_711_; 
v___x_705_ = lean_unbox(v_b_702_);
lean_dec(v_b_702_);
v___x_706_ = l_Nat_Big_shiftRight(v___y_704_, v___x_705_);
lean_dec_ref(v___y_704_);
v___x_707_ = lean_sarray_size(v___x_706_);
v___x_708_ = ((size_t)3ULL);
v___x_709_ = lean_usize_shift_right(v___x_707_, v___x_708_);
v___x_710_ = ((size_t)1ULL);
v___x_711_ = lean_usize_dec_le(v___x_709_, v___x_710_);
if (v___x_711_ == 0)
{
return v___x_706_;
}
else
{
uint64_t v_v_712_; size_t v___x_713_; size_t v___x_714_; uint64_t v___x_715_; uint8_t v___x_716_; 
v_v_712_ = l_Nat_Big_low64(v___x_706_);
v___x_713_ = ((size_t)18446744073709551615ULL);
v___x_714_ = lean_usize_shift_right(v___x_713_, v___x_710_);
v___x_715_ = lean_usize_to_uint64(v___x_714_);
v___x_716_ = lean_uint64_dec_le(v_v_712_, v___x_715_);
if (v___x_716_ == 0)
{
return v___x_706_;
}
else
{
size_t v___x_717_; lean_object* v___x_718_; 
lean_dec_ref(v___x_706_);
v___x_717_ = lean_uint64_to_usize(v_v_712_);
v___x_718_ = lean_box(v___x_717_);
return v___x_718_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_pow(lean_object* v_a_726_, lean_object* v_b_727_){
_start:
{
uint8_t v___x_736_; 
v___x_736_ = lean_is_scalar(v_b_727_);
if (v___x_736_ == 0)
{
lean_dec(v_b_727_);
goto v___jp_731_;
}
else
{
size_t v___x_737_; size_t v___x_738_; size_t v___y_740_; size_t v___y_741_; lean_object* v___y_758_; lean_object* v___y_773_; uint8_t v___x_788_; 
v___x_737_ = ((size_t)4294967295ULL);
v___x_738_ = lean_unbox(v_b_727_);
lean_dec(v_b_727_);
v___x_788_ = lean_usize_dec_lt(v___x_737_, v___x_738_);
if (v___x_788_ == 0)
{
uint8_t v___x_789_; 
v___x_789_ = lean_is_scalar(v_a_726_);
if (v___x_789_ == 0)
{
v___y_773_ = v_a_726_;
goto v___jp_772_;
}
else
{
size_t v___x_790_; uint64_t v___x_791_; lean_object* v___x_792_; 
v___x_790_ = lean_unbox(v_a_726_);
lean_dec(v_a_726_);
v___x_791_ = lean_usize_to_uint64(v___x_790_);
v___x_792_ = l_Nat_Big_ofUInt64(v___x_791_);
v___y_773_ = v___x_792_;
goto v___jp_772_;
}
}
else
{
goto v___jp_731_;
}
v___jp_739_:
{
uint64_t v___x_742_; lean_object* v___x_743_; size_t v___x_744_; lean_object* v___x_745_; size_t v___x_746_; size_t v___x_747_; size_t v___x_748_; uint8_t v___x_749_; 
v___x_742_ = 1ULL;
v___x_743_ = l_Nat_Big_ofUInt64(v___x_742_);
v___x_744_ = lean_usize_mul(v___y_741_, v___x_738_);
v___x_745_ = l_Nat_Big_shiftLeft(v___x_743_, v___x_744_);
lean_dec_ref(v___x_743_);
v___x_746_ = lean_sarray_size(v___x_745_);
v___x_747_ = lean_usize_shift_right(v___x_746_, v___y_740_);
v___x_748_ = ((size_t)1ULL);
v___x_749_ = lean_usize_dec_le(v___x_747_, v___x_748_);
if (v___x_749_ == 0)
{
return v___x_745_;
}
else
{
uint64_t v_v_750_; size_t v___x_751_; size_t v___x_752_; uint64_t v___x_753_; uint8_t v___x_754_; 
v_v_750_ = l_Nat_Big_low64(v___x_745_);
v___x_751_ = ((size_t)18446744073709551615ULL);
v___x_752_ = lean_usize_shift_right(v___x_751_, v___x_748_);
v___x_753_ = lean_usize_to_uint64(v___x_752_);
v___x_754_ = lean_uint64_dec_le(v_v_750_, v___x_753_);
if (v___x_754_ == 0)
{
return v___x_745_;
}
else
{
size_t v___x_755_; lean_object* v___x_756_; 
lean_dec_ref(v___x_745_);
v___x_755_ = lean_uint64_to_usize(v_v_750_);
v___x_756_ = lean_box(v___x_755_);
return v___x_756_;
}
}
}
v___jp_757_:
{
lean_object* v___x_759_; size_t v___x_760_; size_t v___x_761_; size_t v___x_762_; size_t v___x_763_; uint8_t v___x_764_; 
v___x_759_ = l_Nat_Big_pow(v___y_758_, v___x_738_);
v___x_760_ = lean_sarray_size(v___x_759_);
v___x_761_ = ((size_t)3ULL);
v___x_762_ = lean_usize_shift_right(v___x_760_, v___x_761_);
v___x_763_ = ((size_t)1ULL);
v___x_764_ = lean_usize_dec_le(v___x_762_, v___x_763_);
if (v___x_764_ == 0)
{
return v___x_759_;
}
else
{
uint64_t v_v_765_; size_t v___x_766_; size_t v___x_767_; uint64_t v___x_768_; uint8_t v___x_769_; 
v_v_765_ = l_Nat_Big_low64(v___x_759_);
v___x_766_ = ((size_t)18446744073709551615ULL);
v___x_767_ = lean_usize_shift_right(v___x_766_, v___x_763_);
v___x_768_ = lean_usize_to_uint64(v___x_767_);
v___x_769_ = lean_uint64_dec_le(v_v_765_, v___x_768_);
if (v___x_769_ == 0)
{
return v___x_759_;
}
else
{
size_t v___x_770_; lean_object* v___x_771_; 
lean_dec_ref(v___x_759_);
v___x_770_ = lean_uint64_to_usize(v_v_765_);
v___x_771_ = lean_box(v___x_770_);
return v___x_771_;
}
}
}
v___jp_772_:
{
size_t v___x_774_; size_t v___x_775_; size_t v___x_776_; size_t v___x_777_; uint8_t v___x_778_; 
v___x_774_ = lean_sarray_size(v___y_773_);
v___x_775_ = ((size_t)3ULL);
v___x_776_ = lean_usize_shift_right(v___x_774_, v___x_775_);
v___x_777_ = ((size_t)0ULL);
v___x_778_ = lean_usize_dec_eq(v___x_776_, v___x_777_);
if (v___x_778_ == 0)
{
size_t v___x_779_; size_t v___x_780_; uint8_t v___x_781_; 
v___x_779_ = l_Nat_Big_trailingZeros(v___y_773_);
v___x_780_ = l_Nat_Big_log2(v___y_773_);
v___x_781_ = lean_usize_dec_eq(v___x_779_, v___x_780_);
if (v___x_781_ == 0)
{
v___y_758_ = v___y_773_;
goto v___jp_757_;
}
else
{
uint8_t v___x_782_; 
lean_dec_ref(v___y_773_);
v___x_782_ = lean_usize_dec_eq(v___x_780_, v___x_777_);
if (v___x_782_ == 0)
{
size_t v___x_783_; size_t v___x_784_; uint8_t v___x_785_; 
v___x_783_ = ((size_t)18446744073709551615ULL);
v___x_784_ = lean_usize_div(v___x_783_, v___x_780_);
v___x_785_ = lean_usize_dec_lt(v___x_784_, v___x_738_);
if (v___x_785_ == 0)
{
v___y_740_ = v___x_775_;
v___y_741_ = v___x_780_;
goto v___jp_739_;
}
else
{
uint8_t v___x_786_; lean_object* v___x_787_; 
v___x_786_ = 1;
v___x_787_ = lean_bignum_panic_exponent_too_big(v___x_786_);
return v___x_787_;
}
}
else
{
v___y_740_ = v___x_775_;
v___y_741_ = v___x_780_;
goto v___jp_739_;
}
}
}
else
{
v___y_758_ = v___y_773_;
goto v___jp_757_;
}
}
}
v___jp_728_:
{
uint8_t v___x_729_; lean_object* v___x_730_; 
v___x_729_ = 1;
v___x_730_ = lean_bignum_panic_exponent_too_big(v___x_729_);
return v___x_730_;
}
v___jp_731_:
{
uint8_t v___x_732_; 
v___x_732_ = lean_is_scalar(v_a_726_);
if (v___x_732_ == 0)
{
lean_dec(v_a_726_);
goto v___jp_728_;
}
else
{
size_t v___x_733_; size_t v___x_734_; uint8_t v___x_735_; 
v___x_733_ = lean_unbox(v_a_726_);
v___x_734_ = ((size_t)1ULL);
v___x_735_ = lean_usize_dec_le(v___x_733_, v___x_734_);
if (v___x_735_ == 0)
{
lean_dec(v_a_726_);
goto v___jp_728_;
}
else
{
return v_a_726_;
}
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_powmod(lean_object* v_b_793_, lean_object* v_e_794_, lean_object* v_m_795_){
_start:
{
lean_object* v___y_797_; lean_object* v___y_798_; lean_object* v___y_799_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_821_; uint8_t v___x_838_; 
v___x_838_ = lean_is_scalar(v_m_795_);
if (v___x_838_ == 0)
{
goto v___jp_831_;
}
else
{
size_t v___x_839_; size_t v___x_840_; uint8_t v___x_841_; 
v___x_839_ = lean_unbox(v_m_795_);
v___x_840_ = ((size_t)0ULL);
v___x_841_ = lean_usize_dec_eq(v___x_839_, v___x_840_);
if (v___x_841_ == 0)
{
goto v___jp_831_;
}
else
{
lean_object* v___x_842_; 
lean_dec(v_m_795_);
v___x_842_ = lean_bignum_nat_pow(v_b_793_, v_e_794_);
return v___x_842_;
}
}
v___jp_796_:
{
lean_object* v___x_800_; size_t v___x_801_; size_t v___x_802_; size_t v___x_803_; size_t v___x_804_; uint8_t v___x_805_; 
v___x_800_ = l_Nat_Big_powMod(v___y_798_, v___y_797_, v___y_799_);
lean_dec_ref(v___y_797_);
v___x_801_ = lean_sarray_size(v___x_800_);
v___x_802_ = ((size_t)3ULL);
v___x_803_ = lean_usize_shift_right(v___x_801_, v___x_802_);
v___x_804_ = ((size_t)1ULL);
v___x_805_ = lean_usize_dec_le(v___x_803_, v___x_804_);
if (v___x_805_ == 0)
{
return v___x_800_;
}
else
{
uint64_t v_v_806_; size_t v___x_807_; size_t v___x_808_; uint64_t v___x_809_; uint8_t v___x_810_; 
v_v_806_ = l_Nat_Big_low64(v___x_800_);
v___x_807_ = ((size_t)18446744073709551615ULL);
v___x_808_ = lean_usize_shift_right(v___x_807_, v___x_804_);
v___x_809_ = lean_usize_to_uint64(v___x_808_);
v___x_810_ = lean_uint64_dec_le(v_v_806_, v___x_809_);
if (v___x_810_ == 0)
{
return v___x_800_;
}
else
{
size_t v___x_811_; lean_object* v___x_812_; 
lean_dec_ref(v___x_800_);
v___x_811_ = lean_uint64_to_usize(v_v_806_);
v___x_812_ = lean_box(v___x_811_);
return v___x_812_;
}
}
}
v___jp_813_:
{
uint8_t v___x_816_; 
v___x_816_ = lean_is_scalar(v_m_795_);
if (v___x_816_ == 0)
{
v___y_797_ = v___y_815_;
v___y_798_ = v___y_814_;
v___y_799_ = v_m_795_;
goto v___jp_796_;
}
else
{
size_t v___x_817_; uint64_t v___x_818_; lean_object* v___x_819_; 
v___x_817_ = lean_unbox(v_m_795_);
lean_dec(v_m_795_);
v___x_818_ = lean_usize_to_uint64(v___x_817_);
v___x_819_ = l_Nat_Big_ofUInt64(v___x_818_);
v___y_797_ = v___y_815_;
v___y_798_ = v___y_814_;
v___y_799_ = v___x_819_;
goto v___jp_796_;
}
}
v___jp_820_:
{
uint8_t v___x_822_; 
v___x_822_ = lean_is_scalar(v_e_794_);
if (v___x_822_ == 0)
{
v___y_814_ = v___y_821_;
v___y_815_ = v_e_794_;
goto v___jp_813_;
}
else
{
size_t v___x_823_; uint64_t v___x_824_; lean_object* v___x_825_; 
v___x_823_ = lean_unbox(v_e_794_);
lean_dec(v_e_794_);
v___x_824_ = lean_usize_to_uint64(v___x_823_);
v___x_825_ = l_Nat_Big_ofUInt64(v___x_824_);
v___y_814_ = v___y_821_;
v___y_815_ = v___x_825_;
goto v___jp_813_;
}
}
v___jp_826_:
{
uint8_t v___x_827_; 
v___x_827_ = lean_is_scalar(v_b_793_);
if (v___x_827_ == 0)
{
v___y_821_ = v_b_793_;
goto v___jp_820_;
}
else
{
size_t v___x_828_; uint64_t v___x_829_; lean_object* v___x_830_; 
v___x_828_ = lean_unbox(v_b_793_);
lean_dec(v_b_793_);
v___x_829_ = lean_usize_to_uint64(v___x_828_);
v___x_830_ = l_Nat_Big_ofUInt64(v___x_829_);
v___y_821_ = v___x_830_;
goto v___jp_820_;
}
}
v___jp_831_:
{
uint8_t v___x_832_; 
v___x_832_ = lean_is_scalar(v_m_795_);
if (v___x_832_ == 0)
{
goto v___jp_826_;
}
else
{
size_t v___x_833_; size_t v___x_834_; uint8_t v___x_835_; 
v___x_833_ = lean_unbox(v_m_795_);
v___x_834_ = ((size_t)1ULL);
v___x_835_ = lean_usize_dec_eq(v___x_833_, v___x_834_);
if (v___x_835_ == 0)
{
goto v___jp_826_;
}
else
{
size_t v___x_836_; lean_object* v___x_837_; 
lean_dec(v_m_795_);
lean_dec(v_e_794_);
lean_dec(v_b_793_);
v___x_836_ = ((size_t)0ULL);
v___x_837_ = lean_box(v___x_836_);
return v___x_837_;
}
}
}
}
}
LEAN_EXPORT size_t l_Nat_Big_Runtime_gcdUSize(size_t v_a_843_, size_t v_b_844_){
_start:
{
size_t v___x_845_; uint8_t v___x_846_; 
v___x_845_ = ((size_t)0ULL);
v___x_846_ = lean_usize_dec_eq(v_b_844_, v___x_845_);
if (v___x_846_ == 0)
{
size_t v___x_847_; 
v___x_847_ = lean_usize_mod(v_a_843_, v_b_844_);
v_a_843_ = v_b_844_;
v_b_844_ = v___x_847_;
goto _start;
}
else
{
return v_a_843_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_gcdUSize___boxed(lean_object* v_a_849_, lean_object* v_b_850_){
_start:
{
size_t v_a_boxed_851_; size_t v_b_boxed_852_; size_t v_res_853_; lean_object* v_r_854_; 
v_a_boxed_851_ = lean_unbox_usize(v_a_849_);
lean_dec(v_a_849_);
v_b_boxed_852_ = lean_unbox_usize(v_b_850_);
lean_dec(v_b_850_);
v_res_853_ = l_Nat_Big_Runtime_gcdUSize(v_a_boxed_851_, v_b_boxed_852_);
v_r_854_ = lean_box_usize(v_res_853_);
return v_r_854_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_gcd(lean_object* v_a_855_, lean_object* v_b_856_){
_start:
{
lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_874_; uint8_t v___x_884_; 
v___x_884_ = lean_is_scalar(v_a_855_);
if (v___x_884_ == 0)
{
goto v___jp_879_;
}
else
{
uint8_t v___x_885_; 
v___x_885_ = lean_is_scalar(v_b_856_);
if (v___x_885_ == 0)
{
goto v___jp_879_;
}
else
{
size_t v___x_886_; size_t v___x_887_; size_t v___x_888_; lean_object* v___x_889_; 
v___x_886_ = lean_unbox(v_a_855_);
lean_dec(v_a_855_);
v___x_887_ = lean_unbox(v_b_856_);
lean_dec(v_b_856_);
v___x_888_ = l_Nat_Big_Runtime_gcdUSize(v___x_886_, v___x_887_);
v___x_889_ = lean_box(v___x_888_);
return v___x_889_;
}
}
v___jp_857_:
{
lean_object* v___x_860_; size_t v___x_861_; size_t v___x_862_; size_t v___x_863_; size_t v___x_864_; uint8_t v___x_865_; 
v___x_860_ = l_Nat_Big_gcd(v___y_858_, v___y_859_);
v___x_861_ = lean_sarray_size(v___x_860_);
v___x_862_ = ((size_t)3ULL);
v___x_863_ = lean_usize_shift_right(v___x_861_, v___x_862_);
v___x_864_ = ((size_t)1ULL);
v___x_865_ = lean_usize_dec_le(v___x_863_, v___x_864_);
if (v___x_865_ == 0)
{
return v___x_860_;
}
else
{
uint64_t v_v_866_; size_t v___x_867_; size_t v___x_868_; uint64_t v___x_869_; uint8_t v___x_870_; 
v_v_866_ = l_Nat_Big_low64(v___x_860_);
v___x_867_ = ((size_t)18446744073709551615ULL);
v___x_868_ = lean_usize_shift_right(v___x_867_, v___x_864_);
v___x_869_ = lean_usize_to_uint64(v___x_868_);
v___x_870_ = lean_uint64_dec_le(v_v_866_, v___x_869_);
if (v___x_870_ == 0)
{
return v___x_860_;
}
else
{
size_t v___x_871_; lean_object* v___x_872_; 
lean_dec_ref(v___x_860_);
v___x_871_ = lean_uint64_to_usize(v_v_866_);
v___x_872_ = lean_box(v___x_871_);
return v___x_872_;
}
}
}
v___jp_873_:
{
uint8_t v___x_875_; 
v___x_875_ = lean_is_scalar(v_b_856_);
if (v___x_875_ == 0)
{
v___y_858_ = v___y_874_;
v___y_859_ = v_b_856_;
goto v___jp_857_;
}
else
{
size_t v___x_876_; uint64_t v___x_877_; lean_object* v___x_878_; 
v___x_876_ = lean_unbox(v_b_856_);
lean_dec(v_b_856_);
v___x_877_ = lean_usize_to_uint64(v___x_876_);
v___x_878_ = l_Nat_Big_ofUInt64(v___x_877_);
v___y_858_ = v___y_874_;
v___y_859_ = v___x_878_;
goto v___jp_857_;
}
}
v___jp_879_:
{
uint8_t v___x_880_; 
v___x_880_ = lean_is_scalar(v_a_855_);
if (v___x_880_ == 0)
{
v___y_874_ = v_a_855_;
goto v___jp_873_;
}
else
{
size_t v___x_881_; uint64_t v___x_882_; lean_object* v___x_883_; 
v___x_881_ = lean_unbox(v_a_855_);
lean_dec(v_a_855_);
v___x_882_ = lean_usize_to_uint64(v___x_881_);
v___x_883_ = l_Nat_Big_ofUInt64(v___x_882_);
v___y_874_ = v___x_883_;
goto v___jp_873_;
}
}
}
}
LEAN_EXPORT size_t l_Nat_Big_Runtime_log2USize(size_t v_n_890_){
_start:
{
uint64_t v___x_891_; uint64_t v___x_892_; size_t v___x_893_; 
v___x_891_ = lean_usize_to_uint64(v_n_890_);
v___x_892_ = lean_uint64_log2(v___x_891_);
v___x_893_ = lean_uint64_to_usize(v___x_892_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_log2USize___boxed(lean_object* v_n_894_){
_start:
{
size_t v_n_boxed_895_; size_t v_res_896_; lean_object* v_r_897_; 
v_n_boxed_895_ = lean_unbox_usize(v_n_894_);
lean_dec(v_n_894_);
v_res_896_ = l_Nat_Big_Runtime_log2USize(v_n_boxed_895_);
v_r_897_ = lean_box_usize(v_res_896_);
return v_r_897_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_log2(lean_object* v_a_898_){
_start:
{
uint8_t v___x_899_; 
v___x_899_ = lean_is_scalar(v_a_898_);
if (v___x_899_ == 0)
{
size_t v___x_900_; lean_object* v___x_901_; 
v___x_900_ = l_Nat_Big_log2(v_a_898_);
lean_dec(v_a_898_);
v___x_901_ = lean_usize_to_nat(v___x_900_);
return v___x_901_;
}
else
{
size_t v___x_902_; size_t v___x_903_; lean_object* v___x_904_; 
v___x_902_ = lean_unbox(v_a_898_);
lean_dec(v_a_898_);
v___x_903_ = l_Nat_Big_Runtime_log2USize(v___x_902_);
v___x_904_ = lean_box(v___x_903_);
return v___x_904_;
}
}
}
LEAN_EXPORT size_t lean_bignum_nat_size_in_bytes(lean_object* v_a_905_){
_start:
{
uint8_t v___x_906_; 
v___x_906_ = lean_is_scalar(v_a_905_);
if (v___x_906_ == 0)
{
size_t v___x_907_; 
v___x_907_ = lean_sarray_size(v_a_905_);
lean_dec(v_a_905_);
return v___x_907_;
}
else
{
lean_object* v___x_908_; lean_object* v___x_909_; uint8_t v___x_910_; 
lean_dec(v_a_905_);
v___x_908_ = l_System_Platform_numBits;
v___x_909_ = lean_unsigned_to_nat(64u);
v___x_910_ = lean_nat_dec_eq(v___x_908_, v___x_909_);
if (v___x_910_ == 0)
{
size_t v___x_911_; 
v___x_911_ = ((size_t)4ULL);
return v___x_911_;
}
else
{
size_t v___x_912_; 
v___x_912_ = ((size_t)8ULL);
return v___x_912_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_natSizeInBytes___boxed(lean_object* v_a_913_){
_start:
{
size_t v_res_914_; lean_object* v_r_915_; 
v_res_914_ = lean_bignum_nat_size_in_bytes(v_a_913_);
v_r_915_ = lean_box_usize(v_res_914_);
return v_r_915_;
}
}
LEAN_EXPORT size_t l_Nat_Big_Runtime_trailingZerosUSize(size_t v_n_916_){
_start:
{
size_t v___x_917_; size_t v___x_918_; size_t v___x_919_; size_t v___x_920_; 
v___x_917_ = ((size_t)0ULL);
v___x_918_ = lean_usize_sub(v___x_917_, v_n_916_);
v___x_919_ = lean_usize_land(v_n_916_, v___x_918_);
v___x_920_ = l_Nat_Big_Runtime_log2USize(v___x_919_);
return v___x_920_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_trailingZerosUSize___boxed(lean_object* v_n_921_){
_start:
{
size_t v_n_boxed_922_; size_t v_res_923_; lean_object* v_r_924_; 
v_n_boxed_922_ = lean_unbox_usize(v_n_921_);
lean_dec(v_n_921_);
v_res_923_ = l_Nat_Big_Runtime_trailingZerosUSize(v_n_boxed_922_);
v_r_924_ = lean_box_usize(v_res_923_);
return v_r_924_;
}
}
LEAN_EXPORT lean_object* lean_bignum_nat_trailing_zeros(lean_object* v_a_925_){
_start:
{
uint8_t v___x_926_; 
v___x_926_ = lean_is_scalar(v_a_925_);
if (v___x_926_ == 0)
{
size_t v___x_927_; lean_object* v___x_928_; 
v___x_927_ = l_Nat_Big_trailingZeros(v_a_925_);
lean_dec(v_a_925_);
v___x_928_ = lean_usize_to_nat(v___x_927_);
return v___x_928_;
}
else
{
size_t v___x_929_; size_t v___x_930_; size_t v___x_931_; size_t v___x_932_; size_t v___x_933_; lean_object* v___x_934_; 
v___x_929_ = lean_unbox(v_a_925_);
lean_dec(v_a_925_);
v___x_930_ = ((size_t)0ULL);
v___x_931_ = lean_usize_sub(v___x_930_, v___x_929_);
v___x_932_ = lean_usize_land(v___x_929_, v___x_931_);
v___x_933_ = l_Nat_Big_Runtime_log2USize(v___x_932_);
v___x_934_ = lean_box(v___x_933_);
return v___x_934_;
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_trailing_zeros(lean_object* v_a_935_){
_start:
{
uint32_t v___y_937_; uint8_t v___x_945_; 
v___x_945_ = lean_is_scalar(v_a_935_);
if (v___x_945_ == 0)
{
size_t v___x_946_; lean_object* v___x_947_; 
v___x_946_ = l_Nat_Big_trailingZeros(v_a_935_);
lean_dec(v_a_935_);
v___x_947_ = lean_usize_to_nat(v___x_946_);
return v___x_947_;
}
else
{
size_t v___x_948_; uint32_t v_v_949_; lean_object* v___x_950_; lean_object* v___x_951_; uint8_t v___x_952_; 
v___x_948_ = lean_unbox(v_a_935_);
lean_dec(v_a_935_);
v_v_949_ = lean_usize_to_uint32(v___x_948_);
v___x_950_ = l_System_Platform_numBits;
v___x_951_ = lean_unsigned_to_nat(64u);
v___x_952_ = lean_nat_dec_eq(v___x_950_, v___x_951_);
if (v___x_952_ == 0)
{
uint32_t v___x_953_; uint32_t v___x_954_; uint32_t v___x_955_; uint8_t v___x_956_; 
v___x_953_ = 1073741824;
v___x_954_ = lean_uint32_land(v_v_949_, v___x_953_);
v___x_955_ = 0;
v___x_956_ = lean_uint32_dec_eq(v___x_954_, v___x_955_);
if (v___x_956_ == 0)
{
uint32_t v___x_957_; uint32_t v___x_958_; 
v___x_957_ = 2147483648;
v___x_958_ = lean_uint32_lor(v_v_949_, v___x_957_);
v___y_937_ = v___x_958_;
goto v___jp_936_;
}
else
{
v___y_937_ = v_v_949_;
goto v___jp_936_;
}
}
else
{
v___y_937_ = v_v_949_;
goto v___jp_936_;
}
}
v___jp_936_:
{
uint64_t v_v_938_; uint64_t v___x_939_; uint64_t v___x_940_; uint64_t v___x_941_; uint64_t v___x_942_; size_t v___x_943_; lean_object* v___x_944_; 
v_v_938_ = lean_int32_to_int64(v___y_937_);
v___x_939_ = 0ULL;
v___x_940_ = lean_uint64_sub(v___x_939_, v_v_938_);
v___x_941_ = lean_uint64_land(v_v_938_, v___x_940_);
v___x_942_ = lean_uint64_log2(v___x_941_);
v___x_943_ = lean_uint64_to_usize(v___x_942_);
v___x_944_ = lean_box(v___x_943_);
return v___x_944_;
}
}
}
LEAN_EXPORT lean_object* lean_big_int_to_nat(lean_object* v_a_959_){
_start:
{
size_t v___x_960_; size_t v___x_961_; size_t v___x_962_; size_t v___x_963_; uint8_t v___x_964_; 
v___x_960_ = lean_sarray_size(v_a_959_);
v___x_961_ = ((size_t)3ULL);
v___x_962_ = lean_usize_shift_right(v___x_960_, v___x_961_);
v___x_963_ = ((size_t)1ULL);
v___x_964_ = lean_usize_dec_le(v___x_962_, v___x_963_);
if (v___x_964_ == 0)
{
return v_a_959_;
}
else
{
uint64_t v_v_965_; size_t v___x_966_; size_t v___x_967_; uint64_t v___x_968_; uint8_t v___x_969_; 
v_v_965_ = l_Nat_Big_low64(v_a_959_);
v___x_966_ = ((size_t)18446744073709551615ULL);
v___x_967_ = lean_usize_shift_right(v___x_966_, v___x_963_);
v___x_968_ = lean_usize_to_uint64(v___x_967_);
v___x_969_ = lean_uint64_dec_le(v_v_965_, v___x_968_);
if (v___x_969_ == 0)
{
return v_a_959_;
}
else
{
size_t v___x_970_; lean_object* v___x_971_; 
lean_dec(v_a_959_);
v___x_970_ = lean_uint64_to_usize(v_v_965_);
v___x_971_ = lean_box(v___x_970_);
return v___x_971_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intBinop(lean_object* v_f_972_, lean_object* v_a_973_, lean_object* v_b_974_){
_start:
{
lean_object* v___y_976_; uint8_t v___y_977_; uint8_t v_isNeg_978_; lean_object* v_mag_979_; lean_object* v___y_987_; uint8_t v___y_988_; uint8_t v___y_989_; uint32_t v___y_990_; uint8_t v_isNeg_1000_; lean_object* v_mag_1001_; uint8_t v___x_1019_; uint32_t v___y_1021_; 
v___x_1019_ = lean_is_scalar(v_a_973_);
if (v___x_1019_ == 0)
{
size_t v___x_1030_; size_t v___x_1031_; size_t v___x_1032_; size_t v___x_1033_; uint8_t v___x_1034_; 
v___x_1030_ = lean_sarray_size(v_a_973_);
v___x_1031_ = ((size_t)7ULL);
v___x_1032_ = lean_usize_land(v___x_1030_, v___x_1031_);
v___x_1033_ = ((size_t)1ULL);
v___x_1034_ = lean_usize_dec_eq(v___x_1032_, v___x_1033_);
lean_inc(v_a_973_);
v_isNeg_1000_ = v___x_1034_;
v_mag_1001_ = v_a_973_;
goto v___jp_999_;
}
else
{
size_t v___x_1035_; uint32_t v_v_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; uint8_t v___x_1039_; 
v___x_1035_ = lean_unbox(v_a_973_);
v_v_1036_ = lean_usize_to_uint32(v___x_1035_);
v___x_1037_ = l_System_Platform_numBits;
v___x_1038_ = lean_unsigned_to_nat(64u);
v___x_1039_ = lean_nat_dec_eq(v___x_1037_, v___x_1038_);
if (v___x_1039_ == 0)
{
uint32_t v___x_1040_; uint32_t v___x_1041_; uint32_t v___x_1042_; uint8_t v___x_1043_; 
v___x_1040_ = 1073741824;
v___x_1041_ = lean_uint32_land(v_v_1036_, v___x_1040_);
v___x_1042_ = 0;
v___x_1043_ = lean_uint32_dec_eq(v___x_1041_, v___x_1042_);
if (v___x_1043_ == 0)
{
uint32_t v___x_1044_; uint32_t v___x_1045_; 
v___x_1044_ = 2147483648;
v___x_1045_ = lean_uint32_lor(v_v_1036_, v___x_1044_);
v___y_1021_ = v___x_1045_;
goto v___jp_1020_;
}
else
{
v___y_1021_ = v_v_1036_;
goto v___jp_1020_;
}
}
else
{
v___y_1021_ = v_v_1036_;
goto v___jp_1020_;
}
}
v___jp_975_:
{
lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; uint8_t v_isNeg_983_; lean_object* v_mag_984_; lean_object* v___x_985_; 
v___x_980_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_980_, 0, v___y_976_);
lean_ctor_set_uint8(v___x_980_, sizeof(void*)*1, v___y_977_);
v___x_981_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_981_, 0, v_mag_979_);
lean_ctor_set_uint8(v___x_981_, sizeof(void*)*1, v_isNeg_978_);
v___x_982_ = lean_apply_2(v_f_972_, v___x_980_, v___x_981_);
v_isNeg_983_ = lean_ctor_get_uint8(v___x_982_, sizeof(void*)*1);
v_mag_984_ = lean_ctor_get(v___x_982_, 0);
lean_inc_ref(v_mag_984_);
lean_dec_ref(v___x_982_);
v___x_985_ = l_Nat_Big_Runtime_ofIntMag(v_isNeg_983_, v_mag_984_);
return v___x_985_;
}
v___jp_986_:
{
uint64_t v___x_991_; lean_object* v___x_992_; uint64_t v___x_993_; uint8_t v___x_994_; 
v___x_991_ = lean_int32_to_int64(v___y_990_);
v___x_992_ = lean_unsigned_to_nat(0u);
v___x_993_ = lean_int64_of_nat(v___x_992_);
v___x_994_ = lean_int64_dec_lt(v___x_991_, v___x_993_);
if (v___x_994_ == 0)
{
lean_object* v___x_995_; 
v___x_995_ = l_Nat_Big_ofUInt64(v___x_991_);
v___y_976_ = v___y_987_;
v___y_977_ = v___y_989_;
v_isNeg_978_ = v___x_994_;
v_mag_979_ = v___x_995_;
goto v___jp_975_;
}
else
{
uint64_t v___x_996_; uint64_t v___x_997_; lean_object* v___x_998_; 
v___x_996_ = 0ULL;
v___x_997_ = lean_uint64_sub(v___x_996_, v___x_991_);
v___x_998_ = l_Nat_Big_ofUInt64(v___x_997_);
v___y_976_ = v___y_987_;
v___y_977_ = v___y_989_;
v_isNeg_978_ = v___y_988_;
v_mag_979_ = v___x_998_;
goto v___jp_975_;
}
}
v___jp_999_:
{
uint8_t v___x_1002_; 
v___x_1002_ = lean_is_scalar(v_b_974_);
if (v___x_1002_ == 0)
{
size_t v___x_1003_; size_t v___x_1004_; size_t v___x_1005_; size_t v___x_1006_; uint8_t v___x_1007_; 
v___x_1003_ = lean_sarray_size(v_b_974_);
v___x_1004_ = ((size_t)7ULL);
v___x_1005_ = lean_usize_land(v___x_1003_, v___x_1004_);
v___x_1006_ = ((size_t)1ULL);
v___x_1007_ = lean_usize_dec_eq(v___x_1005_, v___x_1006_);
lean_inc(v_b_974_);
v___y_976_ = v_mag_1001_;
v___y_977_ = v_isNeg_1000_;
v_isNeg_978_ = v___x_1007_;
v_mag_979_ = v_b_974_;
goto v___jp_975_;
}
else
{
size_t v___x_1008_; uint32_t v_v_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; uint8_t v___x_1012_; 
v___x_1008_ = lean_unbox(v_b_974_);
v_v_1009_ = lean_usize_to_uint32(v___x_1008_);
v___x_1010_ = l_System_Platform_numBits;
v___x_1011_ = lean_unsigned_to_nat(64u);
v___x_1012_ = lean_nat_dec_eq(v___x_1010_, v___x_1011_);
if (v___x_1012_ == 0)
{
uint32_t v___x_1013_; uint32_t v___x_1014_; uint32_t v___x_1015_; uint8_t v___x_1016_; 
v___x_1013_ = 1073741824;
v___x_1014_ = lean_uint32_land(v_v_1009_, v___x_1013_);
v___x_1015_ = 0;
v___x_1016_ = lean_uint32_dec_eq(v___x_1014_, v___x_1015_);
if (v___x_1016_ == 0)
{
uint32_t v___x_1017_; uint32_t v___x_1018_; 
v___x_1017_ = 2147483648;
v___x_1018_ = lean_uint32_lor(v_v_1009_, v___x_1017_);
v___y_987_ = v_mag_1001_;
v___y_988_ = v___x_1002_;
v___y_989_ = v_isNeg_1000_;
v___y_990_ = v___x_1018_;
goto v___jp_986_;
}
else
{
v___y_987_ = v_mag_1001_;
v___y_988_ = v___x_1002_;
v___y_989_ = v_isNeg_1000_;
v___y_990_ = v_v_1009_;
goto v___jp_986_;
}
}
else
{
v___y_987_ = v_mag_1001_;
v___y_988_ = v___x_1002_;
v___y_989_ = v_isNeg_1000_;
v___y_990_ = v_v_1009_;
goto v___jp_986_;
}
}
}
v___jp_1020_:
{
uint64_t v___x_1022_; lean_object* v___x_1023_; uint64_t v___x_1024_; uint8_t v___x_1025_; 
v___x_1022_ = lean_int32_to_int64(v___y_1021_);
v___x_1023_ = lean_unsigned_to_nat(0u);
v___x_1024_ = lean_int64_of_nat(v___x_1023_);
v___x_1025_ = lean_int64_dec_lt(v___x_1022_, v___x_1024_);
if (v___x_1025_ == 0)
{
lean_object* v___x_1026_; 
v___x_1026_ = l_Nat_Big_ofUInt64(v___x_1022_);
v_isNeg_1000_ = v___x_1025_;
v_mag_1001_ = v___x_1026_;
goto v___jp_999_;
}
else
{
uint64_t v___x_1027_; uint64_t v___x_1028_; lean_object* v___x_1029_; 
v___x_1027_ = 0ULL;
v___x_1028_ = lean_uint64_sub(v___x_1027_, v___x_1022_);
v___x_1029_ = l_Nat_Big_ofUInt64(v___x_1028_);
v_isNeg_1000_ = v___x_1019_;
v_mag_1001_ = v___x_1029_;
goto v___jp_999_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intBinop___boxed(lean_object* v_f_1046_, lean_object* v_a_1047_, lean_object* v_b_1048_){
_start:
{
lean_object* v_res_1049_; 
v_res_1049_ = l_Nat_Big_Runtime_intBinop(v_f_1046_, v_a_1047_, v_b_1048_);
lean_dec(v_b_1048_);
lean_dec(v_a_1047_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_neg(lean_object* v_a_1050_){
_start:
{
lean_object* v_mag_1052_; lean_object* v_mag_1056_; uint32_t v___y_1060_; uint8_t v___x_1069_; 
v___x_1069_ = lean_is_scalar(v_a_1050_);
if (v___x_1069_ == 0)
{
size_t v___x_1070_; size_t v___x_1071_; size_t v___x_1072_; size_t v___x_1073_; uint8_t v___x_1074_; 
v___x_1070_ = lean_sarray_size(v_a_1050_);
v___x_1071_ = ((size_t)7ULL);
v___x_1072_ = lean_usize_land(v___x_1070_, v___x_1071_);
v___x_1073_ = ((size_t)1ULL);
v___x_1074_ = lean_usize_dec_eq(v___x_1072_, v___x_1073_);
if (v___x_1074_ == 0)
{
v_mag_1052_ = v_a_1050_;
goto v___jp_1051_;
}
else
{
v_mag_1056_ = v_a_1050_;
goto v___jp_1055_;
}
}
else
{
size_t v___x_1075_; uint32_t v_v_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; uint8_t v___x_1079_; 
v___x_1075_ = lean_unbox(v_a_1050_);
lean_dec(v_a_1050_);
v_v_1076_ = lean_usize_to_uint32(v___x_1075_);
v___x_1077_ = l_System_Platform_numBits;
v___x_1078_ = lean_unsigned_to_nat(64u);
v___x_1079_ = lean_nat_dec_eq(v___x_1077_, v___x_1078_);
if (v___x_1079_ == 0)
{
uint32_t v___x_1080_; uint32_t v___x_1081_; uint32_t v___x_1082_; uint8_t v___x_1083_; 
v___x_1080_ = 1073741824;
v___x_1081_ = lean_uint32_land(v_v_1076_, v___x_1080_);
v___x_1082_ = 0;
v___x_1083_ = lean_uint32_dec_eq(v___x_1081_, v___x_1082_);
if (v___x_1083_ == 0)
{
uint32_t v___x_1084_; uint32_t v___x_1085_; 
v___x_1084_ = 2147483648;
v___x_1085_ = lean_uint32_lor(v_v_1076_, v___x_1084_);
v___y_1060_ = v___x_1085_;
goto v___jp_1059_;
}
else
{
v___y_1060_ = v_v_1076_;
goto v___jp_1059_;
}
}
else
{
v___y_1060_ = v_v_1076_;
goto v___jp_1059_;
}
}
v___jp_1051_:
{
uint8_t v___x_1053_; lean_object* v___x_1054_; 
v___x_1053_ = 1;
v___x_1054_ = l_Nat_Big_Runtime_ofIntMag(v___x_1053_, v_mag_1052_);
return v___x_1054_;
}
v___jp_1055_:
{
uint8_t v___x_1057_; lean_object* v___x_1058_; 
v___x_1057_ = 0;
v___x_1058_ = l_Nat_Big_Runtime_ofIntMag(v___x_1057_, v_mag_1056_);
return v___x_1058_;
}
v___jp_1059_:
{
uint64_t v___x_1061_; lean_object* v___x_1062_; uint64_t v___x_1063_; uint8_t v___x_1064_; 
v___x_1061_ = lean_int32_to_int64(v___y_1060_);
v___x_1062_ = lean_unsigned_to_nat(0u);
v___x_1063_ = lean_int64_of_nat(v___x_1062_);
v___x_1064_ = lean_int64_dec_lt(v___x_1061_, v___x_1063_);
if (v___x_1064_ == 0)
{
lean_object* v___x_1065_; 
v___x_1065_ = l_Nat_Big_ofUInt64(v___x_1061_);
v_mag_1052_ = v___x_1065_;
goto v___jp_1051_;
}
else
{
uint64_t v___x_1066_; uint64_t v___x_1067_; lean_object* v___x_1068_; 
v___x_1066_ = 0ULL;
v___x_1067_ = lean_uint64_sub(v___x_1066_, v___x_1061_);
v___x_1068_ = l_Nat_Big_ofUInt64(v___x_1067_);
v_mag_1056_ = v___x_1068_;
goto v___jp_1055_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_add(lean_object* v_a_1086_, lean_object* v_b_1087_){
_start:
{
lean_object* v___y_1089_; uint8_t v___y_1090_; uint8_t v___y_1091_; lean_object* v___y_1092_; lean_object* v___y_1103_; uint8_t v___y_1104_; lean_object* v___y_1105_; lean_object* v___y_1109_; uint8_t v___y_1110_; uint8_t v_isNeg_1111_; lean_object* v_mag_1112_; lean_object* v___y_1114_; uint8_t v___y_1115_; uint8_t v_isNeg_1116_; lean_object* v_mag_1117_; lean_object* v___y_1119_; uint8_t v___y_1120_; uint8_t v___y_1121_; uint32_t v___y_1122_; uint8_t v_isNeg_1132_; lean_object* v_mag_1133_; uint8_t v___x_1151_; uint32_t v___y_1153_; 
v___x_1151_ = lean_is_scalar(v_a_1086_);
if (v___x_1151_ == 0)
{
size_t v___x_1162_; size_t v___x_1163_; size_t v___x_1164_; size_t v___x_1165_; uint8_t v___x_1166_; 
v___x_1162_ = lean_sarray_size(v_a_1086_);
v___x_1163_ = ((size_t)7ULL);
v___x_1164_ = lean_usize_land(v___x_1162_, v___x_1163_);
v___x_1165_ = ((size_t)1ULL);
v___x_1166_ = lean_usize_dec_eq(v___x_1164_, v___x_1165_);
v_isNeg_1132_ = v___x_1166_;
v_mag_1133_ = v_a_1086_;
goto v___jp_1131_;
}
else
{
size_t v___x_1167_; uint32_t v_v_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; uint8_t v___x_1171_; 
v___x_1167_ = lean_unbox(v_a_1086_);
lean_dec(v_a_1086_);
v_v_1168_ = lean_usize_to_uint32(v___x_1167_);
v___x_1169_ = l_System_Platform_numBits;
v___x_1170_ = lean_unsigned_to_nat(64u);
v___x_1171_ = lean_nat_dec_eq(v___x_1169_, v___x_1170_);
if (v___x_1171_ == 0)
{
uint32_t v___x_1172_; uint32_t v___x_1173_; uint32_t v___x_1174_; uint8_t v___x_1175_; 
v___x_1172_ = 1073741824;
v___x_1173_ = lean_uint32_land(v_v_1168_, v___x_1172_);
v___x_1174_ = 0;
v___x_1175_ = lean_uint32_dec_eq(v___x_1173_, v___x_1174_);
if (v___x_1175_ == 0)
{
uint32_t v___x_1176_; uint32_t v___x_1177_; 
v___x_1176_ = 2147483648;
v___x_1177_ = lean_uint32_lor(v_v_1168_, v___x_1176_);
v___y_1153_ = v___x_1177_;
goto v___jp_1152_;
}
else
{
v___y_1153_ = v_v_1168_;
goto v___jp_1152_;
}
}
else
{
v___y_1153_ = v_v_1168_;
goto v___jp_1152_;
}
}
v___jp_1088_:
{
uint8_t v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; uint8_t v___x_1097_; 
v___x_1093_ = l_Nat_Big_cmp(v___y_1089_, v___y_1092_);
v___x_1094_ = lean_box(v___x_1093_);
v___x_1095_ = lean_obj_tag_nat(v___x_1094_);
lean_dec(v___x_1094_);
v___x_1096_ = lean_unsigned_to_nat(0u);
v___x_1097_ = lean_nat_dec_eq(v___x_1095_, v___x_1096_);
if (v___x_1097_ == 0)
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1098_ = l_Nat_Big_sub(v___y_1089_, v___y_1092_);
lean_dec_ref(v___y_1092_);
lean_dec_ref(v___y_1089_);
v___x_1099_ = l_Nat_Big_Runtime_ofIntMag(v___y_1091_, v___x_1098_);
return v___x_1099_;
}
else
{
lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1100_ = l_Nat_Big_sub(v___y_1092_, v___y_1089_);
lean_dec_ref(v___y_1089_);
lean_dec_ref(v___y_1092_);
v___x_1101_ = l_Nat_Big_Runtime_ofIntMag(v___y_1090_, v___x_1100_);
return v___x_1101_;
}
}
v___jp_1102_:
{
lean_object* v___x_1106_; lean_object* v___x_1107_; 
v___x_1106_ = l_Nat_Big_add(v___y_1103_, v___y_1105_);
lean_dec_ref(v___y_1105_);
lean_dec_ref(v___y_1103_);
v___x_1107_ = l_Nat_Big_Runtime_ofIntMag(v___y_1104_, v___x_1106_);
return v___x_1107_;
}
v___jp_1108_:
{
if (v___y_1110_ == 0)
{
v___y_1103_ = v___y_1109_;
v___y_1104_ = v___y_1110_;
v___y_1105_ = v_mag_1112_;
goto v___jp_1102_;
}
else
{
v___y_1089_ = v___y_1109_;
v___y_1090_ = v_isNeg_1111_;
v___y_1091_ = v___y_1110_;
v___y_1092_ = v_mag_1112_;
goto v___jp_1088_;
}
}
v___jp_1113_:
{
if (v_isNeg_1116_ == 0)
{
v___y_1109_ = v___y_1114_;
v___y_1110_ = v___y_1115_;
v_isNeg_1111_ = v_isNeg_1116_;
v_mag_1112_ = v_mag_1117_;
goto v___jp_1108_;
}
else
{
if (v___y_1115_ == 0)
{
v___y_1089_ = v___y_1114_;
v___y_1090_ = v_isNeg_1116_;
v___y_1091_ = v___y_1115_;
v___y_1092_ = v_mag_1117_;
goto v___jp_1088_;
}
else
{
v___y_1103_ = v___y_1114_;
v___y_1104_ = v___y_1115_;
v___y_1105_ = v_mag_1117_;
goto v___jp_1102_;
}
}
}
v___jp_1118_:
{
uint64_t v___x_1123_; lean_object* v___x_1124_; uint64_t v___x_1125_; uint8_t v___x_1126_; 
v___x_1123_ = lean_int32_to_int64(v___y_1122_);
v___x_1124_ = lean_unsigned_to_nat(0u);
v___x_1125_ = lean_int64_of_nat(v___x_1124_);
v___x_1126_ = lean_int64_dec_lt(v___x_1123_, v___x_1125_);
if (v___x_1126_ == 0)
{
lean_object* v___x_1127_; 
v___x_1127_ = l_Nat_Big_ofUInt64(v___x_1123_);
v___y_1109_ = v___y_1119_;
v___y_1110_ = v___y_1120_;
v_isNeg_1111_ = v___x_1126_;
v_mag_1112_ = v___x_1127_;
goto v___jp_1108_;
}
else
{
uint64_t v___x_1128_; uint64_t v___x_1129_; lean_object* v___x_1130_; 
v___x_1128_ = 0ULL;
v___x_1129_ = lean_uint64_sub(v___x_1128_, v___x_1123_);
v___x_1130_ = l_Nat_Big_ofUInt64(v___x_1129_);
v___y_1114_ = v___y_1119_;
v___y_1115_ = v___y_1120_;
v_isNeg_1116_ = v___y_1121_;
v_mag_1117_ = v___x_1130_;
goto v___jp_1113_;
}
}
v___jp_1131_:
{
uint8_t v___x_1134_; 
v___x_1134_ = lean_is_scalar(v_b_1087_);
if (v___x_1134_ == 0)
{
size_t v___x_1135_; size_t v___x_1136_; size_t v___x_1137_; size_t v___x_1138_; uint8_t v___x_1139_; 
v___x_1135_ = lean_sarray_size(v_b_1087_);
v___x_1136_ = ((size_t)7ULL);
v___x_1137_ = lean_usize_land(v___x_1135_, v___x_1136_);
v___x_1138_ = ((size_t)1ULL);
v___x_1139_ = lean_usize_dec_eq(v___x_1137_, v___x_1138_);
v___y_1114_ = v_mag_1133_;
v___y_1115_ = v_isNeg_1132_;
v_isNeg_1116_ = v___x_1139_;
v_mag_1117_ = v_b_1087_;
goto v___jp_1113_;
}
else
{
size_t v___x_1140_; uint32_t v_v_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; uint8_t v___x_1144_; 
v___x_1140_ = lean_unbox(v_b_1087_);
lean_dec(v_b_1087_);
v_v_1141_ = lean_usize_to_uint32(v___x_1140_);
v___x_1142_ = l_System_Platform_numBits;
v___x_1143_ = lean_unsigned_to_nat(64u);
v___x_1144_ = lean_nat_dec_eq(v___x_1142_, v___x_1143_);
if (v___x_1144_ == 0)
{
uint32_t v___x_1145_; uint32_t v___x_1146_; uint32_t v___x_1147_; uint8_t v___x_1148_; 
v___x_1145_ = 1073741824;
v___x_1146_ = lean_uint32_land(v_v_1141_, v___x_1145_);
v___x_1147_ = 0;
v___x_1148_ = lean_uint32_dec_eq(v___x_1146_, v___x_1147_);
if (v___x_1148_ == 0)
{
uint32_t v___x_1149_; uint32_t v___x_1150_; 
v___x_1149_ = 2147483648;
v___x_1150_ = lean_uint32_lor(v_v_1141_, v___x_1149_);
v___y_1119_ = v_mag_1133_;
v___y_1120_ = v_isNeg_1132_;
v___y_1121_ = v___x_1134_;
v___y_1122_ = v___x_1150_;
goto v___jp_1118_;
}
else
{
v___y_1119_ = v_mag_1133_;
v___y_1120_ = v_isNeg_1132_;
v___y_1121_ = v___x_1134_;
v___y_1122_ = v_v_1141_;
goto v___jp_1118_;
}
}
else
{
v___y_1119_ = v_mag_1133_;
v___y_1120_ = v_isNeg_1132_;
v___y_1121_ = v___x_1134_;
v___y_1122_ = v_v_1141_;
goto v___jp_1118_;
}
}
}
v___jp_1152_:
{
uint64_t v___x_1154_; lean_object* v___x_1155_; uint64_t v___x_1156_; uint8_t v___x_1157_; 
v___x_1154_ = lean_int32_to_int64(v___y_1153_);
v___x_1155_ = lean_unsigned_to_nat(0u);
v___x_1156_ = lean_int64_of_nat(v___x_1155_);
v___x_1157_ = lean_int64_dec_lt(v___x_1154_, v___x_1156_);
if (v___x_1157_ == 0)
{
lean_object* v___x_1158_; 
v___x_1158_ = l_Nat_Big_ofUInt64(v___x_1154_);
v_isNeg_1132_ = v___x_1157_;
v_mag_1133_ = v___x_1158_;
goto v___jp_1131_;
}
else
{
uint64_t v___x_1159_; uint64_t v___x_1160_; lean_object* v___x_1161_; 
v___x_1159_ = 0ULL;
v___x_1160_ = lean_uint64_sub(v___x_1159_, v___x_1154_);
v___x_1161_ = l_Nat_Big_ofUInt64(v___x_1160_);
v_isNeg_1132_ = v___x_1151_;
v_mag_1133_ = v___x_1161_;
goto v___jp_1131_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_sub(lean_object* v_a_1178_, lean_object* v_b_1179_){
_start:
{
uint8_t v___y_1181_; lean_object* v___y_1182_; uint8_t v___y_1183_; lean_object* v___y_1184_; lean_object* v___y_1195_; uint8_t v___y_1196_; lean_object* v___y_1197_; lean_object* v___y_1201_; uint8_t v___y_1202_; lean_object* v_mag_1203_; lean_object* v___y_1206_; uint8_t v___y_1207_; uint8_t v_isNeg_1208_; lean_object* v_mag_1209_; lean_object* v___y_1212_; uint8_t v___y_1213_; uint8_t v___y_1214_; uint32_t v___y_1215_; uint8_t v_isNeg_1225_; lean_object* v_mag_1226_; uint8_t v___x_1244_; uint32_t v___y_1246_; 
v___x_1244_ = lean_is_scalar(v_a_1178_);
if (v___x_1244_ == 0)
{
size_t v___x_1255_; size_t v___x_1256_; size_t v___x_1257_; size_t v___x_1258_; uint8_t v___x_1259_; 
v___x_1255_ = lean_sarray_size(v_a_1178_);
v___x_1256_ = ((size_t)7ULL);
v___x_1257_ = lean_usize_land(v___x_1255_, v___x_1256_);
v___x_1258_ = ((size_t)1ULL);
v___x_1259_ = lean_usize_dec_eq(v___x_1257_, v___x_1258_);
v_isNeg_1225_ = v___x_1259_;
v_mag_1226_ = v_a_1178_;
goto v___jp_1224_;
}
else
{
size_t v___x_1260_; uint32_t v_v_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; uint8_t v___x_1264_; 
v___x_1260_ = lean_unbox(v_a_1178_);
lean_dec(v_a_1178_);
v_v_1261_ = lean_usize_to_uint32(v___x_1260_);
v___x_1262_ = l_System_Platform_numBits;
v___x_1263_ = lean_unsigned_to_nat(64u);
v___x_1264_ = lean_nat_dec_eq(v___x_1262_, v___x_1263_);
if (v___x_1264_ == 0)
{
uint32_t v___x_1265_; uint32_t v___x_1266_; uint32_t v___x_1267_; uint8_t v___x_1268_; 
v___x_1265_ = 1073741824;
v___x_1266_ = lean_uint32_land(v_v_1261_, v___x_1265_);
v___x_1267_ = 0;
v___x_1268_ = lean_uint32_dec_eq(v___x_1266_, v___x_1267_);
if (v___x_1268_ == 0)
{
uint32_t v___x_1269_; uint32_t v___x_1270_; 
v___x_1269_ = 2147483648;
v___x_1270_ = lean_uint32_lor(v_v_1261_, v___x_1269_);
v___y_1246_ = v___x_1270_;
goto v___jp_1245_;
}
else
{
v___y_1246_ = v_v_1261_;
goto v___jp_1245_;
}
}
else
{
v___y_1246_ = v_v_1261_;
goto v___jp_1245_;
}
}
v___jp_1180_:
{
uint8_t v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; uint8_t v___x_1189_; 
v___x_1185_ = l_Nat_Big_cmp(v___y_1182_, v___y_1184_);
v___x_1186_ = lean_box(v___x_1185_);
v___x_1187_ = lean_obj_tag_nat(v___x_1186_);
lean_dec(v___x_1186_);
v___x_1188_ = lean_unsigned_to_nat(0u);
v___x_1189_ = lean_nat_dec_eq(v___x_1187_, v___x_1188_);
if (v___x_1189_ == 0)
{
lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1190_ = l_Nat_Big_sub(v___y_1182_, v___y_1184_);
lean_dec_ref(v___y_1184_);
lean_dec_ref(v___y_1182_);
v___x_1191_ = l_Nat_Big_Runtime_ofIntMag(v___y_1183_, v___x_1190_);
return v___x_1191_;
}
else
{
lean_object* v___x_1192_; lean_object* v___x_1193_; 
v___x_1192_ = l_Nat_Big_sub(v___y_1184_, v___y_1182_);
lean_dec_ref(v___y_1182_);
lean_dec_ref(v___y_1184_);
v___x_1193_ = l_Nat_Big_Runtime_ofIntMag(v___y_1181_, v___x_1192_);
return v___x_1193_;
}
}
v___jp_1194_:
{
lean_object* v___x_1198_; lean_object* v___x_1199_; 
v___x_1198_ = l_Nat_Big_add(v___y_1195_, v___y_1197_);
lean_dec_ref(v___y_1197_);
lean_dec_ref(v___y_1195_);
v___x_1199_ = l_Nat_Big_Runtime_ofIntMag(v___y_1196_, v___x_1198_);
return v___x_1199_;
}
v___jp_1200_:
{
if (v___y_1202_ == 0)
{
uint8_t v___x_1204_; 
v___x_1204_ = 1;
v___y_1181_ = v___x_1204_;
v___y_1182_ = v___y_1201_;
v___y_1183_ = v___y_1202_;
v___y_1184_ = v_mag_1203_;
goto v___jp_1180_;
}
else
{
v___y_1195_ = v___y_1201_;
v___y_1196_ = v___y_1202_;
v___y_1197_ = v_mag_1203_;
goto v___jp_1194_;
}
}
v___jp_1205_:
{
if (v_isNeg_1208_ == 0)
{
v___y_1201_ = v___y_1206_;
v___y_1202_ = v___y_1207_;
v_mag_1203_ = v_mag_1209_;
goto v___jp_1200_;
}
else
{
if (v___y_1207_ == 0)
{
v___y_1195_ = v___y_1206_;
v___y_1196_ = v___y_1207_;
v___y_1197_ = v_mag_1209_;
goto v___jp_1194_;
}
else
{
uint8_t v___x_1210_; 
v___x_1210_ = 0;
v___y_1181_ = v___x_1210_;
v___y_1182_ = v___y_1206_;
v___y_1183_ = v___y_1207_;
v___y_1184_ = v_mag_1209_;
goto v___jp_1180_;
}
}
}
v___jp_1211_:
{
uint64_t v___x_1216_; lean_object* v___x_1217_; uint64_t v___x_1218_; uint8_t v___x_1219_; 
v___x_1216_ = lean_int32_to_int64(v___y_1215_);
v___x_1217_ = lean_unsigned_to_nat(0u);
v___x_1218_ = lean_int64_of_nat(v___x_1217_);
v___x_1219_ = lean_int64_dec_lt(v___x_1216_, v___x_1218_);
if (v___x_1219_ == 0)
{
lean_object* v___x_1220_; 
v___x_1220_ = l_Nat_Big_ofUInt64(v___x_1216_);
v___y_1201_ = v___y_1212_;
v___y_1202_ = v___y_1214_;
v_mag_1203_ = v___x_1220_;
goto v___jp_1200_;
}
else
{
uint64_t v___x_1221_; uint64_t v___x_1222_; lean_object* v___x_1223_; 
v___x_1221_ = 0ULL;
v___x_1222_ = lean_uint64_sub(v___x_1221_, v___x_1216_);
v___x_1223_ = l_Nat_Big_ofUInt64(v___x_1222_);
v___y_1206_ = v___y_1212_;
v___y_1207_ = v___y_1214_;
v_isNeg_1208_ = v___y_1213_;
v_mag_1209_ = v___x_1223_;
goto v___jp_1205_;
}
}
v___jp_1224_:
{
uint8_t v___x_1227_; 
v___x_1227_ = lean_is_scalar(v_b_1179_);
if (v___x_1227_ == 0)
{
size_t v___x_1228_; size_t v___x_1229_; size_t v___x_1230_; size_t v___x_1231_; uint8_t v___x_1232_; 
v___x_1228_ = lean_sarray_size(v_b_1179_);
v___x_1229_ = ((size_t)7ULL);
v___x_1230_ = lean_usize_land(v___x_1228_, v___x_1229_);
v___x_1231_ = ((size_t)1ULL);
v___x_1232_ = lean_usize_dec_eq(v___x_1230_, v___x_1231_);
v___y_1206_ = v_mag_1226_;
v___y_1207_ = v_isNeg_1225_;
v_isNeg_1208_ = v___x_1232_;
v_mag_1209_ = v_b_1179_;
goto v___jp_1205_;
}
else
{
size_t v___x_1233_; uint32_t v_v_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; uint8_t v___x_1237_; 
v___x_1233_ = lean_unbox(v_b_1179_);
lean_dec(v_b_1179_);
v_v_1234_ = lean_usize_to_uint32(v___x_1233_);
v___x_1235_ = l_System_Platform_numBits;
v___x_1236_ = lean_unsigned_to_nat(64u);
v___x_1237_ = lean_nat_dec_eq(v___x_1235_, v___x_1236_);
if (v___x_1237_ == 0)
{
uint32_t v___x_1238_; uint32_t v___x_1239_; uint32_t v___x_1240_; uint8_t v___x_1241_; 
v___x_1238_ = 1073741824;
v___x_1239_ = lean_uint32_land(v_v_1234_, v___x_1238_);
v___x_1240_ = 0;
v___x_1241_ = lean_uint32_dec_eq(v___x_1239_, v___x_1240_);
if (v___x_1241_ == 0)
{
uint32_t v___x_1242_; uint32_t v___x_1243_; 
v___x_1242_ = 2147483648;
v___x_1243_ = lean_uint32_lor(v_v_1234_, v___x_1242_);
v___y_1212_ = v_mag_1226_;
v___y_1213_ = v___x_1227_;
v___y_1214_ = v_isNeg_1225_;
v___y_1215_ = v___x_1243_;
goto v___jp_1211_;
}
else
{
v___y_1212_ = v_mag_1226_;
v___y_1213_ = v___x_1227_;
v___y_1214_ = v_isNeg_1225_;
v___y_1215_ = v_v_1234_;
goto v___jp_1211_;
}
}
else
{
v___y_1212_ = v_mag_1226_;
v___y_1213_ = v___x_1227_;
v___y_1214_ = v_isNeg_1225_;
v___y_1215_ = v_v_1234_;
goto v___jp_1211_;
}
}
}
v___jp_1245_:
{
uint64_t v___x_1247_; lean_object* v___x_1248_; uint64_t v___x_1249_; uint8_t v___x_1250_; 
v___x_1247_ = lean_int32_to_int64(v___y_1246_);
v___x_1248_ = lean_unsigned_to_nat(0u);
v___x_1249_ = lean_int64_of_nat(v___x_1248_);
v___x_1250_ = lean_int64_dec_lt(v___x_1247_, v___x_1249_);
if (v___x_1250_ == 0)
{
lean_object* v___x_1251_; 
v___x_1251_ = l_Nat_Big_ofUInt64(v___x_1247_);
v_isNeg_1225_ = v___x_1250_;
v_mag_1226_ = v___x_1251_;
goto v___jp_1224_;
}
else
{
uint64_t v___x_1252_; uint64_t v___x_1253_; lean_object* v___x_1254_; 
v___x_1252_ = 0ULL;
v___x_1253_ = lean_uint64_sub(v___x_1252_, v___x_1247_);
v___x_1254_ = l_Nat_Big_ofUInt64(v___x_1253_);
v_isNeg_1225_ = v___x_1244_;
v_mag_1226_ = v___x_1254_;
goto v___jp_1224_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_mul(lean_object* v_a_1271_, lean_object* v_b_1272_){
_start:
{
lean_object* v___y_1274_; lean_object* v___y_1275_; uint8_t v___y_1276_; lean_object* v___y_1280_; lean_object* v___y_1281_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1288_; uint8_t v___y_1289_; lean_object* v_mag_1290_; lean_object* v___y_1292_; uint8_t v___y_1293_; uint8_t v_isNeg_1294_; lean_object* v_mag_1295_; lean_object* v___y_1297_; uint8_t v___y_1298_; uint8_t v___y_1299_; uint32_t v___y_1300_; uint8_t v_isNeg_1310_; lean_object* v_mag_1311_; uint8_t v___x_1329_; uint32_t v___y_1331_; 
v___x_1329_ = lean_is_scalar(v_a_1271_);
if (v___x_1329_ == 0)
{
size_t v___x_1340_; size_t v___x_1341_; size_t v___x_1342_; size_t v___x_1343_; uint8_t v___x_1344_; 
v___x_1340_ = lean_sarray_size(v_a_1271_);
v___x_1341_ = ((size_t)7ULL);
v___x_1342_ = lean_usize_land(v___x_1340_, v___x_1341_);
v___x_1343_ = ((size_t)1ULL);
v___x_1344_ = lean_usize_dec_eq(v___x_1342_, v___x_1343_);
v_isNeg_1310_ = v___x_1344_;
v_mag_1311_ = v_a_1271_;
goto v___jp_1309_;
}
else
{
size_t v___x_1345_; uint32_t v_v_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; uint8_t v___x_1349_; 
v___x_1345_ = lean_unbox(v_a_1271_);
lean_dec(v_a_1271_);
v_v_1346_ = lean_usize_to_uint32(v___x_1345_);
v___x_1347_ = l_System_Platform_numBits;
v___x_1348_ = lean_unsigned_to_nat(64u);
v___x_1349_ = lean_nat_dec_eq(v___x_1347_, v___x_1348_);
if (v___x_1349_ == 0)
{
uint32_t v___x_1350_; uint32_t v___x_1351_; uint32_t v___x_1352_; uint8_t v___x_1353_; 
v___x_1350_ = 1073741824;
v___x_1351_ = lean_uint32_land(v_v_1346_, v___x_1350_);
v___x_1352_ = 0;
v___x_1353_ = lean_uint32_dec_eq(v___x_1351_, v___x_1352_);
if (v___x_1353_ == 0)
{
uint32_t v___x_1354_; uint32_t v___x_1355_; 
v___x_1354_ = 2147483648;
v___x_1355_ = lean_uint32_lor(v_v_1346_, v___x_1354_);
v___y_1331_ = v___x_1355_;
goto v___jp_1330_;
}
else
{
v___y_1331_ = v_v_1346_;
goto v___jp_1330_;
}
}
else
{
v___y_1331_ = v_v_1346_;
goto v___jp_1330_;
}
}
v___jp_1273_:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___x_1277_ = l_Nat_Big_mul(v___y_1274_, v___y_1275_);
lean_dec_ref(v___y_1275_);
lean_dec_ref(v___y_1274_);
v___x_1278_ = l_Nat_Big_Runtime_ofIntMag(v___y_1276_, v___x_1277_);
return v___x_1278_;
}
v___jp_1279_:
{
uint8_t v___x_1282_; 
v___x_1282_ = 1;
v___y_1274_ = v___y_1280_;
v___y_1275_ = v___y_1281_;
v___y_1276_ = v___x_1282_;
goto v___jp_1273_;
}
v___jp_1283_:
{
uint8_t v___x_1286_; 
v___x_1286_ = 0;
v___y_1274_ = v___y_1284_;
v___y_1275_ = v___y_1285_;
v___y_1276_ = v___x_1286_;
goto v___jp_1273_;
}
v___jp_1287_:
{
if (v___y_1289_ == 0)
{
v___y_1284_ = v___y_1288_;
v___y_1285_ = v_mag_1290_;
goto v___jp_1283_;
}
else
{
v___y_1280_ = v___y_1288_;
v___y_1281_ = v_mag_1290_;
goto v___jp_1279_;
}
}
v___jp_1291_:
{
if (v_isNeg_1294_ == 0)
{
v___y_1288_ = v___y_1292_;
v___y_1289_ = v___y_1293_;
v_mag_1290_ = v_mag_1295_;
goto v___jp_1287_;
}
else
{
if (v___y_1293_ == 0)
{
v___y_1280_ = v___y_1292_;
v___y_1281_ = v_mag_1295_;
goto v___jp_1279_;
}
else
{
v___y_1284_ = v___y_1292_;
v___y_1285_ = v_mag_1295_;
goto v___jp_1283_;
}
}
}
v___jp_1296_:
{
uint64_t v___x_1301_; lean_object* v___x_1302_; uint64_t v___x_1303_; uint8_t v___x_1304_; 
v___x_1301_ = lean_int32_to_int64(v___y_1300_);
v___x_1302_ = lean_unsigned_to_nat(0u);
v___x_1303_ = lean_int64_of_nat(v___x_1302_);
v___x_1304_ = lean_int64_dec_lt(v___x_1301_, v___x_1303_);
if (v___x_1304_ == 0)
{
lean_object* v___x_1305_; 
v___x_1305_ = l_Nat_Big_ofUInt64(v___x_1301_);
v___y_1288_ = v___y_1297_;
v___y_1289_ = v___y_1299_;
v_mag_1290_ = v___x_1305_;
goto v___jp_1287_;
}
else
{
uint64_t v___x_1306_; uint64_t v___x_1307_; lean_object* v___x_1308_; 
v___x_1306_ = 0ULL;
v___x_1307_ = lean_uint64_sub(v___x_1306_, v___x_1301_);
v___x_1308_ = l_Nat_Big_ofUInt64(v___x_1307_);
v___y_1292_ = v___y_1297_;
v___y_1293_ = v___y_1299_;
v_isNeg_1294_ = v___y_1298_;
v_mag_1295_ = v___x_1308_;
goto v___jp_1291_;
}
}
v___jp_1309_:
{
uint8_t v___x_1312_; 
v___x_1312_ = lean_is_scalar(v_b_1272_);
if (v___x_1312_ == 0)
{
size_t v___x_1313_; size_t v___x_1314_; size_t v___x_1315_; size_t v___x_1316_; uint8_t v___x_1317_; 
v___x_1313_ = lean_sarray_size(v_b_1272_);
v___x_1314_ = ((size_t)7ULL);
v___x_1315_ = lean_usize_land(v___x_1313_, v___x_1314_);
v___x_1316_ = ((size_t)1ULL);
v___x_1317_ = lean_usize_dec_eq(v___x_1315_, v___x_1316_);
v___y_1292_ = v_mag_1311_;
v___y_1293_ = v_isNeg_1310_;
v_isNeg_1294_ = v___x_1317_;
v_mag_1295_ = v_b_1272_;
goto v___jp_1291_;
}
else
{
size_t v___x_1318_; uint32_t v_v_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; uint8_t v___x_1322_; 
v___x_1318_ = lean_unbox(v_b_1272_);
lean_dec(v_b_1272_);
v_v_1319_ = lean_usize_to_uint32(v___x_1318_);
v___x_1320_ = l_System_Platform_numBits;
v___x_1321_ = lean_unsigned_to_nat(64u);
v___x_1322_ = lean_nat_dec_eq(v___x_1320_, v___x_1321_);
if (v___x_1322_ == 0)
{
uint32_t v___x_1323_; uint32_t v___x_1324_; uint32_t v___x_1325_; uint8_t v___x_1326_; 
v___x_1323_ = 1073741824;
v___x_1324_ = lean_uint32_land(v_v_1319_, v___x_1323_);
v___x_1325_ = 0;
v___x_1326_ = lean_uint32_dec_eq(v___x_1324_, v___x_1325_);
if (v___x_1326_ == 0)
{
uint32_t v___x_1327_; uint32_t v___x_1328_; 
v___x_1327_ = 2147483648;
v___x_1328_ = lean_uint32_lor(v_v_1319_, v___x_1327_);
v___y_1297_ = v_mag_1311_;
v___y_1298_ = v___x_1312_;
v___y_1299_ = v_isNeg_1310_;
v___y_1300_ = v___x_1328_;
goto v___jp_1296_;
}
else
{
v___y_1297_ = v_mag_1311_;
v___y_1298_ = v___x_1312_;
v___y_1299_ = v_isNeg_1310_;
v___y_1300_ = v_v_1319_;
goto v___jp_1296_;
}
}
else
{
v___y_1297_ = v_mag_1311_;
v___y_1298_ = v___x_1312_;
v___y_1299_ = v_isNeg_1310_;
v___y_1300_ = v_v_1319_;
goto v___jp_1296_;
}
}
}
v___jp_1330_:
{
uint64_t v___x_1332_; lean_object* v___x_1333_; uint64_t v___x_1334_; uint8_t v___x_1335_; 
v___x_1332_ = lean_int32_to_int64(v___y_1331_);
v___x_1333_ = lean_unsigned_to_nat(0u);
v___x_1334_ = lean_int64_of_nat(v___x_1333_);
v___x_1335_ = lean_int64_dec_lt(v___x_1332_, v___x_1334_);
if (v___x_1335_ == 0)
{
lean_object* v___x_1336_; 
v___x_1336_ = l_Nat_Big_ofUInt64(v___x_1332_);
v_isNeg_1310_ = v___x_1335_;
v_mag_1311_ = v___x_1336_;
goto v___jp_1309_;
}
else
{
uint64_t v___x_1337_; uint64_t v___x_1338_; lean_object* v___x_1339_; 
v___x_1337_ = 0ULL;
v___x_1338_ = lean_uint64_sub(v___x_1337_, v___x_1332_);
v___x_1339_ = l_Nat_Big_ofUInt64(v___x_1338_);
v_isNeg_1310_ = v___x_1329_;
v_mag_1311_ = v___x_1339_;
goto v___jp_1309_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_div(lean_object* v_a_1356_, lean_object* v_b_1357_){
_start:
{
lean_object* v___y_1359_; lean_object* v___y_1360_; uint8_t v___y_1361_; lean_object* v___y_1366_; lean_object* v___y_1367_; lean_object* v___y_1370_; lean_object* v___y_1371_; lean_object* v___y_1374_; uint8_t v___y_1375_; lean_object* v_mag_1376_; lean_object* v___y_1378_; uint8_t v___y_1379_; uint8_t v_isNeg_1380_; lean_object* v_mag_1381_; lean_object* v___y_1383_; uint8_t v___y_1384_; uint8_t v___y_1385_; uint32_t v___y_1386_; uint8_t v_isNeg_1396_; lean_object* v_mag_1397_; uint8_t v___x_1415_; uint32_t v___y_1417_; 
v___x_1415_ = lean_is_scalar(v_a_1356_);
if (v___x_1415_ == 0)
{
size_t v___x_1426_; size_t v___x_1427_; size_t v___x_1428_; size_t v___x_1429_; uint8_t v___x_1430_; 
v___x_1426_ = lean_sarray_size(v_a_1356_);
v___x_1427_ = ((size_t)7ULL);
v___x_1428_ = lean_usize_land(v___x_1426_, v___x_1427_);
v___x_1429_ = ((size_t)1ULL);
v___x_1430_ = lean_usize_dec_eq(v___x_1428_, v___x_1429_);
v_isNeg_1396_ = v___x_1430_;
v_mag_1397_ = v_a_1356_;
goto v___jp_1395_;
}
else
{
size_t v___x_1431_; uint32_t v_v_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; uint8_t v___x_1435_; 
v___x_1431_ = lean_unbox(v_a_1356_);
lean_dec(v_a_1356_);
v_v_1432_ = lean_usize_to_uint32(v___x_1431_);
v___x_1433_ = l_System_Platform_numBits;
v___x_1434_ = lean_unsigned_to_nat(64u);
v___x_1435_ = lean_nat_dec_eq(v___x_1433_, v___x_1434_);
if (v___x_1435_ == 0)
{
uint32_t v___x_1436_; uint32_t v___x_1437_; uint32_t v___x_1438_; uint8_t v___x_1439_; 
v___x_1436_ = 1073741824;
v___x_1437_ = lean_uint32_land(v_v_1432_, v___x_1436_);
v___x_1438_ = 0;
v___x_1439_ = lean_uint32_dec_eq(v___x_1437_, v___x_1438_);
if (v___x_1439_ == 0)
{
uint32_t v___x_1440_; uint32_t v___x_1441_; 
v___x_1440_ = 2147483648;
v___x_1441_ = lean_uint32_lor(v_v_1432_, v___x_1440_);
v___y_1417_ = v___x_1441_;
goto v___jp_1416_;
}
else
{
v___y_1417_ = v_v_1432_;
goto v___jp_1416_;
}
}
else
{
v___y_1417_ = v_v_1432_;
goto v___jp_1416_;
}
}
v___jp_1358_:
{
lean_object* v___x_1362_; lean_object* v_fst_1363_; lean_object* v___x_1364_; 
v___x_1362_ = l_Nat_Big_divMod(v___y_1360_, v___y_1359_);
v_fst_1363_ = lean_ctor_get(v___x_1362_, 0);
lean_inc(v_fst_1363_);
lean_dec_ref(v___x_1362_);
v___x_1364_ = l_Nat_Big_Runtime_ofIntMag(v___y_1361_, v_fst_1363_);
return v___x_1364_;
}
v___jp_1365_:
{
uint8_t v___x_1368_; 
v___x_1368_ = 1;
v___y_1359_ = v___y_1366_;
v___y_1360_ = v___y_1367_;
v___y_1361_ = v___x_1368_;
goto v___jp_1358_;
}
v___jp_1369_:
{
uint8_t v___x_1372_; 
v___x_1372_ = 0;
v___y_1359_ = v___y_1370_;
v___y_1360_ = v___y_1371_;
v___y_1361_ = v___x_1372_;
goto v___jp_1358_;
}
v___jp_1373_:
{
if (v___y_1375_ == 0)
{
v___y_1370_ = v_mag_1376_;
v___y_1371_ = v___y_1374_;
goto v___jp_1369_;
}
else
{
v___y_1366_ = v_mag_1376_;
v___y_1367_ = v___y_1374_;
goto v___jp_1365_;
}
}
v___jp_1377_:
{
if (v_isNeg_1380_ == 0)
{
v___y_1374_ = v___y_1378_;
v___y_1375_ = v___y_1379_;
v_mag_1376_ = v_mag_1381_;
goto v___jp_1373_;
}
else
{
if (v___y_1379_ == 0)
{
v___y_1366_ = v_mag_1381_;
v___y_1367_ = v___y_1378_;
goto v___jp_1365_;
}
else
{
v___y_1370_ = v_mag_1381_;
v___y_1371_ = v___y_1378_;
goto v___jp_1369_;
}
}
}
v___jp_1382_:
{
uint64_t v___x_1387_; lean_object* v___x_1388_; uint64_t v___x_1389_; uint8_t v___x_1390_; 
v___x_1387_ = lean_int32_to_int64(v___y_1386_);
v___x_1388_ = lean_unsigned_to_nat(0u);
v___x_1389_ = lean_int64_of_nat(v___x_1388_);
v___x_1390_ = lean_int64_dec_lt(v___x_1387_, v___x_1389_);
if (v___x_1390_ == 0)
{
lean_object* v___x_1391_; 
v___x_1391_ = l_Nat_Big_ofUInt64(v___x_1387_);
v___y_1374_ = v___y_1383_;
v___y_1375_ = v___y_1385_;
v_mag_1376_ = v___x_1391_;
goto v___jp_1373_;
}
else
{
uint64_t v___x_1392_; uint64_t v___x_1393_; lean_object* v___x_1394_; 
v___x_1392_ = 0ULL;
v___x_1393_ = lean_uint64_sub(v___x_1392_, v___x_1387_);
v___x_1394_ = l_Nat_Big_ofUInt64(v___x_1393_);
v___y_1378_ = v___y_1383_;
v___y_1379_ = v___y_1385_;
v_isNeg_1380_ = v___y_1384_;
v_mag_1381_ = v___x_1394_;
goto v___jp_1377_;
}
}
v___jp_1395_:
{
uint8_t v___x_1398_; 
v___x_1398_ = lean_is_scalar(v_b_1357_);
if (v___x_1398_ == 0)
{
size_t v___x_1399_; size_t v___x_1400_; size_t v___x_1401_; size_t v___x_1402_; uint8_t v___x_1403_; 
v___x_1399_ = lean_sarray_size(v_b_1357_);
v___x_1400_ = ((size_t)7ULL);
v___x_1401_ = lean_usize_land(v___x_1399_, v___x_1400_);
v___x_1402_ = ((size_t)1ULL);
v___x_1403_ = lean_usize_dec_eq(v___x_1401_, v___x_1402_);
v___y_1378_ = v_mag_1397_;
v___y_1379_ = v_isNeg_1396_;
v_isNeg_1380_ = v___x_1403_;
v_mag_1381_ = v_b_1357_;
goto v___jp_1377_;
}
else
{
size_t v___x_1404_; uint32_t v_v_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; uint8_t v___x_1408_; 
v___x_1404_ = lean_unbox(v_b_1357_);
lean_dec(v_b_1357_);
v_v_1405_ = lean_usize_to_uint32(v___x_1404_);
v___x_1406_ = l_System_Platform_numBits;
v___x_1407_ = lean_unsigned_to_nat(64u);
v___x_1408_ = lean_nat_dec_eq(v___x_1406_, v___x_1407_);
if (v___x_1408_ == 0)
{
uint32_t v___x_1409_; uint32_t v___x_1410_; uint32_t v___x_1411_; uint8_t v___x_1412_; 
v___x_1409_ = 1073741824;
v___x_1410_ = lean_uint32_land(v_v_1405_, v___x_1409_);
v___x_1411_ = 0;
v___x_1412_ = lean_uint32_dec_eq(v___x_1410_, v___x_1411_);
if (v___x_1412_ == 0)
{
uint32_t v___x_1413_; uint32_t v___x_1414_; 
v___x_1413_ = 2147483648;
v___x_1414_ = lean_uint32_lor(v_v_1405_, v___x_1413_);
v___y_1383_ = v_mag_1397_;
v___y_1384_ = v___x_1398_;
v___y_1385_ = v_isNeg_1396_;
v___y_1386_ = v___x_1414_;
goto v___jp_1382_;
}
else
{
v___y_1383_ = v_mag_1397_;
v___y_1384_ = v___x_1398_;
v___y_1385_ = v_isNeg_1396_;
v___y_1386_ = v_v_1405_;
goto v___jp_1382_;
}
}
else
{
v___y_1383_ = v_mag_1397_;
v___y_1384_ = v___x_1398_;
v___y_1385_ = v_isNeg_1396_;
v___y_1386_ = v_v_1405_;
goto v___jp_1382_;
}
}
}
v___jp_1416_:
{
uint64_t v___x_1418_; lean_object* v___x_1419_; uint64_t v___x_1420_; uint8_t v___x_1421_; 
v___x_1418_ = lean_int32_to_int64(v___y_1417_);
v___x_1419_ = lean_unsigned_to_nat(0u);
v___x_1420_ = lean_int64_of_nat(v___x_1419_);
v___x_1421_ = lean_int64_dec_lt(v___x_1418_, v___x_1420_);
if (v___x_1421_ == 0)
{
lean_object* v___x_1422_; 
v___x_1422_ = l_Nat_Big_ofUInt64(v___x_1418_);
v_isNeg_1396_ = v___x_1421_;
v_mag_1397_ = v___x_1422_;
goto v___jp_1395_;
}
else
{
uint64_t v___x_1423_; uint64_t v___x_1424_; lean_object* v___x_1425_; 
v___x_1423_ = 0ULL;
v___x_1424_ = lean_uint64_sub(v___x_1423_, v___x_1418_);
v___x_1425_ = l_Nat_Big_ofUInt64(v___x_1424_);
v_isNeg_1396_ = v___x_1415_;
v_mag_1397_ = v___x_1425_;
goto v___jp_1395_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_div_exact(lean_object* v_a_1442_, lean_object* v_b_1443_){
_start:
{
lean_object* v___x_1444_; 
v___x_1444_ = lean_bignum_int_big_div(v_a_1442_, v_b_1443_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_mod(lean_object* v_a_1445_, lean_object* v_b_1446_){
_start:
{
uint8_t v___y_1448_; lean_object* v___y_1449_; lean_object* v_mag_1450_; uint8_t v___y_1455_; lean_object* v___y_1456_; uint32_t v___y_1457_; uint8_t v_isNeg_1467_; lean_object* v_mag_1468_; uint8_t v___x_1481_; uint32_t v___y_1483_; 
v___x_1481_ = lean_is_scalar(v_a_1445_);
if (v___x_1481_ == 0)
{
size_t v___x_1492_; size_t v___x_1493_; size_t v___x_1494_; size_t v___x_1495_; uint8_t v___x_1496_; 
v___x_1492_ = lean_sarray_size(v_a_1445_);
v___x_1493_ = ((size_t)7ULL);
v___x_1494_ = lean_usize_land(v___x_1492_, v___x_1493_);
v___x_1495_ = ((size_t)1ULL);
v___x_1496_ = lean_usize_dec_eq(v___x_1494_, v___x_1495_);
v_isNeg_1467_ = v___x_1496_;
v_mag_1468_ = v_a_1445_;
goto v___jp_1466_;
}
else
{
size_t v___x_1497_; uint32_t v_v_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; uint8_t v___x_1501_; 
v___x_1497_ = lean_unbox(v_a_1445_);
lean_dec(v_a_1445_);
v_v_1498_ = lean_usize_to_uint32(v___x_1497_);
v___x_1499_ = l_System_Platform_numBits;
v___x_1500_ = lean_unsigned_to_nat(64u);
v___x_1501_ = lean_nat_dec_eq(v___x_1499_, v___x_1500_);
if (v___x_1501_ == 0)
{
uint32_t v___x_1502_; uint32_t v___x_1503_; uint32_t v___x_1504_; uint8_t v___x_1505_; 
v___x_1502_ = 1073741824;
v___x_1503_ = lean_uint32_land(v_v_1498_, v___x_1502_);
v___x_1504_ = 0;
v___x_1505_ = lean_uint32_dec_eq(v___x_1503_, v___x_1504_);
if (v___x_1505_ == 0)
{
uint32_t v___x_1506_; uint32_t v___x_1507_; 
v___x_1506_ = 2147483648;
v___x_1507_ = lean_uint32_lor(v_v_1498_, v___x_1506_);
v___y_1483_ = v___x_1507_;
goto v___jp_1482_;
}
else
{
v___y_1483_ = v_v_1498_;
goto v___jp_1482_;
}
}
else
{
v___y_1483_ = v_v_1498_;
goto v___jp_1482_;
}
}
v___jp_1447_:
{
lean_object* v___x_1451_; lean_object* v_snd_1452_; lean_object* v___x_1453_; 
v___x_1451_ = l_Nat_Big_divMod(v___y_1449_, v_mag_1450_);
v_snd_1452_ = lean_ctor_get(v___x_1451_, 1);
lean_inc(v_snd_1452_);
lean_dec_ref(v___x_1451_);
v___x_1453_ = l_Nat_Big_Runtime_ofIntMag(v___y_1448_, v_snd_1452_);
return v___x_1453_;
}
v___jp_1454_:
{
uint64_t v___x_1458_; lean_object* v___x_1459_; uint64_t v___x_1460_; uint8_t v___x_1461_; 
v___x_1458_ = lean_int32_to_int64(v___y_1457_);
v___x_1459_ = lean_unsigned_to_nat(0u);
v___x_1460_ = lean_int64_of_nat(v___x_1459_);
v___x_1461_ = lean_int64_dec_lt(v___x_1458_, v___x_1460_);
if (v___x_1461_ == 0)
{
lean_object* v___x_1462_; 
v___x_1462_ = l_Nat_Big_ofUInt64(v___x_1458_);
v___y_1448_ = v___y_1455_;
v___y_1449_ = v___y_1456_;
v_mag_1450_ = v___x_1462_;
goto v___jp_1447_;
}
else
{
uint64_t v___x_1463_; uint64_t v___x_1464_; lean_object* v___x_1465_; 
v___x_1463_ = 0ULL;
v___x_1464_ = lean_uint64_sub(v___x_1463_, v___x_1458_);
v___x_1465_ = l_Nat_Big_ofUInt64(v___x_1464_);
v___y_1448_ = v___y_1455_;
v___y_1449_ = v___y_1456_;
v_mag_1450_ = v___x_1465_;
goto v___jp_1447_;
}
}
v___jp_1466_:
{
uint8_t v___x_1469_; 
v___x_1469_ = lean_is_scalar(v_b_1446_);
if (v___x_1469_ == 0)
{
v___y_1448_ = v_isNeg_1467_;
v___y_1449_ = v_mag_1468_;
v_mag_1450_ = v_b_1446_;
goto v___jp_1447_;
}
else
{
size_t v___x_1470_; uint32_t v_v_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; uint8_t v___x_1474_; 
v___x_1470_ = lean_unbox(v_b_1446_);
lean_dec(v_b_1446_);
v_v_1471_ = lean_usize_to_uint32(v___x_1470_);
v___x_1472_ = l_System_Platform_numBits;
v___x_1473_ = lean_unsigned_to_nat(64u);
v___x_1474_ = lean_nat_dec_eq(v___x_1472_, v___x_1473_);
if (v___x_1474_ == 0)
{
uint32_t v___x_1475_; uint32_t v___x_1476_; uint32_t v___x_1477_; uint8_t v___x_1478_; 
v___x_1475_ = 1073741824;
v___x_1476_ = lean_uint32_land(v_v_1471_, v___x_1475_);
v___x_1477_ = 0;
v___x_1478_ = lean_uint32_dec_eq(v___x_1476_, v___x_1477_);
if (v___x_1478_ == 0)
{
uint32_t v___x_1479_; uint32_t v___x_1480_; 
v___x_1479_ = 2147483648;
v___x_1480_ = lean_uint32_lor(v_v_1471_, v___x_1479_);
v___y_1455_ = v_isNeg_1467_;
v___y_1456_ = v_mag_1468_;
v___y_1457_ = v___x_1480_;
goto v___jp_1454_;
}
else
{
v___y_1455_ = v_isNeg_1467_;
v___y_1456_ = v_mag_1468_;
v___y_1457_ = v_v_1471_;
goto v___jp_1454_;
}
}
else
{
v___y_1455_ = v_isNeg_1467_;
v___y_1456_ = v_mag_1468_;
v___y_1457_ = v_v_1471_;
goto v___jp_1454_;
}
}
}
v___jp_1482_:
{
uint64_t v___x_1484_; lean_object* v___x_1485_; uint64_t v___x_1486_; uint8_t v___x_1487_; 
v___x_1484_ = lean_int32_to_int64(v___y_1483_);
v___x_1485_ = lean_unsigned_to_nat(0u);
v___x_1486_ = lean_int64_of_nat(v___x_1485_);
v___x_1487_ = lean_int64_dec_lt(v___x_1484_, v___x_1486_);
if (v___x_1487_ == 0)
{
lean_object* v___x_1488_; 
v___x_1488_ = l_Nat_Big_ofUInt64(v___x_1484_);
v_isNeg_1467_ = v___x_1487_;
v_mag_1468_ = v___x_1488_;
goto v___jp_1466_;
}
else
{
uint64_t v___x_1489_; uint64_t v___x_1490_; lean_object* v___x_1491_; 
v___x_1489_ = 0ULL;
v___x_1490_ = lean_uint64_sub(v___x_1489_, v___x_1484_);
v___x_1491_ = l_Nat_Big_ofUInt64(v___x_1490_);
v_isNeg_1467_ = v___x_1481_;
v_mag_1468_ = v___x_1491_;
goto v___jp_1466_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_ediv(lean_object* v_a_1508_, lean_object* v_b_1509_){
_start:
{
lean_object* v_fst_1511_; uint8_t v___y_1512_; lean_object* v___y_1518_; uint8_t v___y_1519_; lean_object* v___y_1523_; lean_object* v___y_1526_; uint8_t v___y_1527_; uint8_t v___y_1528_; uint8_t v___y_1529_; lean_object* v___y_1531_; uint8_t v___y_1532_; uint8_t v_isNeg_1533_; lean_object* v_mag_1534_; lean_object* v___y_1548_; uint8_t v___y_1549_; uint8_t v___y_1550_; uint32_t v___y_1551_; uint8_t v_isNeg_1561_; lean_object* v_mag_1562_; uint8_t v___x_1580_; uint32_t v___y_1582_; 
v___x_1580_ = lean_is_scalar(v_a_1508_);
if (v___x_1580_ == 0)
{
size_t v___x_1591_; size_t v___x_1592_; size_t v___x_1593_; size_t v___x_1594_; uint8_t v___x_1595_; 
v___x_1591_ = lean_sarray_size(v_a_1508_);
v___x_1592_ = ((size_t)7ULL);
v___x_1593_ = lean_usize_land(v___x_1591_, v___x_1592_);
v___x_1594_ = ((size_t)1ULL);
v___x_1595_ = lean_usize_dec_eq(v___x_1593_, v___x_1594_);
v_isNeg_1561_ = v___x_1595_;
v_mag_1562_ = v_a_1508_;
goto v___jp_1560_;
}
else
{
size_t v___x_1596_; uint32_t v_v_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; uint8_t v___x_1600_; 
v___x_1596_ = lean_unbox(v_a_1508_);
lean_dec(v_a_1508_);
v_v_1597_ = lean_usize_to_uint32(v___x_1596_);
v___x_1598_ = l_System_Platform_numBits;
v___x_1599_ = lean_unsigned_to_nat(64u);
v___x_1600_ = lean_nat_dec_eq(v___x_1598_, v___x_1599_);
if (v___x_1600_ == 0)
{
uint32_t v___x_1601_; uint32_t v___x_1602_; uint32_t v___x_1603_; uint8_t v___x_1604_; 
v___x_1601_ = 1073741824;
v___x_1602_ = lean_uint32_land(v_v_1597_, v___x_1601_);
v___x_1603_ = 0;
v___x_1604_ = lean_uint32_dec_eq(v___x_1602_, v___x_1603_);
if (v___x_1604_ == 0)
{
uint32_t v___x_1605_; uint32_t v___x_1606_; 
v___x_1605_ = 2147483648;
v___x_1606_ = lean_uint32_lor(v_v_1597_, v___x_1605_);
v___y_1582_ = v___x_1606_;
goto v___jp_1581_;
}
else
{
v___y_1582_ = v_v_1597_;
goto v___jp_1581_;
}
}
else
{
v___y_1582_ = v_v_1597_;
goto v___jp_1581_;
}
}
v___jp_1510_:
{
uint64_t v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1513_ = 1ULL;
v___x_1514_ = l_Nat_Big_ofUInt64(v___x_1513_);
v___x_1515_ = l_Nat_Big_add(v_fst_1511_, v___x_1514_);
lean_dec_ref(v___x_1514_);
lean_dec(v_fst_1511_);
v___x_1516_ = l_Nat_Big_Runtime_ofIntMag(v___y_1512_, v___x_1515_);
return v___x_1516_;
}
v___jp_1517_:
{
lean_object* v_fst_1520_; lean_object* v___x_1521_; 
v_fst_1520_ = lean_ctor_get(v___y_1518_, 0);
lean_inc(v_fst_1520_);
lean_dec_ref(v___y_1518_);
v___x_1521_ = l_Nat_Big_Runtime_ofIntMag(v___y_1519_, v_fst_1520_);
return v___x_1521_;
}
v___jp_1522_:
{
uint8_t v___x_1524_; 
v___x_1524_ = 1;
v___y_1518_ = v___y_1523_;
v___y_1519_ = v___x_1524_;
goto v___jp_1517_;
}
v___jp_1525_:
{
if (v___y_1527_ == 0)
{
if (v___y_1528_ == 0)
{
v___y_1518_ = v___y_1526_;
v___y_1519_ = v___y_1529_;
goto v___jp_1517_;
}
else
{
v___y_1523_ = v___y_1526_;
goto v___jp_1522_;
}
}
else
{
if (v___y_1528_ == 0)
{
v___y_1523_ = v___y_1526_;
goto v___jp_1522_;
}
else
{
v___y_1518_ = v___y_1526_;
v___y_1519_ = v___y_1529_;
goto v___jp_1517_;
}
}
}
v___jp_1530_:
{
size_t v___x_1535_; size_t v___x_1536_; size_t v___x_1537_; size_t v___x_1538_; uint8_t v___x_1539_; 
v___x_1535_ = lean_sarray_size(v_mag_1534_);
v___x_1536_ = ((size_t)3ULL);
v___x_1537_ = lean_usize_shift_right(v___x_1535_, v___x_1536_);
v___x_1538_ = ((size_t)0ULL);
v___x_1539_ = lean_usize_dec_eq(v___x_1537_, v___x_1538_);
if (v___x_1539_ == 0)
{
lean_object* v_p_1540_; 
v_p_1540_ = l_Nat_Big_divMod(v___y_1531_, v_mag_1534_);
if (v___y_1532_ == 0)
{
v___y_1526_ = v_p_1540_;
v___y_1527_ = v_isNeg_1533_;
v___y_1528_ = v___y_1532_;
v___y_1529_ = v___x_1539_;
goto v___jp_1525_;
}
else
{
lean_object* v_fst_1541_; lean_object* v_snd_1542_; size_t v___x_1543_; size_t v___x_1544_; uint8_t v___x_1545_; 
v_fst_1541_ = lean_ctor_get(v_p_1540_, 0);
v_snd_1542_ = lean_ctor_get(v_p_1540_, 1);
v___x_1543_ = lean_sarray_size(v_snd_1542_);
v___x_1544_ = lean_usize_shift_right(v___x_1543_, v___x_1536_);
v___x_1545_ = lean_usize_dec_eq(v___x_1544_, v___x_1538_);
if (v___x_1545_ == 0)
{
lean_inc(v_fst_1541_);
lean_dec_ref(v_p_1540_);
if (v_isNeg_1533_ == 0)
{
v_fst_1511_ = v_fst_1541_;
v___y_1512_ = v___y_1532_;
goto v___jp_1510_;
}
else
{
v_fst_1511_ = v_fst_1541_;
v___y_1512_ = v___x_1539_;
goto v___jp_1510_;
}
}
else
{
v___y_1526_ = v_p_1540_;
v___y_1527_ = v_isNeg_1533_;
v___y_1528_ = v___y_1532_;
v___y_1529_ = v___x_1539_;
goto v___jp_1525_;
}
}
}
else
{
lean_object* v___x_1546_; 
lean_dec_ref(v___y_1531_);
v___x_1546_ = l_Nat_Big_Runtime_ofIntMag(v_isNeg_1533_, v_mag_1534_);
return v___x_1546_;
}
}
v___jp_1547_:
{
uint64_t v___x_1552_; lean_object* v___x_1553_; uint64_t v___x_1554_; uint8_t v___x_1555_; 
v___x_1552_ = lean_int32_to_int64(v___y_1551_);
v___x_1553_ = lean_unsigned_to_nat(0u);
v___x_1554_ = lean_int64_of_nat(v___x_1553_);
v___x_1555_ = lean_int64_dec_lt(v___x_1552_, v___x_1554_);
if (v___x_1555_ == 0)
{
lean_object* v___x_1556_; 
v___x_1556_ = l_Nat_Big_ofUInt64(v___x_1552_);
v___y_1531_ = v___y_1548_;
v___y_1532_ = v___y_1550_;
v_isNeg_1533_ = v___x_1555_;
v_mag_1534_ = v___x_1556_;
goto v___jp_1530_;
}
else
{
uint64_t v___x_1557_; uint64_t v___x_1558_; lean_object* v___x_1559_; 
v___x_1557_ = 0ULL;
v___x_1558_ = lean_uint64_sub(v___x_1557_, v___x_1552_);
v___x_1559_ = l_Nat_Big_ofUInt64(v___x_1558_);
v___y_1531_ = v___y_1548_;
v___y_1532_ = v___y_1550_;
v_isNeg_1533_ = v___y_1549_;
v_mag_1534_ = v___x_1559_;
goto v___jp_1530_;
}
}
v___jp_1560_:
{
uint8_t v___x_1563_; 
v___x_1563_ = lean_is_scalar(v_b_1509_);
if (v___x_1563_ == 0)
{
size_t v___x_1564_; size_t v___x_1565_; size_t v___x_1566_; size_t v___x_1567_; uint8_t v___x_1568_; 
v___x_1564_ = lean_sarray_size(v_b_1509_);
v___x_1565_ = ((size_t)7ULL);
v___x_1566_ = lean_usize_land(v___x_1564_, v___x_1565_);
v___x_1567_ = ((size_t)1ULL);
v___x_1568_ = lean_usize_dec_eq(v___x_1566_, v___x_1567_);
v___y_1531_ = v_mag_1562_;
v___y_1532_ = v_isNeg_1561_;
v_isNeg_1533_ = v___x_1568_;
v_mag_1534_ = v_b_1509_;
goto v___jp_1530_;
}
else
{
size_t v___x_1569_; uint32_t v_v_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; uint8_t v___x_1573_; 
v___x_1569_ = lean_unbox(v_b_1509_);
lean_dec(v_b_1509_);
v_v_1570_ = lean_usize_to_uint32(v___x_1569_);
v___x_1571_ = l_System_Platform_numBits;
v___x_1572_ = lean_unsigned_to_nat(64u);
v___x_1573_ = lean_nat_dec_eq(v___x_1571_, v___x_1572_);
if (v___x_1573_ == 0)
{
uint32_t v___x_1574_; uint32_t v___x_1575_; uint32_t v___x_1576_; uint8_t v___x_1577_; 
v___x_1574_ = 1073741824;
v___x_1575_ = lean_uint32_land(v_v_1570_, v___x_1574_);
v___x_1576_ = 0;
v___x_1577_ = lean_uint32_dec_eq(v___x_1575_, v___x_1576_);
if (v___x_1577_ == 0)
{
uint32_t v___x_1578_; uint32_t v___x_1579_; 
v___x_1578_ = 2147483648;
v___x_1579_ = lean_uint32_lor(v_v_1570_, v___x_1578_);
v___y_1548_ = v_mag_1562_;
v___y_1549_ = v___x_1563_;
v___y_1550_ = v_isNeg_1561_;
v___y_1551_ = v___x_1579_;
goto v___jp_1547_;
}
else
{
v___y_1548_ = v_mag_1562_;
v___y_1549_ = v___x_1563_;
v___y_1550_ = v_isNeg_1561_;
v___y_1551_ = v_v_1570_;
goto v___jp_1547_;
}
}
else
{
v___y_1548_ = v_mag_1562_;
v___y_1549_ = v___x_1563_;
v___y_1550_ = v_isNeg_1561_;
v___y_1551_ = v_v_1570_;
goto v___jp_1547_;
}
}
}
v___jp_1581_:
{
uint64_t v___x_1583_; lean_object* v___x_1584_; uint64_t v___x_1585_; uint8_t v___x_1586_; 
v___x_1583_ = lean_int32_to_int64(v___y_1582_);
v___x_1584_ = lean_unsigned_to_nat(0u);
v___x_1585_ = lean_int64_of_nat(v___x_1584_);
v___x_1586_ = lean_int64_dec_lt(v___x_1583_, v___x_1585_);
if (v___x_1586_ == 0)
{
lean_object* v___x_1587_; 
v___x_1587_ = l_Nat_Big_ofUInt64(v___x_1583_);
v_isNeg_1561_ = v___x_1586_;
v_mag_1562_ = v___x_1587_;
goto v___jp_1560_;
}
else
{
uint64_t v___x_1588_; uint64_t v___x_1589_; lean_object* v___x_1590_; 
v___x_1588_ = 0ULL;
v___x_1589_ = lean_uint64_sub(v___x_1588_, v___x_1583_);
v___x_1590_ = l_Nat_Big_ofUInt64(v___x_1589_);
v_isNeg_1561_ = v___x_1580_;
v_mag_1562_ = v___x_1590_;
goto v___jp_1560_;
}
}
}
}
LEAN_EXPORT lean_object* lean_bignum_int_big_emod(lean_object* v_a_1607_, lean_object* v_b_1608_){
_start:
{
lean_object* v___y_1610_; uint8_t v___y_1611_; lean_object* v_mag_1612_; lean_object* v___y_1630_; uint8_t v___y_1631_; uint32_t v___y_1632_; uint8_t v_isNeg_1642_; lean_object* v_mag_1643_; uint8_t v___x_1656_; uint32_t v___y_1658_; 
v___x_1656_ = lean_is_scalar(v_a_1607_);
if (v___x_1656_ == 0)
{
size_t v___x_1667_; size_t v___x_1668_; size_t v___x_1669_; size_t v___x_1670_; uint8_t v___x_1671_; 
v___x_1667_ = lean_sarray_size(v_a_1607_);
v___x_1668_ = ((size_t)7ULL);
v___x_1669_ = lean_usize_land(v___x_1667_, v___x_1668_);
v___x_1670_ = ((size_t)1ULL);
v___x_1671_ = lean_usize_dec_eq(v___x_1669_, v___x_1670_);
v_isNeg_1642_ = v___x_1671_;
v_mag_1643_ = v_a_1607_;
goto v___jp_1641_;
}
else
{
size_t v___x_1672_; uint32_t v_v_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; uint8_t v___x_1676_; 
v___x_1672_ = lean_unbox(v_a_1607_);
lean_dec(v_a_1607_);
v_v_1673_ = lean_usize_to_uint32(v___x_1672_);
v___x_1674_ = l_System_Platform_numBits;
v___x_1675_ = lean_unsigned_to_nat(64u);
v___x_1676_ = lean_nat_dec_eq(v___x_1674_, v___x_1675_);
if (v___x_1676_ == 0)
{
uint32_t v___x_1677_; uint32_t v___x_1678_; uint32_t v___x_1679_; uint8_t v___x_1680_; 
v___x_1677_ = 1073741824;
v___x_1678_ = lean_uint32_land(v_v_1673_, v___x_1677_);
v___x_1679_ = 0;
v___x_1680_ = lean_uint32_dec_eq(v___x_1678_, v___x_1679_);
if (v___x_1680_ == 0)
{
uint32_t v___x_1681_; uint32_t v___x_1682_; 
v___x_1681_ = 2147483648;
v___x_1682_ = lean_uint32_lor(v_v_1673_, v___x_1681_);
v___y_1658_ = v___x_1682_;
goto v___jp_1657_;
}
else
{
v___y_1658_ = v_v_1673_;
goto v___jp_1657_;
}
}
else
{
v___y_1658_ = v_v_1673_;
goto v___jp_1657_;
}
}
v___jp_1609_:
{
size_t v___x_1613_; size_t v___x_1614_; size_t v___x_1615_; size_t v___x_1616_; uint8_t v___x_1617_; 
v___x_1613_ = lean_sarray_size(v_mag_1612_);
v___x_1614_ = ((size_t)3ULL);
v___x_1615_ = lean_usize_shift_right(v___x_1613_, v___x_1614_);
v___x_1616_ = ((size_t)0ULL);
v___x_1617_ = lean_usize_dec_eq(v___x_1615_, v___x_1616_);
if (v___x_1617_ == 0)
{
lean_object* v___x_1618_; 
lean_inc_ref(v_mag_1612_);
v___x_1618_ = l_Nat_Big_divMod(v___y_1610_, v_mag_1612_);
if (v___y_1611_ == 0)
{
lean_object* v_snd_1619_; lean_object* v___x_1620_; 
lean_dec_ref(v_mag_1612_);
v_snd_1619_ = lean_ctor_get(v___x_1618_, 1);
lean_inc(v_snd_1619_);
lean_dec_ref(v___x_1618_);
v___x_1620_ = l_Nat_Big_Runtime_ofIntMag(v___x_1617_, v_snd_1619_);
return v___x_1620_;
}
else
{
lean_object* v_snd_1621_; size_t v___x_1622_; size_t v___x_1623_; uint8_t v___x_1624_; 
v_snd_1621_ = lean_ctor_get(v___x_1618_, 1);
lean_inc(v_snd_1621_);
lean_dec_ref(v___x_1618_);
v___x_1622_ = lean_sarray_size(v_snd_1621_);
v___x_1623_ = lean_usize_shift_right(v___x_1622_, v___x_1614_);
v___x_1624_ = lean_usize_dec_eq(v___x_1623_, v___x_1616_);
if (v___x_1624_ == 0)
{
lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1625_ = l_Nat_Big_sub(v_mag_1612_, v_snd_1621_);
lean_dec(v_snd_1621_);
lean_dec_ref(v_mag_1612_);
v___x_1626_ = l_Nat_Big_Runtime_ofIntMag(v___x_1617_, v___x_1625_);
return v___x_1626_;
}
else
{
lean_object* v___x_1627_; 
lean_dec_ref(v_mag_1612_);
v___x_1627_ = l_Nat_Big_Runtime_ofIntMag(v___x_1617_, v_snd_1621_);
return v___x_1627_;
}
}
}
else
{
lean_object* v___x_1628_; 
lean_dec_ref(v_mag_1612_);
v___x_1628_ = l_Nat_Big_Runtime_ofIntMag(v___y_1611_, v___y_1610_);
return v___x_1628_;
}
}
v___jp_1629_:
{
uint64_t v___x_1633_; lean_object* v___x_1634_; uint64_t v___x_1635_; uint8_t v___x_1636_; 
v___x_1633_ = lean_int32_to_int64(v___y_1632_);
v___x_1634_ = lean_unsigned_to_nat(0u);
v___x_1635_ = lean_int64_of_nat(v___x_1634_);
v___x_1636_ = lean_int64_dec_lt(v___x_1633_, v___x_1635_);
if (v___x_1636_ == 0)
{
lean_object* v___x_1637_; 
v___x_1637_ = l_Nat_Big_ofUInt64(v___x_1633_);
v___y_1610_ = v___y_1630_;
v___y_1611_ = v___y_1631_;
v_mag_1612_ = v___x_1637_;
goto v___jp_1609_;
}
else
{
uint64_t v___x_1638_; uint64_t v___x_1639_; lean_object* v___x_1640_; 
v___x_1638_ = 0ULL;
v___x_1639_ = lean_uint64_sub(v___x_1638_, v___x_1633_);
v___x_1640_ = l_Nat_Big_ofUInt64(v___x_1639_);
v___y_1610_ = v___y_1630_;
v___y_1611_ = v___y_1631_;
v_mag_1612_ = v___x_1640_;
goto v___jp_1609_;
}
}
v___jp_1641_:
{
uint8_t v___x_1644_; 
v___x_1644_ = lean_is_scalar(v_b_1608_);
if (v___x_1644_ == 0)
{
v___y_1610_ = v_mag_1643_;
v___y_1611_ = v_isNeg_1642_;
v_mag_1612_ = v_b_1608_;
goto v___jp_1609_;
}
else
{
size_t v___x_1645_; uint32_t v_v_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; uint8_t v___x_1649_; 
v___x_1645_ = lean_unbox(v_b_1608_);
lean_dec(v_b_1608_);
v_v_1646_ = lean_usize_to_uint32(v___x_1645_);
v___x_1647_ = l_System_Platform_numBits;
v___x_1648_ = lean_unsigned_to_nat(64u);
v___x_1649_ = lean_nat_dec_eq(v___x_1647_, v___x_1648_);
if (v___x_1649_ == 0)
{
uint32_t v___x_1650_; uint32_t v___x_1651_; uint32_t v___x_1652_; uint8_t v___x_1653_; 
v___x_1650_ = 1073741824;
v___x_1651_ = lean_uint32_land(v_v_1646_, v___x_1650_);
v___x_1652_ = 0;
v___x_1653_ = lean_uint32_dec_eq(v___x_1651_, v___x_1652_);
if (v___x_1653_ == 0)
{
uint32_t v___x_1654_; uint32_t v___x_1655_; 
v___x_1654_ = 2147483648;
v___x_1655_ = lean_uint32_lor(v_v_1646_, v___x_1654_);
v___y_1630_ = v_mag_1643_;
v___y_1631_ = v_isNeg_1642_;
v___y_1632_ = v___x_1655_;
goto v___jp_1629_;
}
else
{
v___y_1630_ = v_mag_1643_;
v___y_1631_ = v_isNeg_1642_;
v___y_1632_ = v_v_1646_;
goto v___jp_1629_;
}
}
else
{
v___y_1630_ = v_mag_1643_;
v___y_1631_ = v_isNeg_1642_;
v___y_1632_ = v_v_1646_;
goto v___jp_1629_;
}
}
}
v___jp_1657_:
{
uint64_t v___x_1659_; lean_object* v___x_1660_; uint64_t v___x_1661_; uint8_t v___x_1662_; 
v___x_1659_ = lean_int32_to_int64(v___y_1658_);
v___x_1660_ = lean_unsigned_to_nat(0u);
v___x_1661_ = lean_int64_of_nat(v___x_1660_);
v___x_1662_ = lean_int64_dec_lt(v___x_1659_, v___x_1661_);
if (v___x_1662_ == 0)
{
lean_object* v___x_1663_; 
v___x_1663_ = l_Nat_Big_ofUInt64(v___x_1659_);
v_isNeg_1642_ = v___x_1662_;
v_mag_1643_ = v___x_1663_;
goto v___jp_1641_;
}
else
{
uint64_t v___x_1664_; uint64_t v___x_1665_; lean_object* v___x_1666_; 
v___x_1664_ = 0ULL;
v___x_1665_ = lean_uint64_sub(v___x_1664_, v___x_1659_);
v___x_1666_ = l_Nat_Big_ofUInt64(v___x_1665_);
v_isNeg_1642_ = v___x_1656_;
v_mag_1643_ = v___x_1666_;
goto v___jp_1641_;
}
}
}
}
LEAN_EXPORT uint8_t l_Nat_Big_Runtime_intCmp(lean_object* v_a_1683_, lean_object* v_b_1684_){
_start:
{
uint8_t v___y_1686_; uint8_t v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v___y_1703_; uint8_t v___y_1704_; lean_object* v_mag_1705_; lean_object* v___y_1708_; uint8_t v___y_1709_; uint8_t v_isNeg_1710_; lean_object* v_mag_1711_; uint8_t v___y_1714_; lean_object* v___y_1715_; uint8_t v___y_1716_; uint32_t v___y_1717_; uint8_t v_isNeg_1727_; lean_object* v_mag_1728_; uint8_t v___x_1746_; uint32_t v___y_1748_; 
v___x_1746_ = lean_is_scalar(v_a_1683_);
if (v___x_1746_ == 0)
{
size_t v___x_1757_; size_t v___x_1758_; size_t v___x_1759_; size_t v___x_1760_; uint8_t v___x_1761_; 
v___x_1757_ = lean_sarray_size(v_a_1683_);
v___x_1758_ = ((size_t)7ULL);
v___x_1759_ = lean_usize_land(v___x_1757_, v___x_1758_);
v___x_1760_ = ((size_t)1ULL);
v___x_1761_ = lean_usize_dec_eq(v___x_1759_, v___x_1760_);
lean_inc(v_a_1683_);
v_isNeg_1727_ = v___x_1761_;
v_mag_1728_ = v_a_1683_;
goto v___jp_1726_;
}
else
{
size_t v___x_1762_; uint32_t v_v_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; uint8_t v___x_1766_; 
v___x_1762_ = lean_unbox(v_a_1683_);
v_v_1763_ = lean_usize_to_uint32(v___x_1762_);
v___x_1764_ = l_System_Platform_numBits;
v___x_1765_ = lean_unsigned_to_nat(64u);
v___x_1766_ = lean_nat_dec_eq(v___x_1764_, v___x_1765_);
if (v___x_1766_ == 0)
{
uint32_t v___x_1767_; uint32_t v___x_1768_; uint32_t v___x_1769_; uint8_t v___x_1770_; 
v___x_1767_ = 1073741824;
v___x_1768_ = lean_uint32_land(v_v_1763_, v___x_1767_);
v___x_1769_ = 0;
v___x_1770_ = lean_uint32_dec_eq(v___x_1768_, v___x_1769_);
if (v___x_1770_ == 0)
{
uint32_t v___x_1771_; uint32_t v___x_1772_; 
v___x_1771_ = 2147483648;
v___x_1772_ = lean_uint32_lor(v_v_1763_, v___x_1771_);
v___y_1748_ = v___x_1772_;
goto v___jp_1747_;
}
else
{
v___y_1748_ = v_v_1763_;
goto v___jp_1747_;
}
}
else
{
v___y_1748_ = v_v_1763_;
goto v___jp_1747_;
}
}
v___jp_1685_:
{
if (v___y_1686_ == 0)
{
uint8_t v___x_1687_; 
v___x_1687_ = 2;
return v___x_1687_;
}
else
{
uint8_t v___x_1688_; 
v___x_1688_ = 0;
return v___x_1688_;
}
}
v___jp_1689_:
{
size_t v___x_1693_; size_t v___x_1694_; size_t v___x_1695_; size_t v___x_1696_; uint8_t v___x_1697_; 
v___x_1693_ = lean_sarray_size(v___y_1691_);
lean_dec_ref(v___y_1691_);
v___x_1694_ = ((size_t)3ULL);
v___x_1695_ = lean_usize_shift_right(v___x_1693_, v___x_1694_);
v___x_1696_ = ((size_t)0ULL);
v___x_1697_ = lean_usize_dec_eq(v___x_1695_, v___x_1696_);
if (v___x_1697_ == 0)
{
lean_dec_ref(v___y_1692_);
v___y_1686_ = v___y_1690_;
goto v___jp_1685_;
}
else
{
size_t v___x_1698_; size_t v___x_1699_; uint8_t v___x_1700_; 
v___x_1698_ = lean_sarray_size(v___y_1692_);
lean_dec_ref(v___y_1692_);
v___x_1699_ = lean_usize_shift_right(v___x_1698_, v___x_1694_);
v___x_1700_ = lean_usize_dec_eq(v___x_1699_, v___x_1696_);
if (v___x_1700_ == 0)
{
v___y_1686_ = v___y_1690_;
goto v___jp_1685_;
}
else
{
uint8_t v___x_1701_; 
v___x_1701_ = 1;
return v___x_1701_;
}
}
}
v___jp_1702_:
{
if (v___y_1704_ == 0)
{
uint8_t v___x_1706_; 
v___x_1706_ = l_Nat_Big_cmp(v___y_1703_, v_mag_1705_);
lean_dec_ref(v_mag_1705_);
lean_dec_ref(v___y_1703_);
return v___x_1706_;
}
else
{
v___y_1690_ = v___y_1704_;
v___y_1691_ = v___y_1703_;
v___y_1692_ = v_mag_1705_;
goto v___jp_1689_;
}
}
v___jp_1707_:
{
if (v_isNeg_1710_ == 0)
{
v___y_1703_ = v___y_1708_;
v___y_1704_ = v___y_1709_;
v_mag_1705_ = v_mag_1711_;
goto v___jp_1702_;
}
else
{
if (v___y_1709_ == 0)
{
v___y_1690_ = v___y_1709_;
v___y_1691_ = v___y_1708_;
v___y_1692_ = v_mag_1711_;
goto v___jp_1689_;
}
else
{
uint8_t v___x_1712_; 
v___x_1712_ = l_Nat_Big_cmp(v_mag_1711_, v___y_1708_);
lean_dec_ref(v___y_1708_);
lean_dec_ref(v_mag_1711_);
return v___x_1712_;
}
}
}
v___jp_1713_:
{
uint64_t v___x_1718_; lean_object* v___x_1719_; uint64_t v___x_1720_; uint8_t v___x_1721_; 
v___x_1718_ = lean_int32_to_int64(v___y_1717_);
v___x_1719_ = lean_unsigned_to_nat(0u);
v___x_1720_ = lean_int64_of_nat(v___x_1719_);
v___x_1721_ = lean_int64_dec_lt(v___x_1718_, v___x_1720_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; 
v___x_1722_ = l_Nat_Big_ofUInt64(v___x_1718_);
v___y_1703_ = v___y_1715_;
v___y_1704_ = v___y_1714_;
v_mag_1705_ = v___x_1722_;
goto v___jp_1702_;
}
else
{
uint64_t v___x_1723_; uint64_t v___x_1724_; lean_object* v___x_1725_; 
v___x_1723_ = 0ULL;
v___x_1724_ = lean_uint64_sub(v___x_1723_, v___x_1718_);
v___x_1725_ = l_Nat_Big_ofUInt64(v___x_1724_);
v___y_1708_ = v___y_1715_;
v___y_1709_ = v___y_1714_;
v_isNeg_1710_ = v___y_1716_;
v_mag_1711_ = v___x_1725_;
goto v___jp_1707_;
}
}
v___jp_1726_:
{
uint8_t v___x_1729_; 
v___x_1729_ = lean_is_scalar(v_b_1684_);
if (v___x_1729_ == 0)
{
size_t v___x_1730_; size_t v___x_1731_; size_t v___x_1732_; size_t v___x_1733_; uint8_t v___x_1734_; 
v___x_1730_ = lean_sarray_size(v_b_1684_);
v___x_1731_ = ((size_t)7ULL);
v___x_1732_ = lean_usize_land(v___x_1730_, v___x_1731_);
v___x_1733_ = ((size_t)1ULL);
v___x_1734_ = lean_usize_dec_eq(v___x_1732_, v___x_1733_);
lean_inc(v_b_1684_);
v___y_1708_ = v_mag_1728_;
v___y_1709_ = v_isNeg_1727_;
v_isNeg_1710_ = v___x_1734_;
v_mag_1711_ = v_b_1684_;
goto v___jp_1707_;
}
else
{
size_t v___x_1735_; uint32_t v_v_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; uint8_t v___x_1739_; 
v___x_1735_ = lean_unbox(v_b_1684_);
v_v_1736_ = lean_usize_to_uint32(v___x_1735_);
v___x_1737_ = l_System_Platform_numBits;
v___x_1738_ = lean_unsigned_to_nat(64u);
v___x_1739_ = lean_nat_dec_eq(v___x_1737_, v___x_1738_);
if (v___x_1739_ == 0)
{
uint32_t v___x_1740_; uint32_t v___x_1741_; uint32_t v___x_1742_; uint8_t v___x_1743_; 
v___x_1740_ = 1073741824;
v___x_1741_ = lean_uint32_land(v_v_1736_, v___x_1740_);
v___x_1742_ = 0;
v___x_1743_ = lean_uint32_dec_eq(v___x_1741_, v___x_1742_);
if (v___x_1743_ == 0)
{
uint32_t v___x_1744_; uint32_t v___x_1745_; 
v___x_1744_ = 2147483648;
v___x_1745_ = lean_uint32_lor(v_v_1736_, v___x_1744_);
v___y_1714_ = v_isNeg_1727_;
v___y_1715_ = v_mag_1728_;
v___y_1716_ = v___x_1729_;
v___y_1717_ = v___x_1745_;
goto v___jp_1713_;
}
else
{
v___y_1714_ = v_isNeg_1727_;
v___y_1715_ = v_mag_1728_;
v___y_1716_ = v___x_1729_;
v___y_1717_ = v_v_1736_;
goto v___jp_1713_;
}
}
else
{
v___y_1714_ = v_isNeg_1727_;
v___y_1715_ = v_mag_1728_;
v___y_1716_ = v___x_1729_;
v___y_1717_ = v_v_1736_;
goto v___jp_1713_;
}
}
}
v___jp_1747_:
{
uint64_t v___x_1749_; lean_object* v___x_1750_; uint64_t v___x_1751_; uint8_t v___x_1752_; 
v___x_1749_ = lean_int32_to_int64(v___y_1748_);
v___x_1750_ = lean_unsigned_to_nat(0u);
v___x_1751_ = lean_int64_of_nat(v___x_1750_);
v___x_1752_ = lean_int64_dec_lt(v___x_1749_, v___x_1751_);
if (v___x_1752_ == 0)
{
lean_object* v___x_1753_; 
v___x_1753_ = l_Nat_Big_ofUInt64(v___x_1749_);
v_isNeg_1727_ = v___x_1752_;
v_mag_1728_ = v___x_1753_;
goto v___jp_1726_;
}
else
{
uint64_t v___x_1754_; uint64_t v___x_1755_; lean_object* v___x_1756_; 
v___x_1754_ = 0ULL;
v___x_1755_ = lean_uint64_sub(v___x_1754_, v___x_1749_);
v___x_1756_ = l_Nat_Big_ofUInt64(v___x_1755_);
v_isNeg_1727_ = v___x_1746_;
v_mag_1728_ = v___x_1756_;
goto v___jp_1726_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intCmp___boxed(lean_object* v_a_1773_, lean_object* v_b_1774_){
_start:
{
uint8_t v_res_1775_; lean_object* v_r_1776_; 
v_res_1775_ = l_Nat_Big_Runtime_intCmp(v_a_1773_, v_b_1774_);
lean_dec(v_b_1774_);
lean_dec(v_a_1773_);
v_r_1776_ = lean_box(v_res_1775_);
return v_r_1776_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_eq(lean_object* v_a_1777_, lean_object* v_b_1778_){
_start:
{
uint8_t v___y_1780_; uint8_t v___y_1786_; lean_object* v___y_1790_; lean_object* v___y_1791_; uint8_t v___y_1792_; lean_object* v___y_1803_; uint8_t v___y_1804_; lean_object* v_mag_1805_; lean_object* v___y_1808_; uint8_t v___y_1809_; uint8_t v_isNeg_1810_; lean_object* v_mag_1811_; lean_object* v___y_1814_; uint8_t v___y_1815_; uint8_t v___y_1816_; uint32_t v___y_1817_; uint8_t v_isNeg_1827_; lean_object* v_mag_1828_; uint8_t v___x_1846_; uint32_t v___y_1848_; 
v___x_1846_ = lean_is_scalar(v_a_1777_);
if (v___x_1846_ == 0)
{
size_t v___x_1857_; size_t v___x_1858_; size_t v___x_1859_; size_t v___x_1860_; uint8_t v___x_1861_; 
v___x_1857_ = lean_sarray_size(v_a_1777_);
v___x_1858_ = ((size_t)7ULL);
v___x_1859_ = lean_usize_land(v___x_1857_, v___x_1858_);
v___x_1860_ = ((size_t)1ULL);
v___x_1861_ = lean_usize_dec_eq(v___x_1859_, v___x_1860_);
v_isNeg_1827_ = v___x_1861_;
v_mag_1828_ = v_a_1777_;
goto v___jp_1826_;
}
else
{
size_t v___x_1862_; uint32_t v_v_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; uint8_t v___x_1866_; 
v___x_1862_ = lean_unbox(v_a_1777_);
lean_dec(v_a_1777_);
v_v_1863_ = lean_usize_to_uint32(v___x_1862_);
v___x_1864_ = l_System_Platform_numBits;
v___x_1865_ = lean_unsigned_to_nat(64u);
v___x_1866_ = lean_nat_dec_eq(v___x_1864_, v___x_1865_);
if (v___x_1866_ == 0)
{
uint32_t v___x_1867_; uint32_t v___x_1868_; uint32_t v___x_1869_; uint8_t v___x_1870_; 
v___x_1867_ = 1073741824;
v___x_1868_ = lean_uint32_land(v_v_1863_, v___x_1867_);
v___x_1869_ = 0;
v___x_1870_ = lean_uint32_dec_eq(v___x_1868_, v___x_1869_);
if (v___x_1870_ == 0)
{
uint32_t v___x_1871_; uint32_t v___x_1872_; 
v___x_1871_ = 2147483648;
v___x_1872_ = lean_uint32_lor(v_v_1863_, v___x_1871_);
v___y_1848_ = v___x_1872_;
goto v___jp_1847_;
}
else
{
v___y_1848_ = v_v_1863_;
goto v___jp_1847_;
}
}
else
{
v___y_1848_ = v_v_1863_;
goto v___jp_1847_;
}
}
v___jp_1779_:
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; uint8_t v___x_1784_; 
v___x_1781_ = lean_box(v___y_1780_);
v___x_1782_ = lean_obj_tag_nat(v___x_1781_);
lean_dec(v___x_1781_);
v___x_1783_ = lean_unsigned_to_nat(1u);
v___x_1784_ = lean_nat_dec_eq(v___x_1782_, v___x_1783_);
return v___x_1784_;
}
v___jp_1785_:
{
if (v___y_1786_ == 0)
{
uint8_t v___x_1787_; 
v___x_1787_ = 2;
v___y_1780_ = v___x_1787_;
goto v___jp_1779_;
}
else
{
uint8_t v___x_1788_; 
v___x_1788_ = 0;
v___y_1780_ = v___x_1788_;
goto v___jp_1779_;
}
}
v___jp_1789_:
{
size_t v___x_1793_; size_t v___x_1794_; size_t v___x_1795_; size_t v___x_1796_; uint8_t v___x_1797_; 
v___x_1793_ = lean_sarray_size(v___y_1791_);
lean_dec_ref(v___y_1791_);
v___x_1794_ = ((size_t)3ULL);
v___x_1795_ = lean_usize_shift_right(v___x_1793_, v___x_1794_);
v___x_1796_ = ((size_t)0ULL);
v___x_1797_ = lean_usize_dec_eq(v___x_1795_, v___x_1796_);
if (v___x_1797_ == 0)
{
lean_dec_ref(v___y_1790_);
v___y_1786_ = v___y_1792_;
goto v___jp_1785_;
}
else
{
size_t v___x_1798_; size_t v___x_1799_; uint8_t v___x_1800_; 
v___x_1798_ = lean_sarray_size(v___y_1790_);
lean_dec_ref(v___y_1790_);
v___x_1799_ = lean_usize_shift_right(v___x_1798_, v___x_1794_);
v___x_1800_ = lean_usize_dec_eq(v___x_1799_, v___x_1796_);
if (v___x_1800_ == 0)
{
v___y_1786_ = v___y_1792_;
goto v___jp_1785_;
}
else
{
uint8_t v___x_1801_; 
v___x_1801_ = 1;
v___y_1780_ = v___x_1801_;
goto v___jp_1779_;
}
}
}
v___jp_1802_:
{
if (v___y_1804_ == 0)
{
uint8_t v___x_1806_; 
v___x_1806_ = l_Nat_Big_cmp(v___y_1803_, v_mag_1805_);
lean_dec_ref(v_mag_1805_);
lean_dec_ref(v___y_1803_);
v___y_1780_ = v___x_1806_;
goto v___jp_1779_;
}
else
{
v___y_1790_ = v_mag_1805_;
v___y_1791_ = v___y_1803_;
v___y_1792_ = v___y_1804_;
goto v___jp_1789_;
}
}
v___jp_1807_:
{
if (v_isNeg_1810_ == 0)
{
v___y_1803_ = v___y_1808_;
v___y_1804_ = v___y_1809_;
v_mag_1805_ = v_mag_1811_;
goto v___jp_1802_;
}
else
{
if (v___y_1809_ == 0)
{
v___y_1790_ = v_mag_1811_;
v___y_1791_ = v___y_1808_;
v___y_1792_ = v___y_1809_;
goto v___jp_1789_;
}
else
{
uint8_t v___x_1812_; 
v___x_1812_ = l_Nat_Big_cmp(v_mag_1811_, v___y_1808_);
lean_dec_ref(v___y_1808_);
lean_dec_ref(v_mag_1811_);
v___y_1780_ = v___x_1812_;
goto v___jp_1779_;
}
}
}
v___jp_1813_:
{
uint64_t v___x_1818_; lean_object* v___x_1819_; uint64_t v___x_1820_; uint8_t v___x_1821_; 
v___x_1818_ = lean_int32_to_int64(v___y_1817_);
v___x_1819_ = lean_unsigned_to_nat(0u);
v___x_1820_ = lean_int64_of_nat(v___x_1819_);
v___x_1821_ = lean_int64_dec_lt(v___x_1818_, v___x_1820_);
if (v___x_1821_ == 0)
{
lean_object* v___x_1822_; 
v___x_1822_ = l_Nat_Big_ofUInt64(v___x_1818_);
v___y_1803_ = v___y_1814_;
v___y_1804_ = v___y_1816_;
v_mag_1805_ = v___x_1822_;
goto v___jp_1802_;
}
else
{
uint64_t v___x_1823_; uint64_t v___x_1824_; lean_object* v___x_1825_; 
v___x_1823_ = 0ULL;
v___x_1824_ = lean_uint64_sub(v___x_1823_, v___x_1818_);
v___x_1825_ = l_Nat_Big_ofUInt64(v___x_1824_);
v___y_1808_ = v___y_1814_;
v___y_1809_ = v___y_1816_;
v_isNeg_1810_ = v___y_1815_;
v_mag_1811_ = v___x_1825_;
goto v___jp_1807_;
}
}
v___jp_1826_:
{
uint8_t v___x_1829_; 
v___x_1829_ = lean_is_scalar(v_b_1778_);
if (v___x_1829_ == 0)
{
size_t v___x_1830_; size_t v___x_1831_; size_t v___x_1832_; size_t v___x_1833_; uint8_t v___x_1834_; 
v___x_1830_ = lean_sarray_size(v_b_1778_);
v___x_1831_ = ((size_t)7ULL);
v___x_1832_ = lean_usize_land(v___x_1830_, v___x_1831_);
v___x_1833_ = ((size_t)1ULL);
v___x_1834_ = lean_usize_dec_eq(v___x_1832_, v___x_1833_);
v___y_1808_ = v_mag_1828_;
v___y_1809_ = v_isNeg_1827_;
v_isNeg_1810_ = v___x_1834_;
v_mag_1811_ = v_b_1778_;
goto v___jp_1807_;
}
else
{
size_t v___x_1835_; uint32_t v_v_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; uint8_t v___x_1839_; 
v___x_1835_ = lean_unbox(v_b_1778_);
lean_dec(v_b_1778_);
v_v_1836_ = lean_usize_to_uint32(v___x_1835_);
v___x_1837_ = l_System_Platform_numBits;
v___x_1838_ = lean_unsigned_to_nat(64u);
v___x_1839_ = lean_nat_dec_eq(v___x_1837_, v___x_1838_);
if (v___x_1839_ == 0)
{
uint32_t v___x_1840_; uint32_t v___x_1841_; uint32_t v___x_1842_; uint8_t v___x_1843_; 
v___x_1840_ = 1073741824;
v___x_1841_ = lean_uint32_land(v_v_1836_, v___x_1840_);
v___x_1842_ = 0;
v___x_1843_ = lean_uint32_dec_eq(v___x_1841_, v___x_1842_);
if (v___x_1843_ == 0)
{
uint32_t v___x_1844_; uint32_t v___x_1845_; 
v___x_1844_ = 2147483648;
v___x_1845_ = lean_uint32_lor(v_v_1836_, v___x_1844_);
v___y_1814_ = v_mag_1828_;
v___y_1815_ = v___x_1829_;
v___y_1816_ = v_isNeg_1827_;
v___y_1817_ = v___x_1845_;
goto v___jp_1813_;
}
else
{
v___y_1814_ = v_mag_1828_;
v___y_1815_ = v___x_1829_;
v___y_1816_ = v_isNeg_1827_;
v___y_1817_ = v_v_1836_;
goto v___jp_1813_;
}
}
else
{
v___y_1814_ = v_mag_1828_;
v___y_1815_ = v___x_1829_;
v___y_1816_ = v_isNeg_1827_;
v___y_1817_ = v_v_1836_;
goto v___jp_1813_;
}
}
}
v___jp_1847_:
{
uint64_t v___x_1849_; lean_object* v___x_1850_; uint64_t v___x_1851_; uint8_t v___x_1852_; 
v___x_1849_ = lean_int32_to_int64(v___y_1848_);
v___x_1850_ = lean_unsigned_to_nat(0u);
v___x_1851_ = lean_int64_of_nat(v___x_1850_);
v___x_1852_ = lean_int64_dec_lt(v___x_1849_, v___x_1851_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1853_; 
v___x_1853_ = l_Nat_Big_ofUInt64(v___x_1849_);
v_isNeg_1827_ = v___x_1852_;
v_mag_1828_ = v___x_1853_;
goto v___jp_1826_;
}
else
{
uint64_t v___x_1854_; uint64_t v___x_1855_; lean_object* v___x_1856_; 
v___x_1854_ = 0ULL;
v___x_1855_ = lean_uint64_sub(v___x_1854_, v___x_1849_);
v___x_1856_ = l_Nat_Big_ofUInt64(v___x_1855_);
v_isNeg_1827_ = v___x_1846_;
v_mag_1828_ = v___x_1856_;
goto v___jp_1826_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intEq___boxed(lean_object* v_a_1873_, lean_object* v_b_1874_){
_start:
{
uint8_t v_res_1875_; lean_object* v_r_1876_; 
v_res_1875_ = lean_bignum_int_big_eq(v_a_1873_, v_b_1874_);
v_r_1876_ = lean_box(v_res_1875_);
return v_r_1876_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_le(lean_object* v_a_1877_, lean_object* v_b_1878_){
_start:
{
uint8_t v___y_1880_; uint8_t v___y_1888_; lean_object* v___y_1892_; uint8_t v___y_1893_; lean_object* v___y_1894_; lean_object* v___y_1905_; uint8_t v___y_1906_; lean_object* v_mag_1907_; lean_object* v___y_1910_; uint8_t v___y_1911_; uint8_t v_isNeg_1912_; lean_object* v_mag_1913_; uint8_t v___y_1916_; lean_object* v___y_1917_; uint8_t v___y_1918_; uint32_t v___y_1919_; uint8_t v_isNeg_1929_; lean_object* v_mag_1930_; uint8_t v___x_1948_; uint32_t v___y_1950_; 
v___x_1948_ = lean_is_scalar(v_a_1877_);
if (v___x_1948_ == 0)
{
size_t v___x_1959_; size_t v___x_1960_; size_t v___x_1961_; size_t v___x_1962_; uint8_t v___x_1963_; 
v___x_1959_ = lean_sarray_size(v_a_1877_);
v___x_1960_ = ((size_t)7ULL);
v___x_1961_ = lean_usize_land(v___x_1959_, v___x_1960_);
v___x_1962_ = ((size_t)1ULL);
v___x_1963_ = lean_usize_dec_eq(v___x_1961_, v___x_1962_);
v_isNeg_1929_ = v___x_1963_;
v_mag_1930_ = v_a_1877_;
goto v___jp_1928_;
}
else
{
size_t v___x_1964_; uint32_t v_v_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; uint8_t v___x_1968_; 
v___x_1964_ = lean_unbox(v_a_1877_);
lean_dec(v_a_1877_);
v_v_1965_ = lean_usize_to_uint32(v___x_1964_);
v___x_1966_ = l_System_Platform_numBits;
v___x_1967_ = lean_unsigned_to_nat(64u);
v___x_1968_ = lean_nat_dec_eq(v___x_1966_, v___x_1967_);
if (v___x_1968_ == 0)
{
uint32_t v___x_1969_; uint32_t v___x_1970_; uint32_t v___x_1971_; uint8_t v___x_1972_; 
v___x_1969_ = 1073741824;
v___x_1970_ = lean_uint32_land(v_v_1965_, v___x_1969_);
v___x_1971_ = 0;
v___x_1972_ = lean_uint32_dec_eq(v___x_1970_, v___x_1971_);
if (v___x_1972_ == 0)
{
uint32_t v___x_1973_; uint32_t v___x_1974_; 
v___x_1973_ = 2147483648;
v___x_1974_ = lean_uint32_lor(v_v_1965_, v___x_1973_);
v___y_1950_ = v___x_1974_;
goto v___jp_1949_;
}
else
{
v___y_1950_ = v_v_1965_;
goto v___jp_1949_;
}
}
else
{
v___y_1950_ = v_v_1965_;
goto v___jp_1949_;
}
}
v___jp_1879_:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; uint8_t v___x_1884_; 
v___x_1881_ = lean_box(v___y_1880_);
v___x_1882_ = lean_obj_tag_nat(v___x_1881_);
lean_dec(v___x_1881_);
v___x_1883_ = lean_unsigned_to_nat(2u);
v___x_1884_ = lean_nat_dec_eq(v___x_1882_, v___x_1883_);
if (v___x_1884_ == 0)
{
uint8_t v___x_1885_; 
v___x_1885_ = 1;
return v___x_1885_;
}
else
{
uint8_t v___x_1886_; 
v___x_1886_ = 0;
return v___x_1886_;
}
}
v___jp_1887_:
{
if (v___y_1888_ == 0)
{
uint8_t v___x_1889_; 
v___x_1889_ = 2;
v___y_1880_ = v___x_1889_;
goto v___jp_1879_;
}
else
{
uint8_t v___x_1890_; 
v___x_1890_ = 0;
v___y_1880_ = v___x_1890_;
goto v___jp_1879_;
}
}
v___jp_1891_:
{
size_t v___x_1895_; size_t v___x_1896_; size_t v___x_1897_; size_t v___x_1898_; uint8_t v___x_1899_; 
v___x_1895_ = lean_sarray_size(v___y_1892_);
lean_dec_ref(v___y_1892_);
v___x_1896_ = ((size_t)3ULL);
v___x_1897_ = lean_usize_shift_right(v___x_1895_, v___x_1896_);
v___x_1898_ = ((size_t)0ULL);
v___x_1899_ = lean_usize_dec_eq(v___x_1897_, v___x_1898_);
if (v___x_1899_ == 0)
{
lean_dec_ref(v___y_1894_);
v___y_1888_ = v___y_1893_;
goto v___jp_1887_;
}
else
{
size_t v___x_1900_; size_t v___x_1901_; uint8_t v___x_1902_; 
v___x_1900_ = lean_sarray_size(v___y_1894_);
lean_dec_ref(v___y_1894_);
v___x_1901_ = lean_usize_shift_right(v___x_1900_, v___x_1896_);
v___x_1902_ = lean_usize_dec_eq(v___x_1901_, v___x_1898_);
if (v___x_1902_ == 0)
{
v___y_1888_ = v___y_1893_;
goto v___jp_1887_;
}
else
{
uint8_t v___x_1903_; 
v___x_1903_ = 1;
v___y_1880_ = v___x_1903_;
goto v___jp_1879_;
}
}
}
v___jp_1904_:
{
if (v___y_1906_ == 0)
{
uint8_t v___x_1908_; 
v___x_1908_ = l_Nat_Big_cmp(v___y_1905_, v_mag_1907_);
lean_dec_ref(v_mag_1907_);
lean_dec_ref(v___y_1905_);
v___y_1880_ = v___x_1908_;
goto v___jp_1879_;
}
else
{
v___y_1892_ = v___y_1905_;
v___y_1893_ = v___y_1906_;
v___y_1894_ = v_mag_1907_;
goto v___jp_1891_;
}
}
v___jp_1909_:
{
if (v_isNeg_1912_ == 0)
{
v___y_1905_ = v___y_1910_;
v___y_1906_ = v___y_1911_;
v_mag_1907_ = v_mag_1913_;
goto v___jp_1904_;
}
else
{
if (v___y_1911_ == 0)
{
v___y_1892_ = v___y_1910_;
v___y_1893_ = v___y_1911_;
v___y_1894_ = v_mag_1913_;
goto v___jp_1891_;
}
else
{
uint8_t v___x_1914_; 
v___x_1914_ = l_Nat_Big_cmp(v_mag_1913_, v___y_1910_);
lean_dec_ref(v___y_1910_);
lean_dec_ref(v_mag_1913_);
v___y_1880_ = v___x_1914_;
goto v___jp_1879_;
}
}
}
v___jp_1915_:
{
uint64_t v___x_1920_; lean_object* v___x_1921_; uint64_t v___x_1922_; uint8_t v___x_1923_; 
v___x_1920_ = lean_int32_to_int64(v___y_1919_);
v___x_1921_ = lean_unsigned_to_nat(0u);
v___x_1922_ = lean_int64_of_nat(v___x_1921_);
v___x_1923_ = lean_int64_dec_lt(v___x_1920_, v___x_1922_);
if (v___x_1923_ == 0)
{
lean_object* v___x_1924_; 
v___x_1924_ = l_Nat_Big_ofUInt64(v___x_1920_);
v___y_1905_ = v___y_1917_;
v___y_1906_ = v___y_1918_;
v_mag_1907_ = v___x_1924_;
goto v___jp_1904_;
}
else
{
uint64_t v___x_1925_; uint64_t v___x_1926_; lean_object* v___x_1927_; 
v___x_1925_ = 0ULL;
v___x_1926_ = lean_uint64_sub(v___x_1925_, v___x_1920_);
v___x_1927_ = l_Nat_Big_ofUInt64(v___x_1926_);
v___y_1910_ = v___y_1917_;
v___y_1911_ = v___y_1918_;
v_isNeg_1912_ = v___y_1916_;
v_mag_1913_ = v___x_1927_;
goto v___jp_1909_;
}
}
v___jp_1928_:
{
uint8_t v___x_1931_; 
v___x_1931_ = lean_is_scalar(v_b_1878_);
if (v___x_1931_ == 0)
{
size_t v___x_1932_; size_t v___x_1933_; size_t v___x_1934_; size_t v___x_1935_; uint8_t v___x_1936_; 
v___x_1932_ = lean_sarray_size(v_b_1878_);
v___x_1933_ = ((size_t)7ULL);
v___x_1934_ = lean_usize_land(v___x_1932_, v___x_1933_);
v___x_1935_ = ((size_t)1ULL);
v___x_1936_ = lean_usize_dec_eq(v___x_1934_, v___x_1935_);
v___y_1910_ = v_mag_1930_;
v___y_1911_ = v_isNeg_1929_;
v_isNeg_1912_ = v___x_1936_;
v_mag_1913_ = v_b_1878_;
goto v___jp_1909_;
}
else
{
size_t v___x_1937_; uint32_t v_v_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; uint8_t v___x_1941_; 
v___x_1937_ = lean_unbox(v_b_1878_);
lean_dec(v_b_1878_);
v_v_1938_ = lean_usize_to_uint32(v___x_1937_);
v___x_1939_ = l_System_Platform_numBits;
v___x_1940_ = lean_unsigned_to_nat(64u);
v___x_1941_ = lean_nat_dec_eq(v___x_1939_, v___x_1940_);
if (v___x_1941_ == 0)
{
uint32_t v___x_1942_; uint32_t v___x_1943_; uint32_t v___x_1944_; uint8_t v___x_1945_; 
v___x_1942_ = 1073741824;
v___x_1943_ = lean_uint32_land(v_v_1938_, v___x_1942_);
v___x_1944_ = 0;
v___x_1945_ = lean_uint32_dec_eq(v___x_1943_, v___x_1944_);
if (v___x_1945_ == 0)
{
uint32_t v___x_1946_; uint32_t v___x_1947_; 
v___x_1946_ = 2147483648;
v___x_1947_ = lean_uint32_lor(v_v_1938_, v___x_1946_);
v___y_1916_ = v___x_1931_;
v___y_1917_ = v_mag_1930_;
v___y_1918_ = v_isNeg_1929_;
v___y_1919_ = v___x_1947_;
goto v___jp_1915_;
}
else
{
v___y_1916_ = v___x_1931_;
v___y_1917_ = v_mag_1930_;
v___y_1918_ = v_isNeg_1929_;
v___y_1919_ = v_v_1938_;
goto v___jp_1915_;
}
}
else
{
v___y_1916_ = v___x_1931_;
v___y_1917_ = v_mag_1930_;
v___y_1918_ = v_isNeg_1929_;
v___y_1919_ = v_v_1938_;
goto v___jp_1915_;
}
}
}
v___jp_1949_:
{
uint64_t v___x_1951_; lean_object* v___x_1952_; uint64_t v___x_1953_; uint8_t v___x_1954_; 
v___x_1951_ = lean_int32_to_int64(v___y_1950_);
v___x_1952_ = lean_unsigned_to_nat(0u);
v___x_1953_ = lean_int64_of_nat(v___x_1952_);
v___x_1954_ = lean_int64_dec_lt(v___x_1951_, v___x_1953_);
if (v___x_1954_ == 0)
{
lean_object* v___x_1955_; 
v___x_1955_ = l_Nat_Big_ofUInt64(v___x_1951_);
v_isNeg_1929_ = v___x_1954_;
v_mag_1930_ = v___x_1955_;
goto v___jp_1928_;
}
else
{
uint64_t v___x_1956_; uint64_t v___x_1957_; lean_object* v___x_1958_; 
v___x_1956_ = 0ULL;
v___x_1957_ = lean_uint64_sub(v___x_1956_, v___x_1951_);
v___x_1958_ = l_Nat_Big_ofUInt64(v___x_1957_);
v_isNeg_1929_ = v___x_1948_;
v_mag_1930_ = v___x_1958_;
goto v___jp_1928_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intLe___boxed(lean_object* v_a_1975_, lean_object* v_b_1976_){
_start:
{
uint8_t v_res_1977_; lean_object* v_r_1978_; 
v_res_1977_ = lean_bignum_int_big_le(v_a_1975_, v_b_1976_);
v_r_1978_ = lean_box(v_res_1977_);
return v_r_1978_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_lt(lean_object* v_a_1979_, lean_object* v_b_1980_){
_start:
{
uint8_t v___y_1982_; uint8_t v___y_1988_; lean_object* v___y_1992_; uint8_t v___y_1993_; lean_object* v___y_1994_; uint8_t v___y_2005_; lean_object* v___y_2006_; lean_object* v_mag_2007_; uint8_t v___y_2010_; lean_object* v___y_2011_; uint8_t v_isNeg_2012_; lean_object* v_mag_2013_; uint8_t v___y_2016_; uint8_t v___y_2017_; lean_object* v___y_2018_; uint32_t v___y_2019_; uint8_t v_isNeg_2029_; lean_object* v_mag_2030_; uint8_t v___x_2048_; uint32_t v___y_2050_; 
v___x_2048_ = lean_is_scalar(v_a_1979_);
if (v___x_2048_ == 0)
{
size_t v___x_2059_; size_t v___x_2060_; size_t v___x_2061_; size_t v___x_2062_; uint8_t v___x_2063_; 
v___x_2059_ = lean_sarray_size(v_a_1979_);
v___x_2060_ = ((size_t)7ULL);
v___x_2061_ = lean_usize_land(v___x_2059_, v___x_2060_);
v___x_2062_ = ((size_t)1ULL);
v___x_2063_ = lean_usize_dec_eq(v___x_2061_, v___x_2062_);
v_isNeg_2029_ = v___x_2063_;
v_mag_2030_ = v_a_1979_;
goto v___jp_2028_;
}
else
{
size_t v___x_2064_; uint32_t v_v_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; uint8_t v___x_2068_; 
v___x_2064_ = lean_unbox(v_a_1979_);
lean_dec(v_a_1979_);
v_v_2065_ = lean_usize_to_uint32(v___x_2064_);
v___x_2066_ = l_System_Platform_numBits;
v___x_2067_ = lean_unsigned_to_nat(64u);
v___x_2068_ = lean_nat_dec_eq(v___x_2066_, v___x_2067_);
if (v___x_2068_ == 0)
{
uint32_t v___x_2069_; uint32_t v___x_2070_; uint32_t v___x_2071_; uint8_t v___x_2072_; 
v___x_2069_ = 1073741824;
v___x_2070_ = lean_uint32_land(v_v_2065_, v___x_2069_);
v___x_2071_ = 0;
v___x_2072_ = lean_uint32_dec_eq(v___x_2070_, v___x_2071_);
if (v___x_2072_ == 0)
{
uint32_t v___x_2073_; uint32_t v___x_2074_; 
v___x_2073_ = 2147483648;
v___x_2074_ = lean_uint32_lor(v_v_2065_, v___x_2073_);
v___y_2050_ = v___x_2074_;
goto v___jp_2049_;
}
else
{
v___y_2050_ = v_v_2065_;
goto v___jp_2049_;
}
}
else
{
v___y_2050_ = v_v_2065_;
goto v___jp_2049_;
}
}
v___jp_1981_:
{
lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; uint8_t v___x_1986_; 
v___x_1983_ = lean_box(v___y_1982_);
v___x_1984_ = lean_obj_tag_nat(v___x_1983_);
lean_dec(v___x_1983_);
v___x_1985_ = lean_unsigned_to_nat(0u);
v___x_1986_ = lean_nat_dec_eq(v___x_1984_, v___x_1985_);
return v___x_1986_;
}
v___jp_1987_:
{
if (v___y_1988_ == 0)
{
uint8_t v___x_1989_; 
v___x_1989_ = 2;
v___y_1982_ = v___x_1989_;
goto v___jp_1981_;
}
else
{
uint8_t v___x_1990_; 
v___x_1990_ = 0;
v___y_1982_ = v___x_1990_;
goto v___jp_1981_;
}
}
v___jp_1991_:
{
size_t v___x_1995_; size_t v___x_1996_; size_t v___x_1997_; size_t v___x_1998_; uint8_t v___x_1999_; 
v___x_1995_ = lean_sarray_size(v___y_1994_);
lean_dec_ref(v___y_1994_);
v___x_1996_ = ((size_t)3ULL);
v___x_1997_ = lean_usize_shift_right(v___x_1995_, v___x_1996_);
v___x_1998_ = ((size_t)0ULL);
v___x_1999_ = lean_usize_dec_eq(v___x_1997_, v___x_1998_);
if (v___x_1999_ == 0)
{
lean_dec_ref(v___y_1992_);
v___y_1988_ = v___y_1993_;
goto v___jp_1987_;
}
else
{
size_t v___x_2000_; size_t v___x_2001_; uint8_t v___x_2002_; 
v___x_2000_ = lean_sarray_size(v___y_1992_);
lean_dec_ref(v___y_1992_);
v___x_2001_ = lean_usize_shift_right(v___x_2000_, v___x_1996_);
v___x_2002_ = lean_usize_dec_eq(v___x_2001_, v___x_1998_);
if (v___x_2002_ == 0)
{
v___y_1988_ = v___y_1993_;
goto v___jp_1987_;
}
else
{
uint8_t v___x_2003_; 
v___x_2003_ = 1;
v___y_1982_ = v___x_2003_;
goto v___jp_1981_;
}
}
}
v___jp_2004_:
{
if (v___y_2005_ == 0)
{
uint8_t v___x_2008_; 
v___x_2008_ = l_Nat_Big_cmp(v___y_2006_, v_mag_2007_);
lean_dec_ref(v_mag_2007_);
lean_dec_ref(v___y_2006_);
v___y_1982_ = v___x_2008_;
goto v___jp_1981_;
}
else
{
v___y_1992_ = v_mag_2007_;
v___y_1993_ = v___y_2005_;
v___y_1994_ = v___y_2006_;
goto v___jp_1991_;
}
}
v___jp_2009_:
{
if (v_isNeg_2012_ == 0)
{
v___y_2005_ = v___y_2010_;
v___y_2006_ = v___y_2011_;
v_mag_2007_ = v_mag_2013_;
goto v___jp_2004_;
}
else
{
if (v___y_2010_ == 0)
{
v___y_1992_ = v_mag_2013_;
v___y_1993_ = v___y_2010_;
v___y_1994_ = v___y_2011_;
goto v___jp_1991_;
}
else
{
uint8_t v___x_2014_; 
v___x_2014_ = l_Nat_Big_cmp(v_mag_2013_, v___y_2011_);
lean_dec_ref(v___y_2011_);
lean_dec_ref(v_mag_2013_);
v___y_1982_ = v___x_2014_;
goto v___jp_1981_;
}
}
}
v___jp_2015_:
{
uint64_t v___x_2020_; lean_object* v___x_2021_; uint64_t v___x_2022_; uint8_t v___x_2023_; 
v___x_2020_ = lean_int32_to_int64(v___y_2019_);
v___x_2021_ = lean_unsigned_to_nat(0u);
v___x_2022_ = lean_int64_of_nat(v___x_2021_);
v___x_2023_ = lean_int64_dec_lt(v___x_2020_, v___x_2022_);
if (v___x_2023_ == 0)
{
lean_object* v___x_2024_; 
v___x_2024_ = l_Nat_Big_ofUInt64(v___x_2020_);
v___y_2005_ = v___y_2017_;
v___y_2006_ = v___y_2018_;
v_mag_2007_ = v___x_2024_;
goto v___jp_2004_;
}
else
{
uint64_t v___x_2025_; uint64_t v___x_2026_; lean_object* v___x_2027_; 
v___x_2025_ = 0ULL;
v___x_2026_ = lean_uint64_sub(v___x_2025_, v___x_2020_);
v___x_2027_ = l_Nat_Big_ofUInt64(v___x_2026_);
v___y_2010_ = v___y_2017_;
v___y_2011_ = v___y_2018_;
v_isNeg_2012_ = v___y_2016_;
v_mag_2013_ = v___x_2027_;
goto v___jp_2009_;
}
}
v___jp_2028_:
{
uint8_t v___x_2031_; 
v___x_2031_ = lean_is_scalar(v_b_1980_);
if (v___x_2031_ == 0)
{
size_t v___x_2032_; size_t v___x_2033_; size_t v___x_2034_; size_t v___x_2035_; uint8_t v___x_2036_; 
v___x_2032_ = lean_sarray_size(v_b_1980_);
v___x_2033_ = ((size_t)7ULL);
v___x_2034_ = lean_usize_land(v___x_2032_, v___x_2033_);
v___x_2035_ = ((size_t)1ULL);
v___x_2036_ = lean_usize_dec_eq(v___x_2034_, v___x_2035_);
v___y_2010_ = v_isNeg_2029_;
v___y_2011_ = v_mag_2030_;
v_isNeg_2012_ = v___x_2036_;
v_mag_2013_ = v_b_1980_;
goto v___jp_2009_;
}
else
{
size_t v___x_2037_; uint32_t v_v_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; uint8_t v___x_2041_; 
v___x_2037_ = lean_unbox(v_b_1980_);
lean_dec(v_b_1980_);
v_v_2038_ = lean_usize_to_uint32(v___x_2037_);
v___x_2039_ = l_System_Platform_numBits;
v___x_2040_ = lean_unsigned_to_nat(64u);
v___x_2041_ = lean_nat_dec_eq(v___x_2039_, v___x_2040_);
if (v___x_2041_ == 0)
{
uint32_t v___x_2042_; uint32_t v___x_2043_; uint32_t v___x_2044_; uint8_t v___x_2045_; 
v___x_2042_ = 1073741824;
v___x_2043_ = lean_uint32_land(v_v_2038_, v___x_2042_);
v___x_2044_ = 0;
v___x_2045_ = lean_uint32_dec_eq(v___x_2043_, v___x_2044_);
if (v___x_2045_ == 0)
{
uint32_t v___x_2046_; uint32_t v___x_2047_; 
v___x_2046_ = 2147483648;
v___x_2047_ = lean_uint32_lor(v_v_2038_, v___x_2046_);
v___y_2016_ = v___x_2031_;
v___y_2017_ = v_isNeg_2029_;
v___y_2018_ = v_mag_2030_;
v___y_2019_ = v___x_2047_;
goto v___jp_2015_;
}
else
{
v___y_2016_ = v___x_2031_;
v___y_2017_ = v_isNeg_2029_;
v___y_2018_ = v_mag_2030_;
v___y_2019_ = v_v_2038_;
goto v___jp_2015_;
}
}
else
{
v___y_2016_ = v___x_2031_;
v___y_2017_ = v_isNeg_2029_;
v___y_2018_ = v_mag_2030_;
v___y_2019_ = v_v_2038_;
goto v___jp_2015_;
}
}
}
v___jp_2049_:
{
uint64_t v___x_2051_; lean_object* v___x_2052_; uint64_t v___x_2053_; uint8_t v___x_2054_; 
v___x_2051_ = lean_int32_to_int64(v___y_2050_);
v___x_2052_ = lean_unsigned_to_nat(0u);
v___x_2053_ = lean_int64_of_nat(v___x_2052_);
v___x_2054_ = lean_int64_dec_lt(v___x_2051_, v___x_2053_);
if (v___x_2054_ == 0)
{
lean_object* v___x_2055_; 
v___x_2055_ = l_Nat_Big_ofUInt64(v___x_2051_);
v_isNeg_2029_ = v___x_2054_;
v_mag_2030_ = v___x_2055_;
goto v___jp_2028_;
}
else
{
uint64_t v___x_2056_; uint64_t v___x_2057_; lean_object* v___x_2058_; 
v___x_2056_ = 0ULL;
v___x_2057_ = lean_uint64_sub(v___x_2056_, v___x_2051_);
v___x_2058_ = l_Nat_Big_ofUInt64(v___x_2057_);
v_isNeg_2029_ = v___x_2048_;
v_mag_2030_ = v___x_2058_;
goto v___jp_2028_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intLt___boxed(lean_object* v_a_2075_, lean_object* v_b_2076_){
_start:
{
uint8_t v_res_2077_; lean_object* v_r_2078_; 
v_res_2077_ = lean_bignum_int_big_lt(v_a_2075_, v_b_2076_);
v_r_2078_ = lean_box(v_res_2077_);
return v_r_2078_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int_big_nonneg(lean_object* v_a_2079_){
_start:
{
uint8_t v___x_2080_; uint32_t v___y_2082_; 
v___x_2080_ = lean_is_scalar(v_a_2079_);
if (v___x_2080_ == 0)
{
size_t v___x_2088_; size_t v___x_2089_; size_t v___x_2090_; size_t v___x_2091_; uint8_t v___x_2092_; 
v___x_2088_ = lean_sarray_size(v_a_2079_);
lean_dec(v_a_2079_);
v___x_2089_ = ((size_t)7ULL);
v___x_2090_ = lean_usize_land(v___x_2088_, v___x_2089_);
v___x_2091_ = ((size_t)1ULL);
v___x_2092_ = lean_usize_dec_eq(v___x_2090_, v___x_2091_);
if (v___x_2092_ == 0)
{
uint8_t v___x_2093_; 
v___x_2093_ = 1;
return v___x_2093_;
}
else
{
return v___x_2080_;
}
}
else
{
size_t v___x_2094_; uint32_t v_v_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; uint8_t v___x_2098_; 
v___x_2094_ = lean_unbox(v_a_2079_);
lean_dec(v_a_2079_);
v_v_2095_ = lean_usize_to_uint32(v___x_2094_);
v___x_2096_ = l_System_Platform_numBits;
v___x_2097_ = lean_unsigned_to_nat(64u);
v___x_2098_ = lean_nat_dec_eq(v___x_2096_, v___x_2097_);
if (v___x_2098_ == 0)
{
uint32_t v___x_2099_; uint32_t v___x_2100_; uint32_t v___x_2101_; uint8_t v___x_2102_; 
v___x_2099_ = 1073741824;
v___x_2100_ = lean_uint32_land(v_v_2095_, v___x_2099_);
v___x_2101_ = 0;
v___x_2102_ = lean_uint32_dec_eq(v___x_2100_, v___x_2101_);
if (v___x_2102_ == 0)
{
uint32_t v___x_2103_; uint32_t v___x_2104_; 
v___x_2103_ = 2147483648;
v___x_2104_ = lean_uint32_lor(v_v_2095_, v___x_2103_);
v___y_2082_ = v___x_2104_;
goto v___jp_2081_;
}
else
{
v___y_2082_ = v_v_2095_;
goto v___jp_2081_;
}
}
else
{
v___y_2082_ = v_v_2095_;
goto v___jp_2081_;
}
}
v___jp_2081_:
{
uint64_t v___x_2083_; lean_object* v___x_2084_; uint64_t v___x_2085_; uint8_t v___x_2086_; 
v___x_2083_ = lean_int32_to_int64(v___y_2082_);
v___x_2084_ = lean_unsigned_to_nat(0u);
v___x_2085_ = lean_int64_of_nat(v___x_2084_);
v___x_2086_ = lean_int64_dec_lt(v___x_2083_, v___x_2085_);
if (v___x_2086_ == 0)
{
return v___x_2080_;
}
else
{
uint8_t v___x_2087_; 
v___x_2087_ = 0;
return v___x_2087_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_intNonneg___boxed(lean_object* v_a_2105_){
_start:
{
uint8_t v_res_2106_; lean_object* v_r_2107_; 
v_res_2106_ = lean_bignum_int_big_nonneg(v_a_2105_);
v_r_2107_ = lean_box(v_res_2106_);
return v_r_2107_;
}
}
LEAN_EXPORT uint8_t lean_bignum_uint8_of_big_nat(lean_object* v_a_2108_){
_start:
{
lean_object* v___y_2110_; uint8_t v___x_2113_; 
v___x_2113_ = lean_is_scalar(v_a_2108_);
if (v___x_2113_ == 0)
{
v___y_2110_ = v_a_2108_;
goto v___jp_2109_;
}
else
{
size_t v___x_2114_; uint64_t v___x_2115_; lean_object* v___x_2116_; 
v___x_2114_ = lean_unbox(v_a_2108_);
lean_dec(v_a_2108_);
v___x_2115_ = lean_usize_to_uint64(v___x_2114_);
v___x_2116_ = l_Nat_Big_ofUInt64(v___x_2115_);
v___y_2110_ = v___x_2116_;
goto v___jp_2109_;
}
v___jp_2109_:
{
uint64_t v___x_2111_; uint8_t v___x_2112_; 
v___x_2111_ = l_Nat_Big_low64(v___y_2110_);
lean_dec_ref(v___y_2110_);
v___x_2112_ = lean_uint64_to_uint8(v___x_2111_);
return v___x_2112_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint8OfBigNat___boxed(lean_object* v_a_2117_){
_start:
{
uint8_t v_res_2118_; lean_object* v_r_2119_; 
v_res_2118_ = lean_bignum_uint8_of_big_nat(v_a_2117_);
v_r_2119_ = lean_box(v_res_2118_);
return v_r_2119_;
}
}
LEAN_EXPORT uint16_t lean_bignum_uint16_of_big_nat(lean_object* v_a_2120_){
_start:
{
lean_object* v___y_2122_; uint8_t v___x_2125_; 
v___x_2125_ = lean_is_scalar(v_a_2120_);
if (v___x_2125_ == 0)
{
v___y_2122_ = v_a_2120_;
goto v___jp_2121_;
}
else
{
size_t v___x_2126_; uint64_t v___x_2127_; lean_object* v___x_2128_; 
v___x_2126_ = lean_unbox(v_a_2120_);
lean_dec(v_a_2120_);
v___x_2127_ = lean_usize_to_uint64(v___x_2126_);
v___x_2128_ = l_Nat_Big_ofUInt64(v___x_2127_);
v___y_2122_ = v___x_2128_;
goto v___jp_2121_;
}
v___jp_2121_:
{
uint64_t v___x_2123_; uint16_t v___x_2124_; 
v___x_2123_ = l_Nat_Big_low64(v___y_2122_);
lean_dec_ref(v___y_2122_);
v___x_2124_ = lean_uint64_to_uint16(v___x_2123_);
return v___x_2124_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint16OfBigNat___boxed(lean_object* v_a_2129_){
_start:
{
uint16_t v_res_2130_; lean_object* v_r_2131_; 
v_res_2130_ = lean_bignum_uint16_of_big_nat(v_a_2129_);
v_r_2131_ = lean_box(v_res_2130_);
return v_r_2131_;
}
}
LEAN_EXPORT uint32_t lean_bignum_uint32_of_big_nat(lean_object* v_a_2132_){
_start:
{
lean_object* v___y_2134_; uint8_t v___x_2137_; 
v___x_2137_ = lean_is_scalar(v_a_2132_);
if (v___x_2137_ == 0)
{
v___y_2134_ = v_a_2132_;
goto v___jp_2133_;
}
else
{
size_t v___x_2138_; uint64_t v___x_2139_; lean_object* v___x_2140_; 
v___x_2138_ = lean_unbox(v_a_2132_);
lean_dec(v_a_2132_);
v___x_2139_ = lean_usize_to_uint64(v___x_2138_);
v___x_2140_ = l_Nat_Big_ofUInt64(v___x_2139_);
v___y_2134_ = v___x_2140_;
goto v___jp_2133_;
}
v___jp_2133_:
{
uint64_t v___x_2135_; uint32_t v___x_2136_; 
v___x_2135_ = l_Nat_Big_low64(v___y_2134_);
lean_dec_ref(v___y_2134_);
v___x_2136_ = lean_uint64_to_uint32(v___x_2135_);
return v___x_2136_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint32OfBigNat___boxed(lean_object* v_a_2141_){
_start:
{
uint32_t v_res_2142_; lean_object* v_r_2143_; 
v_res_2142_ = lean_bignum_uint32_of_big_nat(v_a_2141_);
v_r_2143_ = lean_box_uint32(v_res_2142_);
return v_r_2143_;
}
}
LEAN_EXPORT uint64_t lean_bignum_uint64_of_big_nat(lean_object* v_a_2144_){
_start:
{
uint8_t v___x_2145_; 
v___x_2145_ = lean_is_scalar(v_a_2144_);
if (v___x_2145_ == 0)
{
uint64_t v___x_2146_; 
v___x_2146_ = l_Nat_Big_low64(v_a_2144_);
lean_dec(v_a_2144_);
return v___x_2146_;
}
else
{
size_t v___x_2147_; uint64_t v___x_2148_; lean_object* v___x_2149_; uint64_t v___x_2150_; 
v___x_2147_ = lean_unbox(v_a_2144_);
lean_dec(v_a_2144_);
v___x_2148_ = lean_usize_to_uint64(v___x_2147_);
v___x_2149_ = l_Nat_Big_ofUInt64(v___x_2148_);
v___x_2150_ = l_Nat_Big_low64(v___x_2149_);
lean_dec_ref(v___x_2149_);
return v___x_2150_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_uint64OfBigNat___boxed(lean_object* v_a_2151_){
_start:
{
uint64_t v_res_2152_; lean_object* v_r_2153_; 
v_res_2152_ = lean_bignum_uint64_of_big_nat(v_a_2151_);
v_r_2153_ = lean_box_uint64(v_res_2152_);
return v_r_2153_;
}
}
LEAN_EXPORT size_t lean_bignum_usize_of_big_nat(lean_object* v_a_2154_){
_start:
{
lean_object* v___y_2156_; uint8_t v___x_2159_; 
v___x_2159_ = lean_is_scalar(v_a_2154_);
if (v___x_2159_ == 0)
{
v___y_2156_ = v_a_2154_;
goto v___jp_2155_;
}
else
{
size_t v___x_2160_; uint64_t v___x_2161_; lean_object* v___x_2162_; 
v___x_2160_ = lean_unbox(v_a_2154_);
lean_dec(v_a_2154_);
v___x_2161_ = lean_usize_to_uint64(v___x_2160_);
v___x_2162_ = l_Nat_Big_ofUInt64(v___x_2161_);
v___y_2156_ = v___x_2162_;
goto v___jp_2155_;
}
v___jp_2155_:
{
uint64_t v___x_2157_; size_t v___x_2158_; 
v___x_2157_ = l_Nat_Big_low64(v___y_2156_);
lean_dec_ref(v___y_2156_);
v___x_2158_ = lean_uint64_to_usize(v___x_2157_);
return v___x_2158_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_usizeOfBigNat___boxed(lean_object* v_a_2163_){
_start:
{
size_t v_res_2164_; lean_object* v_r_2165_; 
v_res_2164_ = lean_bignum_usize_of_big_nat(v_a_2163_);
v_r_2165_ = lean_box_usize(v_res_2164_);
return v_r_2165_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_Runtime_low64Int(lean_object* v_a_2166_){
_start:
{
lean_object* v_mag_2168_; uint32_t v___y_2173_; uint8_t v___x_2183_; 
v___x_2183_ = lean_is_scalar(v_a_2166_);
if (v___x_2183_ == 0)
{
size_t v___x_2184_; size_t v___x_2185_; size_t v___x_2186_; size_t v___x_2187_; uint8_t v___x_2188_; 
v___x_2184_ = lean_sarray_size(v_a_2166_);
v___x_2185_ = ((size_t)7ULL);
v___x_2186_ = lean_usize_land(v___x_2184_, v___x_2185_);
v___x_2187_ = ((size_t)1ULL);
v___x_2188_ = lean_usize_dec_eq(v___x_2186_, v___x_2187_);
if (v___x_2188_ == 0)
{
uint64_t v___x_2189_; 
v___x_2189_ = l_Nat_Big_low64(v_a_2166_);
return v___x_2189_;
}
else
{
lean_inc(v_a_2166_);
v_mag_2168_ = v_a_2166_;
goto v___jp_2167_;
}
}
else
{
size_t v___x_2190_; uint32_t v_v_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; uint8_t v___x_2194_; 
v___x_2190_ = lean_unbox(v_a_2166_);
v_v_2191_ = lean_usize_to_uint32(v___x_2190_);
v___x_2192_ = l_System_Platform_numBits;
v___x_2193_ = lean_unsigned_to_nat(64u);
v___x_2194_ = lean_nat_dec_eq(v___x_2192_, v___x_2193_);
if (v___x_2194_ == 0)
{
uint32_t v___x_2195_; uint32_t v___x_2196_; uint32_t v___x_2197_; uint8_t v___x_2198_; 
v___x_2195_ = 1073741824;
v___x_2196_ = lean_uint32_land(v_v_2191_, v___x_2195_);
v___x_2197_ = 0;
v___x_2198_ = lean_uint32_dec_eq(v___x_2196_, v___x_2197_);
if (v___x_2198_ == 0)
{
uint32_t v___x_2199_; uint32_t v___x_2200_; 
v___x_2199_ = 2147483648;
v___x_2200_ = lean_uint32_lor(v_v_2191_, v___x_2199_);
v___y_2173_ = v___x_2200_;
goto v___jp_2172_;
}
else
{
v___y_2173_ = v_v_2191_;
goto v___jp_2172_;
}
}
else
{
v___y_2173_ = v_v_2191_;
goto v___jp_2172_;
}
}
v___jp_2167_:
{
uint64_t v___x_2169_; uint64_t v___x_2170_; uint64_t v___x_2171_; 
v___x_2169_ = 0ULL;
v___x_2170_ = l_Nat_Big_low64(v_mag_2168_);
lean_dec_ref(v_mag_2168_);
v___x_2171_ = lean_uint64_sub(v___x_2169_, v___x_2170_);
return v___x_2171_;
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
lean_object* v___x_2178_; uint64_t v___x_2179_; 
v___x_2178_ = l_Nat_Big_ofUInt64(v___x_2174_);
v___x_2179_ = l_Nat_Big_low64(v___x_2178_);
lean_dec_ref(v___x_2178_);
return v___x_2179_;
}
else
{
uint64_t v___x_2180_; uint64_t v___x_2181_; lean_object* v___x_2182_; 
v___x_2180_ = 0ULL;
v___x_2181_ = lean_uint64_sub(v___x_2180_, v___x_2174_);
v___x_2182_ = l_Nat_Big_ofUInt64(v___x_2181_);
v_mag_2168_ = v___x_2182_;
goto v___jp_2167_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_low64Int___boxed(lean_object* v_a_2201_){
_start:
{
uint64_t v_res_2202_; lean_object* v_r_2203_; 
v_res_2202_ = l_Nat_Big_Runtime_low64Int(v_a_2201_);
lean_dec(v_a_2201_);
v_r_2203_ = lean_box_uint64(v_res_2202_);
return v_r_2203_;
}
}
LEAN_EXPORT uint8_t lean_bignum_int8_of_big_int(lean_object* v_a_2204_){
_start:
{
lean_object* v_mag_2206_; uint32_t v___y_2212_; uint8_t v___x_2223_; 
v___x_2223_ = lean_is_scalar(v_a_2204_);
if (v___x_2223_ == 0)
{
size_t v___x_2224_; size_t v___x_2225_; size_t v___x_2226_; size_t v___x_2227_; uint8_t v___x_2228_; 
v___x_2224_ = lean_sarray_size(v_a_2204_);
v___x_2225_ = ((size_t)7ULL);
v___x_2226_ = lean_usize_land(v___x_2224_, v___x_2225_);
v___x_2227_ = ((size_t)1ULL);
v___x_2228_ = lean_usize_dec_eq(v___x_2226_, v___x_2227_);
if (v___x_2228_ == 0)
{
uint64_t v___x_2229_; uint8_t v___x_2230_; 
v___x_2229_ = l_Nat_Big_low64(v_a_2204_);
lean_dec(v_a_2204_);
v___x_2230_ = lean_uint64_to_uint8(v___x_2229_);
return v___x_2230_;
}
else
{
v_mag_2206_ = v_a_2204_;
goto v___jp_2205_;
}
}
else
{
size_t v___x_2231_; uint32_t v_v_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; uint8_t v___x_2235_; 
v___x_2231_ = lean_unbox(v_a_2204_);
lean_dec(v_a_2204_);
v_v_2232_ = lean_usize_to_uint32(v___x_2231_);
v___x_2233_ = l_System_Platform_numBits;
v___x_2234_ = lean_unsigned_to_nat(64u);
v___x_2235_ = lean_nat_dec_eq(v___x_2233_, v___x_2234_);
if (v___x_2235_ == 0)
{
uint32_t v___x_2236_; uint32_t v___x_2237_; uint32_t v___x_2238_; uint8_t v___x_2239_; 
v___x_2236_ = 1073741824;
v___x_2237_ = lean_uint32_land(v_v_2232_, v___x_2236_);
v___x_2238_ = 0;
v___x_2239_ = lean_uint32_dec_eq(v___x_2237_, v___x_2238_);
if (v___x_2239_ == 0)
{
uint32_t v___x_2240_; uint32_t v___x_2241_; 
v___x_2240_ = 2147483648;
v___x_2241_ = lean_uint32_lor(v_v_2232_, v___x_2240_);
v___y_2212_ = v___x_2241_;
goto v___jp_2211_;
}
else
{
v___y_2212_ = v_v_2232_;
goto v___jp_2211_;
}
}
else
{
v___y_2212_ = v_v_2232_;
goto v___jp_2211_;
}
}
v___jp_2205_:
{
uint64_t v___x_2207_; uint64_t v___x_2208_; uint64_t v___x_2209_; uint8_t v___x_2210_; 
v___x_2207_ = 0ULL;
v___x_2208_ = l_Nat_Big_low64(v_mag_2206_);
lean_dec_ref(v_mag_2206_);
v___x_2209_ = lean_uint64_sub(v___x_2207_, v___x_2208_);
v___x_2210_ = lean_uint64_to_uint8(v___x_2209_);
return v___x_2210_;
}
v___jp_2211_:
{
uint64_t v___x_2213_; lean_object* v___x_2214_; uint64_t v___x_2215_; uint8_t v___x_2216_; 
v___x_2213_ = lean_int32_to_int64(v___y_2212_);
v___x_2214_ = lean_unsigned_to_nat(0u);
v___x_2215_ = lean_int64_of_nat(v___x_2214_);
v___x_2216_ = lean_int64_dec_lt(v___x_2213_, v___x_2215_);
if (v___x_2216_ == 0)
{
lean_object* v___x_2217_; uint64_t v___x_2218_; uint8_t v___x_2219_; 
v___x_2217_ = l_Nat_Big_ofUInt64(v___x_2213_);
v___x_2218_ = l_Nat_Big_low64(v___x_2217_);
lean_dec_ref(v___x_2217_);
v___x_2219_ = lean_uint64_to_uint8(v___x_2218_);
return v___x_2219_;
}
else
{
uint64_t v___x_2220_; uint64_t v___x_2221_; lean_object* v___x_2222_; 
v___x_2220_ = 0ULL;
v___x_2221_ = lean_uint64_sub(v___x_2220_, v___x_2213_);
v___x_2222_ = l_Nat_Big_ofUInt64(v___x_2221_);
v_mag_2206_ = v___x_2222_;
goto v___jp_2205_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int8OfBigInt___boxed(lean_object* v_a_2242_){
_start:
{
uint8_t v_res_2243_; lean_object* v_r_2244_; 
v_res_2243_ = lean_bignum_int8_of_big_int(v_a_2242_);
v_r_2244_ = lean_box(v_res_2243_);
return v_r_2244_;
}
}
LEAN_EXPORT uint16_t lean_bignum_int16_of_big_int(lean_object* v_a_2245_){
_start:
{
lean_object* v_mag_2247_; uint32_t v___y_2253_; uint8_t v___x_2264_; 
v___x_2264_ = lean_is_scalar(v_a_2245_);
if (v___x_2264_ == 0)
{
size_t v___x_2265_; size_t v___x_2266_; size_t v___x_2267_; size_t v___x_2268_; uint8_t v___x_2269_; 
v___x_2265_ = lean_sarray_size(v_a_2245_);
v___x_2266_ = ((size_t)7ULL);
v___x_2267_ = lean_usize_land(v___x_2265_, v___x_2266_);
v___x_2268_ = ((size_t)1ULL);
v___x_2269_ = lean_usize_dec_eq(v___x_2267_, v___x_2268_);
if (v___x_2269_ == 0)
{
uint64_t v___x_2270_; uint16_t v___x_2271_; 
v___x_2270_ = l_Nat_Big_low64(v_a_2245_);
lean_dec(v_a_2245_);
v___x_2271_ = lean_uint64_to_uint16(v___x_2270_);
return v___x_2271_;
}
else
{
v_mag_2247_ = v_a_2245_;
goto v___jp_2246_;
}
}
else
{
size_t v___x_2272_; uint32_t v_v_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; uint8_t v___x_2276_; 
v___x_2272_ = lean_unbox(v_a_2245_);
lean_dec(v_a_2245_);
v_v_2273_ = lean_usize_to_uint32(v___x_2272_);
v___x_2274_ = l_System_Platform_numBits;
v___x_2275_ = lean_unsigned_to_nat(64u);
v___x_2276_ = lean_nat_dec_eq(v___x_2274_, v___x_2275_);
if (v___x_2276_ == 0)
{
uint32_t v___x_2277_; uint32_t v___x_2278_; uint32_t v___x_2279_; uint8_t v___x_2280_; 
v___x_2277_ = 1073741824;
v___x_2278_ = lean_uint32_land(v_v_2273_, v___x_2277_);
v___x_2279_ = 0;
v___x_2280_ = lean_uint32_dec_eq(v___x_2278_, v___x_2279_);
if (v___x_2280_ == 0)
{
uint32_t v___x_2281_; uint32_t v___x_2282_; 
v___x_2281_ = 2147483648;
v___x_2282_ = lean_uint32_lor(v_v_2273_, v___x_2281_);
v___y_2253_ = v___x_2282_;
goto v___jp_2252_;
}
else
{
v___y_2253_ = v_v_2273_;
goto v___jp_2252_;
}
}
else
{
v___y_2253_ = v_v_2273_;
goto v___jp_2252_;
}
}
v___jp_2246_:
{
uint64_t v___x_2248_; uint64_t v___x_2249_; uint64_t v___x_2250_; uint16_t v___x_2251_; 
v___x_2248_ = 0ULL;
v___x_2249_ = l_Nat_Big_low64(v_mag_2247_);
lean_dec_ref(v_mag_2247_);
v___x_2250_ = lean_uint64_sub(v___x_2248_, v___x_2249_);
v___x_2251_ = lean_uint64_to_uint16(v___x_2250_);
return v___x_2251_;
}
v___jp_2252_:
{
uint64_t v___x_2254_; lean_object* v___x_2255_; uint64_t v___x_2256_; uint8_t v___x_2257_; 
v___x_2254_ = lean_int32_to_int64(v___y_2253_);
v___x_2255_ = lean_unsigned_to_nat(0u);
v___x_2256_ = lean_int64_of_nat(v___x_2255_);
v___x_2257_ = lean_int64_dec_lt(v___x_2254_, v___x_2256_);
if (v___x_2257_ == 0)
{
lean_object* v___x_2258_; uint64_t v___x_2259_; uint16_t v___x_2260_; 
v___x_2258_ = l_Nat_Big_ofUInt64(v___x_2254_);
v___x_2259_ = l_Nat_Big_low64(v___x_2258_);
lean_dec_ref(v___x_2258_);
v___x_2260_ = lean_uint64_to_uint16(v___x_2259_);
return v___x_2260_;
}
else
{
uint64_t v___x_2261_; uint64_t v___x_2262_; lean_object* v___x_2263_; 
v___x_2261_ = 0ULL;
v___x_2262_ = lean_uint64_sub(v___x_2261_, v___x_2254_);
v___x_2263_ = l_Nat_Big_ofUInt64(v___x_2262_);
v_mag_2247_ = v___x_2263_;
goto v___jp_2246_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int16OfBigInt___boxed(lean_object* v_a_2283_){
_start:
{
uint16_t v_res_2284_; lean_object* v_r_2285_; 
v_res_2284_ = lean_bignum_int16_of_big_int(v_a_2283_);
v_r_2285_ = lean_box(v_res_2284_);
return v_r_2285_;
}
}
LEAN_EXPORT uint32_t lean_bignum_int32_of_big_int(lean_object* v_a_2286_){
_start:
{
lean_object* v_mag_2288_; uint32_t v___y_2294_; uint8_t v___x_2305_; 
v___x_2305_ = lean_is_scalar(v_a_2286_);
if (v___x_2305_ == 0)
{
size_t v___x_2306_; size_t v___x_2307_; size_t v___x_2308_; size_t v___x_2309_; uint8_t v___x_2310_; 
v___x_2306_ = lean_sarray_size(v_a_2286_);
v___x_2307_ = ((size_t)7ULL);
v___x_2308_ = lean_usize_land(v___x_2306_, v___x_2307_);
v___x_2309_ = ((size_t)1ULL);
v___x_2310_ = lean_usize_dec_eq(v___x_2308_, v___x_2309_);
if (v___x_2310_ == 0)
{
uint64_t v___x_2311_; uint32_t v___x_2312_; 
v___x_2311_ = l_Nat_Big_low64(v_a_2286_);
lean_dec(v_a_2286_);
v___x_2312_ = lean_uint64_to_uint32(v___x_2311_);
return v___x_2312_;
}
else
{
v_mag_2288_ = v_a_2286_;
goto v___jp_2287_;
}
}
else
{
size_t v___x_2313_; uint32_t v_v_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; uint8_t v___x_2317_; 
v___x_2313_ = lean_unbox(v_a_2286_);
lean_dec(v_a_2286_);
v_v_2314_ = lean_usize_to_uint32(v___x_2313_);
v___x_2315_ = l_System_Platform_numBits;
v___x_2316_ = lean_unsigned_to_nat(64u);
v___x_2317_ = lean_nat_dec_eq(v___x_2315_, v___x_2316_);
if (v___x_2317_ == 0)
{
uint32_t v___x_2318_; uint32_t v___x_2319_; uint32_t v___x_2320_; uint8_t v___x_2321_; 
v___x_2318_ = 1073741824;
v___x_2319_ = lean_uint32_land(v_v_2314_, v___x_2318_);
v___x_2320_ = 0;
v___x_2321_ = lean_uint32_dec_eq(v___x_2319_, v___x_2320_);
if (v___x_2321_ == 0)
{
uint32_t v___x_2322_; uint32_t v___x_2323_; 
v___x_2322_ = 2147483648;
v___x_2323_ = lean_uint32_lor(v_v_2314_, v___x_2322_);
v___y_2294_ = v___x_2323_;
goto v___jp_2293_;
}
else
{
v___y_2294_ = v_v_2314_;
goto v___jp_2293_;
}
}
else
{
v___y_2294_ = v_v_2314_;
goto v___jp_2293_;
}
}
v___jp_2287_:
{
uint64_t v___x_2289_; uint64_t v___x_2290_; uint64_t v___x_2291_; uint32_t v___x_2292_; 
v___x_2289_ = 0ULL;
v___x_2290_ = l_Nat_Big_low64(v_mag_2288_);
lean_dec_ref(v_mag_2288_);
v___x_2291_ = lean_uint64_sub(v___x_2289_, v___x_2290_);
v___x_2292_ = lean_uint64_to_uint32(v___x_2291_);
return v___x_2292_;
}
v___jp_2293_:
{
uint64_t v___x_2295_; lean_object* v___x_2296_; uint64_t v___x_2297_; uint8_t v___x_2298_; 
v___x_2295_ = lean_int32_to_int64(v___y_2294_);
v___x_2296_ = lean_unsigned_to_nat(0u);
v___x_2297_ = lean_int64_of_nat(v___x_2296_);
v___x_2298_ = lean_int64_dec_lt(v___x_2295_, v___x_2297_);
if (v___x_2298_ == 0)
{
lean_object* v___x_2299_; uint64_t v___x_2300_; uint32_t v___x_2301_; 
v___x_2299_ = l_Nat_Big_ofUInt64(v___x_2295_);
v___x_2300_ = l_Nat_Big_low64(v___x_2299_);
lean_dec_ref(v___x_2299_);
v___x_2301_ = lean_uint64_to_uint32(v___x_2300_);
return v___x_2301_;
}
else
{
uint64_t v___x_2302_; uint64_t v___x_2303_; lean_object* v___x_2304_; 
v___x_2302_ = 0ULL;
v___x_2303_ = lean_uint64_sub(v___x_2302_, v___x_2295_);
v___x_2304_ = l_Nat_Big_ofUInt64(v___x_2303_);
v_mag_2288_ = v___x_2304_;
goto v___jp_2287_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int32OfBigInt___boxed(lean_object* v_a_2324_){
_start:
{
uint32_t v_res_2325_; lean_object* v_r_2326_; 
v_res_2325_ = lean_bignum_int32_of_big_int(v_a_2324_);
v_r_2326_ = lean_box_uint32(v_res_2325_);
return v_r_2326_;
}
}
LEAN_EXPORT uint64_t lean_bignum_int64_of_big_int(lean_object* v_a_2327_){
_start:
{
lean_object* v_mag_2329_; uint32_t v___y_2334_; uint8_t v___x_2344_; 
v___x_2344_ = lean_is_scalar(v_a_2327_);
if (v___x_2344_ == 0)
{
size_t v___x_2345_; size_t v___x_2346_; size_t v___x_2347_; size_t v___x_2348_; uint8_t v___x_2349_; 
v___x_2345_ = lean_sarray_size(v_a_2327_);
v___x_2346_ = ((size_t)7ULL);
v___x_2347_ = lean_usize_land(v___x_2345_, v___x_2346_);
v___x_2348_ = ((size_t)1ULL);
v___x_2349_ = lean_usize_dec_eq(v___x_2347_, v___x_2348_);
if (v___x_2349_ == 0)
{
uint64_t v___x_2350_; 
v___x_2350_ = l_Nat_Big_low64(v_a_2327_);
lean_dec(v_a_2327_);
return v___x_2350_;
}
else
{
v_mag_2329_ = v_a_2327_;
goto v___jp_2328_;
}
}
else
{
size_t v___x_2351_; uint32_t v_v_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; uint8_t v___x_2355_; 
v___x_2351_ = lean_unbox(v_a_2327_);
lean_dec(v_a_2327_);
v_v_2352_ = lean_usize_to_uint32(v___x_2351_);
v___x_2353_ = l_System_Platform_numBits;
v___x_2354_ = lean_unsigned_to_nat(64u);
v___x_2355_ = lean_nat_dec_eq(v___x_2353_, v___x_2354_);
if (v___x_2355_ == 0)
{
uint32_t v___x_2356_; uint32_t v___x_2357_; uint32_t v___x_2358_; uint8_t v___x_2359_; 
v___x_2356_ = 1073741824;
v___x_2357_ = lean_uint32_land(v_v_2352_, v___x_2356_);
v___x_2358_ = 0;
v___x_2359_ = lean_uint32_dec_eq(v___x_2357_, v___x_2358_);
if (v___x_2359_ == 0)
{
uint32_t v___x_2360_; uint32_t v___x_2361_; 
v___x_2360_ = 2147483648;
v___x_2361_ = lean_uint32_lor(v_v_2352_, v___x_2360_);
v___y_2334_ = v___x_2361_;
goto v___jp_2333_;
}
else
{
v___y_2334_ = v_v_2352_;
goto v___jp_2333_;
}
}
else
{
v___y_2334_ = v_v_2352_;
goto v___jp_2333_;
}
}
v___jp_2328_:
{
uint64_t v___x_2330_; uint64_t v___x_2331_; uint64_t v___x_2332_; 
v___x_2330_ = 0ULL;
v___x_2331_ = l_Nat_Big_low64(v_mag_2329_);
lean_dec_ref(v_mag_2329_);
v___x_2332_ = lean_uint64_sub(v___x_2330_, v___x_2331_);
return v___x_2332_;
}
v___jp_2333_:
{
uint64_t v___x_2335_; lean_object* v___x_2336_; uint64_t v___x_2337_; uint8_t v___x_2338_; 
v___x_2335_ = lean_int32_to_int64(v___y_2334_);
v___x_2336_ = lean_unsigned_to_nat(0u);
v___x_2337_ = lean_int64_of_nat(v___x_2336_);
v___x_2338_ = lean_int64_dec_lt(v___x_2335_, v___x_2337_);
if (v___x_2338_ == 0)
{
lean_object* v___x_2339_; uint64_t v___x_2340_; 
v___x_2339_ = l_Nat_Big_ofUInt64(v___x_2335_);
v___x_2340_ = l_Nat_Big_low64(v___x_2339_);
lean_dec_ref(v___x_2339_);
return v___x_2340_;
}
else
{
uint64_t v___x_2341_; uint64_t v___x_2342_; lean_object* v___x_2343_; 
v___x_2341_ = 0ULL;
v___x_2342_ = lean_uint64_sub(v___x_2341_, v___x_2335_);
v___x_2343_ = l_Nat_Big_ofUInt64(v___x_2342_);
v_mag_2329_ = v___x_2343_;
goto v___jp_2328_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_int64OfBigInt___boxed(lean_object* v_a_2362_){
_start:
{
uint64_t v_res_2363_; lean_object* v_r_2364_; 
v_res_2363_ = lean_bignum_int64_of_big_int(v_a_2362_);
v_r_2364_ = lean_box_uint64(v_res_2363_);
return v_r_2364_;
}
}
LEAN_EXPORT size_t lean_bignum_isize_of_big_int(lean_object* v_a_2365_){
_start:
{
lean_object* v_mag_2367_; uint32_t v___y_2373_; uint8_t v___x_2384_; 
v___x_2384_ = lean_is_scalar(v_a_2365_);
if (v___x_2384_ == 0)
{
size_t v___x_2385_; size_t v___x_2386_; size_t v___x_2387_; size_t v___x_2388_; uint8_t v___x_2389_; 
v___x_2385_ = lean_sarray_size(v_a_2365_);
v___x_2386_ = ((size_t)7ULL);
v___x_2387_ = lean_usize_land(v___x_2385_, v___x_2386_);
v___x_2388_ = ((size_t)1ULL);
v___x_2389_ = lean_usize_dec_eq(v___x_2387_, v___x_2388_);
if (v___x_2389_ == 0)
{
uint64_t v___x_2390_; size_t v___x_2391_; 
v___x_2390_ = l_Nat_Big_low64(v_a_2365_);
lean_dec(v_a_2365_);
v___x_2391_ = lean_uint64_to_usize(v___x_2390_);
return v___x_2391_;
}
else
{
v_mag_2367_ = v_a_2365_;
goto v___jp_2366_;
}
}
else
{
size_t v___x_2392_; uint32_t v_v_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; uint8_t v___x_2396_; 
v___x_2392_ = lean_unbox(v_a_2365_);
lean_dec(v_a_2365_);
v_v_2393_ = lean_usize_to_uint32(v___x_2392_);
v___x_2394_ = l_System_Platform_numBits;
v___x_2395_ = lean_unsigned_to_nat(64u);
v___x_2396_ = lean_nat_dec_eq(v___x_2394_, v___x_2395_);
if (v___x_2396_ == 0)
{
uint32_t v___x_2397_; uint32_t v___x_2398_; uint32_t v___x_2399_; uint8_t v___x_2400_; 
v___x_2397_ = 1073741824;
v___x_2398_ = lean_uint32_land(v_v_2393_, v___x_2397_);
v___x_2399_ = 0;
v___x_2400_ = lean_uint32_dec_eq(v___x_2398_, v___x_2399_);
if (v___x_2400_ == 0)
{
uint32_t v___x_2401_; uint32_t v___x_2402_; 
v___x_2401_ = 2147483648;
v___x_2402_ = lean_uint32_lor(v_v_2393_, v___x_2401_);
v___y_2373_ = v___x_2402_;
goto v___jp_2372_;
}
else
{
v___y_2373_ = v_v_2393_;
goto v___jp_2372_;
}
}
else
{
v___y_2373_ = v_v_2393_;
goto v___jp_2372_;
}
}
v___jp_2366_:
{
uint64_t v___x_2368_; uint64_t v___x_2369_; uint64_t v___x_2370_; size_t v___x_2371_; 
v___x_2368_ = 0ULL;
v___x_2369_ = l_Nat_Big_low64(v_mag_2367_);
lean_dec_ref(v_mag_2367_);
v___x_2370_ = lean_uint64_sub(v___x_2368_, v___x_2369_);
v___x_2371_ = lean_uint64_to_usize(v___x_2370_);
return v___x_2371_;
}
v___jp_2372_:
{
uint64_t v___x_2374_; lean_object* v___x_2375_; uint64_t v___x_2376_; uint8_t v___x_2377_; 
v___x_2374_ = lean_int32_to_int64(v___y_2373_);
v___x_2375_ = lean_unsigned_to_nat(0u);
v___x_2376_ = lean_int64_of_nat(v___x_2375_);
v___x_2377_ = lean_int64_dec_lt(v___x_2374_, v___x_2376_);
if (v___x_2377_ == 0)
{
lean_object* v___x_2378_; uint64_t v___x_2379_; size_t v___x_2380_; 
v___x_2378_ = l_Nat_Big_ofUInt64(v___x_2374_);
v___x_2379_ = l_Nat_Big_low64(v___x_2378_);
lean_dec_ref(v___x_2378_);
v___x_2380_ = lean_uint64_to_usize(v___x_2379_);
return v___x_2380_;
}
else
{
uint64_t v___x_2381_; uint64_t v___x_2382_; lean_object* v___x_2383_; 
v___x_2381_ = 0ULL;
v___x_2382_ = lean_uint64_sub(v___x_2381_, v___x_2374_);
v___x_2383_ = l_Nat_Big_ofUInt64(v___x_2382_);
v_mag_2367_ = v___x_2383_;
goto v___jp_2366_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_Runtime_isizeOfBigInt___boxed(lean_object* v_a_2403_){
_start:
{
size_t v_res_2404_; lean_object* v_r_2405_; 
v_res_2404_ = lean_bignum_isize_of_big_int(v_a_2403_);
v_r_2405_ = lean_box_usize(v_res_2404_);
return v_r_2405_;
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
