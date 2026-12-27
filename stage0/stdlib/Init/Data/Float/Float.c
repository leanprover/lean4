// Lean compiler output
// Module: Init.Data.Float.Float
// Imports: public import Init.Data.ToString.Basic public import Init.Data.Float.Model.Float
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
uint8_t lean_uint64_dec_le(uint64_t, uint64_t);
extern uint64_t l_Float_Model_nan;
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
extern uint64_t l_Float_Model_inf;
uint64_t lean_float_to_bits(double);
LEAN_EXPORT lean_object* l_Float_toModel___boxed(lean_object*);
double lean_float_of_bits(uint64_t);
LEAN_EXPORT lean_object* l_Float_ofModel___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqFloat_decEq(double, double);
LEAN_EXPORT lean_object* l_instDecidableEqFloat_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqFloat(double, double);
LEAN_EXPORT lean_object* l_instDecidableEqFloat___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Float_nan___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Float_nan___closed__0;
LEAN_EXPORT double l_Float_nan;
static lean_once_cell_t l_Float_inf___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Float_inf___closed__0;
LEAN_EXPORT double l_Float_inf;
double lean_float_add(double, double);
LEAN_EXPORT lean_object* l_Float_add___boxed(lean_object*, lean_object*);
double lean_float_sub(double, double);
LEAN_EXPORT lean_object* l_Float_sub___boxed(lean_object*, lean_object*);
double lean_float_mul(double, double);
LEAN_EXPORT lean_object* l_Float_mul___boxed(lean_object*, lean_object*);
double lean_float_div(double, double);
LEAN_EXPORT lean_object* l_Float_div___boxed(lean_object*, lean_object*);
double lean_float_negate(double);
LEAN_EXPORT lean_object* l_Float_neg___boxed(lean_object*);
uint8_t lean_float_decLt(double, double);
LEAN_EXPORT lean_object* l_Float_lt___boxed(lean_object*, lean_object*);
uint8_t lean_float_decLe(double, double);
LEAN_EXPORT lean_object* l_Float_le___boxed(lean_object*, lean_object*);
double lean_float_of_bits(uint64_t);
LEAN_EXPORT lean_object* l_Float_ofBits___boxed(lean_object*);
uint64_t lean_float_to_bits(double);
LEAN_EXPORT lean_object* l_Float_toBits___boxed(lean_object*);
static const lean_closure_object l_instAddFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instAddFloat___closed__0 = (const lean_object*)&l_instAddFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instAddFloat = (const lean_object*)&l_instAddFloat___closed__0_value;
static const lean_closure_object l_instSubFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_sub___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSubFloat___closed__0 = (const lean_object*)&l_instSubFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instSubFloat = (const lean_object*)&l_instSubFloat___closed__0_value;
static const lean_closure_object l_instMulFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_mul___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMulFloat___closed__0 = (const lean_object*)&l_instMulFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instMulFloat = (const lean_object*)&l_instMulFloat___closed__0_value;
static const lean_closure_object l_instDivFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_div___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instDivFloat___closed__0 = (const lean_object*)&l_instDivFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instDivFloat = (const lean_object*)&l_instDivFloat___closed__0_value;
static const lean_closure_object l_instNegFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_neg___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instNegFloat___closed__0 = (const lean_object*)&l_instNegFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instNegFloat = (const lean_object*)&l_instNegFloat___closed__0_value;
LEAN_EXPORT lean_object* l_instLTFloat;
LEAN_EXPORT lean_object* l_instLEFloat;
uint8_t lean_float_beq(double, double);
LEAN_EXPORT lean_object* l_Float_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instBEqFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instBEqFloat___closed__0 = (const lean_object*)&l_instBEqFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instBEqFloat = (const lean_object*)&l_instBEqFloat___closed__0_value;
uint8_t lean_float_decLt(double, double);
LEAN_EXPORT lean_object* l_Float_decLt___boxed(lean_object*, lean_object*);
uint8_t lean_float_decLe(double, double);
LEAN_EXPORT lean_object* l_Float_decLe___boxed(lean_object*, lean_object*);
lean_object* lean_float_to_string(double);
LEAN_EXPORT lean_object* l_Float_toString___boxed(lean_object*);
uint8_t lean_float_to_uint8(double);
LEAN_EXPORT lean_object* l_Float_toUInt8___boxed(lean_object*);
uint16_t lean_float_to_uint16(double);
LEAN_EXPORT lean_object* l_Float_toUInt16___boxed(lean_object*);
uint32_t lean_float_to_uint32(double);
LEAN_EXPORT lean_object* l_Float_toUInt32___boxed(lean_object*);
uint64_t lean_float_to_uint64(double);
LEAN_EXPORT lean_object* l_Float_toUInt64___boxed(lean_object*);
size_t lean_float_to_usize(double);
LEAN_EXPORT lean_object* l_Float_toUSize___boxed(lean_object*);
uint8_t lean_float_isnan(double);
LEAN_EXPORT lean_object* l_Float_isNaN___boxed(lean_object*);
uint8_t lean_float_isfinite(double);
LEAN_EXPORT lean_object* l_Float_isFinite___boxed(lean_object*);
uint8_t lean_float_isinf(double);
LEAN_EXPORT lean_object* l_Float_isInf___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Float_signBit(double);
LEAN_EXPORT lean_object* l_Float_signBit___boxed(lean_object*);
lean_object* lean_float_frexp(double);
LEAN_EXPORT lean_object* l_Float_frExp___boxed(lean_object*);
static const lean_closure_object l_instToStringFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instToStringFloat___closed__0 = (const lean_object*)&l_instToStringFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instToStringFloat = (const lean_object*)&l_instToStringFloat___closed__0_value;
double lean_uint8_to_float(uint8_t);
LEAN_EXPORT lean_object* l_UInt8_toFloat___boxed(lean_object*);
double lean_uint16_to_float(uint16_t);
LEAN_EXPORT lean_object* l_UInt16_toFloat___boxed(lean_object*);
double lean_uint32_to_float(uint32_t);
LEAN_EXPORT lean_object* l_UInt32_toFloat___boxed(lean_object*);
double lean_uint64_to_float(uint64_t);
LEAN_EXPORT lean_object* l_UInt64_toFloat___boxed(lean_object*);
double lean_usize_to_float(size_t);
LEAN_EXPORT lean_object* l_USize_toFloat___boxed(lean_object*);
static lean_once_cell_t l_instInhabitedFloat___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_instInhabitedFloat___closed__0;
LEAN_EXPORT double l_instInhabitedFloat;
LEAN_EXPORT lean_object* l_Float_repr(double, lean_object*);
LEAN_EXPORT lean_object* l_Float_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instReprFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instReprFloat___closed__0 = (const lean_object*)&l_instReprFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instReprFloat = (const lean_object*)&l_instReprFloat___closed__0_value;
LEAN_EXPORT lean_object* l_instReprAtomFloat;
double sin(double);
LEAN_EXPORT lean_object* l_Float_sin___boxed(lean_object*);
double cos(double);
LEAN_EXPORT lean_object* l_Float_cos___boxed(lean_object*);
double tan(double);
LEAN_EXPORT lean_object* l_Float_tan___boxed(lean_object*);
double asin(double);
LEAN_EXPORT lean_object* l_Float_asin___boxed(lean_object*);
double acos(double);
LEAN_EXPORT lean_object* l_Float_acos___boxed(lean_object*);
double atan(double);
LEAN_EXPORT lean_object* l_Float_atan___boxed(lean_object*);
double atan2(double, double);
LEAN_EXPORT lean_object* l_Float_atan2___boxed(lean_object*, lean_object*);
double sinh(double);
LEAN_EXPORT lean_object* l_Float_sinh___boxed(lean_object*);
double cosh(double);
LEAN_EXPORT lean_object* l_Float_cosh___boxed(lean_object*);
double tanh(double);
LEAN_EXPORT lean_object* l_Float_tanh___boxed(lean_object*);
double asinh(double);
LEAN_EXPORT lean_object* l_Float_asinh___boxed(lean_object*);
double acosh(double);
LEAN_EXPORT lean_object* l_Float_acosh___boxed(lean_object*);
double atanh(double);
LEAN_EXPORT lean_object* l_Float_atanh___boxed(lean_object*);
double exp(double);
LEAN_EXPORT lean_object* l_Float_exp___boxed(lean_object*);
double expm1(double);
LEAN_EXPORT lean_object* l_Float_expm1___boxed(lean_object*);
double exp2(double);
LEAN_EXPORT lean_object* l_Float_exp2___boxed(lean_object*);
double log(double);
LEAN_EXPORT lean_object* l_Float_log___boxed(lean_object*);
double log2(double);
LEAN_EXPORT lean_object* l_Float_log2___boxed(lean_object*);
double log10(double);
LEAN_EXPORT lean_object* l_Float_log10___boxed(lean_object*);
double log1p(double);
LEAN_EXPORT lean_object* l_Float_log1p___boxed(lean_object*);
double pow(double, double);
LEAN_EXPORT lean_object* l_Float_pow___boxed(lean_object*, lean_object*);
double sqrt(double);
LEAN_EXPORT lean_object* l_Float_sqrt___boxed(lean_object*);
double fma(double, double, double);
LEAN_EXPORT lean_object* l_Float_fma___boxed(lean_object*, lean_object*, lean_object*);
double cbrt(double);
LEAN_EXPORT lean_object* l_Float_cbrt___boxed(lean_object*);
double hypot(double, double);
LEAN_EXPORT lean_object* l_Float_hypot___boxed(lean_object*, lean_object*);
double erf(double);
LEAN_EXPORT lean_object* l_Float_erf___boxed(lean_object*);
double erfc(double);
LEAN_EXPORT lean_object* l_Float_erfc___boxed(lean_object*);
double tgamma(double);
LEAN_EXPORT lean_object* l_Float_gamma___boxed(lean_object*);
double ceil(double);
LEAN_EXPORT lean_object* l_Float_ceil___boxed(lean_object*);
double floor(double);
LEAN_EXPORT lean_object* l_Float_floor___boxed(lean_object*);
double trunc(double);
LEAN_EXPORT lean_object* l_Float_trunc___boxed(lean_object*);
double round(double);
LEAN_EXPORT lean_object* l_Float_round___boxed(lean_object*);
double fmod(double, double);
LEAN_EXPORT lean_object* l_Float_fmod___boxed(lean_object*, lean_object*);
double remainder(double, double);
LEAN_EXPORT lean_object* l_Float_remainder___boxed(lean_object*, lean_object*);
double nextafter(double, double);
LEAN_EXPORT lean_object* l_Float_nextAfter___boxed(lean_object*, lean_object*);
double fabs(double);
LEAN_EXPORT lean_object* l_Float_abs___boxed(lean_object*);
LEAN_EXPORT double l_Float_copySign(double, double);
LEAN_EXPORT lean_object* l_Float_copySign___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instHomogeneousPowFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_pow___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instHomogeneousPowFloat___closed__0 = (const lean_object*)&l_instHomogeneousPowFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instHomogeneousPowFloat = (const lean_object*)&l_instHomogeneousPowFloat___closed__0_value;
double lean_float_minimum(double, double);
LEAN_EXPORT lean_object* l_Float_minimum___boxed(lean_object*, lean_object*);
double lean_float_minimum_number(double, double);
LEAN_EXPORT lean_object* l_Float_minimumNumber___boxed(lean_object*, lean_object*);
double lean_float_maximum(double, double);
LEAN_EXPORT lean_object* l_Float_maximum___boxed(lean_object*, lean_object*);
double lean_float_maximum_number(double, double);
LEAN_EXPORT lean_object* l_Float_maximumNumber___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instMinFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_minimum___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMinFloat___closed__0 = (const lean_object*)&l_instMinFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instMinFloat = (const lean_object*)&l_instMinFloat___closed__0_value;
static const lean_closure_object l_instMaxFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_maximum___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMaxFloat___closed__0 = (const lean_object*)&l_instMaxFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instMaxFloat = (const lean_object*)&l_instMaxFloat___closed__0_value;
double lean_float_scaleb(double, lean_object*);
LEAN_EXPORT lean_object* l_Float_scaleB___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Float_toModel___boxed(lean_object* v_self_2_){
_start:
{
double v_self_boxed_3_; uint64_t v_res_4_; lean_object* v_r_5_; 
v_self_boxed_3_ = lean_unbox_float(v_self_2_);
lean_dec_ref(v_self_2_);
v_res_4_ = lean_float_to_bits(v_self_boxed_3_);
v_r_5_ = lean_box_uint64(v_res_4_);
return v_r_5_;
}
}
LEAN_EXPORT lean_object* l_Float_ofModel___boxed(lean_object* v_toModel_7_){
_start:
{
uint64_t v_toModel_boxed_8_; double v_res_9_; lean_object* v_r_10_; 
v_toModel_boxed_8_ = lean_unbox_uint64(v_toModel_7_);
lean_dec_ref(v_toModel_7_);
v_res_9_ = lean_float_of_bits(v_toModel_boxed_8_);
v_r_10_ = lean_box_float(v_res_9_);
return v_r_10_;
}
}
LEAN_EXPORT uint8_t l_instDecidableEqFloat_decEq(double v_x_11_, double v_x_12_){
_start:
{
uint64_t v_toModel_13_; uint64_t v_toModel_14_; uint8_t v___x_15_; 
v_toModel_13_ = lean_float_to_bits(v_x_11_);
v_toModel_14_ = lean_float_to_bits(v_x_12_);
v___x_15_ = lean_uint64_dec_eq(v_toModel_13_, v_toModel_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_instDecidableEqFloat_decEq___boxed(lean_object* v_x_16_, lean_object* v_x_17_){
_start:
{
double v_x_31__boxed_18_; double v_x_32__boxed_19_; uint8_t v_res_20_; lean_object* v_r_21_; 
v_x_31__boxed_18_ = lean_unbox_float(v_x_16_);
lean_dec_ref(v_x_16_);
v_x_32__boxed_19_ = lean_unbox_float(v_x_17_);
lean_dec_ref(v_x_17_);
v_res_20_ = l_instDecidableEqFloat_decEq(v_x_31__boxed_18_, v_x_32__boxed_19_);
v_r_21_ = lean_box(v_res_20_);
return v_r_21_;
}
}
LEAN_EXPORT uint8_t l_instDecidableEqFloat(double v_x_22_, double v_x_23_){
_start:
{
uint8_t v___x_24_; 
v___x_24_ = l_instDecidableEqFloat_decEq(v_x_22_, v_x_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_instDecidableEqFloat___boxed(lean_object* v_x_25_, lean_object* v_x_26_){
_start:
{
double v_x_5__boxed_27_; double v_x_6__boxed_28_; uint8_t v_res_29_; lean_object* v_r_30_; 
v_x_5__boxed_27_ = lean_unbox_float(v_x_25_);
lean_dec_ref(v_x_25_);
v_x_6__boxed_28_ = lean_unbox_float(v_x_26_);
lean_dec_ref(v_x_26_);
v_res_29_ = l_instDecidableEqFloat(v_x_5__boxed_27_, v_x_6__boxed_28_);
v_r_30_ = lean_box(v_res_29_);
return v_r_30_;
}
}
static double _init_l_Float_nan___closed__0(void){
_start:
{
uint64_t v___x_31_; double v___x_32_; 
v___x_31_ = l_Float_Model_nan;
v___x_32_ = lean_float_of_bits(v___x_31_);
return v___x_32_;
}
}
static double _init_l_Float_nan(void){
_start:
{
double v___x_33_; 
v___x_33_ = lean_float_once(&l_Float_nan___closed__0, &l_Float_nan___closed__0_once, _init_l_Float_nan___closed__0);
return v___x_33_;
}
}
static double _init_l_Float_inf___closed__0(void){
_start:
{
uint64_t v___x_34_; double v___x_35_; 
v___x_34_ = l_Float_Model_inf;
v___x_35_ = lean_float_of_bits(v___x_34_);
return v___x_35_;
}
}
static double _init_l_Float_inf(void){
_start:
{
double v___x_36_; 
v___x_36_ = lean_float_once(&l_Float_inf___closed__0, &l_Float_inf___closed__0_once, _init_l_Float_inf___closed__0);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Float_add___boxed(lean_object* v_a_00___x40___internal___hyg_39_, lean_object* v_a_00___x40___internal___hyg_40_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_41_; double v_a_00___x40___internal___hyg_2__boxed_42_; double v_res_43_; lean_object* v_r_44_; 
v_a_00___x40___internal___hyg_1__boxed_41_ = lean_unbox_float(v_a_00___x40___internal___hyg_39_);
lean_dec_ref(v_a_00___x40___internal___hyg_39_);
v_a_00___x40___internal___hyg_2__boxed_42_ = lean_unbox_float(v_a_00___x40___internal___hyg_40_);
lean_dec_ref(v_a_00___x40___internal___hyg_40_);
v_res_43_ = lean_float_add(v_a_00___x40___internal___hyg_1__boxed_41_, v_a_00___x40___internal___hyg_2__boxed_42_);
v_r_44_ = lean_box_float(v_res_43_);
return v_r_44_;
}
}
LEAN_EXPORT lean_object* l_Float_sub___boxed(lean_object* v_a_00___x40___internal___hyg_47_, lean_object* v_a_00___x40___internal___hyg_48_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_49_; double v_a_00___x40___internal___hyg_2__boxed_50_; double v_res_51_; lean_object* v_r_52_; 
v_a_00___x40___internal___hyg_1__boxed_49_ = lean_unbox_float(v_a_00___x40___internal___hyg_47_);
lean_dec_ref(v_a_00___x40___internal___hyg_47_);
v_a_00___x40___internal___hyg_2__boxed_50_ = lean_unbox_float(v_a_00___x40___internal___hyg_48_);
lean_dec_ref(v_a_00___x40___internal___hyg_48_);
v_res_51_ = lean_float_sub(v_a_00___x40___internal___hyg_1__boxed_49_, v_a_00___x40___internal___hyg_2__boxed_50_);
v_r_52_ = lean_box_float(v_res_51_);
return v_r_52_;
}
}
LEAN_EXPORT lean_object* l_Float_mul___boxed(lean_object* v_a_00___x40___internal___hyg_55_, lean_object* v_a_00___x40___internal___hyg_56_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_57_; double v_a_00___x40___internal___hyg_2__boxed_58_; double v_res_59_; lean_object* v_r_60_; 
v_a_00___x40___internal___hyg_1__boxed_57_ = lean_unbox_float(v_a_00___x40___internal___hyg_55_);
lean_dec_ref(v_a_00___x40___internal___hyg_55_);
v_a_00___x40___internal___hyg_2__boxed_58_ = lean_unbox_float(v_a_00___x40___internal___hyg_56_);
lean_dec_ref(v_a_00___x40___internal___hyg_56_);
v_res_59_ = lean_float_mul(v_a_00___x40___internal___hyg_1__boxed_57_, v_a_00___x40___internal___hyg_2__boxed_58_);
v_r_60_ = lean_box_float(v_res_59_);
return v_r_60_;
}
}
LEAN_EXPORT lean_object* l_Float_div___boxed(lean_object* v_a_00___x40___internal___hyg_63_, lean_object* v_a_00___x40___internal___hyg_64_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_65_; double v_a_00___x40___internal___hyg_2__boxed_66_; double v_res_67_; lean_object* v_r_68_; 
v_a_00___x40___internal___hyg_1__boxed_65_ = lean_unbox_float(v_a_00___x40___internal___hyg_63_);
lean_dec_ref(v_a_00___x40___internal___hyg_63_);
v_a_00___x40___internal___hyg_2__boxed_66_ = lean_unbox_float(v_a_00___x40___internal___hyg_64_);
lean_dec_ref(v_a_00___x40___internal___hyg_64_);
v_res_67_ = lean_float_div(v_a_00___x40___internal___hyg_1__boxed_65_, v_a_00___x40___internal___hyg_2__boxed_66_);
v_r_68_ = lean_box_float(v_res_67_);
return v_r_68_;
}
}
LEAN_EXPORT lean_object* l_Float_neg___boxed(lean_object* v_a_00___x40___internal___hyg_70_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_71_; double v_res_72_; lean_object* v_r_73_; 
v_a_00___x40___internal___hyg_1__boxed_71_ = lean_unbox_float(v_a_00___x40___internal___hyg_70_);
lean_dec_ref(v_a_00___x40___internal___hyg_70_);
v_res_72_ = lean_float_negate(v_a_00___x40___internal___hyg_1__boxed_71_);
v_r_73_ = lean_box_float(v_res_72_);
return v_r_73_;
}
}
LEAN_EXPORT lean_object* l_Float_lt___boxed(lean_object* v_a_00___x40___internal___hyg_76_, lean_object* v_a_00___x40___internal___hyg_77_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_78_; double v_a_00___x40___internal___hyg_2__boxed_79_; uint8_t v_res_80_; lean_object* v_r_81_; 
v_a_00___x40___internal___hyg_1__boxed_78_ = lean_unbox_float(v_a_00___x40___internal___hyg_76_);
lean_dec_ref(v_a_00___x40___internal___hyg_76_);
v_a_00___x40___internal___hyg_2__boxed_79_ = lean_unbox_float(v_a_00___x40___internal___hyg_77_);
lean_dec_ref(v_a_00___x40___internal___hyg_77_);
v_res_80_ = lean_float_decLt(v_a_00___x40___internal___hyg_1__boxed_78_, v_a_00___x40___internal___hyg_2__boxed_79_);
v_r_81_ = lean_box(v_res_80_);
return v_r_81_;
}
}
LEAN_EXPORT lean_object* l_Float_le___boxed(lean_object* v_a_00___x40___internal___hyg_84_, lean_object* v_a_00___x40___internal___hyg_85_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_86_; double v_a_00___x40___internal___hyg_2__boxed_87_; uint8_t v_res_88_; lean_object* v_r_89_; 
v_a_00___x40___internal___hyg_1__boxed_86_ = lean_unbox_float(v_a_00___x40___internal___hyg_84_);
lean_dec_ref(v_a_00___x40___internal___hyg_84_);
v_a_00___x40___internal___hyg_2__boxed_87_ = lean_unbox_float(v_a_00___x40___internal___hyg_85_);
lean_dec_ref(v_a_00___x40___internal___hyg_85_);
v_res_88_ = lean_float_decLe(v_a_00___x40___internal___hyg_1__boxed_86_, v_a_00___x40___internal___hyg_2__boxed_87_);
v_r_89_ = lean_box(v_res_88_);
return v_r_89_;
}
}
LEAN_EXPORT lean_object* l_Float_ofBits___boxed(lean_object* v_a_00___x40___internal___hyg_91_){
_start:
{
uint64_t v_a_00___x40___internal___hyg_1__boxed_92_; double v_res_93_; lean_object* v_r_94_; 
v_a_00___x40___internal___hyg_1__boxed_92_ = lean_unbox_uint64(v_a_00___x40___internal___hyg_91_);
lean_dec_ref(v_a_00___x40___internal___hyg_91_);
v_res_93_ = lean_float_of_bits(v_a_00___x40___internal___hyg_1__boxed_92_);
v_r_94_ = lean_box_float(v_res_93_);
return v_r_94_;
}
}
LEAN_EXPORT lean_object* l_Float_toBits___boxed(lean_object* v_a_00___x40___internal___hyg_96_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_97_; uint64_t v_res_98_; lean_object* v_r_99_; 
v_a_00___x40___internal___hyg_1__boxed_97_ = lean_unbox_float(v_a_00___x40___internal___hyg_96_);
lean_dec_ref(v_a_00___x40___internal___hyg_96_);
v_res_98_ = lean_float_to_bits(v_a_00___x40___internal___hyg_1__boxed_97_);
v_r_99_ = lean_box_uint64(v_res_98_);
return v_r_99_;
}
}
static lean_object* _init_l_instLTFloat(void){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = lean_box(0);
return v___x_110_;
}
}
static lean_object* _init_l_instLEFloat(void){
_start:
{
lean_object* v___x_111_; 
v___x_111_ = lean_box(0);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_Float_beq___boxed(lean_object* v_a_114_, lean_object* v_b_115_){
_start:
{
double v_a_boxed_116_; double v_b_boxed_117_; uint8_t v_res_118_; lean_object* v_r_119_; 
v_a_boxed_116_ = lean_unbox_float(v_a_114_);
lean_dec_ref(v_a_114_);
v_b_boxed_117_ = lean_unbox_float(v_b_115_);
lean_dec_ref(v_b_115_);
v_res_118_ = lean_float_beq(v_a_boxed_116_, v_b_boxed_117_);
v_r_119_ = lean_box(v_res_118_);
return v_r_119_;
}
}
LEAN_EXPORT lean_object* l_Float_decLt___boxed(lean_object* v_a_124_, lean_object* v_b_125_){
_start:
{
double v_a_boxed_126_; double v_b_boxed_127_; uint8_t v_res_128_; lean_object* v_r_129_; 
v_a_boxed_126_ = lean_unbox_float(v_a_124_);
lean_dec_ref(v_a_124_);
v_b_boxed_127_ = lean_unbox_float(v_b_125_);
lean_dec_ref(v_b_125_);
v_res_128_ = lean_float_decLt(v_a_boxed_126_, v_b_boxed_127_);
v_r_129_ = lean_box(v_res_128_);
return v_r_129_;
}
}
LEAN_EXPORT lean_object* l_Float_decLe___boxed(lean_object* v_a_132_, lean_object* v_b_133_){
_start:
{
double v_a_boxed_134_; double v_b_boxed_135_; uint8_t v_res_136_; lean_object* v_r_137_; 
v_a_boxed_134_ = lean_unbox_float(v_a_132_);
lean_dec_ref(v_a_132_);
v_b_boxed_135_ = lean_unbox_float(v_b_133_);
lean_dec_ref(v_b_133_);
v_res_136_ = lean_float_decLe(v_a_boxed_134_, v_b_boxed_135_);
v_r_137_ = lean_box(v_res_136_);
return v_r_137_;
}
}
LEAN_EXPORT lean_object* l_Float_toString___boxed(lean_object* v_a_00___x40___internal___hyg_139_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_140_; lean_object* v_res_141_; 
v_a_00___x40___internal___hyg_1__boxed_140_ = lean_unbox_float(v_a_00___x40___internal___hyg_139_);
lean_dec_ref(v_a_00___x40___internal___hyg_139_);
v_res_141_ = lean_float_to_string(v_a_00___x40___internal___hyg_1__boxed_140_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_Float_toUInt8___boxed(lean_object* v_a_00___x40___internal___hyg_143_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_144_; uint8_t v_res_145_; lean_object* v_r_146_; 
v_a_00___x40___internal___hyg_1__boxed_144_ = lean_unbox_float(v_a_00___x40___internal___hyg_143_);
lean_dec_ref(v_a_00___x40___internal___hyg_143_);
v_res_145_ = lean_float_to_uint8(v_a_00___x40___internal___hyg_1__boxed_144_);
v_r_146_ = lean_box(v_res_145_);
return v_r_146_;
}
}
LEAN_EXPORT lean_object* l_Float_toUInt16___boxed(lean_object* v_a_00___x40___internal___hyg_148_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_149_; uint16_t v_res_150_; lean_object* v_r_151_; 
v_a_00___x40___internal___hyg_1__boxed_149_ = lean_unbox_float(v_a_00___x40___internal___hyg_148_);
lean_dec_ref(v_a_00___x40___internal___hyg_148_);
v_res_150_ = lean_float_to_uint16(v_a_00___x40___internal___hyg_1__boxed_149_);
v_r_151_ = lean_box(v_res_150_);
return v_r_151_;
}
}
LEAN_EXPORT lean_object* l_Float_toUInt32___boxed(lean_object* v_a_00___x40___internal___hyg_153_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_154_; uint32_t v_res_155_; lean_object* v_r_156_; 
v_a_00___x40___internal___hyg_1__boxed_154_ = lean_unbox_float(v_a_00___x40___internal___hyg_153_);
lean_dec_ref(v_a_00___x40___internal___hyg_153_);
v_res_155_ = lean_float_to_uint32(v_a_00___x40___internal___hyg_1__boxed_154_);
v_r_156_ = lean_box_uint32(v_res_155_);
return v_r_156_;
}
}
LEAN_EXPORT lean_object* l_Float_toUInt64___boxed(lean_object* v_a_00___x40___internal___hyg_158_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_159_; uint64_t v_res_160_; lean_object* v_r_161_; 
v_a_00___x40___internal___hyg_1__boxed_159_ = lean_unbox_float(v_a_00___x40___internal___hyg_158_);
lean_dec_ref(v_a_00___x40___internal___hyg_158_);
v_res_160_ = lean_float_to_uint64(v_a_00___x40___internal___hyg_1__boxed_159_);
v_r_161_ = lean_box_uint64(v_res_160_);
return v_r_161_;
}
}
LEAN_EXPORT lean_object* l_Float_toUSize___boxed(lean_object* v_a_00___x40___internal___hyg_163_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_164_; size_t v_res_165_; lean_object* v_r_166_; 
v_a_00___x40___internal___hyg_1__boxed_164_ = lean_unbox_float(v_a_00___x40___internal___hyg_163_);
lean_dec_ref(v_a_00___x40___internal___hyg_163_);
v_res_165_ = lean_float_to_usize(v_a_00___x40___internal___hyg_1__boxed_164_);
v_r_166_ = lean_box_usize(v_res_165_);
return v_r_166_;
}
}
LEAN_EXPORT lean_object* l_Float_isNaN___boxed(lean_object* v_a_00___x40___internal___hyg_168_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_169_; uint8_t v_res_170_; lean_object* v_r_171_; 
v_a_00___x40___internal___hyg_1__boxed_169_ = lean_unbox_float(v_a_00___x40___internal___hyg_168_);
lean_dec_ref(v_a_00___x40___internal___hyg_168_);
v_res_170_ = lean_float_isnan(v_a_00___x40___internal___hyg_1__boxed_169_);
v_r_171_ = lean_box(v_res_170_);
return v_r_171_;
}
}
LEAN_EXPORT lean_object* l_Float_isFinite___boxed(lean_object* v_a_00___x40___internal___hyg_173_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_174_; uint8_t v_res_175_; lean_object* v_r_176_; 
v_a_00___x40___internal___hyg_1__boxed_174_ = lean_unbox_float(v_a_00___x40___internal___hyg_173_);
lean_dec_ref(v_a_00___x40___internal___hyg_173_);
v_res_175_ = lean_float_isfinite(v_a_00___x40___internal___hyg_1__boxed_174_);
v_r_176_ = lean_box(v_res_175_);
return v_r_176_;
}
}
LEAN_EXPORT lean_object* l_Float_isInf___boxed(lean_object* v_a_00___x40___internal___hyg_178_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_179_; uint8_t v_res_180_; lean_object* v_r_181_; 
v_a_00___x40___internal___hyg_1__boxed_179_ = lean_unbox_float(v_a_00___x40___internal___hyg_178_);
lean_dec_ref(v_a_00___x40___internal___hyg_178_);
v_res_180_ = lean_float_isinf(v_a_00___x40___internal___hyg_1__boxed_179_);
v_r_181_ = lean_box(v_res_180_);
return v_r_181_;
}
}
LEAN_EXPORT uint8_t l_Float_signBit(double v_x_182_){
_start:
{
uint64_t v___x_183_; uint64_t v___x_184_; uint8_t v___x_185_; 
v___x_183_ = 9223372036854775808ULL;
v___x_184_ = lean_float_to_bits(v_x_182_);
v___x_185_ = lean_uint64_dec_le(v___x_183_, v___x_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Float_signBit___boxed(lean_object* v_x_186_){
_start:
{
double v_x_boxed_187_; uint8_t v_res_188_; lean_object* v_r_189_; 
v_x_boxed_187_ = lean_unbox_float(v_x_186_);
lean_dec_ref(v_x_186_);
v_res_188_ = l_Float_signBit(v_x_boxed_187_);
v_r_189_ = lean_box(v_res_188_);
return v_r_189_;
}
}
LEAN_EXPORT lean_object* l_Float_frExp___boxed(lean_object* v_a_00___x40___internal___hyg_191_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_192_; lean_object* v_res_193_; 
v_a_00___x40___internal___hyg_1__boxed_192_ = lean_unbox_float(v_a_00___x40___internal___hyg_191_);
lean_dec_ref(v_a_00___x40___internal___hyg_191_);
v_res_193_ = lean_float_frexp(v_a_00___x40___internal___hyg_1__boxed_192_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_UInt8_toFloat___boxed(lean_object* v_n_197_){
_start:
{
uint8_t v_n_boxed_198_; double v_res_199_; lean_object* v_r_200_; 
v_n_boxed_198_ = lean_unbox(v_n_197_);
v_res_199_ = lean_uint8_to_float(v_n_boxed_198_);
v_r_200_ = lean_box_float(v_res_199_);
return v_r_200_;
}
}
LEAN_EXPORT lean_object* l_UInt16_toFloat___boxed(lean_object* v_n_202_){
_start:
{
uint16_t v_n_boxed_203_; double v_res_204_; lean_object* v_r_205_; 
v_n_boxed_203_ = lean_unbox(v_n_202_);
v_res_204_ = lean_uint16_to_float(v_n_boxed_203_);
v_r_205_ = lean_box_float(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT lean_object* l_UInt32_toFloat___boxed(lean_object* v_n_207_){
_start:
{
uint32_t v_n_boxed_208_; double v_res_209_; lean_object* v_r_210_; 
v_n_boxed_208_ = lean_unbox_uint32(v_n_207_);
lean_dec(v_n_207_);
v_res_209_ = lean_uint32_to_float(v_n_boxed_208_);
v_r_210_ = lean_box_float(v_res_209_);
return v_r_210_;
}
}
LEAN_EXPORT lean_object* l_UInt64_toFloat___boxed(lean_object* v_n_212_){
_start:
{
uint64_t v_n_boxed_213_; double v_res_214_; lean_object* v_r_215_; 
v_n_boxed_213_ = lean_unbox_uint64(v_n_212_);
lean_dec_ref(v_n_212_);
v_res_214_ = lean_uint64_to_float(v_n_boxed_213_);
v_r_215_ = lean_box_float(v_res_214_);
return v_r_215_;
}
}
LEAN_EXPORT lean_object* l_USize_toFloat___boxed(lean_object* v_n_217_){
_start:
{
size_t v_n_boxed_218_; double v_res_219_; lean_object* v_r_220_; 
v_n_boxed_218_ = lean_unbox_usize(v_n_217_);
lean_dec(v_n_217_);
v_res_219_ = lean_usize_to_float(v_n_boxed_218_);
v_r_220_ = lean_box_float(v_res_219_);
return v_r_220_;
}
}
static double _init_l_instInhabitedFloat___closed__0(void){
_start:
{
uint64_t v___x_221_; double v___x_222_; 
v___x_221_ = 0ULL;
v___x_222_ = lean_uint64_to_float(v___x_221_);
return v___x_222_;
}
}
static double _init_l_instInhabitedFloat(void){
_start:
{
double v___x_223_; 
v___x_223_ = lean_float_once(&l_instInhabitedFloat___closed__0, &l_instInhabitedFloat___closed__0_once, _init_l_instInhabitedFloat___closed__0);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Float_repr(double v_n_224_, lean_object* v_prec_225_){
_start:
{
double v___x_226_; uint8_t v___x_227_; 
v___x_226_ = lean_float_once(&l_instInhabitedFloat___closed__0, &l_instInhabitedFloat___closed__0_once, _init_l_instInhabitedFloat___closed__0);
v___x_227_ = lean_float_decLt(v_n_224_, v___x_226_);
if (v___x_227_ == 0)
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = lean_float_to_string(v_n_224_);
v___x_229_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_229_, 0, v___x_228_);
return v___x_229_;
}
else
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_230_ = lean_float_to_string(v_n_224_);
v___x_231_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_231_, 0, v___x_230_);
v___x_232_ = l_Repr_addAppParen(v___x_231_, v_prec_225_);
return v___x_232_;
}
}
}
LEAN_EXPORT lean_object* l_Float_repr___boxed(lean_object* v_n_233_, lean_object* v_prec_234_){
_start:
{
double v_n_boxed_235_; lean_object* v_res_236_; 
v_n_boxed_235_ = lean_unbox_float(v_n_233_);
lean_dec_ref(v_n_233_);
v_res_236_ = l_Float_repr(v_n_boxed_235_, v_prec_234_);
lean_dec(v_prec_234_);
return v_res_236_;
}
}
static lean_object* _init_l_instReprAtomFloat(void){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = lean_box(0);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Float_sin___boxed(lean_object* v_a_00___x40___internal___hyg_241_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_242_; double v_res_243_; lean_object* v_r_244_; 
v_a_00___x40___internal___hyg_1__boxed_242_ = lean_unbox_float(v_a_00___x40___internal___hyg_241_);
lean_dec_ref(v_a_00___x40___internal___hyg_241_);
v_res_243_ = sin(v_a_00___x40___internal___hyg_1__boxed_242_);
v_r_244_ = lean_box_float(v_res_243_);
return v_r_244_;
}
}
LEAN_EXPORT lean_object* l_Float_cos___boxed(lean_object* v_a_00___x40___internal___hyg_246_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_247_; double v_res_248_; lean_object* v_r_249_; 
v_a_00___x40___internal___hyg_1__boxed_247_ = lean_unbox_float(v_a_00___x40___internal___hyg_246_);
lean_dec_ref(v_a_00___x40___internal___hyg_246_);
v_res_248_ = cos(v_a_00___x40___internal___hyg_1__boxed_247_);
v_r_249_ = lean_box_float(v_res_248_);
return v_r_249_;
}
}
LEAN_EXPORT lean_object* l_Float_tan___boxed(lean_object* v_a_00___x40___internal___hyg_251_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_252_; double v_res_253_; lean_object* v_r_254_; 
v_a_00___x40___internal___hyg_1__boxed_252_ = lean_unbox_float(v_a_00___x40___internal___hyg_251_);
lean_dec_ref(v_a_00___x40___internal___hyg_251_);
v_res_253_ = tan(v_a_00___x40___internal___hyg_1__boxed_252_);
v_r_254_ = lean_box_float(v_res_253_);
return v_r_254_;
}
}
LEAN_EXPORT lean_object* l_Float_asin___boxed(lean_object* v_a_00___x40___internal___hyg_256_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_257_; double v_res_258_; lean_object* v_r_259_; 
v_a_00___x40___internal___hyg_1__boxed_257_ = lean_unbox_float(v_a_00___x40___internal___hyg_256_);
lean_dec_ref(v_a_00___x40___internal___hyg_256_);
v_res_258_ = asin(v_a_00___x40___internal___hyg_1__boxed_257_);
v_r_259_ = lean_box_float(v_res_258_);
return v_r_259_;
}
}
LEAN_EXPORT lean_object* l_Float_acos___boxed(lean_object* v_a_00___x40___internal___hyg_261_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_262_; double v_res_263_; lean_object* v_r_264_; 
v_a_00___x40___internal___hyg_1__boxed_262_ = lean_unbox_float(v_a_00___x40___internal___hyg_261_);
lean_dec_ref(v_a_00___x40___internal___hyg_261_);
v_res_263_ = acos(v_a_00___x40___internal___hyg_1__boxed_262_);
v_r_264_ = lean_box_float(v_res_263_);
return v_r_264_;
}
}
LEAN_EXPORT lean_object* l_Float_atan___boxed(lean_object* v_a_00___x40___internal___hyg_266_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_267_; double v_res_268_; lean_object* v_r_269_; 
v_a_00___x40___internal___hyg_1__boxed_267_ = lean_unbox_float(v_a_00___x40___internal___hyg_266_);
lean_dec_ref(v_a_00___x40___internal___hyg_266_);
v_res_268_ = atan(v_a_00___x40___internal___hyg_1__boxed_267_);
v_r_269_ = lean_box_float(v_res_268_);
return v_r_269_;
}
}
LEAN_EXPORT lean_object* l_Float_atan2___boxed(lean_object* v_y_272_, lean_object* v_x_273_){
_start:
{
double v_y_boxed_274_; double v_x_boxed_275_; double v_res_276_; lean_object* v_r_277_; 
v_y_boxed_274_ = lean_unbox_float(v_y_272_);
lean_dec_ref(v_y_272_);
v_x_boxed_275_ = lean_unbox_float(v_x_273_);
lean_dec_ref(v_x_273_);
v_res_276_ = atan2(v_y_boxed_274_, v_x_boxed_275_);
v_r_277_ = lean_box_float(v_res_276_);
return v_r_277_;
}
}
LEAN_EXPORT lean_object* l_Float_sinh___boxed(lean_object* v_a_00___x40___internal___hyg_279_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_280_; double v_res_281_; lean_object* v_r_282_; 
v_a_00___x40___internal___hyg_1__boxed_280_ = lean_unbox_float(v_a_00___x40___internal___hyg_279_);
lean_dec_ref(v_a_00___x40___internal___hyg_279_);
v_res_281_ = sinh(v_a_00___x40___internal___hyg_1__boxed_280_);
v_r_282_ = lean_box_float(v_res_281_);
return v_r_282_;
}
}
LEAN_EXPORT lean_object* l_Float_cosh___boxed(lean_object* v_a_00___x40___internal___hyg_284_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_285_; double v_res_286_; lean_object* v_r_287_; 
v_a_00___x40___internal___hyg_1__boxed_285_ = lean_unbox_float(v_a_00___x40___internal___hyg_284_);
lean_dec_ref(v_a_00___x40___internal___hyg_284_);
v_res_286_ = cosh(v_a_00___x40___internal___hyg_1__boxed_285_);
v_r_287_ = lean_box_float(v_res_286_);
return v_r_287_;
}
}
LEAN_EXPORT lean_object* l_Float_tanh___boxed(lean_object* v_a_00___x40___internal___hyg_289_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_290_; double v_res_291_; lean_object* v_r_292_; 
v_a_00___x40___internal___hyg_1__boxed_290_ = lean_unbox_float(v_a_00___x40___internal___hyg_289_);
lean_dec_ref(v_a_00___x40___internal___hyg_289_);
v_res_291_ = tanh(v_a_00___x40___internal___hyg_1__boxed_290_);
v_r_292_ = lean_box_float(v_res_291_);
return v_r_292_;
}
}
LEAN_EXPORT lean_object* l_Float_asinh___boxed(lean_object* v_a_00___x40___internal___hyg_294_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_295_; double v_res_296_; lean_object* v_r_297_; 
v_a_00___x40___internal___hyg_1__boxed_295_ = lean_unbox_float(v_a_00___x40___internal___hyg_294_);
lean_dec_ref(v_a_00___x40___internal___hyg_294_);
v_res_296_ = asinh(v_a_00___x40___internal___hyg_1__boxed_295_);
v_r_297_ = lean_box_float(v_res_296_);
return v_r_297_;
}
}
LEAN_EXPORT lean_object* l_Float_acosh___boxed(lean_object* v_a_00___x40___internal___hyg_299_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_300_; double v_res_301_; lean_object* v_r_302_; 
v_a_00___x40___internal___hyg_1__boxed_300_ = lean_unbox_float(v_a_00___x40___internal___hyg_299_);
lean_dec_ref(v_a_00___x40___internal___hyg_299_);
v_res_301_ = acosh(v_a_00___x40___internal___hyg_1__boxed_300_);
v_r_302_ = lean_box_float(v_res_301_);
return v_r_302_;
}
}
LEAN_EXPORT lean_object* l_Float_atanh___boxed(lean_object* v_a_00___x40___internal___hyg_304_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_305_; double v_res_306_; lean_object* v_r_307_; 
v_a_00___x40___internal___hyg_1__boxed_305_ = lean_unbox_float(v_a_00___x40___internal___hyg_304_);
lean_dec_ref(v_a_00___x40___internal___hyg_304_);
v_res_306_ = atanh(v_a_00___x40___internal___hyg_1__boxed_305_);
v_r_307_ = lean_box_float(v_res_306_);
return v_r_307_;
}
}
LEAN_EXPORT lean_object* l_Float_exp___boxed(lean_object* v_x_309_){
_start:
{
double v_x_boxed_310_; double v_res_311_; lean_object* v_r_312_; 
v_x_boxed_310_ = lean_unbox_float(v_x_309_);
lean_dec_ref(v_x_309_);
v_res_311_ = exp(v_x_boxed_310_);
v_r_312_ = lean_box_float(v_res_311_);
return v_r_312_;
}
}
LEAN_EXPORT lean_object* l_Float_expm1___boxed(lean_object* v_a_00___x40___internal___hyg_314_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_315_; double v_res_316_; lean_object* v_r_317_; 
v_a_00___x40___internal___hyg_1__boxed_315_ = lean_unbox_float(v_a_00___x40___internal___hyg_314_);
lean_dec_ref(v_a_00___x40___internal___hyg_314_);
v_res_316_ = expm1(v_a_00___x40___internal___hyg_1__boxed_315_);
v_r_317_ = lean_box_float(v_res_316_);
return v_r_317_;
}
}
LEAN_EXPORT lean_object* l_Float_exp2___boxed(lean_object* v_x_319_){
_start:
{
double v_x_boxed_320_; double v_res_321_; lean_object* v_r_322_; 
v_x_boxed_320_ = lean_unbox_float(v_x_319_);
lean_dec_ref(v_x_319_);
v_res_321_ = exp2(v_x_boxed_320_);
v_r_322_ = lean_box_float(v_res_321_);
return v_r_322_;
}
}
LEAN_EXPORT lean_object* l_Float_log___boxed(lean_object* v_x_324_){
_start:
{
double v_x_boxed_325_; double v_res_326_; lean_object* v_r_327_; 
v_x_boxed_325_ = lean_unbox_float(v_x_324_);
lean_dec_ref(v_x_324_);
v_res_326_ = log(v_x_boxed_325_);
v_r_327_ = lean_box_float(v_res_326_);
return v_r_327_;
}
}
LEAN_EXPORT lean_object* l_Float_log2___boxed(lean_object* v_a_00___x40___internal___hyg_329_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_330_; double v_res_331_; lean_object* v_r_332_; 
v_a_00___x40___internal___hyg_1__boxed_330_ = lean_unbox_float(v_a_00___x40___internal___hyg_329_);
lean_dec_ref(v_a_00___x40___internal___hyg_329_);
v_res_331_ = log2(v_a_00___x40___internal___hyg_1__boxed_330_);
v_r_332_ = lean_box_float(v_res_331_);
return v_r_332_;
}
}
LEAN_EXPORT lean_object* l_Float_log10___boxed(lean_object* v_a_00___x40___internal___hyg_334_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_335_; double v_res_336_; lean_object* v_r_337_; 
v_a_00___x40___internal___hyg_1__boxed_335_ = lean_unbox_float(v_a_00___x40___internal___hyg_334_);
lean_dec_ref(v_a_00___x40___internal___hyg_334_);
v_res_336_ = log10(v_a_00___x40___internal___hyg_1__boxed_335_);
v_r_337_ = lean_box_float(v_res_336_);
return v_r_337_;
}
}
LEAN_EXPORT lean_object* l_Float_log1p___boxed(lean_object* v_a_00___x40___internal___hyg_339_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_340_; double v_res_341_; lean_object* v_r_342_; 
v_a_00___x40___internal___hyg_1__boxed_340_ = lean_unbox_float(v_a_00___x40___internal___hyg_339_);
lean_dec_ref(v_a_00___x40___internal___hyg_339_);
v_res_341_ = log1p(v_a_00___x40___internal___hyg_1__boxed_340_);
v_r_342_ = lean_box_float(v_res_341_);
return v_r_342_;
}
}
LEAN_EXPORT lean_object* l_Float_pow___boxed(lean_object* v_a_00___x40___internal___hyg_345_, lean_object* v_a_00___x40___internal___hyg_346_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_347_; double v_a_00___x40___internal___hyg_2__boxed_348_; double v_res_349_; lean_object* v_r_350_; 
v_a_00___x40___internal___hyg_1__boxed_347_ = lean_unbox_float(v_a_00___x40___internal___hyg_345_);
lean_dec_ref(v_a_00___x40___internal___hyg_345_);
v_a_00___x40___internal___hyg_2__boxed_348_ = lean_unbox_float(v_a_00___x40___internal___hyg_346_);
lean_dec_ref(v_a_00___x40___internal___hyg_346_);
v_res_349_ = pow(v_a_00___x40___internal___hyg_1__boxed_347_, v_a_00___x40___internal___hyg_2__boxed_348_);
v_r_350_ = lean_box_float(v_res_349_);
return v_r_350_;
}
}
LEAN_EXPORT lean_object* l_Float_sqrt___boxed(lean_object* v_a_00___x40___internal___hyg_352_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_353_; double v_res_354_; lean_object* v_r_355_; 
v_a_00___x40___internal___hyg_1__boxed_353_ = lean_unbox_float(v_a_00___x40___internal___hyg_352_);
lean_dec_ref(v_a_00___x40___internal___hyg_352_);
v_res_354_ = sqrt(v_a_00___x40___internal___hyg_1__boxed_353_);
v_r_355_ = lean_box_float(v_res_354_);
return v_r_355_;
}
}
LEAN_EXPORT lean_object* l_Float_fma___boxed(lean_object* v_a_00___x40___internal___hyg_359_, lean_object* v_a_00___x40___internal___hyg_360_, lean_object* v_a_00___x40___internal___hyg_361_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_362_; double v_a_00___x40___internal___hyg_2__boxed_363_; double v_a_00___x40___internal___hyg_3__boxed_364_; double v_res_365_; lean_object* v_r_366_; 
v_a_00___x40___internal___hyg_1__boxed_362_ = lean_unbox_float(v_a_00___x40___internal___hyg_359_);
lean_dec_ref(v_a_00___x40___internal___hyg_359_);
v_a_00___x40___internal___hyg_2__boxed_363_ = lean_unbox_float(v_a_00___x40___internal___hyg_360_);
lean_dec_ref(v_a_00___x40___internal___hyg_360_);
v_a_00___x40___internal___hyg_3__boxed_364_ = lean_unbox_float(v_a_00___x40___internal___hyg_361_);
lean_dec_ref(v_a_00___x40___internal___hyg_361_);
v_res_365_ = fma(v_a_00___x40___internal___hyg_1__boxed_362_, v_a_00___x40___internal___hyg_2__boxed_363_, v_a_00___x40___internal___hyg_3__boxed_364_);
v_r_366_ = lean_box_float(v_res_365_);
return v_r_366_;
}
}
LEAN_EXPORT lean_object* l_Float_cbrt___boxed(lean_object* v_a_00___x40___internal___hyg_368_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_369_; double v_res_370_; lean_object* v_r_371_; 
v_a_00___x40___internal___hyg_1__boxed_369_ = lean_unbox_float(v_a_00___x40___internal___hyg_368_);
lean_dec_ref(v_a_00___x40___internal___hyg_368_);
v_res_370_ = cbrt(v_a_00___x40___internal___hyg_1__boxed_369_);
v_r_371_ = lean_box_float(v_res_370_);
return v_r_371_;
}
}
LEAN_EXPORT lean_object* l_Float_hypot___boxed(lean_object* v_a_00___x40___internal___hyg_374_, lean_object* v_a_00___x40___internal___hyg_375_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_376_; double v_a_00___x40___internal___hyg_2__boxed_377_; double v_res_378_; lean_object* v_r_379_; 
v_a_00___x40___internal___hyg_1__boxed_376_ = lean_unbox_float(v_a_00___x40___internal___hyg_374_);
lean_dec_ref(v_a_00___x40___internal___hyg_374_);
v_a_00___x40___internal___hyg_2__boxed_377_ = lean_unbox_float(v_a_00___x40___internal___hyg_375_);
lean_dec_ref(v_a_00___x40___internal___hyg_375_);
v_res_378_ = hypot(v_a_00___x40___internal___hyg_1__boxed_376_, v_a_00___x40___internal___hyg_2__boxed_377_);
v_r_379_ = lean_box_float(v_res_378_);
return v_r_379_;
}
}
LEAN_EXPORT lean_object* l_Float_erf___boxed(lean_object* v_a_00___x40___internal___hyg_381_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_382_; double v_res_383_; lean_object* v_r_384_; 
v_a_00___x40___internal___hyg_1__boxed_382_ = lean_unbox_float(v_a_00___x40___internal___hyg_381_);
lean_dec_ref(v_a_00___x40___internal___hyg_381_);
v_res_383_ = erf(v_a_00___x40___internal___hyg_1__boxed_382_);
v_r_384_ = lean_box_float(v_res_383_);
return v_r_384_;
}
}
LEAN_EXPORT lean_object* l_Float_erfc___boxed(lean_object* v_a_00___x40___internal___hyg_386_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_387_; double v_res_388_; lean_object* v_r_389_; 
v_a_00___x40___internal___hyg_1__boxed_387_ = lean_unbox_float(v_a_00___x40___internal___hyg_386_);
lean_dec_ref(v_a_00___x40___internal___hyg_386_);
v_res_388_ = erfc(v_a_00___x40___internal___hyg_1__boxed_387_);
v_r_389_ = lean_box_float(v_res_388_);
return v_r_389_;
}
}
LEAN_EXPORT lean_object* l_Float_gamma___boxed(lean_object* v_a_00___x40___internal___hyg_391_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_392_; double v_res_393_; lean_object* v_r_394_; 
v_a_00___x40___internal___hyg_1__boxed_392_ = lean_unbox_float(v_a_00___x40___internal___hyg_391_);
lean_dec_ref(v_a_00___x40___internal___hyg_391_);
v_res_393_ = tgamma(v_a_00___x40___internal___hyg_1__boxed_392_);
v_r_394_ = lean_box_float(v_res_393_);
return v_r_394_;
}
}
LEAN_EXPORT lean_object* l_Float_ceil___boxed(lean_object* v_a_00___x40___internal___hyg_396_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_397_; double v_res_398_; lean_object* v_r_399_; 
v_a_00___x40___internal___hyg_1__boxed_397_ = lean_unbox_float(v_a_00___x40___internal___hyg_396_);
lean_dec_ref(v_a_00___x40___internal___hyg_396_);
v_res_398_ = ceil(v_a_00___x40___internal___hyg_1__boxed_397_);
v_r_399_ = lean_box_float(v_res_398_);
return v_r_399_;
}
}
LEAN_EXPORT lean_object* l_Float_floor___boxed(lean_object* v_a_00___x40___internal___hyg_401_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_402_; double v_res_403_; lean_object* v_r_404_; 
v_a_00___x40___internal___hyg_1__boxed_402_ = lean_unbox_float(v_a_00___x40___internal___hyg_401_);
lean_dec_ref(v_a_00___x40___internal___hyg_401_);
v_res_403_ = floor(v_a_00___x40___internal___hyg_1__boxed_402_);
v_r_404_ = lean_box_float(v_res_403_);
return v_r_404_;
}
}
LEAN_EXPORT lean_object* l_Float_trunc___boxed(lean_object* v_a_00___x40___internal___hyg_406_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_407_; double v_res_408_; lean_object* v_r_409_; 
v_a_00___x40___internal___hyg_1__boxed_407_ = lean_unbox_float(v_a_00___x40___internal___hyg_406_);
lean_dec_ref(v_a_00___x40___internal___hyg_406_);
v_res_408_ = trunc(v_a_00___x40___internal___hyg_1__boxed_407_);
v_r_409_ = lean_box_float(v_res_408_);
return v_r_409_;
}
}
LEAN_EXPORT lean_object* l_Float_round___boxed(lean_object* v_a_00___x40___internal___hyg_411_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_412_; double v_res_413_; lean_object* v_r_414_; 
v_a_00___x40___internal___hyg_1__boxed_412_ = lean_unbox_float(v_a_00___x40___internal___hyg_411_);
lean_dec_ref(v_a_00___x40___internal___hyg_411_);
v_res_413_ = round(v_a_00___x40___internal___hyg_1__boxed_412_);
v_r_414_ = lean_box_float(v_res_413_);
return v_r_414_;
}
}
LEAN_EXPORT lean_object* l_Float_fmod___boxed(lean_object* v_a_00___x40___internal___hyg_417_, lean_object* v_a_00___x40___internal___hyg_418_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_419_; double v_a_00___x40___internal___hyg_2__boxed_420_; double v_res_421_; lean_object* v_r_422_; 
v_a_00___x40___internal___hyg_1__boxed_419_ = lean_unbox_float(v_a_00___x40___internal___hyg_417_);
lean_dec_ref(v_a_00___x40___internal___hyg_417_);
v_a_00___x40___internal___hyg_2__boxed_420_ = lean_unbox_float(v_a_00___x40___internal___hyg_418_);
lean_dec_ref(v_a_00___x40___internal___hyg_418_);
v_res_421_ = fmod(v_a_00___x40___internal___hyg_1__boxed_419_, v_a_00___x40___internal___hyg_2__boxed_420_);
v_r_422_ = lean_box_float(v_res_421_);
return v_r_422_;
}
}
LEAN_EXPORT lean_object* l_Float_remainder___boxed(lean_object* v_a_00___x40___internal___hyg_425_, lean_object* v_a_00___x40___internal___hyg_426_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_427_; double v_a_00___x40___internal___hyg_2__boxed_428_; double v_res_429_; lean_object* v_r_430_; 
v_a_00___x40___internal___hyg_1__boxed_427_ = lean_unbox_float(v_a_00___x40___internal___hyg_425_);
lean_dec_ref(v_a_00___x40___internal___hyg_425_);
v_a_00___x40___internal___hyg_2__boxed_428_ = lean_unbox_float(v_a_00___x40___internal___hyg_426_);
lean_dec_ref(v_a_00___x40___internal___hyg_426_);
v_res_429_ = remainder(v_a_00___x40___internal___hyg_1__boxed_427_, v_a_00___x40___internal___hyg_2__boxed_428_);
v_r_430_ = lean_box_float(v_res_429_);
return v_r_430_;
}
}
LEAN_EXPORT lean_object* l_Float_nextAfter___boxed(lean_object* v_a_00___x40___internal___hyg_433_, lean_object* v_a_00___x40___internal___hyg_434_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_435_; double v_a_00___x40___internal___hyg_2__boxed_436_; double v_res_437_; lean_object* v_r_438_; 
v_a_00___x40___internal___hyg_1__boxed_435_ = lean_unbox_float(v_a_00___x40___internal___hyg_433_);
lean_dec_ref(v_a_00___x40___internal___hyg_433_);
v_a_00___x40___internal___hyg_2__boxed_436_ = lean_unbox_float(v_a_00___x40___internal___hyg_434_);
lean_dec_ref(v_a_00___x40___internal___hyg_434_);
v_res_437_ = nextafter(v_a_00___x40___internal___hyg_1__boxed_435_, v_a_00___x40___internal___hyg_2__boxed_436_);
v_r_438_ = lean_box_float(v_res_437_);
return v_r_438_;
}
}
LEAN_EXPORT lean_object* l_Float_abs___boxed(lean_object* v_a_00___x40___internal___hyg_440_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_441_; double v_res_442_; lean_object* v_r_443_; 
v_a_00___x40___internal___hyg_1__boxed_441_ = lean_unbox_float(v_a_00___x40___internal___hyg_440_);
lean_dec_ref(v_a_00___x40___internal___hyg_440_);
v_res_442_ = fabs(v_a_00___x40___internal___hyg_1__boxed_441_);
v_r_443_ = lean_box_float(v_res_442_);
return v_r_443_;
}
}
LEAN_EXPORT double l_Float_copySign(double v_x_444_, double v_y_445_){
_start:
{
uint64_t v___x_446_; uint64_t v___x_447_; uint8_t v___x_448_; 
v___x_446_ = 9223372036854775808ULL;
v___x_447_ = lean_float_to_bits(v_y_445_);
v___x_448_ = lean_uint64_dec_le(v___x_446_, v___x_447_);
if (v___x_448_ == 0)
{
double v___x_449_; 
v___x_449_ = fabs(v_x_444_);
return v___x_449_;
}
else
{
double v___x_450_; double v___x_451_; 
v___x_450_ = fabs(v_x_444_);
v___x_451_ = lean_float_negate(v___x_450_);
return v___x_451_;
}
}
}
LEAN_EXPORT lean_object* l_Float_copySign___boxed(lean_object* v_x_452_, lean_object* v_y_453_){
_start:
{
double v_x_boxed_454_; double v_y_boxed_455_; double v_res_456_; lean_object* v_r_457_; 
v_x_boxed_454_ = lean_unbox_float(v_x_452_);
lean_dec_ref(v_x_452_);
v_y_boxed_455_ = lean_unbox_float(v_y_453_);
lean_dec_ref(v_y_453_);
v_res_456_ = l_Float_copySign(v_x_boxed_454_, v_y_boxed_455_);
v_r_457_ = lean_box_float(v_res_456_);
return v_r_457_;
}
}
LEAN_EXPORT lean_object* l_Float_minimum___boxed(lean_object* v_a_00___x40___internal___hyg_462_, lean_object* v_a_00___x40___internal___hyg_463_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_464_; double v_a_00___x40___internal___hyg_2__boxed_465_; double v_res_466_; lean_object* v_r_467_; 
v_a_00___x40___internal___hyg_1__boxed_464_ = lean_unbox_float(v_a_00___x40___internal___hyg_462_);
lean_dec_ref(v_a_00___x40___internal___hyg_462_);
v_a_00___x40___internal___hyg_2__boxed_465_ = lean_unbox_float(v_a_00___x40___internal___hyg_463_);
lean_dec_ref(v_a_00___x40___internal___hyg_463_);
v_res_466_ = lean_float_minimum(v_a_00___x40___internal___hyg_1__boxed_464_, v_a_00___x40___internal___hyg_2__boxed_465_);
v_r_467_ = lean_box_float(v_res_466_);
return v_r_467_;
}
}
LEAN_EXPORT lean_object* l_Float_minimumNumber___boxed(lean_object* v_a_00___x40___internal___hyg_470_, lean_object* v_a_00___x40___internal___hyg_471_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_472_; double v_a_00___x40___internal___hyg_2__boxed_473_; double v_res_474_; lean_object* v_r_475_; 
v_a_00___x40___internal___hyg_1__boxed_472_ = lean_unbox_float(v_a_00___x40___internal___hyg_470_);
lean_dec_ref(v_a_00___x40___internal___hyg_470_);
v_a_00___x40___internal___hyg_2__boxed_473_ = lean_unbox_float(v_a_00___x40___internal___hyg_471_);
lean_dec_ref(v_a_00___x40___internal___hyg_471_);
v_res_474_ = lean_float_minimum_number(v_a_00___x40___internal___hyg_1__boxed_472_, v_a_00___x40___internal___hyg_2__boxed_473_);
v_r_475_ = lean_box_float(v_res_474_);
return v_r_475_;
}
}
LEAN_EXPORT lean_object* l_Float_maximum___boxed(lean_object* v_a_00___x40___internal___hyg_478_, lean_object* v_a_00___x40___internal___hyg_479_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_480_; double v_a_00___x40___internal___hyg_2__boxed_481_; double v_res_482_; lean_object* v_r_483_; 
v_a_00___x40___internal___hyg_1__boxed_480_ = lean_unbox_float(v_a_00___x40___internal___hyg_478_);
lean_dec_ref(v_a_00___x40___internal___hyg_478_);
v_a_00___x40___internal___hyg_2__boxed_481_ = lean_unbox_float(v_a_00___x40___internal___hyg_479_);
lean_dec_ref(v_a_00___x40___internal___hyg_479_);
v_res_482_ = lean_float_maximum(v_a_00___x40___internal___hyg_1__boxed_480_, v_a_00___x40___internal___hyg_2__boxed_481_);
v_r_483_ = lean_box_float(v_res_482_);
return v_r_483_;
}
}
LEAN_EXPORT lean_object* l_Float_maximumNumber___boxed(lean_object* v_a_00___x40___internal___hyg_486_, lean_object* v_a_00___x40___internal___hyg_487_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_488_; double v_a_00___x40___internal___hyg_2__boxed_489_; double v_res_490_; lean_object* v_r_491_; 
v_a_00___x40___internal___hyg_1__boxed_488_ = lean_unbox_float(v_a_00___x40___internal___hyg_486_);
lean_dec_ref(v_a_00___x40___internal___hyg_486_);
v_a_00___x40___internal___hyg_2__boxed_489_ = lean_unbox_float(v_a_00___x40___internal___hyg_487_);
lean_dec_ref(v_a_00___x40___internal___hyg_487_);
v_res_490_ = lean_float_maximum_number(v_a_00___x40___internal___hyg_1__boxed_488_, v_a_00___x40___internal___hyg_2__boxed_489_);
v_r_491_ = lean_box_float(v_res_490_);
return v_r_491_;
}
}
LEAN_EXPORT lean_object* l_Float_scaleB___boxed(lean_object* v_x_498_, lean_object* v_i_499_){
_start:
{
double v_x_boxed_500_; double v_res_501_; lean_object* v_r_502_; 
v_x_boxed_500_ = lean_unbox_float(v_x_498_);
lean_dec_ref(v_x_498_);
v_res_501_ = lean_float_scaleb(v_x_boxed_500_, v_i_499_);
lean_dec(v_i_499_);
v_r_502_ = lean_box_float(v_res_501_);
return v_r_502_;
}
}
lean_object* runtime_initialize_Init_Data_ToString_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Float_Model_Float(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Float_Float(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_ToString_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Float_Model_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Float_nan = _init_l_Float_nan();
l_Float_inf = _init_l_Float_inf();
l_instLTFloat = _init_l_instLTFloat();
lean_mark_persistent(l_instLTFloat);
l_instLEFloat = _init_l_instLEFloat();
lean_mark_persistent(l_instLEFloat);
l_instInhabitedFloat = _init_l_instInhabitedFloat();
l_instReprAtomFloat = _init_l_instReprAtomFloat();
lean_mark_persistent(l_instReprAtomFloat);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Float_Float(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_ToString_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Float_Model_Float(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Float_Float(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_ToString_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Float_Model_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Float_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Float_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Float_Float(builtin);
}
#ifdef __cplusplus
}
#endif
