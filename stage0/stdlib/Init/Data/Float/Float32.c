// Lean compiler output
// Module: Init.Data.Float.Float32
// Imports: public import Init.Data.Float.Float public import Init.Data.Float.Model.Float32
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
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
extern uint32_t l_Float32_Model_nan;
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
extern uint32_t l_Float32_Model_inf;
uint32_t lean_float32_to_bits(float);
LEAN_EXPORT lean_object* l_Float32_toModel___boxed(lean_object*);
float lean_float32_of_bits(uint32_t);
LEAN_EXPORT lean_object* l_Float32_ofModel___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqFloat32_decEq(float, float);
LEAN_EXPORT lean_object* l_instDecidableEqFloat32_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqFloat32(float, float);
LEAN_EXPORT lean_object* l_instDecidableEqFloat32___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Float32_nan___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static float l_Float32_nan___closed__0;
LEAN_EXPORT float l_Float32_nan;
static lean_once_cell_t l_Float32_inf___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static float l_Float32_inf___closed__0;
LEAN_EXPORT float l_Float32_inf;
float lean_float32_add(float, float);
LEAN_EXPORT lean_object* l_Float32_add___boxed(lean_object*, lean_object*);
float lean_float32_sub(float, float);
LEAN_EXPORT lean_object* l_Float32_sub___boxed(lean_object*, lean_object*);
float lean_float32_mul(float, float);
LEAN_EXPORT lean_object* l_Float32_mul___boxed(lean_object*, lean_object*);
float lean_float32_div(float, float);
LEAN_EXPORT lean_object* l_Float32_div___boxed(lean_object*, lean_object*);
float lean_float32_negate(float);
LEAN_EXPORT lean_object* l_Float32_neg___boxed(lean_object*);
uint8_t lean_float32_decLt(float, float);
LEAN_EXPORT lean_object* l_Float32_lt___boxed(lean_object*, lean_object*);
uint8_t lean_float32_decLe(float, float);
LEAN_EXPORT lean_object* l_Float32_le___boxed(lean_object*, lean_object*);
float lean_float32_of_bits(uint32_t);
LEAN_EXPORT lean_object* l_Float32_ofBits___boxed(lean_object*);
uint32_t lean_float32_to_bits(float);
LEAN_EXPORT lean_object* l_Float32_toBits___boxed(lean_object*);
static const lean_closure_object l_instAddFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instAddFloat32___closed__0 = (const lean_object*)&l_instAddFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instAddFloat32 = (const lean_object*)&l_instAddFloat32___closed__0_value;
static const lean_closure_object l_instSubFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_sub___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instSubFloat32___closed__0 = (const lean_object*)&l_instSubFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instSubFloat32 = (const lean_object*)&l_instSubFloat32___closed__0_value;
static const lean_closure_object l_instMulFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_mul___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMulFloat32___closed__0 = (const lean_object*)&l_instMulFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instMulFloat32 = (const lean_object*)&l_instMulFloat32___closed__0_value;
static const lean_closure_object l_instDivFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_div___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instDivFloat32___closed__0 = (const lean_object*)&l_instDivFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instDivFloat32 = (const lean_object*)&l_instDivFloat32___closed__0_value;
static const lean_closure_object l_instNegFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_neg___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instNegFloat32___closed__0 = (const lean_object*)&l_instNegFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instNegFloat32 = (const lean_object*)&l_instNegFloat32___closed__0_value;
LEAN_EXPORT lean_object* l_instLTFloat32;
LEAN_EXPORT lean_object* l_instLEFloat32;
uint8_t lean_float32_beq(float, float);
LEAN_EXPORT lean_object* l_Float32_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instBEqFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instBEqFloat32___closed__0 = (const lean_object*)&l_instBEqFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instBEqFloat32 = (const lean_object*)&l_instBEqFloat32___closed__0_value;
uint8_t lean_float32_decLt(float, float);
LEAN_EXPORT lean_object* l_Float32_decLt___boxed(lean_object*, lean_object*);
uint8_t lean_float32_decLe(float, float);
LEAN_EXPORT lean_object* l_Float32_decLe___boxed(lean_object*, lean_object*);
lean_object* lean_float32_to_string(float);
LEAN_EXPORT lean_object* l_Float32_toString___boxed(lean_object*);
uint8_t lean_float32_to_uint8(float);
LEAN_EXPORT lean_object* l_Float32_toUInt8___boxed(lean_object*);
uint16_t lean_float32_to_uint16(float);
LEAN_EXPORT lean_object* l_Float32_toUInt16___boxed(lean_object*);
uint32_t lean_float32_to_uint32(float);
LEAN_EXPORT lean_object* l_Float32_toUInt32___boxed(lean_object*);
uint64_t lean_float32_to_uint64(float);
LEAN_EXPORT lean_object* l_Float32_toUInt64___boxed(lean_object*);
size_t lean_float32_to_usize(float);
LEAN_EXPORT lean_object* l_Float32_toUSize___boxed(lean_object*);
uint8_t lean_float32_isnan(float);
LEAN_EXPORT lean_object* l_Float32_isNaN___boxed(lean_object*);
uint8_t lean_float32_isfinite(float);
LEAN_EXPORT lean_object* l_Float32_isFinite___boxed(lean_object*);
uint8_t lean_float32_isinf(float);
LEAN_EXPORT lean_object* l_Float32_isInf___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Float32_signBit(float);
LEAN_EXPORT lean_object* l_Float32_signBit___boxed(lean_object*);
lean_object* lean_float32_frexp(float);
LEAN_EXPORT lean_object* l_Float32_frExp___boxed(lean_object*);
static const lean_closure_object l_instToStringFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instToStringFloat32___closed__0 = (const lean_object*)&l_instToStringFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instToStringFloat32 = (const lean_object*)&l_instToStringFloat32___closed__0_value;
float lean_uint8_to_float32(uint8_t);
LEAN_EXPORT lean_object* l_UInt8_toFloat32___boxed(lean_object*);
float lean_uint16_to_float32(uint16_t);
LEAN_EXPORT lean_object* l_UInt16_toFloat32___boxed(lean_object*);
float lean_uint32_to_float32(uint32_t);
LEAN_EXPORT lean_object* l_UInt32_toFloat32___boxed(lean_object*);
float lean_uint64_to_float32(uint64_t);
LEAN_EXPORT lean_object* l_UInt64_toFloat32___boxed(lean_object*);
float lean_usize_to_float32(size_t);
LEAN_EXPORT lean_object* l_USize_toFloat32___boxed(lean_object*);
static lean_once_cell_t l_instInhabitedFloat32___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static float l_instInhabitedFloat32___closed__0;
LEAN_EXPORT float l_instInhabitedFloat32;
LEAN_EXPORT lean_object* l_Float32_repr(float, lean_object*);
LEAN_EXPORT lean_object* l_Float32_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instReprFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instReprFloat32___closed__0 = (const lean_object*)&l_instReprFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instReprFloat32 = (const lean_object*)&l_instReprFloat32___closed__0_value;
LEAN_EXPORT lean_object* l_instReprAtomFloat32;
float sinf(float);
LEAN_EXPORT lean_object* l_Float32_sin___boxed(lean_object*);
float cosf(float);
LEAN_EXPORT lean_object* l_Float32_cos___boxed(lean_object*);
float tanf(float);
LEAN_EXPORT lean_object* l_Float32_tan___boxed(lean_object*);
float asinf(float);
LEAN_EXPORT lean_object* l_Float32_asin___boxed(lean_object*);
float acosf(float);
LEAN_EXPORT lean_object* l_Float32_acos___boxed(lean_object*);
float atanf(float);
LEAN_EXPORT lean_object* l_Float32_atan___boxed(lean_object*);
float atan2f(float, float);
LEAN_EXPORT lean_object* l_Float32_atan2___boxed(lean_object*, lean_object*);
float sinhf(float);
LEAN_EXPORT lean_object* l_Float32_sinh___boxed(lean_object*);
float coshf(float);
LEAN_EXPORT lean_object* l_Float32_cosh___boxed(lean_object*);
float tanhf(float);
LEAN_EXPORT lean_object* l_Float32_tanh___boxed(lean_object*);
float asinhf(float);
LEAN_EXPORT lean_object* l_Float32_asinh___boxed(lean_object*);
float acoshf(float);
LEAN_EXPORT lean_object* l_Float32_acosh___boxed(lean_object*);
float atanhf(float);
LEAN_EXPORT lean_object* l_Float32_atanh___boxed(lean_object*);
float expf(float);
LEAN_EXPORT lean_object* l_Float32_exp___boxed(lean_object*);
float expm1f(float);
LEAN_EXPORT lean_object* l_Float32_expm1___boxed(lean_object*);
float exp2f(float);
LEAN_EXPORT lean_object* l_Float32_exp2___boxed(lean_object*);
float logf(float);
LEAN_EXPORT lean_object* l_Float32_log___boxed(lean_object*);
float log2f(float);
LEAN_EXPORT lean_object* l_Float32_log2___boxed(lean_object*);
float log10f(float);
LEAN_EXPORT lean_object* l_Float32_log10___boxed(lean_object*);
float log1pf(float);
LEAN_EXPORT lean_object* l_Float32_log1p___boxed(lean_object*);
float powf(float, float);
LEAN_EXPORT lean_object* l_Float32_pow___boxed(lean_object*, lean_object*);
float sqrtf(float);
LEAN_EXPORT lean_object* l_Float32_sqrt___boxed(lean_object*);
float fmaf(float, float, float);
LEAN_EXPORT lean_object* l_Float32_fma___boxed(lean_object*, lean_object*, lean_object*);
float cbrtf(float);
LEAN_EXPORT lean_object* l_Float32_cbrt___boxed(lean_object*);
float hypotf(float, float);
LEAN_EXPORT lean_object* l_Float32_hypot___boxed(lean_object*, lean_object*);
float erff(float);
LEAN_EXPORT lean_object* l_Float32_erf___boxed(lean_object*);
float erfcf(float);
LEAN_EXPORT lean_object* l_Float32_erfc___boxed(lean_object*);
float tgammaf(float);
LEAN_EXPORT lean_object* l_Float32_gamma___boxed(lean_object*);
float ceilf(float);
LEAN_EXPORT lean_object* l_Float32_ceil___boxed(lean_object*);
float floorf(float);
LEAN_EXPORT lean_object* l_Float32_floor___boxed(lean_object*);
float truncf(float);
LEAN_EXPORT lean_object* l_Float32_trunc___boxed(lean_object*);
float roundf(float);
LEAN_EXPORT lean_object* l_Float32_round___boxed(lean_object*);
float fmodf(float, float);
LEAN_EXPORT lean_object* l_Float32_fmod___boxed(lean_object*, lean_object*);
float remainderf(float, float);
LEAN_EXPORT lean_object* l_Float32_remainder___boxed(lean_object*, lean_object*);
float nextafterf(float, float);
LEAN_EXPORT lean_object* l_Float32_nextAfter___boxed(lean_object*, lean_object*);
float fabsf(float);
LEAN_EXPORT lean_object* l_Float32_abs___boxed(lean_object*);
LEAN_EXPORT float l_Float32_copySign(float, float);
LEAN_EXPORT lean_object* l_Float32_copySign___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instHomogeneousPowFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_pow___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instHomogeneousPowFloat32___closed__0 = (const lean_object*)&l_instHomogeneousPowFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instHomogeneousPowFloat32 = (const lean_object*)&l_instHomogeneousPowFloat32___closed__0_value;
float lean_float32_minimum(float, float);
LEAN_EXPORT lean_object* l_Float32_minimum___boxed(lean_object*, lean_object*);
float lean_float32_minimum_number(float, float);
LEAN_EXPORT lean_object* l_Float32_minimumNumber___boxed(lean_object*, lean_object*);
float lean_float32_maximum(float, float);
LEAN_EXPORT lean_object* l_Float32_maximum___boxed(lean_object*, lean_object*);
float lean_float32_maximum_number(float, float);
LEAN_EXPORT lean_object* l_Float32_maximumNumber___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instMinFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_minimum___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMinFloat32___closed__0 = (const lean_object*)&l_instMinFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instMinFloat32 = (const lean_object*)&l_instMinFloat32___closed__0_value;
static const lean_closure_object l_instMaxFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_maximum___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMaxFloat32___closed__0 = (const lean_object*)&l_instMaxFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instMaxFloat32 = (const lean_object*)&l_instMaxFloat32___closed__0_value;
float lean_float32_scaleb(float, lean_object*);
LEAN_EXPORT lean_object* l_Float32_scaleB___boxed(lean_object*, lean_object*);
double lean_float32_to_float(float);
LEAN_EXPORT lean_object* l_Float32_toFloat___boxed(lean_object*);
float lean_float_to_float32(double);
LEAN_EXPORT lean_object* l_Float_toFloat32___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Float32_toModel___boxed(lean_object* v_self_2_){
_start:
{
float v_self_boxed_3_; uint32_t v_res_4_; lean_object* v_r_5_; 
v_self_boxed_3_ = lean_unbox_float32(v_self_2_);
lean_dec_ref(v_self_2_);
v_res_4_ = lean_float32_to_bits(v_self_boxed_3_);
v_r_5_ = lean_box_uint32(v_res_4_);
return v_r_5_;
}
}
LEAN_EXPORT lean_object* l_Float32_ofModel___boxed(lean_object* v_toModel_7_){
_start:
{
uint32_t v_toModel_boxed_8_; float v_res_9_; lean_object* v_r_10_; 
v_toModel_boxed_8_ = lean_unbox_uint32(v_toModel_7_);
lean_dec(v_toModel_7_);
v_res_9_ = lean_float32_of_bits(v_toModel_boxed_8_);
v_r_10_ = lean_box_float32(v_res_9_);
return v_r_10_;
}
}
LEAN_EXPORT uint8_t l_instDecidableEqFloat32_decEq(float v_x_11_, float v_x_12_){
_start:
{
uint32_t v_toModel_13_; uint32_t v_toModel_14_; uint8_t v___x_15_; 
v_toModel_13_ = lean_float32_to_bits(v_x_11_);
v_toModel_14_ = lean_float32_to_bits(v_x_12_);
v___x_15_ = lean_uint32_dec_eq(v_toModel_13_, v_toModel_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_instDecidableEqFloat32_decEq___boxed(lean_object* v_x_16_, lean_object* v_x_17_){
_start:
{
float v_x_31__boxed_18_; float v_x_32__boxed_19_; uint8_t v_res_20_; lean_object* v_r_21_; 
v_x_31__boxed_18_ = lean_unbox_float32(v_x_16_);
lean_dec_ref(v_x_16_);
v_x_32__boxed_19_ = lean_unbox_float32(v_x_17_);
lean_dec_ref(v_x_17_);
v_res_20_ = l_instDecidableEqFloat32_decEq(v_x_31__boxed_18_, v_x_32__boxed_19_);
v_r_21_ = lean_box(v_res_20_);
return v_r_21_;
}
}
LEAN_EXPORT uint8_t l_instDecidableEqFloat32(float v_x_22_, float v_x_23_){
_start:
{
uint8_t v___x_24_; 
v___x_24_ = l_instDecidableEqFloat32_decEq(v_x_22_, v_x_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_instDecidableEqFloat32___boxed(lean_object* v_x_25_, lean_object* v_x_26_){
_start:
{
float v_x_5__boxed_27_; float v_x_6__boxed_28_; uint8_t v_res_29_; lean_object* v_r_30_; 
v_x_5__boxed_27_ = lean_unbox_float32(v_x_25_);
lean_dec_ref(v_x_25_);
v_x_6__boxed_28_ = lean_unbox_float32(v_x_26_);
lean_dec_ref(v_x_26_);
v_res_29_ = l_instDecidableEqFloat32(v_x_5__boxed_27_, v_x_6__boxed_28_);
v_r_30_ = lean_box(v_res_29_);
return v_r_30_;
}
}
static float _init_l_Float32_nan___closed__0(void){
_start:
{
uint32_t v___x_31_; float v___x_32_; 
v___x_31_ = l_Float32_Model_nan;
v___x_32_ = lean_float32_of_bits(v___x_31_);
return v___x_32_;
}
}
static float _init_l_Float32_nan(void){
_start:
{
float v___x_33_; 
v___x_33_ = lean_float32_once(&l_Float32_nan___closed__0, &l_Float32_nan___closed__0_once, _init_l_Float32_nan___closed__0);
return v___x_33_;
}
}
static float _init_l_Float32_inf___closed__0(void){
_start:
{
uint32_t v___x_34_; float v___x_35_; 
v___x_34_ = l_Float32_Model_inf;
v___x_35_ = lean_float32_of_bits(v___x_34_);
return v___x_35_;
}
}
static float _init_l_Float32_inf(void){
_start:
{
float v___x_36_; 
v___x_36_ = lean_float32_once(&l_Float32_inf___closed__0, &l_Float32_inf___closed__0_once, _init_l_Float32_inf___closed__0);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Float32_add___boxed(lean_object* v_a_00___x40___internal___hyg_39_, lean_object* v_a_00___x40___internal___hyg_40_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_41_; float v_a_00___x40___internal___hyg_2__boxed_42_; float v_res_43_; lean_object* v_r_44_; 
v_a_00___x40___internal___hyg_1__boxed_41_ = lean_unbox_float32(v_a_00___x40___internal___hyg_39_);
lean_dec_ref(v_a_00___x40___internal___hyg_39_);
v_a_00___x40___internal___hyg_2__boxed_42_ = lean_unbox_float32(v_a_00___x40___internal___hyg_40_);
lean_dec_ref(v_a_00___x40___internal___hyg_40_);
v_res_43_ = lean_float32_add(v_a_00___x40___internal___hyg_1__boxed_41_, v_a_00___x40___internal___hyg_2__boxed_42_);
v_r_44_ = lean_box_float32(v_res_43_);
return v_r_44_;
}
}
LEAN_EXPORT lean_object* l_Float32_sub___boxed(lean_object* v_a_00___x40___internal___hyg_47_, lean_object* v_a_00___x40___internal___hyg_48_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_49_; float v_a_00___x40___internal___hyg_2__boxed_50_; float v_res_51_; lean_object* v_r_52_; 
v_a_00___x40___internal___hyg_1__boxed_49_ = lean_unbox_float32(v_a_00___x40___internal___hyg_47_);
lean_dec_ref(v_a_00___x40___internal___hyg_47_);
v_a_00___x40___internal___hyg_2__boxed_50_ = lean_unbox_float32(v_a_00___x40___internal___hyg_48_);
lean_dec_ref(v_a_00___x40___internal___hyg_48_);
v_res_51_ = lean_float32_sub(v_a_00___x40___internal___hyg_1__boxed_49_, v_a_00___x40___internal___hyg_2__boxed_50_);
v_r_52_ = lean_box_float32(v_res_51_);
return v_r_52_;
}
}
LEAN_EXPORT lean_object* l_Float32_mul___boxed(lean_object* v_a_00___x40___internal___hyg_55_, lean_object* v_a_00___x40___internal___hyg_56_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_57_; float v_a_00___x40___internal___hyg_2__boxed_58_; float v_res_59_; lean_object* v_r_60_; 
v_a_00___x40___internal___hyg_1__boxed_57_ = lean_unbox_float32(v_a_00___x40___internal___hyg_55_);
lean_dec_ref(v_a_00___x40___internal___hyg_55_);
v_a_00___x40___internal___hyg_2__boxed_58_ = lean_unbox_float32(v_a_00___x40___internal___hyg_56_);
lean_dec_ref(v_a_00___x40___internal___hyg_56_);
v_res_59_ = lean_float32_mul(v_a_00___x40___internal___hyg_1__boxed_57_, v_a_00___x40___internal___hyg_2__boxed_58_);
v_r_60_ = lean_box_float32(v_res_59_);
return v_r_60_;
}
}
LEAN_EXPORT lean_object* l_Float32_div___boxed(lean_object* v_a_00___x40___internal___hyg_63_, lean_object* v_a_00___x40___internal___hyg_64_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_65_; float v_a_00___x40___internal___hyg_2__boxed_66_; float v_res_67_; lean_object* v_r_68_; 
v_a_00___x40___internal___hyg_1__boxed_65_ = lean_unbox_float32(v_a_00___x40___internal___hyg_63_);
lean_dec_ref(v_a_00___x40___internal___hyg_63_);
v_a_00___x40___internal___hyg_2__boxed_66_ = lean_unbox_float32(v_a_00___x40___internal___hyg_64_);
lean_dec_ref(v_a_00___x40___internal___hyg_64_);
v_res_67_ = lean_float32_div(v_a_00___x40___internal___hyg_1__boxed_65_, v_a_00___x40___internal___hyg_2__boxed_66_);
v_r_68_ = lean_box_float32(v_res_67_);
return v_r_68_;
}
}
LEAN_EXPORT lean_object* l_Float32_neg___boxed(lean_object* v_a_00___x40___internal___hyg_70_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_71_; float v_res_72_; lean_object* v_r_73_; 
v_a_00___x40___internal___hyg_1__boxed_71_ = lean_unbox_float32(v_a_00___x40___internal___hyg_70_);
lean_dec_ref(v_a_00___x40___internal___hyg_70_);
v_res_72_ = lean_float32_negate(v_a_00___x40___internal___hyg_1__boxed_71_);
v_r_73_ = lean_box_float32(v_res_72_);
return v_r_73_;
}
}
LEAN_EXPORT lean_object* l_Float32_lt___boxed(lean_object* v_a_00___x40___internal___hyg_76_, lean_object* v_a_00___x40___internal___hyg_77_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_78_; float v_a_00___x40___internal___hyg_2__boxed_79_; uint8_t v_res_80_; lean_object* v_r_81_; 
v_a_00___x40___internal___hyg_1__boxed_78_ = lean_unbox_float32(v_a_00___x40___internal___hyg_76_);
lean_dec_ref(v_a_00___x40___internal___hyg_76_);
v_a_00___x40___internal___hyg_2__boxed_79_ = lean_unbox_float32(v_a_00___x40___internal___hyg_77_);
lean_dec_ref(v_a_00___x40___internal___hyg_77_);
v_res_80_ = lean_float32_decLt(v_a_00___x40___internal___hyg_1__boxed_78_, v_a_00___x40___internal___hyg_2__boxed_79_);
v_r_81_ = lean_box(v_res_80_);
return v_r_81_;
}
}
LEAN_EXPORT lean_object* l_Float32_le___boxed(lean_object* v_a_00___x40___internal___hyg_84_, lean_object* v_a_00___x40___internal___hyg_85_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_86_; float v_a_00___x40___internal___hyg_2__boxed_87_; uint8_t v_res_88_; lean_object* v_r_89_; 
v_a_00___x40___internal___hyg_1__boxed_86_ = lean_unbox_float32(v_a_00___x40___internal___hyg_84_);
lean_dec_ref(v_a_00___x40___internal___hyg_84_);
v_a_00___x40___internal___hyg_2__boxed_87_ = lean_unbox_float32(v_a_00___x40___internal___hyg_85_);
lean_dec_ref(v_a_00___x40___internal___hyg_85_);
v_res_88_ = lean_float32_decLe(v_a_00___x40___internal___hyg_1__boxed_86_, v_a_00___x40___internal___hyg_2__boxed_87_);
v_r_89_ = lean_box(v_res_88_);
return v_r_89_;
}
}
LEAN_EXPORT lean_object* l_Float32_ofBits___boxed(lean_object* v_a_00___x40___internal___hyg_91_){
_start:
{
uint32_t v_a_00___x40___internal___hyg_1__boxed_92_; float v_res_93_; lean_object* v_r_94_; 
v_a_00___x40___internal___hyg_1__boxed_92_ = lean_unbox_uint32(v_a_00___x40___internal___hyg_91_);
lean_dec(v_a_00___x40___internal___hyg_91_);
v_res_93_ = lean_float32_of_bits(v_a_00___x40___internal___hyg_1__boxed_92_);
v_r_94_ = lean_box_float32(v_res_93_);
return v_r_94_;
}
}
LEAN_EXPORT lean_object* l_Float32_toBits___boxed(lean_object* v_a_00___x40___internal___hyg_96_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_97_; uint32_t v_res_98_; lean_object* v_r_99_; 
v_a_00___x40___internal___hyg_1__boxed_97_ = lean_unbox_float32(v_a_00___x40___internal___hyg_96_);
lean_dec_ref(v_a_00___x40___internal___hyg_96_);
v_res_98_ = lean_float32_to_bits(v_a_00___x40___internal___hyg_1__boxed_97_);
v_r_99_ = lean_box_uint32(v_res_98_);
return v_r_99_;
}
}
static lean_object* _init_l_instLTFloat32(void){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = lean_box(0);
return v___x_110_;
}
}
static lean_object* _init_l_instLEFloat32(void){
_start:
{
lean_object* v___x_111_; 
v___x_111_ = lean_box(0);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_Float32_beq___boxed(lean_object* v_a_114_, lean_object* v_b_115_){
_start:
{
float v_a_boxed_116_; float v_b_boxed_117_; uint8_t v_res_118_; lean_object* v_r_119_; 
v_a_boxed_116_ = lean_unbox_float32(v_a_114_);
lean_dec_ref(v_a_114_);
v_b_boxed_117_ = lean_unbox_float32(v_b_115_);
lean_dec_ref(v_b_115_);
v_res_118_ = lean_float32_beq(v_a_boxed_116_, v_b_boxed_117_);
v_r_119_ = lean_box(v_res_118_);
return v_r_119_;
}
}
LEAN_EXPORT lean_object* l_Float32_decLt___boxed(lean_object* v_a_124_, lean_object* v_b_125_){
_start:
{
float v_a_boxed_126_; float v_b_boxed_127_; uint8_t v_res_128_; lean_object* v_r_129_; 
v_a_boxed_126_ = lean_unbox_float32(v_a_124_);
lean_dec_ref(v_a_124_);
v_b_boxed_127_ = lean_unbox_float32(v_b_125_);
lean_dec_ref(v_b_125_);
v_res_128_ = lean_float32_decLt(v_a_boxed_126_, v_b_boxed_127_);
v_r_129_ = lean_box(v_res_128_);
return v_r_129_;
}
}
LEAN_EXPORT lean_object* l_Float32_decLe___boxed(lean_object* v_a_132_, lean_object* v_b_133_){
_start:
{
float v_a_boxed_134_; float v_b_boxed_135_; uint8_t v_res_136_; lean_object* v_r_137_; 
v_a_boxed_134_ = lean_unbox_float32(v_a_132_);
lean_dec_ref(v_a_132_);
v_b_boxed_135_ = lean_unbox_float32(v_b_133_);
lean_dec_ref(v_b_133_);
v_res_136_ = lean_float32_decLe(v_a_boxed_134_, v_b_boxed_135_);
v_r_137_ = lean_box(v_res_136_);
return v_r_137_;
}
}
LEAN_EXPORT lean_object* l_Float32_toString___boxed(lean_object* v_a_00___x40___internal___hyg_139_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_140_; lean_object* v_res_141_; 
v_a_00___x40___internal___hyg_1__boxed_140_ = lean_unbox_float32(v_a_00___x40___internal___hyg_139_);
lean_dec_ref(v_a_00___x40___internal___hyg_139_);
v_res_141_ = lean_float32_to_string(v_a_00___x40___internal___hyg_1__boxed_140_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_Float32_toUInt8___boxed(lean_object* v_a_00___x40___internal___hyg_143_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_144_; uint8_t v_res_145_; lean_object* v_r_146_; 
v_a_00___x40___internal___hyg_1__boxed_144_ = lean_unbox_float32(v_a_00___x40___internal___hyg_143_);
lean_dec_ref(v_a_00___x40___internal___hyg_143_);
v_res_145_ = lean_float32_to_uint8(v_a_00___x40___internal___hyg_1__boxed_144_);
v_r_146_ = lean_box(v_res_145_);
return v_r_146_;
}
}
LEAN_EXPORT lean_object* l_Float32_toUInt16___boxed(lean_object* v_a_00___x40___internal___hyg_148_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_149_; uint16_t v_res_150_; lean_object* v_r_151_; 
v_a_00___x40___internal___hyg_1__boxed_149_ = lean_unbox_float32(v_a_00___x40___internal___hyg_148_);
lean_dec_ref(v_a_00___x40___internal___hyg_148_);
v_res_150_ = lean_float32_to_uint16(v_a_00___x40___internal___hyg_1__boxed_149_);
v_r_151_ = lean_box(v_res_150_);
return v_r_151_;
}
}
LEAN_EXPORT lean_object* l_Float32_toUInt32___boxed(lean_object* v_a_00___x40___internal___hyg_153_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_154_; uint32_t v_res_155_; lean_object* v_r_156_; 
v_a_00___x40___internal___hyg_1__boxed_154_ = lean_unbox_float32(v_a_00___x40___internal___hyg_153_);
lean_dec_ref(v_a_00___x40___internal___hyg_153_);
v_res_155_ = lean_float32_to_uint32(v_a_00___x40___internal___hyg_1__boxed_154_);
v_r_156_ = lean_box_uint32(v_res_155_);
return v_r_156_;
}
}
LEAN_EXPORT lean_object* l_Float32_toUInt64___boxed(lean_object* v_a_00___x40___internal___hyg_158_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_159_; uint64_t v_res_160_; lean_object* v_r_161_; 
v_a_00___x40___internal___hyg_1__boxed_159_ = lean_unbox_float32(v_a_00___x40___internal___hyg_158_);
lean_dec_ref(v_a_00___x40___internal___hyg_158_);
v_res_160_ = lean_float32_to_uint64(v_a_00___x40___internal___hyg_1__boxed_159_);
v_r_161_ = lean_box_uint64(v_res_160_);
return v_r_161_;
}
}
LEAN_EXPORT lean_object* l_Float32_toUSize___boxed(lean_object* v_a_00___x40___internal___hyg_163_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_164_; size_t v_res_165_; lean_object* v_r_166_; 
v_a_00___x40___internal___hyg_1__boxed_164_ = lean_unbox_float32(v_a_00___x40___internal___hyg_163_);
lean_dec_ref(v_a_00___x40___internal___hyg_163_);
v_res_165_ = lean_float32_to_usize(v_a_00___x40___internal___hyg_1__boxed_164_);
v_r_166_ = lean_box_usize(v_res_165_);
return v_r_166_;
}
}
LEAN_EXPORT lean_object* l_Float32_isNaN___boxed(lean_object* v_a_00___x40___internal___hyg_168_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_169_; uint8_t v_res_170_; lean_object* v_r_171_; 
v_a_00___x40___internal___hyg_1__boxed_169_ = lean_unbox_float32(v_a_00___x40___internal___hyg_168_);
lean_dec_ref(v_a_00___x40___internal___hyg_168_);
v_res_170_ = lean_float32_isnan(v_a_00___x40___internal___hyg_1__boxed_169_);
v_r_171_ = lean_box(v_res_170_);
return v_r_171_;
}
}
LEAN_EXPORT lean_object* l_Float32_isFinite___boxed(lean_object* v_a_00___x40___internal___hyg_173_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_174_; uint8_t v_res_175_; lean_object* v_r_176_; 
v_a_00___x40___internal___hyg_1__boxed_174_ = lean_unbox_float32(v_a_00___x40___internal___hyg_173_);
lean_dec_ref(v_a_00___x40___internal___hyg_173_);
v_res_175_ = lean_float32_isfinite(v_a_00___x40___internal___hyg_1__boxed_174_);
v_r_176_ = lean_box(v_res_175_);
return v_r_176_;
}
}
LEAN_EXPORT lean_object* l_Float32_isInf___boxed(lean_object* v_a_00___x40___internal___hyg_178_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_179_; uint8_t v_res_180_; lean_object* v_r_181_; 
v_a_00___x40___internal___hyg_1__boxed_179_ = lean_unbox_float32(v_a_00___x40___internal___hyg_178_);
lean_dec_ref(v_a_00___x40___internal___hyg_178_);
v_res_180_ = lean_float32_isinf(v_a_00___x40___internal___hyg_1__boxed_179_);
v_r_181_ = lean_box(v_res_180_);
return v_r_181_;
}
}
LEAN_EXPORT uint8_t l_Float32_signBit(float v_x_182_){
_start:
{
uint32_t v___x_183_; uint32_t v___x_184_; uint8_t v___x_185_; 
v___x_183_ = 2147483648;
v___x_184_ = lean_float32_to_bits(v_x_182_);
v___x_185_ = lean_uint32_dec_le(v___x_183_, v___x_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Float32_signBit___boxed(lean_object* v_x_186_){
_start:
{
float v_x_boxed_187_; uint8_t v_res_188_; lean_object* v_r_189_; 
v_x_boxed_187_ = lean_unbox_float32(v_x_186_);
lean_dec_ref(v_x_186_);
v_res_188_ = l_Float32_signBit(v_x_boxed_187_);
v_r_189_ = lean_box(v_res_188_);
return v_r_189_;
}
}
LEAN_EXPORT lean_object* l_Float32_frExp___boxed(lean_object* v_a_00___x40___internal___hyg_191_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_192_; lean_object* v_res_193_; 
v_a_00___x40___internal___hyg_1__boxed_192_ = lean_unbox_float32(v_a_00___x40___internal___hyg_191_);
lean_dec_ref(v_a_00___x40___internal___hyg_191_);
v_res_193_ = lean_float32_frexp(v_a_00___x40___internal___hyg_1__boxed_192_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_UInt8_toFloat32___boxed(lean_object* v_n_197_){
_start:
{
uint8_t v_n_boxed_198_; float v_res_199_; lean_object* v_r_200_; 
v_n_boxed_198_ = lean_unbox(v_n_197_);
v_res_199_ = lean_uint8_to_float32(v_n_boxed_198_);
v_r_200_ = lean_box_float32(v_res_199_);
return v_r_200_;
}
}
LEAN_EXPORT lean_object* l_UInt16_toFloat32___boxed(lean_object* v_n_202_){
_start:
{
uint16_t v_n_boxed_203_; float v_res_204_; lean_object* v_r_205_; 
v_n_boxed_203_ = lean_unbox(v_n_202_);
v_res_204_ = lean_uint16_to_float32(v_n_boxed_203_);
v_r_205_ = lean_box_float32(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT lean_object* l_UInt32_toFloat32___boxed(lean_object* v_n_207_){
_start:
{
uint32_t v_n_boxed_208_; float v_res_209_; lean_object* v_r_210_; 
v_n_boxed_208_ = lean_unbox_uint32(v_n_207_);
lean_dec(v_n_207_);
v_res_209_ = lean_uint32_to_float32(v_n_boxed_208_);
v_r_210_ = lean_box_float32(v_res_209_);
return v_r_210_;
}
}
LEAN_EXPORT lean_object* l_UInt64_toFloat32___boxed(lean_object* v_n_212_){
_start:
{
uint64_t v_n_boxed_213_; float v_res_214_; lean_object* v_r_215_; 
v_n_boxed_213_ = lean_unbox_uint64(v_n_212_);
lean_dec_ref(v_n_212_);
v_res_214_ = lean_uint64_to_float32(v_n_boxed_213_);
v_r_215_ = lean_box_float32(v_res_214_);
return v_r_215_;
}
}
LEAN_EXPORT lean_object* l_USize_toFloat32___boxed(lean_object* v_n_217_){
_start:
{
size_t v_n_boxed_218_; float v_res_219_; lean_object* v_r_220_; 
v_n_boxed_218_ = lean_unbox_usize(v_n_217_);
lean_dec(v_n_217_);
v_res_219_ = lean_usize_to_float32(v_n_boxed_218_);
v_r_220_ = lean_box_float32(v_res_219_);
return v_r_220_;
}
}
static float _init_l_instInhabitedFloat32___closed__0(void){
_start:
{
uint64_t v___x_221_; float v___x_222_; 
v___x_221_ = 0ULL;
v___x_222_ = lean_uint64_to_float32(v___x_221_);
return v___x_222_;
}
}
static float _init_l_instInhabitedFloat32(void){
_start:
{
float v___x_223_; 
v___x_223_ = lean_float32_once(&l_instInhabitedFloat32___closed__0, &l_instInhabitedFloat32___closed__0_once, _init_l_instInhabitedFloat32___closed__0);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Float32_repr(float v_n_224_, lean_object* v_prec_225_){
_start:
{
float v___x_226_; uint8_t v___x_227_; 
v___x_226_ = lean_float32_once(&l_instInhabitedFloat32___closed__0, &l_instInhabitedFloat32___closed__0_once, _init_l_instInhabitedFloat32___closed__0);
v___x_227_ = lean_float32_decLt(v_n_224_, v___x_226_);
if (v___x_227_ == 0)
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = lean_float32_to_string(v_n_224_);
v___x_229_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_229_, 0, v___x_228_);
return v___x_229_;
}
else
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_230_ = lean_float32_to_string(v_n_224_);
v___x_231_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_231_, 0, v___x_230_);
v___x_232_ = l_Repr_addAppParen(v___x_231_, v_prec_225_);
return v___x_232_;
}
}
}
LEAN_EXPORT lean_object* l_Float32_repr___boxed(lean_object* v_n_233_, lean_object* v_prec_234_){
_start:
{
float v_n_boxed_235_; lean_object* v_res_236_; 
v_n_boxed_235_ = lean_unbox_float32(v_n_233_);
lean_dec_ref(v_n_233_);
v_res_236_ = l_Float32_repr(v_n_boxed_235_, v_prec_234_);
lean_dec(v_prec_234_);
return v_res_236_;
}
}
static lean_object* _init_l_instReprAtomFloat32(void){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = lean_box(0);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Float32_sin___boxed(lean_object* v_a_00___x40___internal___hyg_241_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_242_; float v_res_243_; lean_object* v_r_244_; 
v_a_00___x40___internal___hyg_1__boxed_242_ = lean_unbox_float32(v_a_00___x40___internal___hyg_241_);
lean_dec_ref(v_a_00___x40___internal___hyg_241_);
v_res_243_ = sinf(v_a_00___x40___internal___hyg_1__boxed_242_);
v_r_244_ = lean_box_float32(v_res_243_);
return v_r_244_;
}
}
LEAN_EXPORT lean_object* l_Float32_cos___boxed(lean_object* v_a_00___x40___internal___hyg_246_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_247_; float v_res_248_; lean_object* v_r_249_; 
v_a_00___x40___internal___hyg_1__boxed_247_ = lean_unbox_float32(v_a_00___x40___internal___hyg_246_);
lean_dec_ref(v_a_00___x40___internal___hyg_246_);
v_res_248_ = cosf(v_a_00___x40___internal___hyg_1__boxed_247_);
v_r_249_ = lean_box_float32(v_res_248_);
return v_r_249_;
}
}
LEAN_EXPORT lean_object* l_Float32_tan___boxed(lean_object* v_a_00___x40___internal___hyg_251_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_252_; float v_res_253_; lean_object* v_r_254_; 
v_a_00___x40___internal___hyg_1__boxed_252_ = lean_unbox_float32(v_a_00___x40___internal___hyg_251_);
lean_dec_ref(v_a_00___x40___internal___hyg_251_);
v_res_253_ = tanf(v_a_00___x40___internal___hyg_1__boxed_252_);
v_r_254_ = lean_box_float32(v_res_253_);
return v_r_254_;
}
}
LEAN_EXPORT lean_object* l_Float32_asin___boxed(lean_object* v_a_00___x40___internal___hyg_256_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_257_; float v_res_258_; lean_object* v_r_259_; 
v_a_00___x40___internal___hyg_1__boxed_257_ = lean_unbox_float32(v_a_00___x40___internal___hyg_256_);
lean_dec_ref(v_a_00___x40___internal___hyg_256_);
v_res_258_ = asinf(v_a_00___x40___internal___hyg_1__boxed_257_);
v_r_259_ = lean_box_float32(v_res_258_);
return v_r_259_;
}
}
LEAN_EXPORT lean_object* l_Float32_acos___boxed(lean_object* v_a_00___x40___internal___hyg_261_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_262_; float v_res_263_; lean_object* v_r_264_; 
v_a_00___x40___internal___hyg_1__boxed_262_ = lean_unbox_float32(v_a_00___x40___internal___hyg_261_);
lean_dec_ref(v_a_00___x40___internal___hyg_261_);
v_res_263_ = acosf(v_a_00___x40___internal___hyg_1__boxed_262_);
v_r_264_ = lean_box_float32(v_res_263_);
return v_r_264_;
}
}
LEAN_EXPORT lean_object* l_Float32_atan___boxed(lean_object* v_a_00___x40___internal___hyg_266_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_267_; float v_res_268_; lean_object* v_r_269_; 
v_a_00___x40___internal___hyg_1__boxed_267_ = lean_unbox_float32(v_a_00___x40___internal___hyg_266_);
lean_dec_ref(v_a_00___x40___internal___hyg_266_);
v_res_268_ = atanf(v_a_00___x40___internal___hyg_1__boxed_267_);
v_r_269_ = lean_box_float32(v_res_268_);
return v_r_269_;
}
}
LEAN_EXPORT lean_object* l_Float32_atan2___boxed(lean_object* v_a_00___x40___internal___hyg_272_, lean_object* v_a_00___x40___internal___hyg_273_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_274_; float v_a_00___x40___internal___hyg_2__boxed_275_; float v_res_276_; lean_object* v_r_277_; 
v_a_00___x40___internal___hyg_1__boxed_274_ = lean_unbox_float32(v_a_00___x40___internal___hyg_272_);
lean_dec_ref(v_a_00___x40___internal___hyg_272_);
v_a_00___x40___internal___hyg_2__boxed_275_ = lean_unbox_float32(v_a_00___x40___internal___hyg_273_);
lean_dec_ref(v_a_00___x40___internal___hyg_273_);
v_res_276_ = atan2f(v_a_00___x40___internal___hyg_1__boxed_274_, v_a_00___x40___internal___hyg_2__boxed_275_);
v_r_277_ = lean_box_float32(v_res_276_);
return v_r_277_;
}
}
LEAN_EXPORT lean_object* l_Float32_sinh___boxed(lean_object* v_a_00___x40___internal___hyg_279_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_280_; float v_res_281_; lean_object* v_r_282_; 
v_a_00___x40___internal___hyg_1__boxed_280_ = lean_unbox_float32(v_a_00___x40___internal___hyg_279_);
lean_dec_ref(v_a_00___x40___internal___hyg_279_);
v_res_281_ = sinhf(v_a_00___x40___internal___hyg_1__boxed_280_);
v_r_282_ = lean_box_float32(v_res_281_);
return v_r_282_;
}
}
LEAN_EXPORT lean_object* l_Float32_cosh___boxed(lean_object* v_a_00___x40___internal___hyg_284_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_285_; float v_res_286_; lean_object* v_r_287_; 
v_a_00___x40___internal___hyg_1__boxed_285_ = lean_unbox_float32(v_a_00___x40___internal___hyg_284_);
lean_dec_ref(v_a_00___x40___internal___hyg_284_);
v_res_286_ = coshf(v_a_00___x40___internal___hyg_1__boxed_285_);
v_r_287_ = lean_box_float32(v_res_286_);
return v_r_287_;
}
}
LEAN_EXPORT lean_object* l_Float32_tanh___boxed(lean_object* v_a_00___x40___internal___hyg_289_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_290_; float v_res_291_; lean_object* v_r_292_; 
v_a_00___x40___internal___hyg_1__boxed_290_ = lean_unbox_float32(v_a_00___x40___internal___hyg_289_);
lean_dec_ref(v_a_00___x40___internal___hyg_289_);
v_res_291_ = tanhf(v_a_00___x40___internal___hyg_1__boxed_290_);
v_r_292_ = lean_box_float32(v_res_291_);
return v_r_292_;
}
}
LEAN_EXPORT lean_object* l_Float32_asinh___boxed(lean_object* v_a_00___x40___internal___hyg_294_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_295_; float v_res_296_; lean_object* v_r_297_; 
v_a_00___x40___internal___hyg_1__boxed_295_ = lean_unbox_float32(v_a_00___x40___internal___hyg_294_);
lean_dec_ref(v_a_00___x40___internal___hyg_294_);
v_res_296_ = asinhf(v_a_00___x40___internal___hyg_1__boxed_295_);
v_r_297_ = lean_box_float32(v_res_296_);
return v_r_297_;
}
}
LEAN_EXPORT lean_object* l_Float32_acosh___boxed(lean_object* v_a_00___x40___internal___hyg_299_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_300_; float v_res_301_; lean_object* v_r_302_; 
v_a_00___x40___internal___hyg_1__boxed_300_ = lean_unbox_float32(v_a_00___x40___internal___hyg_299_);
lean_dec_ref(v_a_00___x40___internal___hyg_299_);
v_res_301_ = acoshf(v_a_00___x40___internal___hyg_1__boxed_300_);
v_r_302_ = lean_box_float32(v_res_301_);
return v_r_302_;
}
}
LEAN_EXPORT lean_object* l_Float32_atanh___boxed(lean_object* v_a_00___x40___internal___hyg_304_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_305_; float v_res_306_; lean_object* v_r_307_; 
v_a_00___x40___internal___hyg_1__boxed_305_ = lean_unbox_float32(v_a_00___x40___internal___hyg_304_);
lean_dec_ref(v_a_00___x40___internal___hyg_304_);
v_res_306_ = atanhf(v_a_00___x40___internal___hyg_1__boxed_305_);
v_r_307_ = lean_box_float32(v_res_306_);
return v_r_307_;
}
}
LEAN_EXPORT lean_object* l_Float32_exp___boxed(lean_object* v_a_00___x40___internal___hyg_309_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_310_; float v_res_311_; lean_object* v_r_312_; 
v_a_00___x40___internal___hyg_1__boxed_310_ = lean_unbox_float32(v_a_00___x40___internal___hyg_309_);
lean_dec_ref(v_a_00___x40___internal___hyg_309_);
v_res_311_ = expf(v_a_00___x40___internal___hyg_1__boxed_310_);
v_r_312_ = lean_box_float32(v_res_311_);
return v_r_312_;
}
}
LEAN_EXPORT lean_object* l_Float32_expm1___boxed(lean_object* v_a_00___x40___internal___hyg_314_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_315_; float v_res_316_; lean_object* v_r_317_; 
v_a_00___x40___internal___hyg_1__boxed_315_ = lean_unbox_float32(v_a_00___x40___internal___hyg_314_);
lean_dec_ref(v_a_00___x40___internal___hyg_314_);
v_res_316_ = expm1f(v_a_00___x40___internal___hyg_1__boxed_315_);
v_r_317_ = lean_box_float32(v_res_316_);
return v_r_317_;
}
}
LEAN_EXPORT lean_object* l_Float32_exp2___boxed(lean_object* v_a_00___x40___internal___hyg_319_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_320_; float v_res_321_; lean_object* v_r_322_; 
v_a_00___x40___internal___hyg_1__boxed_320_ = lean_unbox_float32(v_a_00___x40___internal___hyg_319_);
lean_dec_ref(v_a_00___x40___internal___hyg_319_);
v_res_321_ = exp2f(v_a_00___x40___internal___hyg_1__boxed_320_);
v_r_322_ = lean_box_float32(v_res_321_);
return v_r_322_;
}
}
LEAN_EXPORT lean_object* l_Float32_log___boxed(lean_object* v_a_00___x40___internal___hyg_324_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_325_; float v_res_326_; lean_object* v_r_327_; 
v_a_00___x40___internal___hyg_1__boxed_325_ = lean_unbox_float32(v_a_00___x40___internal___hyg_324_);
lean_dec_ref(v_a_00___x40___internal___hyg_324_);
v_res_326_ = logf(v_a_00___x40___internal___hyg_1__boxed_325_);
v_r_327_ = lean_box_float32(v_res_326_);
return v_r_327_;
}
}
LEAN_EXPORT lean_object* l_Float32_log2___boxed(lean_object* v_a_00___x40___internal___hyg_329_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_330_; float v_res_331_; lean_object* v_r_332_; 
v_a_00___x40___internal___hyg_1__boxed_330_ = lean_unbox_float32(v_a_00___x40___internal___hyg_329_);
lean_dec_ref(v_a_00___x40___internal___hyg_329_);
v_res_331_ = log2f(v_a_00___x40___internal___hyg_1__boxed_330_);
v_r_332_ = lean_box_float32(v_res_331_);
return v_r_332_;
}
}
LEAN_EXPORT lean_object* l_Float32_log10___boxed(lean_object* v_a_00___x40___internal___hyg_334_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_335_; float v_res_336_; lean_object* v_r_337_; 
v_a_00___x40___internal___hyg_1__boxed_335_ = lean_unbox_float32(v_a_00___x40___internal___hyg_334_);
lean_dec_ref(v_a_00___x40___internal___hyg_334_);
v_res_336_ = log10f(v_a_00___x40___internal___hyg_1__boxed_335_);
v_r_337_ = lean_box_float32(v_res_336_);
return v_r_337_;
}
}
LEAN_EXPORT lean_object* l_Float32_log1p___boxed(lean_object* v_a_00___x40___internal___hyg_339_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_340_; float v_res_341_; lean_object* v_r_342_; 
v_a_00___x40___internal___hyg_1__boxed_340_ = lean_unbox_float32(v_a_00___x40___internal___hyg_339_);
lean_dec_ref(v_a_00___x40___internal___hyg_339_);
v_res_341_ = log1pf(v_a_00___x40___internal___hyg_1__boxed_340_);
v_r_342_ = lean_box_float32(v_res_341_);
return v_r_342_;
}
}
LEAN_EXPORT lean_object* l_Float32_pow___boxed(lean_object* v_a_00___x40___internal___hyg_345_, lean_object* v_a_00___x40___internal___hyg_346_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_347_; float v_a_00___x40___internal___hyg_2__boxed_348_; float v_res_349_; lean_object* v_r_350_; 
v_a_00___x40___internal___hyg_1__boxed_347_ = lean_unbox_float32(v_a_00___x40___internal___hyg_345_);
lean_dec_ref(v_a_00___x40___internal___hyg_345_);
v_a_00___x40___internal___hyg_2__boxed_348_ = lean_unbox_float32(v_a_00___x40___internal___hyg_346_);
lean_dec_ref(v_a_00___x40___internal___hyg_346_);
v_res_349_ = powf(v_a_00___x40___internal___hyg_1__boxed_347_, v_a_00___x40___internal___hyg_2__boxed_348_);
v_r_350_ = lean_box_float32(v_res_349_);
return v_r_350_;
}
}
LEAN_EXPORT lean_object* l_Float32_sqrt___boxed(lean_object* v_a_00___x40___internal___hyg_352_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_353_; float v_res_354_; lean_object* v_r_355_; 
v_a_00___x40___internal___hyg_1__boxed_353_ = lean_unbox_float32(v_a_00___x40___internal___hyg_352_);
lean_dec_ref(v_a_00___x40___internal___hyg_352_);
v_res_354_ = sqrtf(v_a_00___x40___internal___hyg_1__boxed_353_);
v_r_355_ = lean_box_float32(v_res_354_);
return v_r_355_;
}
}
LEAN_EXPORT lean_object* l_Float32_fma___boxed(lean_object* v_a_00___x40___internal___hyg_359_, lean_object* v_a_00___x40___internal___hyg_360_, lean_object* v_a_00___x40___internal___hyg_361_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_362_; float v_a_00___x40___internal___hyg_2__boxed_363_; float v_a_00___x40___internal___hyg_3__boxed_364_; float v_res_365_; lean_object* v_r_366_; 
v_a_00___x40___internal___hyg_1__boxed_362_ = lean_unbox_float32(v_a_00___x40___internal___hyg_359_);
lean_dec_ref(v_a_00___x40___internal___hyg_359_);
v_a_00___x40___internal___hyg_2__boxed_363_ = lean_unbox_float32(v_a_00___x40___internal___hyg_360_);
lean_dec_ref(v_a_00___x40___internal___hyg_360_);
v_a_00___x40___internal___hyg_3__boxed_364_ = lean_unbox_float32(v_a_00___x40___internal___hyg_361_);
lean_dec_ref(v_a_00___x40___internal___hyg_361_);
v_res_365_ = fmaf(v_a_00___x40___internal___hyg_1__boxed_362_, v_a_00___x40___internal___hyg_2__boxed_363_, v_a_00___x40___internal___hyg_3__boxed_364_);
v_r_366_ = lean_box_float32(v_res_365_);
return v_r_366_;
}
}
LEAN_EXPORT lean_object* l_Float32_cbrt___boxed(lean_object* v_a_00___x40___internal___hyg_368_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_369_; float v_res_370_; lean_object* v_r_371_; 
v_a_00___x40___internal___hyg_1__boxed_369_ = lean_unbox_float32(v_a_00___x40___internal___hyg_368_);
lean_dec_ref(v_a_00___x40___internal___hyg_368_);
v_res_370_ = cbrtf(v_a_00___x40___internal___hyg_1__boxed_369_);
v_r_371_ = lean_box_float32(v_res_370_);
return v_r_371_;
}
}
LEAN_EXPORT lean_object* l_Float32_hypot___boxed(lean_object* v_a_00___x40___internal___hyg_374_, lean_object* v_a_00___x40___internal___hyg_375_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_376_; float v_a_00___x40___internal___hyg_2__boxed_377_; float v_res_378_; lean_object* v_r_379_; 
v_a_00___x40___internal___hyg_1__boxed_376_ = lean_unbox_float32(v_a_00___x40___internal___hyg_374_);
lean_dec_ref(v_a_00___x40___internal___hyg_374_);
v_a_00___x40___internal___hyg_2__boxed_377_ = lean_unbox_float32(v_a_00___x40___internal___hyg_375_);
lean_dec_ref(v_a_00___x40___internal___hyg_375_);
v_res_378_ = hypotf(v_a_00___x40___internal___hyg_1__boxed_376_, v_a_00___x40___internal___hyg_2__boxed_377_);
v_r_379_ = lean_box_float32(v_res_378_);
return v_r_379_;
}
}
LEAN_EXPORT lean_object* l_Float32_erf___boxed(lean_object* v_a_00___x40___internal___hyg_381_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_382_; float v_res_383_; lean_object* v_r_384_; 
v_a_00___x40___internal___hyg_1__boxed_382_ = lean_unbox_float32(v_a_00___x40___internal___hyg_381_);
lean_dec_ref(v_a_00___x40___internal___hyg_381_);
v_res_383_ = erff(v_a_00___x40___internal___hyg_1__boxed_382_);
v_r_384_ = lean_box_float32(v_res_383_);
return v_r_384_;
}
}
LEAN_EXPORT lean_object* l_Float32_erfc___boxed(lean_object* v_a_00___x40___internal___hyg_386_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_387_; float v_res_388_; lean_object* v_r_389_; 
v_a_00___x40___internal___hyg_1__boxed_387_ = lean_unbox_float32(v_a_00___x40___internal___hyg_386_);
lean_dec_ref(v_a_00___x40___internal___hyg_386_);
v_res_388_ = erfcf(v_a_00___x40___internal___hyg_1__boxed_387_);
v_r_389_ = lean_box_float32(v_res_388_);
return v_r_389_;
}
}
LEAN_EXPORT lean_object* l_Float32_gamma___boxed(lean_object* v_a_00___x40___internal___hyg_391_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_392_; float v_res_393_; lean_object* v_r_394_; 
v_a_00___x40___internal___hyg_1__boxed_392_ = lean_unbox_float32(v_a_00___x40___internal___hyg_391_);
lean_dec_ref(v_a_00___x40___internal___hyg_391_);
v_res_393_ = tgammaf(v_a_00___x40___internal___hyg_1__boxed_392_);
v_r_394_ = lean_box_float32(v_res_393_);
return v_r_394_;
}
}
LEAN_EXPORT lean_object* l_Float32_ceil___boxed(lean_object* v_a_00___x40___internal___hyg_396_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_397_; float v_res_398_; lean_object* v_r_399_; 
v_a_00___x40___internal___hyg_1__boxed_397_ = lean_unbox_float32(v_a_00___x40___internal___hyg_396_);
lean_dec_ref(v_a_00___x40___internal___hyg_396_);
v_res_398_ = ceilf(v_a_00___x40___internal___hyg_1__boxed_397_);
v_r_399_ = lean_box_float32(v_res_398_);
return v_r_399_;
}
}
LEAN_EXPORT lean_object* l_Float32_floor___boxed(lean_object* v_a_00___x40___internal___hyg_401_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_402_; float v_res_403_; lean_object* v_r_404_; 
v_a_00___x40___internal___hyg_1__boxed_402_ = lean_unbox_float32(v_a_00___x40___internal___hyg_401_);
lean_dec_ref(v_a_00___x40___internal___hyg_401_);
v_res_403_ = floorf(v_a_00___x40___internal___hyg_1__boxed_402_);
v_r_404_ = lean_box_float32(v_res_403_);
return v_r_404_;
}
}
LEAN_EXPORT lean_object* l_Float32_trunc___boxed(lean_object* v_a_00___x40___internal___hyg_406_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_407_; float v_res_408_; lean_object* v_r_409_; 
v_a_00___x40___internal___hyg_1__boxed_407_ = lean_unbox_float32(v_a_00___x40___internal___hyg_406_);
lean_dec_ref(v_a_00___x40___internal___hyg_406_);
v_res_408_ = truncf(v_a_00___x40___internal___hyg_1__boxed_407_);
v_r_409_ = lean_box_float32(v_res_408_);
return v_r_409_;
}
}
LEAN_EXPORT lean_object* l_Float32_round___boxed(lean_object* v_a_00___x40___internal___hyg_411_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_412_; float v_res_413_; lean_object* v_r_414_; 
v_a_00___x40___internal___hyg_1__boxed_412_ = lean_unbox_float32(v_a_00___x40___internal___hyg_411_);
lean_dec_ref(v_a_00___x40___internal___hyg_411_);
v_res_413_ = roundf(v_a_00___x40___internal___hyg_1__boxed_412_);
v_r_414_ = lean_box_float32(v_res_413_);
return v_r_414_;
}
}
LEAN_EXPORT lean_object* l_Float32_fmod___boxed(lean_object* v_a_00___x40___internal___hyg_417_, lean_object* v_a_00___x40___internal___hyg_418_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_419_; float v_a_00___x40___internal___hyg_2__boxed_420_; float v_res_421_; lean_object* v_r_422_; 
v_a_00___x40___internal___hyg_1__boxed_419_ = lean_unbox_float32(v_a_00___x40___internal___hyg_417_);
lean_dec_ref(v_a_00___x40___internal___hyg_417_);
v_a_00___x40___internal___hyg_2__boxed_420_ = lean_unbox_float32(v_a_00___x40___internal___hyg_418_);
lean_dec_ref(v_a_00___x40___internal___hyg_418_);
v_res_421_ = fmodf(v_a_00___x40___internal___hyg_1__boxed_419_, v_a_00___x40___internal___hyg_2__boxed_420_);
v_r_422_ = lean_box_float32(v_res_421_);
return v_r_422_;
}
}
LEAN_EXPORT lean_object* l_Float32_remainder___boxed(lean_object* v_a_00___x40___internal___hyg_425_, lean_object* v_a_00___x40___internal___hyg_426_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_427_; float v_a_00___x40___internal___hyg_2__boxed_428_; float v_res_429_; lean_object* v_r_430_; 
v_a_00___x40___internal___hyg_1__boxed_427_ = lean_unbox_float32(v_a_00___x40___internal___hyg_425_);
lean_dec_ref(v_a_00___x40___internal___hyg_425_);
v_a_00___x40___internal___hyg_2__boxed_428_ = lean_unbox_float32(v_a_00___x40___internal___hyg_426_);
lean_dec_ref(v_a_00___x40___internal___hyg_426_);
v_res_429_ = remainderf(v_a_00___x40___internal___hyg_1__boxed_427_, v_a_00___x40___internal___hyg_2__boxed_428_);
v_r_430_ = lean_box_float32(v_res_429_);
return v_r_430_;
}
}
LEAN_EXPORT lean_object* l_Float32_nextAfter___boxed(lean_object* v_a_00___x40___internal___hyg_433_, lean_object* v_a_00___x40___internal___hyg_434_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_435_; float v_a_00___x40___internal___hyg_2__boxed_436_; float v_res_437_; lean_object* v_r_438_; 
v_a_00___x40___internal___hyg_1__boxed_435_ = lean_unbox_float32(v_a_00___x40___internal___hyg_433_);
lean_dec_ref(v_a_00___x40___internal___hyg_433_);
v_a_00___x40___internal___hyg_2__boxed_436_ = lean_unbox_float32(v_a_00___x40___internal___hyg_434_);
lean_dec_ref(v_a_00___x40___internal___hyg_434_);
v_res_437_ = nextafterf(v_a_00___x40___internal___hyg_1__boxed_435_, v_a_00___x40___internal___hyg_2__boxed_436_);
v_r_438_ = lean_box_float32(v_res_437_);
return v_r_438_;
}
}
LEAN_EXPORT lean_object* l_Float32_abs___boxed(lean_object* v_a_00___x40___internal___hyg_440_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_441_; float v_res_442_; lean_object* v_r_443_; 
v_a_00___x40___internal___hyg_1__boxed_441_ = lean_unbox_float32(v_a_00___x40___internal___hyg_440_);
lean_dec_ref(v_a_00___x40___internal___hyg_440_);
v_res_442_ = fabsf(v_a_00___x40___internal___hyg_1__boxed_441_);
v_r_443_ = lean_box_float32(v_res_442_);
return v_r_443_;
}
}
LEAN_EXPORT float l_Float32_copySign(float v_x_444_, float v_y_445_){
_start:
{
uint32_t v___x_446_; uint32_t v___x_447_; uint8_t v___x_448_; 
v___x_446_ = 2147483648;
v___x_447_ = lean_float32_to_bits(v_y_445_);
v___x_448_ = lean_uint32_dec_le(v___x_446_, v___x_447_);
if (v___x_448_ == 0)
{
float v___x_449_; 
v___x_449_ = fabsf(v_x_444_);
return v___x_449_;
}
else
{
float v___x_450_; float v___x_451_; 
v___x_450_ = fabsf(v_x_444_);
v___x_451_ = lean_float32_negate(v___x_450_);
return v___x_451_;
}
}
}
LEAN_EXPORT lean_object* l_Float32_copySign___boxed(lean_object* v_x_452_, lean_object* v_y_453_){
_start:
{
float v_x_boxed_454_; float v_y_boxed_455_; float v_res_456_; lean_object* v_r_457_; 
v_x_boxed_454_ = lean_unbox_float32(v_x_452_);
lean_dec_ref(v_x_452_);
v_y_boxed_455_ = lean_unbox_float32(v_y_453_);
lean_dec_ref(v_y_453_);
v_res_456_ = l_Float32_copySign(v_x_boxed_454_, v_y_boxed_455_);
v_r_457_ = lean_box_float32(v_res_456_);
return v_r_457_;
}
}
LEAN_EXPORT lean_object* l_Float32_minimum___boxed(lean_object* v_a_00___x40___internal___hyg_462_, lean_object* v_a_00___x40___internal___hyg_463_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_464_; float v_a_00___x40___internal___hyg_2__boxed_465_; float v_res_466_; lean_object* v_r_467_; 
v_a_00___x40___internal___hyg_1__boxed_464_ = lean_unbox_float32(v_a_00___x40___internal___hyg_462_);
lean_dec_ref(v_a_00___x40___internal___hyg_462_);
v_a_00___x40___internal___hyg_2__boxed_465_ = lean_unbox_float32(v_a_00___x40___internal___hyg_463_);
lean_dec_ref(v_a_00___x40___internal___hyg_463_);
v_res_466_ = lean_float32_minimum(v_a_00___x40___internal___hyg_1__boxed_464_, v_a_00___x40___internal___hyg_2__boxed_465_);
v_r_467_ = lean_box_float32(v_res_466_);
return v_r_467_;
}
}
LEAN_EXPORT lean_object* l_Float32_minimumNumber___boxed(lean_object* v_a_00___x40___internal___hyg_470_, lean_object* v_a_00___x40___internal___hyg_471_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_472_; float v_a_00___x40___internal___hyg_2__boxed_473_; float v_res_474_; lean_object* v_r_475_; 
v_a_00___x40___internal___hyg_1__boxed_472_ = lean_unbox_float32(v_a_00___x40___internal___hyg_470_);
lean_dec_ref(v_a_00___x40___internal___hyg_470_);
v_a_00___x40___internal___hyg_2__boxed_473_ = lean_unbox_float32(v_a_00___x40___internal___hyg_471_);
lean_dec_ref(v_a_00___x40___internal___hyg_471_);
v_res_474_ = lean_float32_minimum_number(v_a_00___x40___internal___hyg_1__boxed_472_, v_a_00___x40___internal___hyg_2__boxed_473_);
v_r_475_ = lean_box_float32(v_res_474_);
return v_r_475_;
}
}
LEAN_EXPORT lean_object* l_Float32_maximum___boxed(lean_object* v_a_00___x40___internal___hyg_478_, lean_object* v_a_00___x40___internal___hyg_479_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_480_; float v_a_00___x40___internal___hyg_2__boxed_481_; float v_res_482_; lean_object* v_r_483_; 
v_a_00___x40___internal___hyg_1__boxed_480_ = lean_unbox_float32(v_a_00___x40___internal___hyg_478_);
lean_dec_ref(v_a_00___x40___internal___hyg_478_);
v_a_00___x40___internal___hyg_2__boxed_481_ = lean_unbox_float32(v_a_00___x40___internal___hyg_479_);
lean_dec_ref(v_a_00___x40___internal___hyg_479_);
v_res_482_ = lean_float32_maximum(v_a_00___x40___internal___hyg_1__boxed_480_, v_a_00___x40___internal___hyg_2__boxed_481_);
v_r_483_ = lean_box_float32(v_res_482_);
return v_r_483_;
}
}
LEAN_EXPORT lean_object* l_Float32_maximumNumber___boxed(lean_object* v_a_00___x40___internal___hyg_486_, lean_object* v_a_00___x40___internal___hyg_487_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_488_; float v_a_00___x40___internal___hyg_2__boxed_489_; float v_res_490_; lean_object* v_r_491_; 
v_a_00___x40___internal___hyg_1__boxed_488_ = lean_unbox_float32(v_a_00___x40___internal___hyg_486_);
lean_dec_ref(v_a_00___x40___internal___hyg_486_);
v_a_00___x40___internal___hyg_2__boxed_489_ = lean_unbox_float32(v_a_00___x40___internal___hyg_487_);
lean_dec_ref(v_a_00___x40___internal___hyg_487_);
v_res_490_ = lean_float32_maximum_number(v_a_00___x40___internal___hyg_1__boxed_488_, v_a_00___x40___internal___hyg_2__boxed_489_);
v_r_491_ = lean_box_float32(v_res_490_);
return v_r_491_;
}
}
LEAN_EXPORT lean_object* l_Float32_scaleB___boxed(lean_object* v_x_498_, lean_object* v_i_499_){
_start:
{
float v_x_boxed_500_; float v_res_501_; lean_object* v_r_502_; 
v_x_boxed_500_ = lean_unbox_float32(v_x_498_);
lean_dec_ref(v_x_498_);
v_res_501_ = lean_float32_scaleb(v_x_boxed_500_, v_i_499_);
lean_dec(v_i_499_);
v_r_502_ = lean_box_float32(v_res_501_);
return v_r_502_;
}
}
LEAN_EXPORT lean_object* l_Float32_toFloat___boxed(lean_object* v_a_00___x40___internal___hyg_504_){
_start:
{
float v_a_00___x40___internal___hyg_1__boxed_505_; double v_res_506_; lean_object* v_r_507_; 
v_a_00___x40___internal___hyg_1__boxed_505_ = lean_unbox_float32(v_a_00___x40___internal___hyg_504_);
lean_dec_ref(v_a_00___x40___internal___hyg_504_);
v_res_506_ = lean_float32_to_float(v_a_00___x40___internal___hyg_1__boxed_505_);
v_r_507_ = lean_box_float(v_res_506_);
return v_r_507_;
}
}
LEAN_EXPORT lean_object* l_Float_toFloat32___boxed(lean_object* v_a_00___x40___internal___hyg_509_){
_start:
{
double v_a_00___x40___internal___hyg_1__boxed_510_; float v_res_511_; lean_object* v_r_512_; 
v_a_00___x40___internal___hyg_1__boxed_510_ = lean_unbox_float(v_a_00___x40___internal___hyg_509_);
lean_dec_ref(v_a_00___x40___internal___hyg_509_);
v_res_511_ = lean_float_to_float32(v_a_00___x40___internal___hyg_1__boxed_510_);
v_r_512_ = lean_box_float32(v_res_511_);
return v_r_512_;
}
}
lean_object* runtime_initialize_Init_Data_Float_Float(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Float_Model_Float32(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Float_Float32(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Float_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Float_Model_Float32(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Float32_nan = _init_l_Float32_nan();
l_Float32_inf = _init_l_Float32_inf();
l_instLTFloat32 = _init_l_instLTFloat32();
lean_mark_persistent(l_instLTFloat32);
l_instLEFloat32 = _init_l_instLEFloat32();
lean_mark_persistent(l_instLEFloat32);
l_instInhabitedFloat32 = _init_l_instInhabitedFloat32();
l_instReprAtomFloat32 = _init_l_instReprAtomFloat32();
lean_mark_persistent(l_instReprAtomFloat32);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Float_Float32(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Float_Float(uint8_t builtin);
lean_object* initialize_Init_Data_Float_Model_Float32(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Float_Float32(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Float_Float(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Float_Model_Float32(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Float_Float32(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Float_Float32(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Float_Float32(builtin);
}
#ifdef __cplusplus
}
#endif
