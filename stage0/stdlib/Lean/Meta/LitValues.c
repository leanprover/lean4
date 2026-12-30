// Lean compiler output
// Module: Lean.Meta.LitValues
// Imports: public import Lean.Meta.Basic import Init.While import Lean.Util.SafeExponentiation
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isRawNatLit(lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint16_t lean_uint16_of_nat(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
lean_object* l_Rat_neg(lean_object*);
uint64_t lean_int64_of_nat(lean_object*);
uint8_t l_Lean_isSafeBitVecWidth(lean_object*);
lean_object* l_BitVec_ofNat(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Rat_ofScientific(lean_object*, uint8_t, lean_object*);
lean_object* l_Rat_div(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_eagerReflBoolTrue;
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
uint32_t lean_int32_of_int(lean_object*);
float lean_float32_of_nat(lean_object*);
float l_Float32_ofScientific(lean_object*, uint8_t, lean_object*);
float lean_float32_negate(float);
uint32_t lean_float32_to_bits(float);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
double lean_float_of_nat(lean_object*);
double l_Float_ofScientific(lean_object*, uint8_t, lean_object*);
double lean_float_negate(double);
uint64_t lean_float_to_bits(double);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_instToExprInt_mkNat(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkStrLit(lean_object*);
lean_object* l_Lean_Expr_lit___override(lean_object*);
uint32_t l_Char_ofNat(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
uint8_t lean_uint8_of_nat(lean_object*);
lean_object* lean_uint8_to_nat(uint8_t);
lean_object* lean_uint16_to_nat(uint16_t);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
uint8_t lean_int8_of_int(lean_object*);
uint8_t lean_int8_of_nat(lean_object*);
uint8_t lean_int8_dec_le(uint8_t, uint8_t);
lean_object* lean_int8_to_int(uint8_t);
lean_object* l_Lean_instToExprInt8_mkNat(lean_object*);
uint16_t lean_int16_of_int(lean_object*);
uint16_t lean_int16_of_nat(lean_object*);
uint8_t lean_int16_dec_le(uint16_t, uint16_t);
lean_object* lean_int16_to_int(uint16_t);
lean_object* l_Lean_instToExprInt16_mkNat(lean_object*);
uint32_t lean_int32_of_nat(lean_object*);
uint8_t lean_int32_dec_le(uint32_t, uint32_t);
lean_object* lean_int32_to_int(uint32_t);
lean_object* l_Lean_instToExprInt32_mkNat(lean_object*);
uint64_t lean_int64_of_int(lean_object*);
uint8_t lean_int64_dec_le(uint64_t, uint64_t);
lean_object* lean_int64_to_int_sint(uint64_t);
lean_object* l_Lean_instToExprInt64_mkNat(lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getRawNatValue_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getRawNatValue_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_getOfNatValue_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l_Lean_Meta_getOfNatValue_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_getOfNatValue_x3f___closed__0_value;
static const lean_string_object l_Lean_Meta_getOfNatValue_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_getOfNatValue_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_getOfNatValue_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_getOfNatValue_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getOfNatValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l_Lean_Meta_getOfNatValue_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getOfNatValue_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_getOfNatValue_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l_Lean_Meta_getOfNatValue_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_getOfNatValue_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getOfNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getOfNatValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_getNatValue_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Meta_getNatValue_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_getNatValue_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_getNatValue_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getNatValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Meta_getNatValue_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_getNatValue_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getNatValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isNatValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isNatValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isNonZeroNatValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isNonZeroNatValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_getIntValue_x3f_spec__0(lean_object*);
static const lean_string_object l_Lean_Meta_getIntValue_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Meta_getIntValue_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_getIntValue_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Meta_getIntValue_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_getIntValue_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Meta_getIntValue_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__2_value;
static const lean_string_object l_Lean_Meta_getIntValue_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Meta_getIntValue_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__3_value;
static const lean_ctor_object l_Lean_Meta_getIntValue_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Meta_getIntValue_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Meta_getIntValue_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getIntValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isIntValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isIntValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Rat"};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(231, 55, 105, 214, 206, 30, 120, 51)}};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "OfScientific"};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ofScientific"};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(1, 219, 72, 84, 44, 38, 226, 47)}};
static const lean_ctor_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(101, 32, 126, 239, 82, 155, 222, 105)}};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatValue_x3f_getRatValueNum_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatValue_x3f_getRatValueNum_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_getRatValue_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l_Lean_Meta_getRatValue_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_getRatValue_x3f___closed__0_value;
static const lean_string_object l_Lean_Meta_getRatValue_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l_Lean_Meta_getRatValue_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_getRatValue_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_getRatValue_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getRatValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l_Lean_Meta_getRatValue_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getRatValue_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_getRatValue_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l_Lean_Meta_getRatValue_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_getRatValue_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getRatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getRatValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_getCharValue_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Char"};
static const lean_object* l_Lean_Meta_getCharValue_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_getCharValue_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_getCharValue_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getCharValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 67, 155, 167, 151, 71, 146, 196)}};
static const lean_ctor_object l_Lean_Meta_getCharValue_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getCharValue_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_getOfNatValue_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(27, 51, 10, 169, 25, 67, 44, 251)}};
static const lean_object* l_Lean_Meta_getCharValue_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_getCharValue_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getCharValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getCharValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getStringValue_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getByteArrayValue_x3f(lean_object*);
static const lean_string_object l_Lean_Meta_getFinValue_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fin"};
static const lean_object* l_Lean_Meta_getFinValue_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_getFinValue_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_getFinValue_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getFinValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_object* l_Lean_Meta_getFinValue_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_getFinValue_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFinValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFinValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_getBitVecValue_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l_Lean_Meta_getBitVecValue_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_getBitVecValue_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_getBitVecValue_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getBitVecValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_object* l_Lean_Meta_getBitVecValue_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_getBitVecValue_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_getBitVecValue_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getBitVecValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_getBitVecValue_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getBitVecValue_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_getOfNatValue_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 105, 192, 171, 214, 131, 43, 105)}};
static const lean_object* l_Lean_Meta_getBitVecValue_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_getBitVecValue_x3f___closed__2_value;
static const lean_string_object l_Lean_Meta_getBitVecValue_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ofNatLT"};
static const lean_object* l_Lean_Meta_getBitVecValue_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_getBitVecValue_x3f___closed__3_value;
static const lean_ctor_object l_Lean_Meta_getBitVecValue_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getBitVecValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_getBitVecValue_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getBitVecValue_x3f___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_getBitVecValue_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 44, 243, 4, 118, 78, 150, 28)}};
static const lean_object* l_Lean_Meta_getBitVecValue_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_getBitVecValue_x3f___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getBitVecValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getBitVecValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_getLitValueModulus_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__0;
static lean_once_cell_t l_Lean_Meta_getLitValueModulus_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__1;
static lean_once_cell_t l_Lean_Meta_getLitValueModulus_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__2;
static const lean_ctor_object l_Lean_Meta_getLitValueModulus_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(65536) << 1) | 1))}};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__3_value;
static const lean_ctor_object l_Lean_Meta_getLitValueModulus_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(256) << 1) | 1))}};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__4_value;
static const lean_string_object l_Lean_Meta_getLitValueModulus_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int64"};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__5_value;
static const lean_ctor_object l_Lean_Meta_getLitValueModulus_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(67, 100, 38, 50, 157, 43, 83, 90)}};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__6 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__6_value;
static const lean_string_object l_Lean_Meta_getLitValueModulus_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int32"};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__7_value;
static const lean_ctor_object l_Lean_Meta_getLitValueModulus_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(202, 24, 245, 188, 10, 96, 206, 241)}};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__8 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__8_value;
static const lean_string_object l_Lean_Meta_getLitValueModulus_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int16"};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__9 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__9_value;
static const lean_ctor_object l_Lean_Meta_getLitValueModulus_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(61, 121, 89, 120, 57, 100, 28, 22)}};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__10 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__10_value;
static const lean_string_object l_Lean_Meta_getLitValueModulus_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Int8"};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__11 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__11_value;
static const lean_ctor_object l_Lean_Meta_getLitValueModulus_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__11_value),LEAN_SCALAR_PTR_LITERAL(17, 171, 155, 218, 43, 77, 1, 67)}};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__12 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__12_value;
static const lean_string_object l_Lean_Meta_getLitValueModulus_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__13 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__13_value;
static const lean_ctor_object l_Lean_Meta_getLitValueModulus_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__13_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__14 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__14_value;
static const lean_string_object l_Lean_Meta_getLitValueModulus_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__15 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__15_value;
static const lean_ctor_object l_Lean_Meta_getLitValueModulus_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__16 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__16_value;
static const lean_string_object l_Lean_Meta_getLitValueModulus_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__17 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__17_value;
static const lean_ctor_object l_Lean_Meta_getLitValueModulus_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__18 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__18_value;
static const lean_string_object l_Lean_Meta_getLitValueModulus_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__19 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__19_value;
static const lean_ctor_object l_Lean_Meta_getLitValueModulus_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__19_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l_Lean_Meta_getLitValueModulus_x3f___closed__20 = (const lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__20_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getLitValueModulus_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getLitValueModulus_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUInt8Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getUInt8Value_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUInt16Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getUInt16Value_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUInt32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getUInt32Value_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUInt64Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getUInt64Value_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_getSignedOfNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getSignedOfNatValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getInt8Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getInt8Value_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getInt16Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getInt16Value_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getInt32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getInt32Value_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getInt64Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getInt64Value_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Float"};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 69, 114, 85, 163, 177, 220, 67)}};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFloatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFloatValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Float32"};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 232, 182, 48, 64, 193, 160, 231)}};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFloat32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getFloat32Value_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_floatLitValuesEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_floatLitValuesEq_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__0;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__1;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__2;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__3;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__4;
static const lean_string_object l_Lean_Meta_normLitValue___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l_Lean_Meta_normLitValue___closed__5 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__5_value;
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_normLitValue___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_normLitValue___closed__5_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l_Lean_Meta_normLitValue___closed__6 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__6_value;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__7;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__8;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__9;
static const lean_string_object l_Lean_Meta_normLitValue___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instOfNat"};
static const lean_object* l_Lean_Meta_normLitValue___closed__10 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__10_value;
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getFinValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_normLitValue___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_normLitValue___closed__10_value),LEAN_SCALAR_PTR_LITERAL(92, 84, 52, 176, 228, 163, 228, 83)}};
static const lean_object* l_Lean_Meta_normLitValue___closed__11 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__11_value;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__12;
static const lean_string_object l_Lean_Meta_normLitValue___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instNeZeroSucc"};
static const lean_object* l_Lean_Meta_normLitValue___closed__13 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__13_value;
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getNatValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_normLitValue___closed__14_value_aux_0),((lean_object*)&l_Lean_Meta_normLitValue___closed__13_value),LEAN_SCALAR_PTR_LITERAL(163, 205, 35, 215, 215, 220, 7, 150)}};
static const lean_object* l_Lean_Meta_normLitValue___closed__14 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__14_value;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__15;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__16;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__17;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__18;
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__19_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_normLitValue___closed__19_value_aux_0),((lean_object*)&l_Lean_Meta_normLitValue___closed__10_value),LEAN_SCALAR_PTR_LITERAL(106, 22, 191, 22, 91, 53, 63, 20)}};
static const lean_object* l_Lean_Meta_normLitValue___closed__19 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__19_value;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__20;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__21;
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_normLitValue___closed__22_value_aux_0),((lean_object*)&l_Lean_Meta_normLitValue___closed__10_value),LEAN_SCALAR_PTR_LITERAL(100, 85, 82, 103, 43, 170, 82, 231)}};
static const lean_object* l_Lean_Meta_normLitValue___closed__22 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__22_value;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__23;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__24;
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_normLitValue___closed__25_value_aux_0),((lean_object*)&l_Lean_Meta_normLitValue___closed__10_value),LEAN_SCALAR_PTR_LITERAL(112, 78, 205, 187, 174, 188, 116, 224)}};
static const lean_object* l_Lean_Meta_normLitValue___closed__25 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__25_value;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__26;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__27;
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__13_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_normLitValue___closed__28_value_aux_0),((lean_object*)&l_Lean_Meta_normLitValue___closed__10_value),LEAN_SCALAR_PTR_LITERAL(8, 204, 85, 89, 36, 115, 101, 7)}};
static const lean_object* l_Lean_Meta_normLitValue___closed__28 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__28_value;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__29;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lean_Meta_normLitValue___closed__30;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__31;
static const lean_string_object l_Lean_Meta_normLitValue___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instNeg"};
static const lean_object* l_Lean_Meta_normLitValue___closed__32 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__32_value;
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__33_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__11_value),LEAN_SCALAR_PTR_LITERAL(17, 171, 155, 218, 43, 77, 1, 67)}};
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_normLitValue___closed__33_value_aux_0),((lean_object*)&l_Lean_Meta_normLitValue___closed__32_value),LEAN_SCALAR_PTR_LITERAL(50, 136, 113, 74, 244, 2, 252, 64)}};
static const lean_object* l_Lean_Meta_normLitValue___closed__33 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__33_value;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__34;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l_Lean_Meta_normLitValue___closed__35;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__36;
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(61, 121, 89, 120, 57, 100, 28, 22)}};
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_normLitValue___closed__37_value_aux_0),((lean_object*)&l_Lean_Meta_normLitValue___closed__32_value),LEAN_SCALAR_PTR_LITERAL(62, 21, 130, 152, 152, 188, 226, 171)}};
static const lean_object* l_Lean_Meta_normLitValue___closed__37 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__37_value;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__38;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static uint32_t l_Lean_Meta_normLitValue___closed__39;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__40;
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__41_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(202, 24, 245, 188, 10, 96, 206, 241)}};
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_normLitValue___closed__41_value_aux_0),((lean_object*)&l_Lean_Meta_normLitValue___closed__32_value),LEAN_SCALAR_PTR_LITERAL(133, 86, 165, 75, 15, 11, 161, 233)}};
static const lean_object* l_Lean_Meta_normLitValue___closed__41 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__41_value;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__42;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_Meta_normLitValue___closed__43;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__44;
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__45_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getLitValueModulus_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(67, 100, 38, 50, 157, 43, 83, 90)}};
static const lean_ctor_object l_Lean_Meta_normLitValue___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_normLitValue___closed__45_value_aux_0),((lean_object*)&l_Lean_Meta_normLitValue___closed__32_value),LEAN_SCALAR_PTR_LITERAL(24, 152, 19, 102, 101, 167, 71, 92)}};
static const lean_object* l_Lean_Meta_normLitValue___closed__45 = (const lean_object*)&l_Lean_Meta_normLitValue___closed__45_value;
static lean_once_cell_t l_Lean_Meta_normLitValue___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_normLitValue___closed__46;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_normLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_normLitValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__0 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__1 = (const lean_object*)&l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatLitValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isNegLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isNegLitValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue_isRatOfNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue_isRatOfNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isLitValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_litToCtor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l_Lean_Meta_litToCtor___closed__0 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__0_value;
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getNatValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_litToCtor___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_litToCtor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 165, 73, 246, 125, 40, 156, 223)}};
static const lean_object* l_Lean_Meta_litToCtor___closed__1 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__1_value;
static lean_once_cell_t l_Lean_Meta_litToCtor___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_litToCtor___closed__2;
static const lean_string_object l_Lean_Meta_litToCtor___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l_Lean_Meta_litToCtor___closed__3 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__3_value;
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getNatValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_litToCtor___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_litToCtor___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 81, 163, 94, 71, 156, 90, 186)}};
static const lean_object* l_Lean_Meta_litToCtor___closed__4 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__4_value;
static lean_once_cell_t l_Lean_Meta_litToCtor___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_litToCtor___closed__5;
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_litToCtor___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_getOfNatValue_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(192, 66, 133, 102, 95, 170, 134, 92)}};
static const lean_object* l_Lean_Meta_litToCtor___closed__6 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__6_value;
static lean_once_cell_t l_Lean_Meta_litToCtor___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_litToCtor___closed__7;
static const lean_string_object l_Lean_Meta_litToCtor___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "negSucc"};
static const lean_object* l_Lean_Meta_litToCtor___closed__8 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__8_value;
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getIntValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_litToCtor___closed__9_value_aux_0),((lean_object*)&l_Lean_Meta_litToCtor___closed__8_value),LEAN_SCALAR_PTR_LITERAL(181, 236, 205, 0, 179, 53, 99, 201)}};
static const lean_object* l_Lean_Meta_litToCtor___closed__9 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__9_value;
static lean_once_cell_t l_Lean_Meta_litToCtor___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_litToCtor___closed__10;
static lean_once_cell_t l_Lean_Meta_litToCtor___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_litToCtor___closed__11;
static const lean_string_object l_Lean_Meta_litToCtor___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l_Lean_Meta_litToCtor___closed__12 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__12_value;
static const lean_string_object l_Lean_Meta_litToCtor___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l_Lean_Meta_litToCtor___closed__13 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__13_value;
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_litToCtor___closed__12_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_litToCtor___closed__14_value_aux_0),((lean_object*)&l_Lean_Meta_litToCtor___closed__13_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l_Lean_Meta_litToCtor___closed__14 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__14_value;
static lean_once_cell_t l_Lean_Meta_litToCtor___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_litToCtor___closed__15;
static lean_once_cell_t l_Lean_Meta_litToCtor___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_litToCtor___closed__16;
static const lean_string_object l_Lean_Meta_litToCtor___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLTNat"};
static const lean_object* l_Lean_Meta_litToCtor___closed__17 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__17_value;
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_litToCtor___closed__17_value),LEAN_SCALAR_PTR_LITERAL(141, 27, 201, 217, 48, 203, 85, 203)}};
static const lean_object* l_Lean_Meta_litToCtor___closed__18 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__18_value;
static lean_once_cell_t l_Lean_Meta_litToCtor___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_litToCtor___closed__19;
static const lean_string_object l_Lean_Meta_litToCtor___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "of_decide_eq_true"};
static const lean_object* l_Lean_Meta_litToCtor___closed__20 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__20_value;
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_litToCtor___closed__20_value),LEAN_SCALAR_PTR_LITERAL(199, 143, 142, 104, 169, 34, 63, 25)}};
static const lean_object* l_Lean_Meta_litToCtor___closed__21 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__21_value;
static lean_once_cell_t l_Lean_Meta_litToCtor___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_litToCtor___closed__22;
static const lean_string_object l_Lean_Meta_litToCtor___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decLt"};
static const lean_object* l_Lean_Meta_litToCtor___closed__23 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__23_value;
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getNatValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_litToCtor___closed__24_value_aux_0),((lean_object*)&l_Lean_Meta_litToCtor___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 116, 195, 81, 41, 93, 3, 179)}};
static const lean_object* l_Lean_Meta_litToCtor___closed__24 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__24_value;
static lean_once_cell_t l_Lean_Meta_litToCtor___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_litToCtor___closed__25;
static const lean_string_object l_Lean_Meta_litToCtor___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Lean_Meta_litToCtor___closed__26 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__26_value;
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getFinValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Lean_Meta_litToCtor___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_litToCtor___closed__27_value_aux_0),((lean_object*)&l_Lean_Meta_litToCtor___closed__26_value),LEAN_SCALAR_PTR_LITERAL(30, 240, 210, 97, 67, 170, 216, 80)}};
static const lean_object* l_Lean_Meta_litToCtor___closed__27 = (const lean_object*)&l_Lean_Meta_litToCtor___closed__27_value;
static lean_once_cell_t l_Lean_Meta_litToCtor___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_litToCtor___closed__28;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_litToCtor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_litToCtor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__2_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__3_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__4_value_aux_0),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(98, 170, 59, 223, 79, 132, 139, 119)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__4 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__4_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__5 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_getListLitOf_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_getListLitOf_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_getListLitOf_x3f___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getListLitOf_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getListLitOf_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getListLitOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getListLitOf_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getListLit_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getListLit_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_getListLit_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_getListLit_x3f___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_getListLit_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_getListLit_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getListLit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getListLit_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_getArrayLitOf_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "toArray"};
static const lean_object* l_Lean_Meta_getArrayLitOf_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_getArrayLitOf_x3f___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_getArrayLitOf_x3f___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Meta_getArrayLitOf_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getArrayLitOf_x3f___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_getArrayLitOf_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 54, 189, 64, 249, 49, 198, 116)}};
static const lean_object* l_Lean_Meta_getArrayLitOf_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_getArrayLitOf_x3f___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getArrayLitOf_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getArrayLitOf_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getArrayLitOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getArrayLitOf_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getArrayLit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getArrayLit_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getRawNatValue_x3f(lean_object* v_e_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = l_Lean_Expr_consumeMData(v_e_1_);
if (lean_ptr_tag(v___x_2_) == 9)
{
lean_object* v_a_3_; 
v_a_3_ = lean_ctor_get(v___x_2_, 0);
lean_inc_ref(v_a_3_);
lean_dec_ref_known(v___x_2_, 1);
if (lean_ptr_tag(v_a_3_) == 0)
{
lean_object* v_val_4_; lean_object* v___x_6_; uint8_t v_isShared_7_; uint8_t v_isSharedCheck_11_; 
v_val_4_ = lean_ctor_get(v_a_3_, 0);
v_isSharedCheck_11_ = !lean_is_exclusive(v_a_3_);
if (v_isSharedCheck_11_ == 0)
{
v___x_6_ = v_a_3_;
v_isShared_7_ = v_isSharedCheck_11_;
goto v_resetjp_5_;
}
else
{
lean_inc(v_val_4_);
lean_dec(v_a_3_);
v___x_6_ = lean_box(0);
v_isShared_7_ = v_isSharedCheck_11_;
goto v_resetjp_5_;
}
v_resetjp_5_:
{
lean_object* v___x_9_; 
if (v_isShared_7_ == 0)
{
lean_ctor_set_tag(v___x_6_, 1);
v___x_9_ = v___x_6_;
goto v_reusejp_8_;
}
else
{
lean_object* v_reuseFailAlloc_10_; 
v_reuseFailAlloc_10_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_10_, 0, v_val_4_);
v___x_9_ = v_reuseFailAlloc_10_;
goto v_reusejp_8_;
}
v_reusejp_8_:
{
return v___x_9_;
}
}
}
else
{
lean_object* v___x_12_; 
lean_dec_ref(v_a_3_);
v___x_12_ = lean_box(0);
return v___x_12_;
}
}
else
{
lean_object* v___x_13_; 
lean_dec_ref(v___x_2_);
v___x_13_ = lean_box(0);
return v___x_13_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getRawNatValue_x3f___boxed(lean_object* v_e_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = l_Lean_Meta_getRawNatValue_x3f(v_e_14_);
lean_dec_ref(v_e_14_);
return v_res_15_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getOfNatValue_x3f(lean_object* v_e_21_, lean_object* v_typeDeclName_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_){
_start:
{
lean_object* v___y_34_; uint8_t v___y_35_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_21_, v_a_24_);
v___y_34_ = _res.v0;
v___y_35_ = _res.v1;
}
if (v___y_35_ == 0)
{
lean_object* v___x_36_; uint8_t v___x_37_; 
v___x_36_ = l_Lean_Expr_cleanupAnnotations(v___y_34_);
lean_dec(v___y_34_);
v___x_37_ = l_Lean_Expr_isApp(v___x_36_);
if (v___x_37_ == 0)
{
lean_dec_ref(v___x_36_);
goto v___jp_28_;
}
else
{
lean_object* v___x_38_; uint8_t v___x_39_; 
v___x_38_ = l_Lean_Expr_appFnCleanup___redArg(v___x_36_);
lean_dec_ref(v___x_36_);
v___x_39_ = l_Lean_Expr_isApp(v___x_38_);
if (v___x_39_ == 0)
{
lean_dec_ref(v___x_38_);
goto v___jp_28_;
}
else
{
lean_object* v___x_40_; uint8_t v___x_41_; 
v___x_40_ = l_Lean_Expr_appFnCleanup___redArg(v___x_38_);
v___x_41_ = l_Lean_Expr_isApp(v___x_40_);
if (v___x_41_ == 0)
{
lean_dec_ref(v___x_40_);
lean_dec_ref(v___x_38_);
goto v___jp_28_;
}
else
{
lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v___x_44_; 
v___x_42_ = l_Lean_Expr_appFnCleanup___redArg(v___x_40_);
v___x_43_ = ((lean_object*)(l_Lean_Meta_getOfNatValue_x3f___closed__2));
v___x_44_ = l_Lean_Expr_isConstOf(v___x_42_, v___x_43_);
lean_dec_ref(v___x_42_);
if (v___x_44_ == 0)
{
lean_dec_ref(v___x_40_);
lean_dec_ref(v___x_38_);
goto v___jp_28_;
}
else
{
lean_object* v_arg_45_; lean_object* v_arg_46_; lean_object* v___y_47_; uint8_t v___y_48_; 
v_arg_45_ = lean_ctor_get(v___x_38_, 1);
lean_inc_ref(v_arg_45_);
lean_dec_ref(v___x_38_);
v_arg_46_ = lean_ctor_get(v___x_40_, 1);
lean_inc_ref(v_arg_46_);
lean_dec_ref(v___x_40_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_arg_46_, v_a_23_, v_a_24_, v_a_25_, v_a_26_);
v___y_47_ = _res.v0;
v___y_48_ = _res.v1;
}
if (v___y_48_ == 0)
{
lean_object* v___x_49_; uint8_t v___x_50_; 
v___x_49_ = l_Lean_Expr_getAppFn(v___y_47_);
v___x_50_ = l_Lean_Expr_isConstOf(v___x_49_, v_typeDeclName_22_);
lean_dec_ref(v___x_49_);
if (v___x_50_ == 0)
{
lean_object* v___x_51_; uint8_t v_tag_52_; 
lean_dec(v___y_47_);
lean_dec_ref(v_arg_45_);
v___x_51_ = lean_box(0);
v_tag_52_ = 0;
struct lean_results_1 _res = {v___x_51_, v_tag_52_};
return _res;
}
else
{
lean_object* v___x_53_; 
v___x_53_ = l_Lean_Expr_consumeMData(v_arg_45_);
lean_dec_ref(v_arg_45_);
if (lean_ptr_tag(v___x_53_) == 9)
{
lean_object* v_a_54_; 
v_a_54_ = lean_ctor_get(v___x_53_, 0);
lean_inc_ref(v_a_54_);
lean_dec_ref_known(v___x_53_, 1);
if (lean_ptr_tag(v_a_54_) == 0)
{
lean_object* v_val_55_; lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_64_; 
v_val_55_ = lean_ctor_get(v_a_54_, 0);
v_isSharedCheck_64_ = !lean_is_exclusive(v_a_54_);
if (v_isSharedCheck_64_ == 0)
{
v___x_57_ = v_a_54_;
v_isShared_58_ = v_isSharedCheck_64_;
goto v_resetjp_56_;
}
else
{
lean_inc(v_val_55_);
lean_dec(v_a_54_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_64_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
lean_object* v___x_59_; lean_object* v___x_61_; 
v___x_59_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_59_, 0, v_val_55_);
lean_ctor_set(v___x_59_, 1, v___y_47_);
if (v_isShared_58_ == 0)
{
lean_ctor_set_tag(v___x_57_, 1);
lean_ctor_set(v___x_57_, 0, v___x_59_);
v___x_61_ = v___x_57_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v___x_59_);
v___x_61_ = v_reuseFailAlloc_63_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
uint8_t v_tag_62_; 
v_tag_62_ = 0;
struct lean_results_1 _res = {v___x_61_, v_tag_62_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_54_);
lean_dec(v___y_47_);
goto v___jp_31_;
}
}
else
{
lean_dec_ref(v___x_53_);
lean_dec(v___y_47_);
goto v___jp_31_;
}
}
}
else
{
uint8_t v_tag_65_; 
lean_dec_ref(v_arg_45_);
v_tag_65_ = 1;
struct lean_results_1 _res = {v___y_47_, v_tag_65_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_66_; 
v_tag_66_ = 1;
struct lean_results_1 _res = {v___y_34_, v_tag_66_};
return _res;
}
v___jp_28_:
{
lean_object* v___x_29_; uint8_t v_tag_30_; 
v___x_29_ = lean_box(0);
v_tag_30_ = 0;
struct lean_results_1 _res = {v___x_29_, v_tag_30_};
return _res;
}
v___jp_31_:
{
lean_object* v___x_32_; uint8_t v_tag_33_; 
v___x_32_ = lean_box(0);
v_tag_33_ = 0;
struct lean_results_1 _res = {v___x_32_, v_tag_33_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getOfNatValue_x3f___boxed(lean_object* v_e_67_, lean_object* v_typeDeclName_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
lean_object* v_res_74_; 
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_67_, v_typeDeclName_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_);
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
lean_dec(v_a_72_);
lean_dec_ref(v_a_71_);
lean_dec(v_a_70_);
lean_dec_ref(v_a_69_);
lean_dec(v_typeDeclName_68_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object* v_e_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_){
_start:
{
lean_object* v_e_84_; lean_object* v___x_85_; 
v_e_84_ = l_Lean_Expr_consumeMData(v_e_78_);
v___x_85_ = l_Lean_Meta_getRawNatValue_x3f(v_e_84_);
if (lean_obj_tag(v___x_85_) == 1)
{
uint8_t v_tag_86_; 
lean_dec_ref(v_e_84_);
v_tag_86_ = 0;
struct lean_results_1 _res = {v___x_85_, v_tag_86_};
return _res;
}
else
{
lean_object* v___x_87_; lean_object* v___y_88_; uint8_t v___y_89_; 
lean_dec(v___x_85_);
v___x_87_ = ((lean_object*)(l_Lean_Meta_getNatValue_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_84_, v___x_87_, v_a_79_, v_a_80_, v_a_81_, v_a_82_);
v___y_88_ = _res.v0;
v___y_89_ = _res.v1;
}
if (v___y_89_ == 0)
{
if (lean_obj_tag(v___y_88_) == 1)
{
lean_object* v_val_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_99_; 
v_val_90_ = lean_ctor_get(v___y_88_, 0);
v_isSharedCheck_99_ = !lean_is_exclusive(v___y_88_);
if (v_isSharedCheck_99_ == 0)
{
v___x_92_ = v___y_88_;
v_isShared_93_ = v_isSharedCheck_99_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_val_90_);
lean_dec(v___y_88_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_99_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
lean_object* v_fst_94_; lean_object* v___x_96_; 
v_fst_94_ = lean_ctor_get(v_val_90_, 0);
lean_inc(v_fst_94_);
lean_dec(v_val_90_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 0, v_fst_94_);
v___x_96_ = v___x_92_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v_fst_94_);
v___x_96_ = v_reuseFailAlloc_98_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
uint8_t v_tag_97_; 
v_tag_97_ = 0;
struct lean_results_1 _res = {v___x_96_, v_tag_97_};
return _res;
}
}
}
else
{
lean_object* v___x_100_; uint8_t v_tag_101_; 
lean_dec(v___y_88_);
v___x_100_ = lean_box(0);
v_tag_101_ = 0;
struct lean_results_1 _res = {v___x_100_, v_tag_101_};
return _res;
}
}
else
{
uint8_t v_tag_102_; 
v_tag_102_ = 1;
struct lean_results_1 _res = {v___y_88_, v_tag_102_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getNatValue_x3f___boxed(lean_object* v_e_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_){
_start:
{
lean_object* v_res_109_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_e_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
lean_dec(v_a_107_);
lean_dec_ref(v_a_106_);
lean_dec(v_a_105_);
lean_dec_ref(v_a_104_);
lean_dec_ref(v_e_103_);
return v_res_109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isNatValue(lean_object* v_e_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_){
_start:
{
lean_object* v_e_116_; uint8_t v___x_117_; 
v_e_116_ = l_Lean_Expr_consumeMData(v_e_110_);
v___x_117_ = l_Lean_Expr_isRawNatLit(v_e_116_);
if (v___x_117_ == 0)
{
lean_object* v___y_118_; uint8_t v___y_119_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_116_, v_a_112_);
v___y_118_ = _res.v0;
v___y_119_ = _res.v1;
}
if (v___y_119_ == 0)
{
lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_120_ = l_Lean_Expr_cleanupAnnotations(v___y_118_);
lean_dec(v___y_118_);
v___x_121_ = l_Lean_Expr_isApp(v___x_120_);
if (v___x_121_ == 0)
{
uint8_t v_tag_122_; lean_object* v___x_123_; 
lean_dec_ref(v___x_120_);
v_tag_122_ = 0;
v___x_123_ = lean_box(v___x_117_);
struct lean_results_1 _res = {v___x_123_, v_tag_122_};
return _res;
}
else
{
lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_124_ = l_Lean_Expr_appFnCleanup___redArg(v___x_120_);
lean_dec_ref(v___x_120_);
v___x_125_ = l_Lean_Expr_isApp(v___x_124_);
if (v___x_125_ == 0)
{
uint8_t v_tag_126_; lean_object* v___x_127_; 
lean_dec_ref(v___x_124_);
v_tag_126_ = 0;
v___x_127_ = lean_box(v___x_117_);
struct lean_results_1 _res = {v___x_127_, v_tag_126_};
return _res;
}
else
{
lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_128_ = l_Lean_Expr_appFnCleanup___redArg(v___x_124_);
v___x_129_ = l_Lean_Expr_isApp(v___x_128_);
if (v___x_129_ == 0)
{
uint8_t v_tag_130_; lean_object* v___x_131_; 
lean_dec_ref(v___x_128_);
lean_dec_ref(v___x_124_);
v_tag_130_ = 0;
v___x_131_ = lean_box(v___x_117_);
struct lean_results_1 _res = {v___x_131_, v_tag_130_};
return _res;
}
else
{
lean_object* v___x_132_; lean_object* v___x_133_; uint8_t v___x_134_; 
v___x_132_ = l_Lean_Expr_appFnCleanup___redArg(v___x_128_);
v___x_133_ = ((lean_object*)(l_Lean_Meta_getOfNatValue_x3f___closed__2));
v___x_134_ = l_Lean_Expr_isConstOf(v___x_132_, v___x_133_);
lean_dec_ref(v___x_132_);
if (v___x_134_ == 0)
{
uint8_t v_tag_135_; lean_object* v___x_136_; 
lean_dec_ref(v___x_128_);
lean_dec_ref(v___x_124_);
v_tag_135_ = 0;
v___x_136_ = lean_box(v___x_117_);
struct lean_results_1 _res = {v___x_136_, v_tag_135_};
return _res;
}
else
{
lean_object* v_arg_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v_arg_137_ = lean_ctor_get(v___x_124_, 1);
lean_inc_ref(v_arg_137_);
lean_dec_ref(v___x_124_);
v___x_138_ = l_Lean_Expr_consumeMData(v_arg_137_);
lean_dec_ref(v_arg_137_);
v___x_139_ = l_Lean_Expr_isRawNatLit(v___x_138_);
lean_dec_ref(v___x_138_);
if (v___x_139_ == 0)
{
uint8_t v_tag_140_; lean_object* v___x_141_; 
lean_dec_ref(v___x_128_);
v_tag_140_ = 0;
v___x_141_ = lean_box(v___x_139_);
struct lean_results_1 _res = {v___x_141_, v_tag_140_};
return _res;
}
else
{
lean_object* v_arg_142_; lean_object* v___y_143_; uint8_t v___y_144_; 
v_arg_142_ = lean_ctor_get(v___x_128_, 1);
lean_inc_ref(v_arg_142_);
lean_dec_ref(v___x_128_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_arg_142_, v_a_111_, v_a_112_, v_a_113_, v_a_114_);
v___y_143_ = _res.v0;
v___y_144_ = _res.v1;
}
if (v___y_144_ == 0)
{
lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; uint8_t v_tag_148_; lean_object* v___x_149_; 
v___x_145_ = l_Lean_Expr_getAppFn(v___y_143_);
lean_dec(v___y_143_);
v___x_146_ = ((lean_object*)(l_Lean_Meta_getNatValue_x3f___closed__1));
v___x_147_ = l_Lean_Expr_isConstOf(v___x_145_, v___x_146_);
lean_dec_ref(v___x_145_);
v_tag_148_ = 0;
v___x_149_ = lean_box(v___x_147_);
struct lean_results_1 _res = {v___x_149_, v_tag_148_};
return _res;
}
else
{
uint8_t v_tag_150_; 
v_tag_150_ = 1;
struct lean_results_1 _res = {v___y_143_, v_tag_150_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_151_; 
v_tag_151_ = 1;
struct lean_results_1 _res = {v___y_118_, v_tag_151_};
return _res;
}
}
else
{
uint8_t v_tag_152_; lean_object* v___x_153_; 
lean_dec_ref(v_e_116_);
v_tag_152_ = 0;
v___x_153_ = lean_box(v___x_117_);
struct lean_results_1 _res = {v___x_153_, v_tag_152_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isNatValue___boxed(lean_object* v_e_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
lean_object* v_res_160_; 
{
struct lean_results_1 _res = l_Lean_Meta_isNatValue(v_e_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v_res_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_160_, 0, _res.v0);
}
lean_dec(v_a_158_);
lean_dec_ref(v_a_157_);
lean_dec(v_a_156_);
lean_dec_ref(v_a_155_);
lean_dec_ref(v_e_154_);
return v_res_160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isNonZeroNatValue(lean_object* v_e_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_){
_start:
{
lean_object* v_e_175_; lean_object* v___y_177_; lean_object* v___y_178_; lean_object* v___y_179_; lean_object* v___y_180_; 
v_e_175_ = l_Lean_Expr_consumeMData(v_e_161_);
if (lean_ptr_tag(v_e_175_) == 9)
{
lean_object* v_a_211_; 
v_a_211_ = lean_ctor_get(v_e_175_, 0);
if (lean_ptr_tag(v_a_211_) == 0)
{
lean_object* v_val_212_; lean_object* v___x_213_; uint8_t v___x_214_; 
lean_inc_ref(v_a_211_);
lean_dec_ref_known(v_e_175_, 1);
v_val_212_ = lean_ctor_get(v_a_211_, 0);
lean_inc(v_val_212_);
lean_dec_ref_known(v_a_211_, 1);
v___x_213_ = lean_unsigned_to_nat(0u);
v___x_214_ = lean_nat_dec_eq(v_val_212_, v___x_213_);
lean_dec(v_val_212_);
if (v___x_214_ == 0)
{
uint8_t v___x_215_; uint8_t v_tag_216_; lean_object* v___x_217_; 
v___x_215_ = 1;
v_tag_216_ = 0;
v___x_217_ = lean_box(v___x_215_);
struct lean_results_1 _res = {v___x_217_, v_tag_216_};
return _res;
}
else
{
uint8_t v___x_218_; uint8_t v_tag_219_; lean_object* v___x_220_; 
v___x_218_ = 0;
v_tag_219_ = 0;
v___x_220_ = lean_box(v___x_218_);
struct lean_results_1 _res = {v___x_220_, v_tag_219_};
return _res;
}
}
else
{
v___y_177_ = v_a_162_;
v___y_178_ = v_a_163_;
v___y_179_ = v_a_164_;
v___y_180_ = v_a_165_;
goto v___jp_176_;
}
}
else
{
v___y_177_ = v_a_162_;
v___y_178_ = v_a_163_;
v___y_179_ = v_a_164_;
v___y_180_ = v_a_165_;
goto v___jp_176_;
}
v___jp_167_:
{
uint8_t v___x_168_; uint8_t v_tag_169_; lean_object* v___x_170_; 
v___x_168_ = 0;
v_tag_169_ = 0;
v___x_170_ = lean_box(v___x_168_);
struct lean_results_1 _res = {v___x_170_, v_tag_169_};
return _res;
}
v___jp_171_:
{
uint8_t v___x_172_; uint8_t v_tag_173_; lean_object* v___x_174_; 
v___x_172_ = 0;
v_tag_173_ = 0;
v___x_174_ = lean_box(v___x_172_);
struct lean_results_1 _res = {v___x_174_, v_tag_173_};
return _res;
}
v___jp_176_:
{
lean_object* v___y_181_; uint8_t v___y_182_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_175_, v___y_178_);
v___y_181_ = _res.v0;
v___y_182_ = _res.v1;
}
if (v___y_182_ == 0)
{
lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_183_ = l_Lean_Expr_cleanupAnnotations(v___y_181_);
lean_dec(v___y_181_);
v___x_184_ = l_Lean_Expr_isApp(v___x_183_);
if (v___x_184_ == 0)
{
lean_dec_ref(v___x_183_);
goto v___jp_171_;
}
else
{
lean_object* v___x_185_; uint8_t v___x_186_; 
v___x_185_ = l_Lean_Expr_appFnCleanup___redArg(v___x_183_);
lean_dec_ref(v___x_183_);
v___x_186_ = l_Lean_Expr_isApp(v___x_185_);
if (v___x_186_ == 0)
{
lean_dec_ref(v___x_185_);
goto v___jp_171_;
}
else
{
lean_object* v___x_187_; uint8_t v___x_188_; 
v___x_187_ = l_Lean_Expr_appFnCleanup___redArg(v___x_185_);
v___x_188_ = l_Lean_Expr_isApp(v___x_187_);
if (v___x_188_ == 0)
{
lean_dec_ref(v___x_187_);
lean_dec_ref(v___x_185_);
goto v___jp_171_;
}
else
{
lean_object* v___x_189_; lean_object* v___x_190_; uint8_t v___x_191_; 
v___x_189_ = l_Lean_Expr_appFnCleanup___redArg(v___x_187_);
v___x_190_ = ((lean_object*)(l_Lean_Meta_getOfNatValue_x3f___closed__2));
v___x_191_ = l_Lean_Expr_isConstOf(v___x_189_, v___x_190_);
lean_dec_ref(v___x_189_);
if (v___x_191_ == 0)
{
lean_dec_ref(v___x_187_);
lean_dec_ref(v___x_185_);
goto v___jp_171_;
}
else
{
lean_object* v_arg_192_; lean_object* v___x_193_; 
v_arg_192_ = lean_ctor_get(v___x_185_, 1);
lean_inc_ref(v_arg_192_);
lean_dec_ref(v___x_185_);
v___x_193_ = l_Lean_Expr_consumeMData(v_arg_192_);
lean_dec_ref(v_arg_192_);
if (lean_ptr_tag(v___x_193_) == 9)
{
lean_object* v_a_194_; 
v_a_194_ = lean_ctor_get(v___x_193_, 0);
lean_inc_ref(v_a_194_);
lean_dec_ref_known(v___x_193_, 1);
if (lean_ptr_tag(v_a_194_) == 0)
{
lean_object* v_val_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v_val_195_ = lean_ctor_get(v_a_194_, 0);
lean_inc(v_val_195_);
lean_dec_ref_known(v_a_194_, 1);
v___x_196_ = lean_unsigned_to_nat(0u);
v___x_197_ = lean_nat_dec_eq(v_val_195_, v___x_196_);
lean_dec(v_val_195_);
if (v___x_197_ == 0)
{
lean_object* v_arg_198_; lean_object* v___y_199_; uint8_t v___y_200_; 
v_arg_198_ = lean_ctor_get(v___x_187_, 1);
lean_inc_ref(v_arg_198_);
lean_dec_ref(v___x_187_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_arg_198_, v___y_177_, v___y_178_, v___y_179_, v___y_180_);
v___y_199_ = _res.v0;
v___y_200_ = _res.v1;
}
if (v___y_200_ == 0)
{
lean_object* v___x_201_; lean_object* v___x_202_; uint8_t v___x_203_; uint8_t v_tag_204_; lean_object* v___x_205_; 
v___x_201_ = l_Lean_Expr_getAppFn(v___y_199_);
lean_dec(v___y_199_);
v___x_202_ = ((lean_object*)(l_Lean_Meta_getNatValue_x3f___closed__1));
v___x_203_ = l_Lean_Expr_isConstOf(v___x_201_, v___x_202_);
lean_dec_ref(v___x_201_);
v_tag_204_ = 0;
v___x_205_ = lean_box(v___x_203_);
struct lean_results_1 _res = {v___x_205_, v_tag_204_};
return _res;
}
else
{
uint8_t v_tag_206_; 
v_tag_206_ = 1;
struct lean_results_1 _res = {v___y_199_, v_tag_206_};
return _res;
}
}
else
{
uint8_t v___x_207_; uint8_t v_tag_208_; lean_object* v___x_209_; 
lean_dec_ref(v___x_187_);
v___x_207_ = 0;
v_tag_208_ = 0;
v___x_209_ = lean_box(v___x_207_);
struct lean_results_1 _res = {v___x_209_, v_tag_208_};
return _res;
}
}
else
{
lean_dec_ref(v_a_194_);
lean_dec_ref(v___x_187_);
goto v___jp_167_;
}
}
else
{
lean_dec_ref(v___x_193_);
lean_dec_ref(v___x_187_);
goto v___jp_167_;
}
}
}
}
}
}
else
{
uint8_t v_tag_210_; 
v_tag_210_ = 1;
struct lean_results_1 _res = {v___y_181_, v_tag_210_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isNonZeroNatValue___boxed(lean_object* v_e_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_){
_start:
{
lean_object* v_res_227_; 
{
struct lean_results_1 _res = l_Lean_Meta_isNonZeroNatValue(v_e_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_);
v_res_227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_227_, 0, _res.v0);
}
lean_dec(v_a_225_);
lean_dec_ref(v_a_224_);
lean_dec(v_a_223_);
lean_dec_ref(v_a_222_);
lean_dec_ref(v_e_221_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_getIntValue_x3f_spec__0(lean_object* v_a_228_){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = lean_nat_to_int(v_a_228_);
return v___x_229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object* v_e_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_){
_start:
{
lean_object* v___x_247_; lean_object* v___y_248_; uint8_t v___y_249_; 
v___x_247_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__1));
lean_inc_ref(v_e_238_);
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_238_, v___x_247_, v_a_239_, v_a_240_, v_a_241_, v_a_242_);
v___y_248_ = _res.v0;
v___y_249_ = _res.v1;
}
if (v___y_249_ == 0)
{
if (lean_obj_tag(v___y_248_) == 1)
{
lean_object* v_val_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_260_; 
lean_dec_ref(v_e_238_);
v_val_250_ = lean_ctor_get(v___y_248_, 0);
v_isSharedCheck_260_ = !lean_is_exclusive(v___y_248_);
if (v_isSharedCheck_260_ == 0)
{
v___x_252_ = v___y_248_;
v_isShared_253_ = v_isSharedCheck_260_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_val_250_);
lean_dec(v___y_248_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_260_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v_fst_254_; lean_object* v___x_255_; lean_object* v___x_257_; 
v_fst_254_ = lean_ctor_get(v_val_250_, 0);
lean_inc(v_fst_254_);
lean_dec(v_val_250_);
v___x_255_ = lean_nat_to_int(v_fst_254_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 0, v___x_255_);
v___x_257_ = v___x_252_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_255_);
v___x_257_ = v_reuseFailAlloc_259_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
uint8_t v_tag_258_; 
v_tag_258_ = 0;
struct lean_results_1 _res = {v___x_257_, v_tag_258_};
return _res;
}
}
}
else
{
lean_object* v___y_261_; uint8_t v___y_262_; 
lean_dec(v___y_248_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_238_, v_a_240_);
v___y_261_ = _res.v0;
v___y_262_ = _res.v1;
}
if (v___y_262_ == 0)
{
lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_263_ = l_Lean_Expr_cleanupAnnotations(v___y_261_);
lean_dec(v___y_261_);
v___x_264_ = l_Lean_Expr_isApp(v___x_263_);
if (v___x_264_ == 0)
{
lean_dec_ref(v___x_263_);
goto v___jp_244_;
}
else
{
lean_object* v___x_265_; uint8_t v___x_266_; 
v___x_265_ = l_Lean_Expr_appFnCleanup___redArg(v___x_263_);
v___x_266_ = l_Lean_Expr_isApp(v___x_265_);
if (v___x_266_ == 0)
{
lean_dec_ref(v___x_265_);
lean_dec_ref(v___x_263_);
goto v___jp_244_;
}
else
{
lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_267_ = l_Lean_Expr_appFnCleanup___redArg(v___x_265_);
lean_dec_ref(v___x_265_);
v___x_268_ = l_Lean_Expr_isApp(v___x_267_);
if (v___x_268_ == 0)
{
lean_dec_ref(v___x_267_);
lean_dec_ref(v___x_263_);
goto v___jp_244_;
}
else
{
lean_object* v___x_269_; lean_object* v___x_270_; uint8_t v___x_271_; 
v___x_269_ = l_Lean_Expr_appFnCleanup___redArg(v___x_267_);
lean_dec_ref(v___x_267_);
v___x_270_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__4));
v___x_271_ = l_Lean_Expr_isConstOf(v___x_269_, v___x_270_);
lean_dec_ref(v___x_269_);
if (v___x_271_ == 0)
{
lean_dec_ref(v___x_263_);
goto v___jp_244_;
}
else
{
lean_object* v_arg_272_; lean_object* v___y_273_; uint8_t v___y_274_; 
v_arg_272_ = lean_ctor_get(v___x_263_, 1);
lean_inc_ref(v_arg_272_);
lean_dec_ref(v___x_263_);
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_arg_272_, v___x_247_, v_a_239_, v_a_240_, v_a_241_, v_a_242_);
v___y_273_ = _res.v0;
v___y_274_ = _res.v1;
}
if (v___y_274_ == 0)
{
if (lean_obj_tag(v___y_273_) == 1)
{
lean_object* v_val_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_286_; 
v_val_275_ = lean_ctor_get(v___y_273_, 0);
v_isSharedCheck_286_ = !lean_is_exclusive(v___y_273_);
if (v_isSharedCheck_286_ == 0)
{
v___x_277_ = v___y_273_;
v_isShared_278_ = v_isSharedCheck_286_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_val_275_);
lean_dec(v___y_273_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_286_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v_fst_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_283_; 
v_fst_279_ = lean_ctor_get(v_val_275_, 0);
lean_inc(v_fst_279_);
lean_dec(v_val_275_);
v___x_280_ = lean_nat_to_int(v_fst_279_);
v___x_281_ = lean_int_neg(v___x_280_);
lean_dec(v___x_280_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 0, v___x_281_);
v___x_283_ = v___x_277_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___x_281_);
v___x_283_ = v_reuseFailAlloc_285_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
uint8_t v_tag_284_; 
v_tag_284_ = 0;
struct lean_results_1 _res = {v___x_283_, v_tag_284_};
return _res;
}
}
}
else
{
lean_object* v___x_287_; uint8_t v_tag_288_; 
lean_dec(v___y_273_);
v___x_287_ = lean_box(0);
v_tag_288_ = 0;
struct lean_results_1 _res = {v___x_287_, v_tag_288_};
return _res;
}
}
else
{
uint8_t v_tag_289_; 
v_tag_289_ = 1;
struct lean_results_1 _res = {v___y_273_, v_tag_289_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_290_; 
v_tag_290_ = 1;
struct lean_results_1 _res = {v___y_261_, v_tag_290_};
return _res;
}
}
}
else
{
uint8_t v_tag_291_; 
lean_dec_ref(v_e_238_);
v_tag_291_ = 1;
struct lean_results_1 _res = {v___y_248_, v_tag_291_};
return _res;
}
v___jp_244_:
{
lean_object* v___x_245_; uint8_t v_tag_246_; 
v___x_245_ = lean_box(0);
v_tag_246_ = 0;
struct lean_results_1 _res = {v___x_245_, v_tag_246_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getIntValue_x3f___boxed(lean_object* v_e_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_){
_start:
{
lean_object* v_res_298_; 
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_e_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
v_res_298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_298_, 0, _res.v0);
}
lean_dec(v_a_296_);
lean_dec_ref(v_a_295_);
lean_dec(v_a_294_);
lean_dec_ref(v_a_293_);
return v_res_298_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatValue(lean_object* v_e_299_, lean_object* v_typeDeclName_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
lean_object* v___y_310_; uint8_t v___y_311_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_299_, v_a_302_);
v___y_310_ = _res.v0;
v___y_311_ = _res.v1;
}
if (v___y_311_ == 0)
{
lean_object* v___x_312_; uint8_t v___x_313_; 
v___x_312_ = l_Lean_Expr_cleanupAnnotations(v___y_310_);
lean_dec(v___y_310_);
v___x_313_ = l_Lean_Expr_isApp(v___x_312_);
if (v___x_313_ == 0)
{
lean_dec_ref(v___x_312_);
goto v___jp_306_;
}
else
{
lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_314_ = l_Lean_Expr_appFnCleanup___redArg(v___x_312_);
lean_dec_ref(v___x_312_);
v___x_315_ = l_Lean_Expr_isApp(v___x_314_);
if (v___x_315_ == 0)
{
lean_dec_ref(v___x_314_);
goto v___jp_306_;
}
else
{
lean_object* v___x_316_; uint8_t v___x_317_; 
v___x_316_ = l_Lean_Expr_appFnCleanup___redArg(v___x_314_);
v___x_317_ = l_Lean_Expr_isApp(v___x_316_);
if (v___x_317_ == 0)
{
lean_dec_ref(v___x_316_);
lean_dec_ref(v___x_314_);
goto v___jp_306_;
}
else
{
lean_object* v___x_318_; lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_318_ = l_Lean_Expr_appFnCleanup___redArg(v___x_316_);
v___x_319_ = ((lean_object*)(l_Lean_Meta_getOfNatValue_x3f___closed__2));
v___x_320_ = l_Lean_Expr_isConstOf(v___x_318_, v___x_319_);
lean_dec_ref(v___x_318_);
if (v___x_320_ == 0)
{
lean_dec_ref(v___x_316_);
lean_dec_ref(v___x_314_);
goto v___jp_306_;
}
else
{
lean_object* v_arg_321_; lean_object* v___x_322_; uint8_t v___x_323_; 
v_arg_321_ = lean_ctor_get(v___x_314_, 1);
lean_inc_ref(v_arg_321_);
lean_dec_ref(v___x_314_);
v___x_322_ = l_Lean_Expr_consumeMData(v_arg_321_);
lean_dec_ref(v_arg_321_);
v___x_323_ = l_Lean_Expr_isRawNatLit(v___x_322_);
lean_dec_ref(v___x_322_);
if (v___x_323_ == 0)
{
uint8_t v_tag_324_; lean_object* v___x_325_; 
lean_dec_ref(v___x_316_);
v_tag_324_ = 0;
v___x_325_ = lean_box(v___x_323_);
struct lean_results_1 _res = {v___x_325_, v_tag_324_};
return _res;
}
else
{
lean_object* v_arg_326_; lean_object* v___y_327_; uint8_t v___y_328_; 
v_arg_326_ = lean_ctor_get(v___x_316_, 1);
lean_inc_ref(v_arg_326_);
lean_dec_ref(v___x_316_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_arg_326_, v_a_301_, v_a_302_, v_a_303_, v_a_304_);
v___y_327_ = _res.v0;
v___y_328_ = _res.v1;
}
if (v___y_328_ == 0)
{
lean_object* v___x_329_; uint8_t v___x_330_; uint8_t v_tag_331_; lean_object* v___x_332_; 
v___x_329_ = l_Lean_Expr_getAppFn(v___y_327_);
lean_dec(v___y_327_);
v___x_330_ = l_Lean_Expr_isConstOf(v___x_329_, v_typeDeclName_300_);
lean_dec_ref(v___x_329_);
v_tag_331_ = 0;
v___x_332_ = lean_box(v___x_330_);
struct lean_results_1 _res = {v___x_332_, v_tag_331_};
return _res;
}
else
{
uint8_t v_tag_333_; 
v_tag_333_ = 1;
struct lean_results_1 _res = {v___y_327_, v_tag_333_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_334_; 
v_tag_334_ = 1;
struct lean_results_1 _res = {v___y_310_, v_tag_334_};
return _res;
}
v___jp_306_:
{
uint8_t v___x_307_; uint8_t v_tag_308_; lean_object* v___x_309_; 
v___x_307_ = 0;
v_tag_308_ = 0;
v___x_309_ = lean_box(v___x_307_);
struct lean_results_1 _res = {v___x_309_, v_tag_308_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatValue___boxed(lean_object* v_e_335_, lean_object* v_typeDeclName_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_){
_start:
{
lean_object* v_res_342_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatValue(v_e_335_, v_typeDeclName_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v_res_342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_342_, 0, _res.v0);
}
lean_dec(v_a_340_);
lean_dec_ref(v_a_339_);
lean_dec(v_a_338_);
lean_dec_ref(v_a_337_);
lean_dec(v_typeDeclName_336_);
return v_res_342_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isIntValue(lean_object* v_e_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_){
_start:
{
lean_object* v___x_349_; lean_object* v___y_350_; uint8_t v___y_351_; 
v___x_349_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__1));
lean_inc_ref(v_e_343_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatValue(v_e_343_, v___x_349_, v_a_344_, v_a_345_, v_a_346_, v_a_347_);
v___y_350_ = _res.v0;
v___y_351_ = _res.v1;
}
if (v___y_351_ == 0)
{
uint8_t v___x_352_; 
v___x_352_ = lean_unbox(v___y_350_);
if (v___x_352_ == 0)
{
lean_object* v___y_353_; uint8_t v___y_354_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_343_, v_a_345_);
v___y_353_ = _res.v0;
v___y_354_ = _res.v1;
}
if (v___y_354_ == 0)
{
lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_355_ = l_Lean_Expr_cleanupAnnotations(v___y_353_);
lean_dec(v___y_353_);
v___x_356_ = l_Lean_Expr_isApp(v___x_355_);
if (v___x_356_ == 0)
{
uint8_t v_tag_357_; 
lean_dec_ref(v___x_355_);
v_tag_357_ = 0;
struct lean_results_1 _res = {v___y_350_, v_tag_357_};
return _res;
}
else
{
lean_object* v___x_358_; uint8_t v___x_359_; 
v___x_358_ = l_Lean_Expr_appFnCleanup___redArg(v___x_355_);
v___x_359_ = l_Lean_Expr_isApp(v___x_358_);
if (v___x_359_ == 0)
{
uint8_t v_tag_360_; 
lean_dec_ref(v___x_358_);
lean_dec_ref(v___x_355_);
v_tag_360_ = 0;
struct lean_results_1 _res = {v___y_350_, v_tag_360_};
return _res;
}
else
{
lean_object* v___x_361_; uint8_t v___x_362_; 
v___x_361_ = l_Lean_Expr_appFnCleanup___redArg(v___x_358_);
lean_dec_ref(v___x_358_);
v___x_362_ = l_Lean_Expr_isApp(v___x_361_);
if (v___x_362_ == 0)
{
uint8_t v_tag_363_; 
lean_dec_ref(v___x_361_);
lean_dec_ref(v___x_355_);
v_tag_363_ = 0;
struct lean_results_1 _res = {v___y_350_, v_tag_363_};
return _res;
}
else
{
lean_object* v___x_364_; lean_object* v___x_365_; uint8_t v___x_366_; 
v___x_364_ = l_Lean_Expr_appFnCleanup___redArg(v___x_361_);
lean_dec_ref(v___x_361_);
v___x_365_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__4));
v___x_366_ = l_Lean_Expr_isConstOf(v___x_364_, v___x_365_);
lean_dec_ref(v___x_364_);
if (v___x_366_ == 0)
{
uint8_t v_tag_367_; 
lean_dec_ref(v___x_355_);
v_tag_367_ = 0;
struct lean_results_1 _res = {v___y_350_, v_tag_367_};
return _res;
}
else
{
lean_object* v_arg_368_; 
lean_dec(v___y_350_);
v_arg_368_ = lean_ctor_get(v___x_355_, 1);
lean_inc_ref(v_arg_368_);
lean_dec_ref(v___x_355_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatValue(v_arg_368_, v___x_349_, v_a_344_, v_a_345_, v_a_346_, v_a_347_);
}
}
}
}
}
else
{
uint8_t v_tag_371_; 
lean_dec(v___y_350_);
v_tag_371_ = 1;
struct lean_results_1 _res = {v___y_353_, v_tag_371_};
return _res;
}
}
else
{
lean_dec_ref(v_e_343_);
struct lean_results_1 _res = {v___y_350_, v___y_351_};
return _res;
}
}
else
{
lean_dec_ref(v_e_343_);
struct lean_results_1 _res = {v___y_350_, v___y_351_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isIntValue___boxed(lean_object* v_e_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_){
_start:
{
lean_object* v_res_378_; 
{
struct lean_results_1 _res = l_Lean_Meta_isIntValue(v_e_372_, v_a_373_, v_a_374_, v_a_375_, v_a_376_);
v_res_378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_378_, 0, _res.v0);
}
lean_dec(v_a_376_);
lean_dec_ref(v_a_375_);
lean_dec(v_a_374_);
lean_dec_ref(v_a_373_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f(lean_object* v_e_382_){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = l_Lean_Expr_consumeMData(v_e_382_);
if (lean_ptr_tag(v___x_383_) == 4)
{
lean_object* v_declName_384_; 
v_declName_384_ = lean_ctor_get(v___x_383_, 0);
lean_inc(v_declName_384_);
lean_dec_ref_known(v___x_383_, 2);
if (lean_obj_tag(v_declName_384_) == 1)
{
lean_object* v_pre_385_; 
v_pre_385_ = lean_ctor_get(v_declName_384_, 0);
lean_inc(v_pre_385_);
if (lean_obj_tag(v_pre_385_) == 1)
{
lean_object* v_pre_386_; 
v_pre_386_ = lean_ctor_get(v_pre_385_, 0);
if (lean_obj_tag(v_pre_386_) == 0)
{
lean_object* v_str_387_; lean_object* v_str_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v_str_387_ = lean_ctor_get(v_declName_384_, 1);
lean_inc_ref(v_str_387_);
lean_dec_ref_known(v_declName_384_, 2);
v_str_388_ = lean_ctor_get(v_pre_385_, 1);
lean_inc_ref(v_str_388_);
lean_dec_ref_known(v_pre_385_, 2);
v___x_389_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__0));
v___x_390_ = lean_string_dec_eq(v_str_388_, v___x_389_);
lean_dec_ref(v_str_388_);
if (v___x_390_ == 0)
{
lean_object* v___x_391_; 
lean_dec_ref(v_str_387_);
v___x_391_ = lean_box(0);
return v___x_391_;
}
else
{
lean_object* v___x_392_; uint8_t v___x_393_; 
v___x_392_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__1));
v___x_393_ = lean_string_dec_eq(v_str_387_, v___x_392_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; uint8_t v___x_395_; 
v___x_394_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___closed__2));
v___x_395_ = lean_string_dec_eq(v_str_387_, v___x_394_);
lean_dec_ref(v_str_387_);
if (v___x_395_ == 0)
{
lean_object* v___x_396_; 
v___x_396_ = lean_box(0);
return v___x_396_;
}
else
{
lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_397_ = lean_box(v___x_393_);
v___x_398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
return v___x_398_;
}
}
else
{
lean_object* v___x_399_; lean_object* v___x_400_; 
lean_dec_ref(v_str_387_);
v___x_399_ = lean_box(v___x_393_);
v___x_400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_400_, 0, v___x_399_);
return v___x_400_;
}
}
}
else
{
lean_object* v___x_401_; 
lean_dec_ref_known(v_pre_385_, 2);
lean_dec_ref_known(v_declName_384_, 2);
v___x_401_ = lean_box(0);
return v___x_401_;
}
}
else
{
lean_object* v___x_402_; 
lean_dec_ref_known(v_declName_384_, 2);
lean_dec(v_pre_385_);
v___x_402_ = lean_box(0);
return v___x_402_;
}
}
else
{
lean_object* v___x_403_; 
lean_dec(v_declName_384_);
v___x_403_ = lean_box(0);
return v___x_403_;
}
}
else
{
lean_object* v___x_404_; 
lean_dec_ref(v___x_383_);
v___x_404_ = lean_box(0);
return v___x_404_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f___boxed(lean_object* v_e_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f(v_e_405_);
lean_dec_ref(v_e_405_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f_spec__0(lean_object* v_a_407_){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_408_ = lean_nat_to_int(v_a_407_);
v___x_409_ = l_Rat_ofInt(v___x_408_);
return v___x_409_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f(lean_object* v_e_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_){
_start:
{
lean_object* v___y_425_; lean_object* v___y_426_; lean_object* v___y_427_; lean_object* v___y_428_; lean_object* v___y_446_; uint8_t v___y_447_; 
lean_inc_ref(v_e_418_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_418_, v_a_420_);
v___y_446_ = _res.v0;
v___y_447_ = _res.v1;
}
if (v___y_447_ == 0)
{
lean_object* v___x_448_; uint8_t v___x_449_; 
v___x_448_ = l_Lean_Expr_cleanupAnnotations(v___y_446_);
lean_dec(v___y_446_);
v___x_449_ = l_Lean_Expr_isApp(v___x_448_);
if (v___x_449_ == 0)
{
lean_dec_ref(v___x_448_);
v___y_425_ = v_a_419_;
v___y_426_ = v_a_420_;
v___y_427_ = v_a_421_;
v___y_428_ = v_a_422_;
goto v___jp_424_;
}
else
{
lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_450_ = l_Lean_Expr_appFnCleanup___redArg(v___x_448_);
v___x_451_ = l_Lean_Expr_isApp(v___x_450_);
if (v___x_451_ == 0)
{
lean_dec_ref(v___x_450_);
lean_dec_ref(v___x_448_);
v___y_425_ = v_a_419_;
v___y_426_ = v_a_420_;
v___y_427_ = v_a_421_;
v___y_428_ = v_a_422_;
goto v___jp_424_;
}
else
{
lean_object* v___x_452_; uint8_t v___x_453_; 
v___x_452_ = l_Lean_Expr_appFnCleanup___redArg(v___x_450_);
v___x_453_ = l_Lean_Expr_isApp(v___x_452_);
if (v___x_453_ == 0)
{
lean_dec_ref(v___x_452_);
lean_dec_ref(v___x_450_);
lean_dec_ref(v___x_448_);
v___y_425_ = v_a_419_;
v___y_426_ = v_a_420_;
v___y_427_ = v_a_421_;
v___y_428_ = v_a_422_;
goto v___jp_424_;
}
else
{
lean_object* v___x_454_; uint8_t v___x_455_; 
v___x_454_ = l_Lean_Expr_appFnCleanup___redArg(v___x_452_);
v___x_455_ = l_Lean_Expr_isApp(v___x_454_);
if (v___x_455_ == 0)
{
lean_dec_ref(v___x_454_);
lean_dec_ref(v___x_452_);
lean_dec_ref(v___x_450_);
lean_dec_ref(v___x_448_);
v___y_425_ = v_a_419_;
v___y_426_ = v_a_420_;
v___y_427_ = v_a_421_;
v___y_428_ = v_a_422_;
goto v___jp_424_;
}
else
{
lean_object* v___x_456_; uint8_t v___x_457_; 
v___x_456_ = l_Lean_Expr_appFnCleanup___redArg(v___x_454_);
lean_dec_ref(v___x_454_);
v___x_457_ = l_Lean_Expr_isApp(v___x_456_);
if (v___x_457_ == 0)
{
lean_dec_ref(v___x_456_);
lean_dec_ref(v___x_452_);
lean_dec_ref(v___x_450_);
lean_dec_ref(v___x_448_);
v___y_425_ = v_a_419_;
v___y_426_ = v_a_420_;
v___y_427_ = v_a_421_;
v___y_428_ = v_a_422_;
goto v___jp_424_;
}
else
{
lean_object* v___x_458_; lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_458_ = l_Lean_Expr_appFnCleanup___redArg(v___x_456_);
v___x_459_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__4));
v___x_460_ = l_Lean_Expr_isConstOf(v___x_458_, v___x_459_);
lean_dec_ref(v___x_458_);
if (v___x_460_ == 0)
{
lean_dec_ref(v___x_456_);
lean_dec_ref(v___x_452_);
lean_dec_ref(v___x_450_);
lean_dec_ref(v___x_448_);
v___y_425_ = v_a_419_;
v___y_426_ = v_a_420_;
v___y_427_ = v_a_421_;
v___y_428_ = v_a_422_;
goto v___jp_424_;
}
else
{
lean_object* v_arg_461_; lean_object* v_arg_462_; lean_object* v_arg_463_; lean_object* v_arg_464_; lean_object* v___y_465_; uint8_t v___y_466_; 
lean_dec_ref(v_e_418_);
v_arg_461_ = lean_ctor_get(v___x_448_, 1);
lean_inc_ref(v_arg_461_);
lean_dec_ref(v___x_448_);
v_arg_462_ = lean_ctor_get(v___x_450_, 1);
lean_inc_ref(v_arg_462_);
lean_dec_ref(v___x_450_);
v_arg_463_ = lean_ctor_get(v___x_452_, 1);
lean_inc_ref(v_arg_463_);
lean_dec_ref(v___x_452_);
v_arg_464_ = lean_ctor_get(v___x_456_, 1);
lean_inc_ref(v_arg_464_);
lean_dec_ref(v___x_456_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_arg_464_, v_a_419_, v_a_420_, v_a_421_, v_a_422_);
v___y_465_ = _res.v0;
v___y_466_ = _res.v1;
}
if (v___y_466_ == 0)
{
lean_object* v___x_467_; uint8_t v___x_468_; 
v___x_467_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__1));
v___x_468_ = l_Lean_Expr_isConstOf(v___y_465_, v___x_467_);
lean_dec(v___y_465_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; uint8_t v_tag_470_; 
lean_dec_ref(v_arg_463_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_461_);
v___x_469_ = lean_box(0);
v_tag_470_ = 0;
struct lean_results_1 _res = {v___x_469_, v_tag_470_};
return _res;
}
else
{
lean_object* v___x_471_; 
v___x_471_ = l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f(v_arg_462_);
lean_dec_ref(v_arg_462_);
if (lean_obj_tag(v___x_471_) == 1)
{
lean_object* v_val_472_; lean_object* v___y_473_; uint8_t v___y_474_; 
v_val_472_ = lean_ctor_get(v___x_471_, 0);
lean_inc(v_val_472_);
lean_dec_ref_known(v___x_471_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_463_, v_a_419_, v_a_420_, v_a_421_, v_a_422_);
v___y_473_ = _res.v0;
v___y_474_ = _res.v1;
}
lean_dec_ref(v_arg_463_);
if (v___y_474_ == 0)
{
if (!lean_is_scalar(v___y_473_))
{
lean_object* v_val_477_; lean_object* v___y_478_; uint8_t v___y_479_; 
v_val_477_ = lean_ctor_get(v___y_473_, 0);
lean_inc(v_val_477_);
lean_dec_ref_known(v___y_473_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_461_, v_a_419_, v_a_420_, v_a_421_, v_a_422_);
v___y_478_ = _res.v0;
v___y_479_ = _res.v1;
}
lean_dec_ref(v_arg_461_);
if (v___y_479_ == 0)
{
if (!lean_is_scalar(v___y_478_))
{
lean_object* v_val_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_492_; 
v_val_482_ = lean_ctor_get(v___y_478_, 0);
v_isSharedCheck_492_ = !lean_is_exclusive(v___y_478_);
if (v_isSharedCheck_492_ == 0)
{
v___x_484_ = v___y_478_;
v_isShared_485_ = v_isSharedCheck_492_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_val_482_);
lean_dec(v___y_478_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_492_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
uint8_t v___x_486_; lean_object* v___x_487_; lean_object* v___x_489_; 
v___x_486_ = lean_unbox(v_val_472_);
lean_dec(v_val_472_);
v___x_487_ = l_Rat_ofScientific(v_val_477_, v___x_486_, v_val_482_);
lean_dec(v_val_482_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 0, v___x_487_);
v___x_489_ = v___x_484_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v___x_487_);
v___x_489_ = v_reuseFailAlloc_491_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
uint8_t v_tag_490_; 
v_tag_490_ = 0;
struct lean_results_1 _res = {v___x_489_, v_tag_490_};
return _res;
}
}
}
else
{
lean_object* v___x_480_; uint8_t v_tag_481_; 
lean_dec(v_val_477_);
lean_dec(v_val_472_);
v___x_480_ = lean_box(0);
v_tag_481_ = 0;
struct lean_results_1 _res = {v___x_480_, v_tag_481_};
return _res;
}
}
else
{
uint8_t v_tag_493_; 
lean_dec(v_val_477_);
lean_dec(v_val_472_);
v_tag_493_ = 1;
struct lean_results_1 _res = {v___y_478_, v_tag_493_};
return _res;
}
}
else
{
lean_object* v___x_475_; uint8_t v_tag_476_; 
lean_dec(v_val_472_);
lean_dec_ref(v_arg_461_);
v___x_475_ = lean_box(0);
v_tag_476_ = 0;
struct lean_results_1 _res = {v___x_475_, v_tag_476_};
return _res;
}
}
else
{
uint8_t v_tag_494_; 
lean_dec(v_val_472_);
lean_dec_ref(v_arg_461_);
v_tag_494_ = 1;
struct lean_results_1 _res = {v___y_473_, v_tag_494_};
return _res;
}
}
else
{
lean_object* v___x_495_; uint8_t v_tag_496_; 
lean_dec(v___x_471_);
lean_dec_ref(v_arg_463_);
lean_dec_ref(v_arg_461_);
v___x_495_ = lean_box(0);
v_tag_496_ = 0;
struct lean_results_1 _res = {v___x_495_, v_tag_496_};
return _res;
}
}
}
else
{
uint8_t v_tag_497_; 
lean_dec_ref(v_arg_463_);
lean_dec_ref(v_arg_462_);
lean_dec_ref(v_arg_461_);
v_tag_497_ = 1;
struct lean_results_1 _res = {v___y_465_, v_tag_497_};
return _res;
}
}
}
}
}
}
}
}
else
{
uint8_t v_tag_498_; 
lean_dec_ref(v_e_418_);
v_tag_498_ = 1;
struct lean_results_1 _res = {v___y_446_, v_tag_498_};
return _res;
}
v___jp_424_:
{
lean_object* v___x_429_; lean_object* v___y_430_; uint8_t v___y_431_; 
v___x_429_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_418_, v___x_429_, v___y_425_, v___y_426_, v___y_427_, v___y_428_);
v___y_430_ = _res.v0;
v___y_431_ = _res.v1;
}
if (v___y_431_ == 0)
{
if (!lean_is_scalar(v___y_430_))
{
lean_object* v_val_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_444_; 
v_val_434_ = lean_ctor_get(v___y_430_, 0);
v_isSharedCheck_444_ = !lean_is_exclusive(v___y_430_);
if (v_isSharedCheck_444_ == 0)
{
v___x_436_ = v___y_430_;
v_isShared_437_ = v_isSharedCheck_444_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_val_434_);
lean_dec(v___y_430_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_444_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v_fst_438_; lean_object* v___x_439_; lean_object* v___x_441_; 
v_fst_438_ = lean_ctor_get(v_val_434_, 0);
lean_inc(v_fst_438_);
lean_dec(v_val_434_);
v___x_439_ = l_Nat_cast___at___00__private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f_spec__0(v_fst_438_);
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_439_);
v___x_441_ = v___x_436_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v___x_439_);
v___x_441_ = v_reuseFailAlloc_443_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
uint8_t v_tag_442_; 
v_tag_442_ = 0;
struct lean_results_1 _res = {v___x_441_, v_tag_442_};
return _res;
}
}
}
else
{
lean_object* v___x_432_; uint8_t v_tag_433_; 
v___x_432_ = lean_box(0);
v_tag_433_ = 0;
struct lean_results_1 _res = {v___x_432_, v_tag_433_};
return _res;
}
}
else
{
uint8_t v_tag_445_; 
v_tag_445_ = 1;
struct lean_results_1 _res = {v___y_430_, v_tag_445_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___boxed(lean_object* v_e_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_){
_start:
{
lean_object* v_res_505_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f(v_e_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_);
v_res_505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_505_, 0, _res.v0);
}
lean_dec(v_a_503_);
lean_dec_ref(v_a_502_);
lean_dec(v_a_501_);
lean_dec_ref(v_a_500_);
return v_res_505_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatValue_x3f_getRatValueNum_x3f(lean_object* v_e_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_){
_start:
{
lean_object* v___x_515_; lean_object* v___y_516_; uint8_t v___y_517_; 
v___x_515_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__1));
lean_inc_ref(v_e_506_);
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_506_, v___x_515_, v_a_507_, v_a_508_, v_a_509_, v_a_510_);
v___y_516_ = _res.v0;
v___y_517_ = _res.v1;
}
if (v___y_517_ == 0)
{
if (lean_obj_tag(v___y_516_) == 1)
{
lean_object* v_val_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_528_; 
lean_dec_ref(v_e_506_);
v_val_518_ = lean_ctor_get(v___y_516_, 0);
v_isSharedCheck_528_ = !lean_is_exclusive(v___y_516_);
if (v_isSharedCheck_528_ == 0)
{
v___x_520_ = v___y_516_;
v_isShared_521_ = v_isSharedCheck_528_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_val_518_);
lean_dec(v___y_516_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_528_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v_fst_522_; lean_object* v___x_523_; lean_object* v___x_525_; 
v_fst_522_ = lean_ctor_get(v_val_518_, 0);
lean_inc(v_fst_522_);
lean_dec(v_val_518_);
v___x_523_ = l_Nat_cast___at___00__private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f_spec__0(v_fst_522_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 0, v___x_523_);
v___x_525_ = v___x_520_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_523_);
v___x_525_ = v_reuseFailAlloc_527_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
uint8_t v_tag_526_; 
v_tag_526_ = 0;
struct lean_results_1 _res = {v___x_525_, v_tag_526_};
return _res;
}
}
}
else
{
lean_object* v___y_529_; uint8_t v___y_530_; 
lean_dec(v___y_516_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_506_, v_a_508_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
lean_object* v___x_531_; uint8_t v___x_532_; 
v___x_531_ = l_Lean_Expr_cleanupAnnotations(v___y_529_);
lean_dec(v___y_529_);
v___x_532_ = l_Lean_Expr_isApp(v___x_531_);
if (v___x_532_ == 0)
{
lean_dec_ref(v___x_531_);
goto v___jp_512_;
}
else
{
lean_object* v___x_533_; uint8_t v___x_534_; 
v___x_533_ = l_Lean_Expr_appFnCleanup___redArg(v___x_531_);
v___x_534_ = l_Lean_Expr_isApp(v___x_533_);
if (v___x_534_ == 0)
{
lean_dec_ref(v___x_533_);
lean_dec_ref(v___x_531_);
goto v___jp_512_;
}
else
{
lean_object* v___x_535_; uint8_t v___x_536_; 
v___x_535_ = l_Lean_Expr_appFnCleanup___redArg(v___x_533_);
lean_dec_ref(v___x_533_);
v___x_536_ = l_Lean_Expr_isApp(v___x_535_);
if (v___x_536_ == 0)
{
lean_dec_ref(v___x_535_);
lean_dec_ref(v___x_531_);
goto v___jp_512_;
}
else
{
lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_537_ = l_Lean_Expr_appFnCleanup___redArg(v___x_535_);
lean_dec_ref(v___x_535_);
v___x_538_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__4));
v___x_539_ = l_Lean_Expr_isConstOf(v___x_537_, v___x_538_);
lean_dec_ref(v___x_537_);
if (v___x_539_ == 0)
{
lean_dec_ref(v___x_531_);
goto v___jp_512_;
}
else
{
lean_object* v_arg_540_; lean_object* v___y_541_; uint8_t v___y_542_; 
v_arg_540_ = lean_ctor_get(v___x_531_, 1);
lean_inc_ref(v_arg_540_);
lean_dec_ref(v___x_531_);
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_arg_540_, v___x_515_, v_a_507_, v_a_508_, v_a_509_, v_a_510_);
v___y_541_ = _res.v0;
v___y_542_ = _res.v1;
}
if (v___y_542_ == 0)
{
if (lean_obj_tag(v___y_541_) == 1)
{
lean_object* v_val_543_; lean_object* v___x_545_; uint8_t v_isShared_546_; uint8_t v_isSharedCheck_554_; 
v_val_543_ = lean_ctor_get(v___y_541_, 0);
v_isSharedCheck_554_ = !lean_is_exclusive(v___y_541_);
if (v_isSharedCheck_554_ == 0)
{
v___x_545_ = v___y_541_;
v_isShared_546_ = v_isSharedCheck_554_;
goto v_resetjp_544_;
}
else
{
lean_inc(v_val_543_);
lean_dec(v___y_541_);
v___x_545_ = lean_box(0);
v_isShared_546_ = v_isSharedCheck_554_;
goto v_resetjp_544_;
}
v_resetjp_544_:
{
lean_object* v_fst_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_551_; 
v_fst_547_ = lean_ctor_get(v_val_543_, 0);
lean_inc(v_fst_547_);
lean_dec(v_val_543_);
v___x_548_ = l_Nat_cast___at___00__private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f_spec__0(v_fst_547_);
v___x_549_ = l_Rat_neg(v___x_548_);
if (v_isShared_546_ == 0)
{
lean_ctor_set(v___x_545_, 0, v___x_549_);
v___x_551_ = v___x_545_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v___x_549_);
v___x_551_ = v_reuseFailAlloc_553_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
uint8_t v_tag_552_; 
v_tag_552_ = 0;
struct lean_results_1 _res = {v___x_551_, v_tag_552_};
return _res;
}
}
}
else
{
lean_object* v___x_555_; uint8_t v_tag_556_; 
lean_dec(v___y_541_);
v___x_555_ = lean_box(0);
v_tag_556_ = 0;
struct lean_results_1 _res = {v___x_555_, v_tag_556_};
return _res;
}
}
else
{
uint8_t v_tag_557_; 
v_tag_557_ = 1;
struct lean_results_1 _res = {v___y_541_, v_tag_557_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_558_; 
v_tag_558_ = 1;
struct lean_results_1 _res = {v___y_529_, v_tag_558_};
return _res;
}
}
}
else
{
uint8_t v_tag_559_; 
lean_dec_ref(v_e_506_);
v_tag_559_ = 1;
struct lean_results_1 _res = {v___y_516_, v_tag_559_};
return _res;
}
v___jp_512_:
{
lean_object* v___x_513_; uint8_t v_tag_514_; 
v___x_513_ = lean_box(0);
v_tag_514_ = 0;
struct lean_results_1 _res = {v___x_513_, v_tag_514_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatValue_x3f_getRatValueNum_x3f___boxed(lean_object* v_e_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_){
_start:
{
lean_object* v_res_566_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatValue_x3f_getRatValueNum_x3f(v_e_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_);
v_res_566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_566_, 0, _res.v0);
}
lean_dec(v_a_564_);
lean_dec_ref(v_a_563_);
lean_dec(v_a_562_);
lean_dec_ref(v_a_561_);
return v_res_566_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getRatValue_x3f(lean_object* v_e_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_){
_start:
{
lean_object* v___y_578_; uint8_t v___y_579_; 
lean_inc_ref(v_e_572_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_572_, v_a_574_);
v___y_578_ = _res.v0;
v___y_579_ = _res.v1;
}
if (v___y_579_ == 0)
{
lean_object* v___x_580_; uint8_t v___x_581_; 
v___x_580_ = l_Lean_Expr_cleanupAnnotations(v___y_578_);
lean_dec(v___y_578_);
v___x_581_ = l_Lean_Expr_isApp(v___x_580_);
if (v___x_581_ == 0)
{
lean_dec_ref(v___x_580_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f(v_e_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
}
else
{
lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_584_ = l_Lean_Expr_appFnCleanup___redArg(v___x_580_);
v___x_585_ = l_Lean_Expr_isApp(v___x_584_);
if (v___x_585_ == 0)
{
lean_dec_ref(v___x_584_);
lean_dec_ref(v___x_580_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f(v_e_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
}
else
{
lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_588_ = l_Lean_Expr_appFnCleanup___redArg(v___x_584_);
v___x_589_ = l_Lean_Expr_isApp(v___x_588_);
if (v___x_589_ == 0)
{
lean_dec_ref(v___x_588_);
lean_dec_ref(v___x_584_);
lean_dec_ref(v___x_580_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f(v_e_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
}
else
{
lean_object* v_arg_592_; lean_object* v___x_593_; lean_object* v___x_594_; uint8_t v___x_595_; 
v_arg_592_ = lean_ctor_get(v___x_580_, 1);
lean_inc_ref(v_arg_592_);
lean_dec_ref(v___x_580_);
v___x_593_ = l_Lean_Expr_appFnCleanup___redArg(v___x_588_);
lean_dec_ref(v___x_588_);
v___x_594_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__4));
v___x_595_ = l_Lean_Expr_isConstOf(v___x_593_, v___x_594_);
if (v___x_595_ == 0)
{
uint8_t v___x_596_; 
v___x_596_ = l_Lean_Expr_isApp(v___x_593_);
if (v___x_596_ == 0)
{
lean_dec_ref(v___x_593_);
lean_dec_ref(v_arg_592_);
lean_dec_ref(v___x_584_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f(v_e_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
}
else
{
lean_object* v___x_599_; uint8_t v___x_600_; 
v___x_599_ = l_Lean_Expr_appFnCleanup___redArg(v___x_593_);
lean_dec_ref(v___x_593_);
v___x_600_ = l_Lean_Expr_isApp(v___x_599_);
if (v___x_600_ == 0)
{
lean_dec_ref(v___x_599_);
lean_dec_ref(v_arg_592_);
lean_dec_ref(v___x_584_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f(v_e_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
}
else
{
lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_603_ = l_Lean_Expr_appFnCleanup___redArg(v___x_599_);
lean_dec_ref(v___x_599_);
v___x_604_ = l_Lean_Expr_isApp(v___x_603_);
if (v___x_604_ == 0)
{
lean_dec_ref(v___x_603_);
lean_dec_ref(v_arg_592_);
lean_dec_ref(v___x_584_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f(v_e_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
}
else
{
lean_object* v___x_607_; lean_object* v___x_608_; uint8_t v___x_609_; 
v___x_607_ = l_Lean_Expr_appFnCleanup___redArg(v___x_603_);
lean_dec_ref(v___x_603_);
v___x_608_ = ((lean_object*)(l_Lean_Meta_getRatValue_x3f___closed__2));
v___x_609_ = l_Lean_Expr_isConstOf(v___x_607_, v___x_608_);
lean_dec_ref(v___x_607_);
if (v___x_609_ == 0)
{
lean_dec_ref(v_arg_592_);
lean_dec_ref(v___x_584_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f(v_e_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
}
else
{
lean_object* v_arg_612_; lean_object* v___y_613_; uint8_t v___y_614_; 
lean_dec_ref(v_e_572_);
v_arg_612_ = lean_ctor_get(v___x_584_, 1);
lean_inc_ref(v_arg_612_);
lean_dec_ref(v___x_584_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatValue_x3f_getRatValueNum_x3f(v_arg_612_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
if (v___y_614_ == 0)
{
if (lean_obj_tag(v___y_613_) == 1)
{
lean_object* v_val_615_; lean_object* v___x_616_; lean_object* v___y_617_; uint8_t v___y_618_; 
v_val_615_ = lean_ctor_get(v___y_613_, 0);
lean_inc(v_val_615_);
lean_dec_ref_known(v___y_613_, 1);
v___x_616_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_arg_592_, v___x_616_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
v___y_617_ = _res.v0;
v___y_618_ = _res.v1;
}
if (v___y_618_ == 0)
{
if (lean_obj_tag(v___y_617_) == 1)
{
lean_object* v_val_619_; lean_object* v___x_621_; uint8_t v_isShared_622_; uint8_t v_isSharedCheck_630_; 
v_val_619_ = lean_ctor_get(v___y_617_, 0);
v_isSharedCheck_630_ = !lean_is_exclusive(v___y_617_);
if (v_isSharedCheck_630_ == 0)
{
v___x_621_ = v___y_617_;
v_isShared_622_ = v_isSharedCheck_630_;
goto v_resetjp_620_;
}
else
{
lean_inc(v_val_619_);
lean_dec(v___y_617_);
v___x_621_ = lean_box(0);
v_isShared_622_ = v_isSharedCheck_630_;
goto v_resetjp_620_;
}
v_resetjp_620_:
{
lean_object* v_fst_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_627_; 
v_fst_623_ = lean_ctor_get(v_val_619_, 0);
lean_inc(v_fst_623_);
lean_dec(v_val_619_);
v___x_624_ = l_Nat_cast___at___00__private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f_spec__0(v_fst_623_);
v___x_625_ = l_Rat_div(v_val_615_, v___x_624_);
lean_dec(v_val_615_);
if (v_isShared_622_ == 0)
{
lean_ctor_set(v___x_621_, 0, v___x_625_);
v___x_627_ = v___x_621_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v___x_625_);
v___x_627_ = v_reuseFailAlloc_629_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
uint8_t v_tag_628_; 
v_tag_628_ = 0;
struct lean_results_1 _res = {v___x_627_, v_tag_628_};
return _res;
}
}
}
else
{
lean_object* v___x_631_; uint8_t v_tag_632_; 
lean_dec(v___y_617_);
lean_dec(v_val_615_);
v___x_631_ = lean_box(0);
v_tag_632_ = 0;
struct lean_results_1 _res = {v___x_631_, v_tag_632_};
return _res;
}
}
else
{
uint8_t v_tag_633_; 
lean_dec(v_val_615_);
v_tag_633_ = 1;
struct lean_results_1 _res = {v___y_617_, v_tag_633_};
return _res;
}
}
else
{
lean_object* v___x_634_; uint8_t v_tag_635_; 
lean_dec(v___y_613_);
lean_dec_ref(v_arg_592_);
v___x_634_ = lean_box(0);
v_tag_635_ = 0;
struct lean_results_1 _res = {v___x_634_, v_tag_635_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_592_);
struct lean_results_1 _res = {v___y_613_, v___y_614_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___y_636_; uint8_t v___y_637_; 
lean_dec_ref(v___x_593_);
lean_dec_ref(v___x_584_);
lean_dec_ref(v_e_572_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f(v_arg_592_, v_a_573_, v_a_574_, v_a_575_, v_a_576_);
v___y_636_ = _res.v0;
v___y_637_ = _res.v1;
}
if (v___y_637_ == 0)
{
if (lean_obj_tag(v___y_636_) == 1)
{
lean_object* v_val_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_647_; 
v_val_638_ = lean_ctor_get(v___y_636_, 0);
v_isSharedCheck_647_ = !lean_is_exclusive(v___y_636_);
if (v_isSharedCheck_647_ == 0)
{
v___x_640_ = v___y_636_;
v_isShared_641_ = v_isSharedCheck_647_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_val_638_);
lean_dec(v___y_636_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_647_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v___x_642_; lean_object* v___x_644_; 
v___x_642_ = l_Rat_neg(v_val_638_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 0, v___x_642_);
v___x_644_ = v___x_640_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v___x_642_);
v___x_644_ = v_reuseFailAlloc_646_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
uint8_t v_tag_645_; 
v_tag_645_ = 0;
struct lean_results_1 _res = {v___x_644_, v_tag_645_};
return _res;
}
}
}
else
{
lean_object* v___x_648_; uint8_t v_tag_649_; 
lean_dec(v___y_636_);
v___x_648_ = lean_box(0);
v_tag_649_ = 0;
struct lean_results_1 _res = {v___x_648_, v_tag_649_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_636_, v___y_637_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_650_; 
lean_dec_ref(v_e_572_);
v_tag_650_ = 1;
struct lean_results_1 _res = {v___y_578_, v_tag_650_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getRatValue_x3f___boxed(lean_object* v_e_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_){
_start:
{
lean_object* v_res_657_; 
{
struct lean_results_1 _res = l_Lean_Meta_getRatValue_x3f(v_e_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_);
v_res_657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_657_, 0, _res.v0);
}
lean_dec(v_a_655_);
lean_dec_ref(v_a_654_);
lean_dec(v_a_653_);
lean_dec_ref(v_a_652_);
return v_res_657_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getCharValue_x3f(lean_object* v_e_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_){
_start:
{
lean_object* v___y_671_; uint8_t v___y_672_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_662_, v_a_664_);
v___y_671_ = _res.v0;
v___y_672_ = _res.v1;
}
if (v___y_672_ == 0)
{
lean_object* v___x_673_; uint8_t v___x_674_; 
v___x_673_ = l_Lean_Expr_cleanupAnnotations(v___y_671_);
lean_dec(v___y_671_);
v___x_674_ = l_Lean_Expr_isApp(v___x_673_);
if (v___x_674_ == 0)
{
lean_dec_ref(v___x_673_);
goto v___jp_668_;
}
else
{
lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v___x_675_ = l_Lean_Expr_appFnCleanup___redArg(v___x_673_);
v___x_676_ = ((lean_object*)(l_Lean_Meta_getCharValue_x3f___closed__1));
v___x_677_ = l_Lean_Expr_isConstOf(v___x_675_, v___x_676_);
lean_dec_ref(v___x_675_);
if (v___x_677_ == 0)
{
lean_dec_ref(v___x_673_);
goto v___jp_668_;
}
else
{
lean_object* v_arg_678_; lean_object* v___y_679_; uint8_t v___y_680_; 
v_arg_678_ = lean_ctor_get(v___x_673_, 1);
lean_inc_ref(v_arg_678_);
lean_dec_ref(v___x_673_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_678_, v_a_663_, v_a_664_, v_a_665_, v_a_666_);
v___y_679_ = _res.v0;
v___y_680_ = _res.v1;
}
lean_dec_ref(v_arg_678_);
if (v___y_680_ == 0)
{
if (lean_obj_tag(v___y_679_) == 1)
{
lean_object* v_val_681_; lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_691_; 
v_val_681_ = lean_ctor_get(v___y_679_, 0);
v_isSharedCheck_691_ = !lean_is_exclusive(v___y_679_);
if (v_isSharedCheck_691_ == 0)
{
v___x_683_ = v___y_679_;
v_isShared_684_ = v_isSharedCheck_691_;
goto v_resetjp_682_;
}
else
{
lean_inc(v_val_681_);
lean_dec(v___y_679_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_691_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
uint32_t v___x_685_; lean_object* v___x_686_; lean_object* v___x_688_; 
v___x_685_ = l_Char_ofNat(v_val_681_);
lean_dec(v_val_681_);
v___x_686_ = lean_box_uint32(v___x_685_);
if (v_isShared_684_ == 0)
{
lean_ctor_set(v___x_683_, 0, v___x_686_);
v___x_688_ = v___x_683_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v___x_686_);
v___x_688_ = v_reuseFailAlloc_690_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
uint8_t v_tag_689_; 
v_tag_689_ = 0;
struct lean_results_1 _res = {v___x_688_, v_tag_689_};
return _res;
}
}
}
else
{
lean_object* v___x_692_; uint8_t v_tag_693_; 
lean_dec(v___y_679_);
v___x_692_ = lean_box(0);
v_tag_693_ = 0;
struct lean_results_1 _res = {v___x_692_, v_tag_693_};
return _res;
}
}
else
{
uint8_t v_tag_694_; 
v_tag_694_ = 1;
struct lean_results_1 _res = {v___y_679_, v_tag_694_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_695_; 
v_tag_695_ = 1;
struct lean_results_1 _res = {v___y_671_, v_tag_695_};
return _res;
}
v___jp_668_:
{
lean_object* v___x_669_; uint8_t v_tag_670_; 
v___x_669_ = lean_box(0);
v_tag_670_ = 0;
struct lean_results_1 _res = {v___x_669_, v_tag_670_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getCharValue_x3f___boxed(lean_object* v_e_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_){
_start:
{
lean_object* v_res_702_; 
{
struct lean_results_1 _res = l_Lean_Meta_getCharValue_x3f(v_e_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_);
v_res_702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_702_, 0, _res.v0);
}
lean_dec(v_a_700_);
lean_dec_ref(v_a_699_);
lean_dec(v_a_698_);
lean_dec_ref(v_a_697_);
return v_res_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getStringValue_x3f(lean_object* v_e_703_){
_start:
{
if (lean_ptr_tag(v_e_703_) == 9)
{
lean_object* v_a_704_; 
v_a_704_ = lean_ctor_get(v_e_703_, 0);
lean_inc_ref(v_a_704_);
lean_dec_ref_known(v_e_703_, 1);
if (lean_ptr_tag(v_a_704_) == 1)
{
lean_object* v_val_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_712_; 
v_val_705_ = lean_ctor_get(v_a_704_, 0);
v_isSharedCheck_712_ = !lean_is_exclusive(v_a_704_);
if (v_isSharedCheck_712_ == 0)
{
v___x_707_ = v_a_704_;
v_isShared_708_ = v_isSharedCheck_712_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_val_705_);
lean_dec(v_a_704_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_712_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___x_710_; 
if (v_isShared_708_ == 0)
{
v___x_710_ = v___x_707_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v_val_705_);
v___x_710_ = v_reuseFailAlloc_711_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
return v___x_710_;
}
}
}
else
{
lean_object* v___x_713_; 
lean_dec_ref(v_a_704_);
v___x_713_ = lean_box(0);
return v___x_713_;
}
}
else
{
lean_object* v___x_714_; 
lean_dec_ref(v_e_703_);
v___x_714_ = lean_box(0);
return v___x_714_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getByteArrayValue_x3f(lean_object* v_e_715_){
_start:
{
if (lean_ptr_tag(v_e_715_) == 9)
{
lean_object* v_a_716_; 
v_a_716_ = lean_ctor_get(v_e_715_, 0);
lean_inc_ref(v_a_716_);
lean_dec_ref_known(v_e_715_, 1);
if (lean_ptr_tag(v_a_716_) == 2)
{
lean_object* v_val_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_724_; 
v_val_717_ = lean_ctor_get(v_a_716_, 0);
v_isSharedCheck_724_ = !lean_is_exclusive(v_a_716_);
if (v_isSharedCheck_724_ == 0)
{
v___x_719_ = v_a_716_;
v_isShared_720_ = v_isSharedCheck_724_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_val_717_);
lean_dec(v_a_716_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_724_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_722_; 
if (v_isShared_720_ == 0)
{
lean_ctor_set_tag(v___x_719_, 1);
v___x_722_ = v___x_719_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_val_717_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
}
else
{
lean_object* v___x_725_; 
lean_dec_ref(v_a_716_);
v___x_725_ = lean_box(0);
return v___x_725_;
}
}
else
{
lean_object* v___x_726_; 
lean_dec_ref(v_e_715_);
v___x_726_ = lean_box(0);
return v___x_726_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFinValue_x3f(lean_object* v_e_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_){
_start:
{
lean_object* v___x_736_; lean_object* v___y_737_; uint8_t v___y_738_; 
v___x_736_ = ((lean_object*)(l_Lean_Meta_getFinValue_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_730_, v___x_736_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
v___y_737_ = _res.v0;
v___y_738_ = _res.v1;
}
if (v___y_738_ == 0)
{
if (!lean_is_scalar(v___y_737_))
{
lean_object* v_val_741_; lean_object* v_fst_742_; lean_object* v_snd_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_776_; 
v_val_741_ = lean_ctor_get(v___y_737_, 0);
lean_inc(v_val_741_);
lean_dec_ref_known(v___y_737_, 1);
v_fst_742_ = lean_ctor_get(v_val_741_, 0);
v_snd_743_ = lean_ctor_get(v_val_741_, 1);
v_isSharedCheck_776_ = !lean_is_exclusive(v_val_741_);
if (v_isSharedCheck_776_ == 0)
{
v___x_745_ = v_val_741_;
v_isShared_746_ = v_isSharedCheck_776_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_snd_743_);
lean_inc(v_fst_742_);
lean_dec(v_val_741_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_776_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___x_747_; lean_object* v___y_748_; uint8_t v___y_749_; 
v___x_747_ = l_Lean_Expr_appArg_x21(v_snd_743_);
lean_dec(v_snd_743_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_747_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
v___y_748_ = _res.v0;
v___y_749_ = _res.v1;
}
if (v___y_749_ == 0)
{
lean_object* v___y_750_; uint8_t v___y_751_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___y_748_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
lean_dec(v___y_748_);
if (v___y_751_ == 0)
{
if (!lean_is_scalar(v___y_750_))
{
lean_object* v_val_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_773_; 
v_val_754_ = lean_ctor_get(v___y_750_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v___y_750_);
if (v_isSharedCheck_773_ == 0)
{
v___x_756_ = v___y_750_;
v_isShared_757_ = v_isSharedCheck_773_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_val_754_);
lean_dec(v___y_750_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_773_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v_zero_758_; uint8_t v_isZero_759_; 
v_zero_758_ = lean_unsigned_to_nat(0u);
v_isZero_759_ = lean_nat_dec_eq(v_val_754_, v_zero_758_);
if (v_isZero_759_ == 1)
{
lean_object* v___x_760_; uint8_t v_tag_761_; 
lean_del_object(v___x_756_);
lean_dec(v_val_754_);
lean_del_object(v___x_745_);
lean_dec(v_fst_742_);
v___x_760_ = lean_box(0);
v_tag_761_ = 0;
struct lean_results_1 _res = {v___x_760_, v_tag_761_};
return _res;
}
else
{
lean_object* v_one_762_; lean_object* v_n_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_767_; 
v_one_762_ = lean_unsigned_to_nat(1u);
v_n_763_ = lean_nat_sub(v_val_754_, v_one_762_);
lean_dec(v_val_754_);
v___x_764_ = lean_nat_add(v_n_763_, v_one_762_);
lean_dec(v_n_763_);
v___x_765_ = lean_nat_mod(v_fst_742_, v___x_764_);
lean_dec(v_fst_742_);
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 1, v___x_765_);
lean_ctor_set(v___x_745_, 0, v___x_764_);
v___x_767_ = v___x_745_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v___x_765_);
v___x_767_ = v_reuseFailAlloc_772_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
lean_object* v___x_769_; 
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 0, v___x_767_);
v___x_769_ = v___x_756_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v___x_767_);
v___x_769_ = v_reuseFailAlloc_771_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
uint8_t v_tag_770_; 
v_tag_770_ = 0;
struct lean_results_1 _res = {v___x_769_, v_tag_770_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_752_; uint8_t v_tag_753_; 
lean_del_object(v___x_745_);
lean_dec(v_fst_742_);
v___x_752_ = lean_box(0);
v_tag_753_ = 0;
struct lean_results_1 _res = {v___x_752_, v_tag_753_};
return _res;
}
}
else
{
uint8_t v_tag_774_; 
lean_del_object(v___x_745_);
lean_dec(v_fst_742_);
v_tag_774_ = 1;
struct lean_results_1 _res = {v___y_750_, v_tag_774_};
return _res;
}
}
else
{
uint8_t v_tag_775_; 
lean_del_object(v___x_745_);
lean_dec(v_fst_742_);
v_tag_775_ = 1;
struct lean_results_1 _res = {v___y_748_, v_tag_775_};
return _res;
}
}
}
else
{
lean_object* v___x_739_; uint8_t v_tag_740_; 
v___x_739_ = lean_box(0);
v_tag_740_ = 0;
struct lean_results_1 _res = {v___x_739_, v_tag_740_};
return _res;
}
}
else
{
uint8_t v_tag_777_; 
v_tag_777_ = 1;
struct lean_results_1 _res = {v___y_737_, v_tag_777_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFinValue_x3f___boxed(lean_object* v_e_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_){
_start:
{
lean_object* v_res_784_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFinValue_x3f(v_e_778_, v_a_779_, v_a_780_, v_a_781_, v_a_782_);
v_res_784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_784_, 0, _res.v0);
}
lean_dec(v_a_782_);
lean_dec_ref(v_a_781_);
lean_dec(v_a_780_);
lean_dec_ref(v_a_779_);
return v_res_784_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getBitVecValue_x3f(lean_object* v_e_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_){
_start:
{
lean_object* v___y_802_; lean_object* v___y_803_; lean_object* v___y_804_; lean_object* v___y_805_; lean_object* v_nExpr_845_; lean_object* v_vExpr_846_; lean_object* v___y_847_; lean_object* v___y_848_; lean_object* v___y_849_; lean_object* v___y_850_; lean_object* v___y_876_; uint8_t v___y_877_; 
lean_inc_ref(v_e_795_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_795_, v_a_797_);
v___y_876_ = _res.v0;
v___y_877_ = _res.v1;
}
if (v___y_877_ == 0)
{
lean_object* v___x_878_; uint8_t v___x_879_; 
v___x_878_ = l_Lean_Expr_cleanupAnnotations(v___y_876_);
lean_dec(v___y_876_);
v___x_879_ = l_Lean_Expr_isApp(v___x_878_);
if (v___x_879_ == 0)
{
lean_dec_ref(v___x_878_);
v___y_802_ = v_a_796_;
v___y_803_ = v_a_797_;
v___y_804_ = v_a_798_;
v___y_805_ = v_a_799_;
goto v___jp_801_;
}
else
{
lean_object* v___x_880_; uint8_t v___x_881_; 
v___x_880_ = l_Lean_Expr_appFnCleanup___redArg(v___x_878_);
v___x_881_ = l_Lean_Expr_isApp(v___x_880_);
if (v___x_881_ == 0)
{
lean_dec_ref(v___x_880_);
lean_dec_ref(v___x_878_);
v___y_802_ = v_a_796_;
v___y_803_ = v_a_797_;
v___y_804_ = v_a_798_;
v___y_805_ = v_a_799_;
goto v___jp_801_;
}
else
{
lean_object* v_arg_882_; lean_object* v___x_883_; lean_object* v___x_884_; uint8_t v___x_885_; 
v_arg_882_ = lean_ctor_get(v___x_880_, 1);
lean_inc_ref(v_arg_882_);
v___x_883_ = l_Lean_Expr_appFnCleanup___redArg(v___x_880_);
lean_dec_ref(v___x_880_);
v___x_884_ = ((lean_object*)(l_Lean_Meta_getBitVecValue_x3f___closed__2));
v___x_885_ = l_Lean_Expr_isConstOf(v___x_883_, v___x_884_);
if (v___x_885_ == 0)
{
uint8_t v___x_886_; 
lean_dec_ref(v___x_878_);
v___x_886_ = l_Lean_Expr_isApp(v___x_883_);
if (v___x_886_ == 0)
{
lean_dec_ref(v___x_883_);
lean_dec_ref(v_arg_882_);
v___y_802_ = v_a_796_;
v___y_803_ = v_a_797_;
v___y_804_ = v_a_798_;
v___y_805_ = v_a_799_;
goto v___jp_801_;
}
else
{
lean_object* v___x_887_; lean_object* v___x_888_; uint8_t v___x_889_; 
v___x_887_ = l_Lean_Expr_appFnCleanup___redArg(v___x_883_);
v___x_888_ = ((lean_object*)(l_Lean_Meta_getBitVecValue_x3f___closed__4));
v___x_889_ = l_Lean_Expr_isConstOf(v___x_887_, v___x_888_);
lean_dec_ref(v___x_887_);
if (v___x_889_ == 0)
{
lean_dec_ref(v___x_883_);
lean_dec_ref(v_arg_882_);
v___y_802_ = v_a_796_;
v___y_803_ = v_a_797_;
v___y_804_ = v_a_798_;
v___y_805_ = v_a_799_;
goto v___jp_801_;
}
else
{
lean_object* v_arg_890_; 
lean_dec_ref(v_e_795_);
v_arg_890_ = lean_ctor_get(v___x_883_, 1);
lean_inc_ref(v_arg_890_);
lean_dec_ref(v___x_883_);
v_nExpr_845_ = v_arg_890_;
v_vExpr_846_ = v_arg_882_;
v___y_847_ = v_a_796_;
v___y_848_ = v_a_797_;
v___y_849_ = v_a_798_;
v___y_850_ = v_a_799_;
goto v___jp_844_;
}
}
}
else
{
lean_object* v_arg_891_; 
lean_dec_ref(v___x_883_);
lean_dec_ref(v_e_795_);
v_arg_891_ = lean_ctor_get(v___x_878_, 1);
lean_inc_ref(v_arg_891_);
lean_dec_ref(v___x_878_);
v_nExpr_845_ = v_arg_882_;
v_vExpr_846_ = v_arg_891_;
v___y_847_ = v_a_796_;
v___y_848_ = v_a_797_;
v___y_849_ = v_a_798_;
v___y_850_ = v_a_799_;
goto v___jp_844_;
}
}
}
}
else
{
uint8_t v_tag_892_; 
lean_dec_ref(v_e_795_);
v_tag_892_ = 1;
struct lean_results_1 _res = {v___y_876_, v_tag_892_};
return _res;
}
v___jp_801_:
{
lean_object* v___x_806_; lean_object* v___y_807_; uint8_t v___y_808_; 
v___x_806_ = ((lean_object*)(l_Lean_Meta_getBitVecValue_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_795_, v___x_806_, v___y_802_, v___y_803_, v___y_804_, v___y_805_);
v___y_807_ = _res.v0;
v___y_808_ = _res.v1;
}
if (v___y_808_ == 0)
{
if (!lean_is_scalar(v___y_807_))
{
lean_object* v_val_811_; lean_object* v_fst_812_; lean_object* v_snd_813_; lean_object* v___x_815_; uint8_t v_isShared_816_; uint8_t v_isSharedCheck_842_; 
v_val_811_ = lean_ctor_get(v___y_807_, 0);
lean_inc(v_val_811_);
lean_dec_ref_known(v___y_807_, 1);
v_fst_812_ = lean_ctor_get(v_val_811_, 0);
v_snd_813_ = lean_ctor_get(v_val_811_, 1);
v_isSharedCheck_842_ = !lean_is_exclusive(v_val_811_);
if (v_isSharedCheck_842_ == 0)
{
v___x_815_ = v_val_811_;
v_isShared_816_ = v_isSharedCheck_842_;
goto v_resetjp_814_;
}
else
{
lean_inc(v_snd_813_);
lean_inc(v_fst_812_);
lean_dec(v_val_811_);
v___x_815_ = lean_box(0);
v_isShared_816_ = v_isSharedCheck_842_;
goto v_resetjp_814_;
}
v_resetjp_814_:
{
lean_object* v___x_817_; lean_object* v___y_818_; uint8_t v___y_819_; 
v___x_817_ = l_Lean_Expr_appArg_x21(v_snd_813_);
lean_dec(v_snd_813_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_817_, v___y_802_, v___y_803_, v___y_804_, v___y_805_);
v___y_818_ = _res.v0;
v___y_819_ = _res.v1;
}
if (v___y_819_ == 0)
{
lean_object* v___y_820_; uint8_t v___y_821_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___y_818_, v___y_802_, v___y_803_, v___y_804_, v___y_805_);
v___y_820_ = _res.v0;
v___y_821_ = _res.v1;
}
lean_dec(v___y_818_);
if (v___y_821_ == 0)
{
if (!lean_is_scalar(v___y_820_))
{
lean_object* v_val_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_839_; 
v_val_824_ = lean_ctor_get(v___y_820_, 0);
v_isSharedCheck_839_ = !lean_is_exclusive(v___y_820_);
if (v_isSharedCheck_839_ == 0)
{
v___x_826_ = v___y_820_;
v_isShared_827_ = v_isSharedCheck_839_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_val_824_);
lean_dec(v___y_820_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_839_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
uint8_t v___x_828_; 
v___x_828_ = l_Lean_isSafeBitVecWidth(v_val_824_);
if (v___x_828_ == 0)
{
lean_object* v___x_829_; uint8_t v_tag_830_; 
lean_del_object(v___x_826_);
lean_dec(v_val_824_);
lean_del_object(v___x_815_);
lean_dec(v_fst_812_);
v___x_829_ = lean_box(0);
v_tag_830_ = 0;
struct lean_results_1 _res = {v___x_829_, v_tag_830_};
return _res;
}
else
{
lean_object* v___x_831_; lean_object* v___x_833_; 
v___x_831_ = l_BitVec_ofNat(v_val_824_, v_fst_812_);
lean_dec(v_fst_812_);
if (v_isShared_816_ == 0)
{
lean_ctor_set(v___x_815_, 1, v___x_831_);
lean_ctor_set(v___x_815_, 0, v_val_824_);
v___x_833_ = v___x_815_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v_val_824_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v___x_831_);
v___x_833_ = v_reuseFailAlloc_838_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
lean_object* v___x_835_; 
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 0, v___x_833_);
v___x_835_ = v___x_826_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v___x_833_);
v___x_835_ = v_reuseFailAlloc_837_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
uint8_t v_tag_836_; 
v_tag_836_ = 0;
struct lean_results_1 _res = {v___x_835_, v_tag_836_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_822_; uint8_t v_tag_823_; 
lean_del_object(v___x_815_);
lean_dec(v_fst_812_);
v___x_822_ = lean_box(0);
v_tag_823_ = 0;
struct lean_results_1 _res = {v___x_822_, v_tag_823_};
return _res;
}
}
else
{
uint8_t v_tag_840_; 
lean_del_object(v___x_815_);
lean_dec(v_fst_812_);
v_tag_840_ = 1;
struct lean_results_1 _res = {v___y_820_, v_tag_840_};
return _res;
}
}
else
{
uint8_t v_tag_841_; 
lean_del_object(v___x_815_);
lean_dec(v_fst_812_);
v_tag_841_ = 1;
struct lean_results_1 _res = {v___y_818_, v_tag_841_};
return _res;
}
}
}
else
{
lean_object* v___x_809_; uint8_t v_tag_810_; 
v___x_809_ = lean_box(0);
v_tag_810_ = 0;
struct lean_results_1 _res = {v___x_809_, v_tag_810_};
return _res;
}
}
else
{
uint8_t v_tag_843_; 
v_tag_843_ = 1;
struct lean_results_1 _res = {v___y_807_, v_tag_843_};
return _res;
}
}
v___jp_844_:
{
lean_object* v___y_851_; uint8_t v___y_852_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_nExpr_845_, v___y_847_, v___y_848_, v___y_849_, v___y_850_);
v___y_851_ = _res.v0;
v___y_852_ = _res.v1;
}
lean_dec_ref(v_nExpr_845_);
if (v___y_852_ == 0)
{
if (!lean_is_scalar(v___y_851_))
{
lean_object* v_val_855_; uint8_t v___x_856_; 
v_val_855_ = lean_ctor_get(v___y_851_, 0);
lean_inc(v_val_855_);
lean_dec_ref_known(v___y_851_, 1);
v___x_856_ = l_Lean_isSafeBitVecWidth(v_val_855_);
if (v___x_856_ == 0)
{
lean_object* v___x_857_; uint8_t v_tag_858_; 
lean_dec(v_val_855_);
lean_dec_ref(v_vExpr_846_);
v___x_857_ = lean_box(0);
v_tag_858_ = 0;
struct lean_results_1 _res = {v___x_857_, v_tag_858_};
return _res;
}
else
{
lean_object* v___y_859_; uint8_t v___y_860_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_vExpr_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_);
v___y_859_ = _res.v0;
v___y_860_ = _res.v1;
}
lean_dec_ref(v_vExpr_846_);
if (v___y_860_ == 0)
{
if (!lean_is_scalar(v___y_859_))
{
lean_object* v_val_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_873_; 
v_val_863_ = lean_ctor_get(v___y_859_, 0);
v_isSharedCheck_873_ = !lean_is_exclusive(v___y_859_);
if (v_isSharedCheck_873_ == 0)
{
v___x_865_ = v___y_859_;
v_isShared_866_ = v_isSharedCheck_873_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_val_863_);
lean_dec(v___y_859_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_873_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_870_; 
v___x_867_ = l_BitVec_ofNat(v_val_855_, v_val_863_);
lean_dec(v_val_863_);
v___x_868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_868_, 0, v_val_855_);
lean_ctor_set(v___x_868_, 1, v___x_867_);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 0, v___x_868_);
v___x_870_ = v___x_865_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v___x_868_);
v___x_870_ = v_reuseFailAlloc_872_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
uint8_t v_tag_871_; 
v_tag_871_ = 0;
struct lean_results_1 _res = {v___x_870_, v_tag_871_};
return _res;
}
}
}
else
{
lean_object* v___x_861_; uint8_t v_tag_862_; 
lean_dec(v_val_855_);
v___x_861_ = lean_box(0);
v_tag_862_ = 0;
struct lean_results_1 _res = {v___x_861_, v_tag_862_};
return _res;
}
}
else
{
uint8_t v_tag_874_; 
lean_dec(v_val_855_);
v_tag_874_ = 1;
struct lean_results_1 _res = {v___y_859_, v_tag_874_};
return _res;
}
}
}
else
{
lean_object* v___x_853_; uint8_t v_tag_854_; 
lean_dec_ref(v_vExpr_846_);
v___x_853_ = lean_box(0);
v_tag_854_ = 0;
struct lean_results_1 _res = {v___x_853_, v_tag_854_};
return _res;
}
}
else
{
uint8_t v_tag_875_; 
lean_dec_ref(v_vExpr_846_);
v_tag_875_ = 1;
struct lean_results_1 _res = {v___y_851_, v_tag_875_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getBitVecValue_x3f___boxed(lean_object* v_e_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_){
_start:
{
lean_object* v_res_899_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_e_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_);
v_res_899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_899_, 0, _res.v0);
}
lean_dec(v_a_897_);
lean_dec_ref(v_a_896_);
lean_dec(v_a_895_);
lean_dec_ref(v_a_894_);
return v_res_899_;
}
}
static lean_object* _init_l_Lean_Meta_getLitValueModulus_x3f___closed__0(void){
_start:
{
lean_object* v___x_900_; 
v___x_900_ = lean_cstr_to_nat("18446744073709551616");
return v___x_900_;
}
}
static lean_object* _init_l_Lean_Meta_getLitValueModulus_x3f___closed__1(void){
_start:
{
lean_object* v___x_901_; lean_object* v___x_902_; 
v___x_901_ = lean_obj_once(&l_Lean_Meta_getLitValueModulus_x3f___closed__0, &l_Lean_Meta_getLitValueModulus_x3f___closed__0_once, _init_l_Lean_Meta_getLitValueModulus_x3f___closed__0);
v___x_902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_902_, 0, v___x_901_);
return v___x_902_;
}
}
static lean_object* _init_l_Lean_Meta_getLitValueModulus_x3f___closed__2(void){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; 
v___x_903_ = lean_uint64_to_nat(4294967296ULL);
v___x_904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_904_, 0, v___x_903_);
return v___x_904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getLitValueModulus_x3f(lean_object* v_00_u03b1_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_){
_start:
{
lean_object* v___y_954_; uint8_t v___y_955_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_00_u03b1_933_, v_a_935_);
v___y_954_ = _res.v0;
v___y_955_ = _res.v1;
}
if (v___y_955_ == 0)
{
lean_object* v___x_956_; lean_object* v___x_957_; uint8_t v___x_958_; 
v___x_956_ = l_Lean_Expr_cleanupAnnotations(v___y_954_);
lean_dec(v___y_954_);
v___x_957_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__6));
v___x_958_ = l_Lean_Expr_isConstOf(v___x_956_, v___x_957_);
if (v___x_958_ == 0)
{
lean_object* v___x_959_; uint8_t v___x_960_; 
v___x_959_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__8));
v___x_960_ = l_Lean_Expr_isConstOf(v___x_956_, v___x_959_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; uint8_t v___x_962_; 
v___x_961_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__10));
v___x_962_ = l_Lean_Expr_isConstOf(v___x_956_, v___x_961_);
if (v___x_962_ == 0)
{
lean_object* v___x_963_; uint8_t v___x_964_; 
v___x_963_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__12));
v___x_964_ = l_Lean_Expr_isConstOf(v___x_956_, v___x_963_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; uint8_t v___x_966_; 
v___x_965_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__14));
v___x_966_ = l_Lean_Expr_isConstOf(v___x_956_, v___x_965_);
if (v___x_966_ == 0)
{
lean_object* v___x_967_; uint8_t v___x_968_; 
v___x_967_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__16));
v___x_968_ = l_Lean_Expr_isConstOf(v___x_956_, v___x_967_);
if (v___x_968_ == 0)
{
lean_object* v___x_969_; uint8_t v___x_970_; 
v___x_969_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__18));
v___x_970_ = l_Lean_Expr_isConstOf(v___x_956_, v___x_969_);
if (v___x_970_ == 0)
{
lean_object* v___x_971_; uint8_t v___x_972_; 
v___x_971_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__20));
v___x_972_ = l_Lean_Expr_isConstOf(v___x_956_, v___x_971_);
if (v___x_972_ == 0)
{
uint8_t v___x_973_; 
v___x_973_ = l_Lean_Expr_isApp(v___x_956_);
if (v___x_973_ == 0)
{
lean_dec_ref(v___x_956_);
goto v___jp_951_;
}
else
{
lean_object* v_arg_974_; lean_object* v___x_975_; lean_object* v___x_976_; uint8_t v___x_977_; 
v_arg_974_ = lean_ctor_get(v___x_956_, 1);
lean_inc_ref(v_arg_974_);
v___x_975_ = l_Lean_Expr_appFnCleanup___redArg(v___x_956_);
lean_dec_ref(v___x_956_);
v___x_976_ = ((lean_object*)(l_Lean_Meta_getBitVecValue_x3f___closed__1));
v___x_977_ = l_Lean_Expr_isConstOf(v___x_975_, v___x_976_);
if (v___x_977_ == 0)
{
lean_object* v___x_978_; uint8_t v___x_979_; 
v___x_978_ = ((lean_object*)(l_Lean_Meta_getFinValue_x3f___closed__1));
v___x_979_ = l_Lean_Expr_isConstOf(v___x_975_, v___x_978_);
lean_dec_ref(v___x_975_);
if (v___x_979_ == 0)
{
lean_dec_ref(v_arg_974_);
goto v___jp_951_;
}
else
{
lean_object* v___y_980_; uint8_t v___y_981_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_974_, v_a_934_, v_a_935_, v_a_936_, v_a_937_);
v___y_980_ = _res.v0;
v___y_981_ = _res.v1;
}
lean_dec_ref(v_arg_974_);
struct lean_results_1 _res = {v___y_980_, v___y_981_};
return _res;
}
}
else
{
lean_object* v___y_982_; uint8_t v___y_983_; 
lean_dec_ref(v___x_975_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_974_, v_a_934_, v_a_935_, v_a_936_, v_a_937_);
v___y_982_ = _res.v0;
v___y_983_ = _res.v1;
}
lean_dec_ref(v_arg_974_);
if (v___y_983_ == 0)
{
if (lean_obj_tag(v___y_982_) == 1)
{
lean_object* v_val_984_; lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_997_; 
v_val_984_ = lean_ctor_get(v___y_982_, 0);
v_isSharedCheck_997_ = !lean_is_exclusive(v___y_982_);
if (v_isSharedCheck_997_ == 0)
{
v___x_986_ = v___y_982_;
v_isShared_987_ = v_isSharedCheck_997_;
goto v_resetjp_985_;
}
else
{
lean_inc(v_val_984_);
lean_dec(v___y_982_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_997_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
uint8_t v___x_988_; 
v___x_988_ = l_Lean_isSafeBitVecWidth(v_val_984_);
if (v___x_988_ == 0)
{
lean_object* v___x_989_; uint8_t v_tag_990_; 
lean_del_object(v___x_986_);
lean_dec(v_val_984_);
v___x_989_ = lean_box(0);
v_tag_990_ = 0;
struct lean_results_1 _res = {v___x_989_, v_tag_990_};
return _res;
}
else
{
lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_994_; 
v___x_991_ = lean_unsigned_to_nat(2u);
v___x_992_ = lean_nat_pow(v___x_991_, v_val_984_);
lean_dec(v_val_984_);
if (v_isShared_987_ == 0)
{
lean_ctor_set(v___x_986_, 0, v___x_992_);
v___x_994_ = v___x_986_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v___x_992_);
v___x_994_ = v_reuseFailAlloc_996_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
uint8_t v_tag_995_; 
v_tag_995_ = 0;
struct lean_results_1 _res = {v___x_994_, v_tag_995_};
return _res;
}
}
}
}
else
{
lean_object* v___x_998_; uint8_t v_tag_999_; 
lean_dec(v___y_982_);
v___x_998_ = lean_box(0);
v_tag_999_ = 0;
struct lean_results_1 _res = {v___x_998_, v_tag_999_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_982_, v___y_983_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___x_956_);
goto v___jp_948_;
}
}
else
{
lean_dec_ref(v___x_956_);
goto v___jp_945_;
}
}
else
{
lean_dec_ref(v___x_956_);
goto v___jp_942_;
}
}
else
{
lean_dec_ref(v___x_956_);
goto v___jp_939_;
}
}
else
{
lean_dec_ref(v___x_956_);
goto v___jp_948_;
}
}
else
{
lean_dec_ref(v___x_956_);
goto v___jp_945_;
}
}
else
{
lean_dec_ref(v___x_956_);
goto v___jp_942_;
}
}
else
{
lean_dec_ref(v___x_956_);
goto v___jp_939_;
}
}
else
{
uint8_t v_tag_1000_; 
v_tag_1000_ = 1;
struct lean_results_1 _res = {v___y_954_, v_tag_1000_};
return _res;
}
v___jp_939_:
{
lean_object* v___x_940_; uint8_t v_tag_941_; 
v___x_940_ = lean_obj_once(&l_Lean_Meta_getLitValueModulus_x3f___closed__1, &l_Lean_Meta_getLitValueModulus_x3f___closed__1_once, _init_l_Lean_Meta_getLitValueModulus_x3f___closed__1);
v_tag_941_ = 0;
struct lean_results_1 _res = {v___x_940_, v_tag_941_};
return _res;
}
v___jp_942_:
{
lean_object* v___x_943_; uint8_t v_tag_944_; 
v___x_943_ = lean_obj_once(&l_Lean_Meta_getLitValueModulus_x3f___closed__2, &l_Lean_Meta_getLitValueModulus_x3f___closed__2_once, _init_l_Lean_Meta_getLitValueModulus_x3f___closed__2);
v_tag_944_ = 0;
struct lean_results_1 _res = {v___x_943_, v_tag_944_};
return _res;
}
v___jp_945_:
{
lean_object* v___x_946_; uint8_t v_tag_947_; 
v___x_946_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__3));
v_tag_947_ = 0;
struct lean_results_1 _res = {v___x_946_, v_tag_947_};
return _res;
}
v___jp_948_:
{
lean_object* v___x_949_; uint8_t v_tag_950_; 
v___x_949_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__4));
v_tag_950_ = 0;
struct lean_results_1 _res = {v___x_949_, v_tag_950_};
return _res;
}
v___jp_951_:
{
lean_object* v___x_952_; uint8_t v_tag_953_; 
v___x_952_ = lean_box(0);
v_tag_953_ = 0;
struct lean_results_1 _res = {v___x_952_, v_tag_953_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getLitValueModulus_x3f___boxed(lean_object* v_00_u03b1_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_){
_start:
{
lean_object* v_res_1007_; 
{
struct lean_results_1 _res = l_Lean_Meta_getLitValueModulus_x3f(v_00_u03b1_1001_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_);
v_res_1007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1007_, 0, _res.v0);
}
lean_dec(v_a_1005_);
lean_dec_ref(v_a_1004_);
lean_dec(v_a_1003_);
lean_dec_ref(v_a_1002_);
return v_res_1007_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUInt8Value_x3f(lean_object* v_e_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_){
_start:
{
lean_object* v___x_1014_; lean_object* v___y_1015_; uint8_t v___y_1016_; 
v___x_1014_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__20));
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_1008_, v___x_1014_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
v___y_1015_ = _res.v0;
v___y_1016_ = _res.v1;
}
if (v___y_1016_ == 0)
{
if (!lean_is_scalar(v___y_1015_))
{
lean_object* v_val_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1030_; 
v_val_1019_ = lean_ctor_get(v___y_1015_, 0);
v_isSharedCheck_1030_ = !lean_is_exclusive(v___y_1015_);
if (v_isSharedCheck_1030_ == 0)
{
v___x_1021_ = v___y_1015_;
v_isShared_1022_ = v_isSharedCheck_1030_;
goto v_resetjp_1020_;
}
else
{
lean_inc(v_val_1019_);
lean_dec(v___y_1015_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1030_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v_fst_1023_; uint8_t v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1027_; 
v_fst_1023_ = lean_ctor_get(v_val_1019_, 0);
lean_inc(v_fst_1023_);
lean_dec(v_val_1019_);
v___x_1024_ = lean_uint8_of_nat(v_fst_1023_);
lean_dec(v_fst_1023_);
v___x_1025_ = lean_box(v___x_1024_);
if (v_isShared_1022_ == 0)
{
lean_ctor_set(v___x_1021_, 0, v___x_1025_);
v___x_1027_ = v___x_1021_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v___x_1025_);
v___x_1027_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
uint8_t v_tag_1028_; 
v_tag_1028_ = 0;
struct lean_results_1 _res = {v___x_1027_, v_tag_1028_};
return _res;
}
}
}
else
{
lean_object* v___x_1017_; uint8_t v_tag_1018_; 
v___x_1017_ = lean_box(0);
v_tag_1018_ = 0;
struct lean_results_1 _res = {v___x_1017_, v_tag_1018_};
return _res;
}
}
else
{
uint8_t v_tag_1031_; 
v_tag_1031_ = 1;
struct lean_results_1 _res = {v___y_1015_, v_tag_1031_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getUInt8Value_x3f___boxed(lean_object* v_e_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v_res_1038_; 
{
struct lean_results_1 _res = l_Lean_Meta_getUInt8Value_x3f(v_e_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v_a_1036_);
lean_dec_ref(v_a_1035_);
lean_dec(v_a_1034_);
lean_dec_ref(v_a_1033_);
return v_res_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUInt16Value_x3f(lean_object* v_e_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_){
_start:
{
lean_object* v___x_1045_; lean_object* v___y_1046_; uint8_t v___y_1047_; 
v___x_1045_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__18));
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_1039_, v___x_1045_, v_a_1040_, v_a_1041_, v_a_1042_, v_a_1043_);
v___y_1046_ = _res.v0;
v___y_1047_ = _res.v1;
}
if (v___y_1047_ == 0)
{
if (!lean_is_scalar(v___y_1046_))
{
lean_object* v_val_1050_; lean_object* v___x_1052_; uint8_t v_isShared_1053_; uint8_t v_isSharedCheck_1061_; 
v_val_1050_ = lean_ctor_get(v___y_1046_, 0);
v_isSharedCheck_1061_ = !lean_is_exclusive(v___y_1046_);
if (v_isSharedCheck_1061_ == 0)
{
v___x_1052_ = v___y_1046_;
v_isShared_1053_ = v_isSharedCheck_1061_;
goto v_resetjp_1051_;
}
else
{
lean_inc(v_val_1050_);
lean_dec(v___y_1046_);
v___x_1052_ = lean_box(0);
v_isShared_1053_ = v_isSharedCheck_1061_;
goto v_resetjp_1051_;
}
v_resetjp_1051_:
{
lean_object* v_fst_1054_; uint16_t v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1058_; 
v_fst_1054_ = lean_ctor_get(v_val_1050_, 0);
lean_inc(v_fst_1054_);
lean_dec(v_val_1050_);
v___x_1055_ = lean_uint16_of_nat(v_fst_1054_);
lean_dec(v_fst_1054_);
v___x_1056_ = lean_box(v___x_1055_);
if (v_isShared_1053_ == 0)
{
lean_ctor_set(v___x_1052_, 0, v___x_1056_);
v___x_1058_ = v___x_1052_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1056_);
v___x_1058_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
uint8_t v_tag_1059_; 
v_tag_1059_ = 0;
struct lean_results_1 _res = {v___x_1058_, v_tag_1059_};
return _res;
}
}
}
else
{
lean_object* v___x_1048_; uint8_t v_tag_1049_; 
v___x_1048_ = lean_box(0);
v_tag_1049_ = 0;
struct lean_results_1 _res = {v___x_1048_, v_tag_1049_};
return _res;
}
}
else
{
uint8_t v_tag_1062_; 
v_tag_1062_ = 1;
struct lean_results_1 _res = {v___y_1046_, v_tag_1062_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getUInt16Value_x3f___boxed(lean_object* v_e_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_){
_start:
{
lean_object* v_res_1069_; 
{
struct lean_results_1 _res = l_Lean_Meta_getUInt16Value_x3f(v_e_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_);
v_res_1069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1069_, 0, _res.v0);
}
lean_dec(v_a_1067_);
lean_dec_ref(v_a_1066_);
lean_dec(v_a_1065_);
lean_dec_ref(v_a_1064_);
return v_res_1069_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUInt32Value_x3f(lean_object* v_e_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_){
_start:
{
lean_object* v___x_1076_; lean_object* v___y_1077_; uint8_t v___y_1078_; 
v___x_1076_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__16));
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_1070_, v___x_1076_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_);
v___y_1077_ = _res.v0;
v___y_1078_ = _res.v1;
}
if (v___y_1078_ == 0)
{
if (!lean_is_scalar(v___y_1077_))
{
lean_object* v_val_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1092_; 
v_val_1081_ = lean_ctor_get(v___y_1077_, 0);
v_isSharedCheck_1092_ = !lean_is_exclusive(v___y_1077_);
if (v_isSharedCheck_1092_ == 0)
{
v___x_1083_ = v___y_1077_;
v_isShared_1084_ = v_isSharedCheck_1092_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_val_1081_);
lean_dec(v___y_1077_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1092_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v_fst_1085_; uint32_t v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1089_; 
v_fst_1085_ = lean_ctor_get(v_val_1081_, 0);
lean_inc(v_fst_1085_);
lean_dec(v_val_1081_);
v___x_1086_ = lean_uint32_of_nat(v_fst_1085_);
lean_dec(v_fst_1085_);
v___x_1087_ = lean_box_uint32(v___x_1086_);
if (v_isShared_1084_ == 0)
{
lean_ctor_set(v___x_1083_, 0, v___x_1087_);
v___x_1089_ = v___x_1083_;
goto v_reusejp_1088_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v___x_1087_);
v___x_1089_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1088_;
}
v_reusejp_1088_:
{
uint8_t v_tag_1090_; 
v_tag_1090_ = 0;
struct lean_results_1 _res = {v___x_1089_, v_tag_1090_};
return _res;
}
}
}
else
{
lean_object* v___x_1079_; uint8_t v_tag_1080_; 
v___x_1079_ = lean_box(0);
v_tag_1080_ = 0;
struct lean_results_1 _res = {v___x_1079_, v_tag_1080_};
return _res;
}
}
else
{
uint8_t v_tag_1093_; 
v_tag_1093_ = 1;
struct lean_results_1 _res = {v___y_1077_, v_tag_1093_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getUInt32Value_x3f___boxed(lean_object* v_e_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_){
_start:
{
lean_object* v_res_1100_; 
{
struct lean_results_1 _res = l_Lean_Meta_getUInt32Value_x3f(v_e_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_);
v_res_1100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1100_, 0, _res.v0);
}
lean_dec(v_a_1098_);
lean_dec_ref(v_a_1097_);
lean_dec(v_a_1096_);
lean_dec_ref(v_a_1095_);
return v_res_1100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getUInt64Value_x3f(lean_object* v_e_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v___x_1107_; lean_object* v___y_1108_; uint8_t v___y_1109_; 
v___x_1107_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__14));
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_1101_, v___x_1107_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_);
v___y_1108_ = _res.v0;
v___y_1109_ = _res.v1;
}
if (v___y_1109_ == 0)
{
if (!lean_is_scalar(v___y_1108_))
{
lean_object* v_val_1112_; lean_object* v___x_1114_; uint8_t v_isShared_1115_; uint8_t v_isSharedCheck_1123_; 
v_val_1112_ = lean_ctor_get(v___y_1108_, 0);
v_isSharedCheck_1123_ = !lean_is_exclusive(v___y_1108_);
if (v_isSharedCheck_1123_ == 0)
{
v___x_1114_ = v___y_1108_;
v_isShared_1115_ = v_isSharedCheck_1123_;
goto v_resetjp_1113_;
}
else
{
lean_inc(v_val_1112_);
lean_dec(v___y_1108_);
v___x_1114_ = lean_box(0);
v_isShared_1115_ = v_isSharedCheck_1123_;
goto v_resetjp_1113_;
}
v_resetjp_1113_:
{
lean_object* v_fst_1116_; uint64_t v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1120_; 
v_fst_1116_ = lean_ctor_get(v_val_1112_, 0);
lean_inc(v_fst_1116_);
lean_dec(v_val_1112_);
v___x_1117_ = lean_uint64_of_nat(v_fst_1116_);
lean_dec(v_fst_1116_);
v___x_1118_ = lean_box_uint64(v___x_1117_);
if (v_isShared_1115_ == 0)
{
lean_ctor_set(v___x_1114_, 0, v___x_1118_);
v___x_1120_ = v___x_1114_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1122_; 
v_reuseFailAlloc_1122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1122_, 0, v___x_1118_);
v___x_1120_ = v_reuseFailAlloc_1122_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
uint8_t v_tag_1121_; 
v_tag_1121_ = 0;
struct lean_results_1 _res = {v___x_1120_, v_tag_1121_};
return _res;
}
}
}
else
{
lean_object* v___x_1110_; uint8_t v_tag_1111_; 
v___x_1110_ = lean_box(0);
v_tag_1111_ = 0;
struct lean_results_1 _res = {v___x_1110_, v_tag_1111_};
return _res;
}
}
else
{
uint8_t v_tag_1124_; 
v_tag_1124_ = 1;
struct lean_results_1 _res = {v___y_1108_, v_tag_1124_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getUInt64Value_x3f___boxed(lean_object* v_e_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_){
_start:
{
lean_object* v_res_1131_; 
{
struct lean_results_1 _res = l_Lean_Meta_getUInt64Value_x3f(v_e_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_);
v_res_1131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1131_, 0, _res.v0);
}
lean_dec(v_a_1129_);
lean_dec_ref(v_a_1128_);
lean_dec(v_a_1127_);
lean_dec_ref(v_a_1126_);
return v_res_1131_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_getSignedOfNatValue_x3f(lean_object* v_e_1132_, lean_object* v_typeDeclName_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_){
_start:
{
lean_object* v___y_1140_; lean_object* v___y_1141_; lean_object* v___y_1142_; lean_object* v___y_1143_; lean_object* v___y_1160_; uint8_t v___y_1161_; 
lean_inc_ref(v_e_1132_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1132_, v_a_1135_);
v___y_1160_ = _res.v0;
v___y_1161_ = _res.v1;
}
if (v___y_1161_ == 0)
{
lean_object* v___x_1162_; uint8_t v___x_1163_; 
v___x_1162_ = l_Lean_Expr_cleanupAnnotations(v___y_1160_);
lean_dec(v___y_1160_);
v___x_1163_ = l_Lean_Expr_isApp(v___x_1162_);
if (v___x_1163_ == 0)
{
lean_dec_ref(v___x_1162_);
v___y_1140_ = v_a_1134_;
v___y_1141_ = v_a_1135_;
v___y_1142_ = v_a_1136_;
v___y_1143_ = v_a_1137_;
goto v___jp_1139_;
}
else
{
lean_object* v___x_1164_; uint8_t v___x_1165_; 
v___x_1164_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1162_);
v___x_1165_ = l_Lean_Expr_isApp(v___x_1164_);
if (v___x_1165_ == 0)
{
lean_dec_ref(v___x_1164_);
lean_dec_ref(v___x_1162_);
v___y_1140_ = v_a_1134_;
v___y_1141_ = v_a_1135_;
v___y_1142_ = v_a_1136_;
v___y_1143_ = v_a_1137_;
goto v___jp_1139_;
}
else
{
lean_object* v___x_1166_; uint8_t v___x_1167_; 
v___x_1166_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1164_);
lean_dec_ref(v___x_1164_);
v___x_1167_ = l_Lean_Expr_isApp(v___x_1166_);
if (v___x_1167_ == 0)
{
lean_dec_ref(v___x_1166_);
lean_dec_ref(v___x_1162_);
v___y_1140_ = v_a_1134_;
v___y_1141_ = v_a_1135_;
v___y_1142_ = v_a_1136_;
v___y_1143_ = v_a_1137_;
goto v___jp_1139_;
}
else
{
lean_object* v___x_1168_; lean_object* v___x_1169_; uint8_t v___x_1170_; 
v___x_1168_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1166_);
lean_dec_ref(v___x_1166_);
v___x_1169_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__4));
v___x_1170_ = l_Lean_Expr_isConstOf(v___x_1168_, v___x_1169_);
lean_dec_ref(v___x_1168_);
if (v___x_1170_ == 0)
{
lean_dec_ref(v___x_1162_);
v___y_1140_ = v_a_1134_;
v___y_1141_ = v_a_1135_;
v___y_1142_ = v_a_1136_;
v___y_1143_ = v_a_1137_;
goto v___jp_1139_;
}
else
{
lean_object* v_arg_1171_; lean_object* v___y_1172_; uint8_t v___y_1173_; 
lean_dec_ref(v_e_1132_);
v_arg_1171_ = lean_ctor_get(v___x_1162_, 1);
lean_inc_ref(v_arg_1171_);
lean_dec_ref(v___x_1162_);
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_arg_1171_, v_typeDeclName_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_);
v___y_1172_ = _res.v0;
v___y_1173_ = _res.v1;
}
if (v___y_1173_ == 0)
{
if (!lean_is_scalar(v___y_1172_))
{
lean_object* v_val_1176_; lean_object* v___x_1178_; uint8_t v_isShared_1179_; uint8_t v_isSharedCheck_1187_; 
v_val_1176_ = lean_ctor_get(v___y_1172_, 0);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___y_1172_);
if (v_isSharedCheck_1187_ == 0)
{
v___x_1178_ = v___y_1172_;
v_isShared_1179_ = v_isSharedCheck_1187_;
goto v_resetjp_1177_;
}
else
{
lean_inc(v_val_1176_);
lean_dec(v___y_1172_);
v___x_1178_ = lean_box(0);
v_isShared_1179_ = v_isSharedCheck_1187_;
goto v_resetjp_1177_;
}
v_resetjp_1177_:
{
lean_object* v_fst_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1184_; 
v_fst_1180_ = lean_ctor_get(v_val_1176_, 0);
lean_inc(v_fst_1180_);
lean_dec(v_val_1176_);
v___x_1181_ = lean_nat_to_int(v_fst_1180_);
v___x_1182_ = lean_int_neg(v___x_1181_);
lean_dec(v___x_1181_);
if (v_isShared_1179_ == 0)
{
lean_ctor_set(v___x_1178_, 0, v___x_1182_);
v___x_1184_ = v___x_1178_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v___x_1182_);
v___x_1184_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
uint8_t v_tag_1185_; 
v_tag_1185_ = 0;
struct lean_results_1 _res = {v___x_1184_, v_tag_1185_};
return _res;
}
}
}
else
{
lean_object* v___x_1174_; uint8_t v_tag_1175_; 
v___x_1174_ = lean_box(0);
v_tag_1175_ = 0;
struct lean_results_1 _res = {v___x_1174_, v_tag_1175_};
return _res;
}
}
else
{
uint8_t v_tag_1188_; 
v_tag_1188_ = 1;
struct lean_results_1 _res = {v___y_1172_, v_tag_1188_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1189_; 
lean_dec_ref(v_e_1132_);
v_tag_1189_ = 1;
struct lean_results_1 _res = {v___y_1160_, v_tag_1189_};
return _res;
}
v___jp_1139_:
{
lean_object* v___y_1144_; uint8_t v___y_1145_; 
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_1132_, v_typeDeclName_1133_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
v___y_1144_ = _res.v0;
v___y_1145_ = _res.v1;
}
if (v___y_1145_ == 0)
{
if (!lean_is_scalar(v___y_1144_))
{
lean_object* v_val_1148_; lean_object* v___x_1150_; uint8_t v_isShared_1151_; uint8_t v_isSharedCheck_1158_; 
v_val_1148_ = lean_ctor_get(v___y_1144_, 0);
v_isSharedCheck_1158_ = !lean_is_exclusive(v___y_1144_);
if (v_isSharedCheck_1158_ == 0)
{
v___x_1150_ = v___y_1144_;
v_isShared_1151_ = v_isSharedCheck_1158_;
goto v_resetjp_1149_;
}
else
{
lean_inc(v_val_1148_);
lean_dec(v___y_1144_);
v___x_1150_ = lean_box(0);
v_isShared_1151_ = v_isSharedCheck_1158_;
goto v_resetjp_1149_;
}
v_resetjp_1149_:
{
lean_object* v_fst_1152_; lean_object* v___x_1153_; lean_object* v___x_1155_; 
v_fst_1152_ = lean_ctor_get(v_val_1148_, 0);
lean_inc(v_fst_1152_);
lean_dec(v_val_1148_);
v___x_1153_ = lean_nat_to_int(v_fst_1152_);
if (v_isShared_1151_ == 0)
{
lean_ctor_set(v___x_1150_, 0, v___x_1153_);
v___x_1155_ = v___x_1150_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v___x_1153_);
v___x_1155_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
uint8_t v_tag_1156_; 
v_tag_1156_ = 0;
struct lean_results_1 _res = {v___x_1155_, v_tag_1156_};
return _res;
}
}
}
else
{
lean_object* v___x_1146_; uint8_t v_tag_1147_; 
v___x_1146_ = lean_box(0);
v_tag_1147_ = 0;
struct lean_results_1 _res = {v___x_1146_, v_tag_1147_};
return _res;
}
}
else
{
uint8_t v_tag_1159_; 
v_tag_1159_ = 1;
struct lean_results_1 _res = {v___y_1144_, v_tag_1159_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getSignedOfNatValue_x3f___boxed(lean_object* v_e_1190_, lean_object* v_typeDeclName_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_){
_start:
{
lean_object* v_res_1197_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getSignedOfNatValue_x3f(v_e_1190_, v_typeDeclName_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_);
v_res_1197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1197_, 0, _res.v0);
}
lean_dec(v_a_1195_);
lean_dec_ref(v_a_1194_);
lean_dec(v_a_1193_);
lean_dec_ref(v_a_1192_);
lean_dec(v_typeDeclName_1191_);
return v_res_1197_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getInt8Value_x3f(lean_object* v_e_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_){
_start:
{
lean_object* v___x_1204_; lean_object* v___y_1205_; uint8_t v___y_1206_; 
v___x_1204_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__12));
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getSignedOfNatValue_x3f(v_e_1198_, v___x_1204_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_);
v___y_1205_ = _res.v0;
v___y_1206_ = _res.v1;
}
if (v___y_1206_ == 0)
{
if (!lean_is_scalar(v___y_1205_))
{
lean_object* v_val_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1219_; 
v_val_1209_ = lean_ctor_get(v___y_1205_, 0);
v_isSharedCheck_1219_ = !lean_is_exclusive(v___y_1205_);
if (v_isSharedCheck_1219_ == 0)
{
v___x_1211_ = v___y_1205_;
v_isShared_1212_ = v_isSharedCheck_1219_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_val_1209_);
lean_dec(v___y_1205_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1219_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
uint8_t v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1216_; 
v___x_1213_ = lean_int8_of_int(v_val_1209_);
lean_dec(v_val_1209_);
v___x_1214_ = lean_box(v___x_1213_);
if (v_isShared_1212_ == 0)
{
lean_ctor_set(v___x_1211_, 0, v___x_1214_);
v___x_1216_ = v___x_1211_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v___x_1214_);
v___x_1216_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
uint8_t v_tag_1217_; 
v_tag_1217_ = 0;
struct lean_results_1 _res = {v___x_1216_, v_tag_1217_};
return _res;
}
}
}
else
{
lean_object* v___x_1207_; uint8_t v_tag_1208_; 
v___x_1207_ = lean_box(0);
v_tag_1208_ = 0;
struct lean_results_1 _res = {v___x_1207_, v_tag_1208_};
return _res;
}
}
else
{
uint8_t v_tag_1220_; 
v_tag_1220_ = 1;
struct lean_results_1 _res = {v___y_1205_, v_tag_1220_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getInt8Value_x3f___boxed(lean_object* v_e_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_){
_start:
{
lean_object* v_res_1227_; 
{
struct lean_results_1 _res = l_Lean_Meta_getInt8Value_x3f(v_e_1221_, v_a_1222_, v_a_1223_, v_a_1224_, v_a_1225_);
v_res_1227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1227_, 0, _res.v0);
}
lean_dec(v_a_1225_);
lean_dec_ref(v_a_1224_);
lean_dec(v_a_1223_);
lean_dec_ref(v_a_1222_);
return v_res_1227_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getInt16Value_x3f(lean_object* v_e_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_){
_start:
{
lean_object* v___x_1234_; lean_object* v___y_1235_; uint8_t v___y_1236_; 
v___x_1234_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__10));
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getSignedOfNatValue_x3f(v_e_1228_, v___x_1234_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_);
v___y_1235_ = _res.v0;
v___y_1236_ = _res.v1;
}
if (v___y_1236_ == 0)
{
if (!lean_is_scalar(v___y_1235_))
{
lean_object* v_val_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1249_; 
v_val_1239_ = lean_ctor_get(v___y_1235_, 0);
v_isSharedCheck_1249_ = !lean_is_exclusive(v___y_1235_);
if (v_isSharedCheck_1249_ == 0)
{
v___x_1241_ = v___y_1235_;
v_isShared_1242_ = v_isSharedCheck_1249_;
goto v_resetjp_1240_;
}
else
{
lean_inc(v_val_1239_);
lean_dec(v___y_1235_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1249_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
uint16_t v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1246_; 
v___x_1243_ = lean_int16_of_int(v_val_1239_);
lean_dec(v_val_1239_);
v___x_1244_ = lean_box(v___x_1243_);
if (v_isShared_1242_ == 0)
{
lean_ctor_set(v___x_1241_, 0, v___x_1244_);
v___x_1246_ = v___x_1241_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v___x_1244_);
v___x_1246_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
uint8_t v_tag_1247_; 
v_tag_1247_ = 0;
struct lean_results_1 _res = {v___x_1246_, v_tag_1247_};
return _res;
}
}
}
else
{
lean_object* v___x_1237_; uint8_t v_tag_1238_; 
v___x_1237_ = lean_box(0);
v_tag_1238_ = 0;
struct lean_results_1 _res = {v___x_1237_, v_tag_1238_};
return _res;
}
}
else
{
uint8_t v_tag_1250_; 
v_tag_1250_ = 1;
struct lean_results_1 _res = {v___y_1235_, v_tag_1250_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getInt16Value_x3f___boxed(lean_object* v_e_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_){
_start:
{
lean_object* v_res_1257_; 
{
struct lean_results_1 _res = l_Lean_Meta_getInt16Value_x3f(v_e_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_);
v_res_1257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1257_, 0, _res.v0);
}
lean_dec(v_a_1255_);
lean_dec_ref(v_a_1254_);
lean_dec(v_a_1253_);
lean_dec_ref(v_a_1252_);
return v_res_1257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getInt32Value_x3f(lean_object* v_e_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_){
_start:
{
lean_object* v___x_1264_; lean_object* v___y_1265_; uint8_t v___y_1266_; 
v___x_1264_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__8));
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getSignedOfNatValue_x3f(v_e_1258_, v___x_1264_, v_a_1259_, v_a_1260_, v_a_1261_, v_a_1262_);
v___y_1265_ = _res.v0;
v___y_1266_ = _res.v1;
}
if (v___y_1266_ == 0)
{
if (!lean_is_scalar(v___y_1265_))
{
lean_object* v_val_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1279_; 
v_val_1269_ = lean_ctor_get(v___y_1265_, 0);
v_isSharedCheck_1279_ = !lean_is_exclusive(v___y_1265_);
if (v_isSharedCheck_1279_ == 0)
{
v___x_1271_ = v___y_1265_;
v_isShared_1272_ = v_isSharedCheck_1279_;
goto v_resetjp_1270_;
}
else
{
lean_inc(v_val_1269_);
lean_dec(v___y_1265_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1279_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
uint32_t v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1276_; 
v___x_1273_ = lean_int32_of_int(v_val_1269_);
lean_dec(v_val_1269_);
v___x_1274_ = lean_box_uint32(v___x_1273_);
if (v_isShared_1272_ == 0)
{
lean_ctor_set(v___x_1271_, 0, v___x_1274_);
v___x_1276_ = v___x_1271_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v___x_1274_);
v___x_1276_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
uint8_t v_tag_1277_; 
v_tag_1277_ = 0;
struct lean_results_1 _res = {v___x_1276_, v_tag_1277_};
return _res;
}
}
}
else
{
lean_object* v___x_1267_; uint8_t v_tag_1268_; 
v___x_1267_ = lean_box(0);
v_tag_1268_ = 0;
struct lean_results_1 _res = {v___x_1267_, v_tag_1268_};
return _res;
}
}
else
{
uint8_t v_tag_1280_; 
v_tag_1280_ = 1;
struct lean_results_1 _res = {v___y_1265_, v_tag_1280_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getInt32Value_x3f___boxed(lean_object* v_e_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_){
_start:
{
lean_object* v_res_1287_; 
{
struct lean_results_1 _res = l_Lean_Meta_getInt32Value_x3f(v_e_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_);
v_res_1287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1287_, 0, _res.v0);
}
lean_dec(v_a_1285_);
lean_dec_ref(v_a_1284_);
lean_dec(v_a_1283_);
lean_dec_ref(v_a_1282_);
return v_res_1287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getInt64Value_x3f(lean_object* v_e_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_){
_start:
{
lean_object* v___x_1294_; lean_object* v___y_1295_; uint8_t v___y_1296_; 
v___x_1294_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__6));
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getSignedOfNatValue_x3f(v_e_1288_, v___x_1294_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_);
v___y_1295_ = _res.v0;
v___y_1296_ = _res.v1;
}
if (v___y_1296_ == 0)
{
if (!lean_is_scalar(v___y_1295_))
{
lean_object* v_val_1299_; lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1309_; 
v_val_1299_ = lean_ctor_get(v___y_1295_, 0);
v_isSharedCheck_1309_ = !lean_is_exclusive(v___y_1295_);
if (v_isSharedCheck_1309_ == 0)
{
v___x_1301_ = v___y_1295_;
v_isShared_1302_ = v_isSharedCheck_1309_;
goto v_resetjp_1300_;
}
else
{
lean_inc(v_val_1299_);
lean_dec(v___y_1295_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1309_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
uint64_t v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1303_ = lean_int64_of_int(v_val_1299_);
lean_dec(v_val_1299_);
v___x_1304_ = lean_box_uint64(v___x_1303_);
if (v_isShared_1302_ == 0)
{
lean_ctor_set(v___x_1301_, 0, v___x_1304_);
v___x_1306_ = v___x_1301_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v___x_1304_);
v___x_1306_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
uint8_t v_tag_1307_; 
v_tag_1307_ = 0;
struct lean_results_1 _res = {v___x_1306_, v_tag_1307_};
return _res;
}
}
}
else
{
lean_object* v___x_1297_; uint8_t v_tag_1298_; 
v___x_1297_ = lean_box(0);
v_tag_1298_ = 0;
struct lean_results_1 _res = {v___x_1297_, v_tag_1298_};
return _res;
}
}
else
{
uint8_t v_tag_1310_; 
v_tag_1310_ = 1;
struct lean_results_1 _res = {v___y_1295_, v_tag_1310_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getInt64Value_x3f___boxed(lean_object* v_e_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_){
_start:
{
lean_object* v_res_1317_; 
{
struct lean_results_1 _res = l_Lean_Meta_getInt64Value_x3f(v_e_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_);
v_res_1317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1317_, 0, _res.v0);
}
lean_dec(v_a_1315_);
lean_dec_ref(v_a_1314_);
lean_dec(v_a_1313_);
lean_dec_ref(v_a_1312_);
return v_res_1317_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f(lean_object* v_e_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_){
_start:
{
lean_object* v___y_1328_; lean_object* v___y_1329_; lean_object* v___y_1330_; lean_object* v___y_1331_; lean_object* v___y_1350_; uint8_t v___y_1351_; 
lean_inc_ref(v_e_1321_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1321_, v_a_1323_);
v___y_1350_ = _res.v0;
v___y_1351_ = _res.v1;
}
if (v___y_1351_ == 0)
{
lean_object* v___x_1352_; uint8_t v___x_1353_; 
v___x_1352_ = l_Lean_Expr_cleanupAnnotations(v___y_1350_);
lean_dec(v___y_1350_);
v___x_1353_ = l_Lean_Expr_isApp(v___x_1352_);
if (v___x_1353_ == 0)
{
lean_dec_ref(v___x_1352_);
v___y_1328_ = v_a_1322_;
v___y_1329_ = v_a_1323_;
v___y_1330_ = v_a_1324_;
v___y_1331_ = v_a_1325_;
goto v___jp_1327_;
}
else
{
lean_object* v___x_1354_; uint8_t v___x_1355_; 
v___x_1354_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1352_);
v___x_1355_ = l_Lean_Expr_isApp(v___x_1354_);
if (v___x_1355_ == 0)
{
lean_dec_ref(v___x_1354_);
lean_dec_ref(v___x_1352_);
v___y_1328_ = v_a_1322_;
v___y_1329_ = v_a_1323_;
v___y_1330_ = v_a_1324_;
v___y_1331_ = v_a_1325_;
goto v___jp_1327_;
}
else
{
lean_object* v___x_1356_; uint8_t v___x_1357_; 
v___x_1356_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1354_);
v___x_1357_ = l_Lean_Expr_isApp(v___x_1356_);
if (v___x_1357_ == 0)
{
lean_dec_ref(v___x_1356_);
lean_dec_ref(v___x_1354_);
lean_dec_ref(v___x_1352_);
v___y_1328_ = v_a_1322_;
v___y_1329_ = v_a_1323_;
v___y_1330_ = v_a_1324_;
v___y_1331_ = v_a_1325_;
goto v___jp_1327_;
}
else
{
lean_object* v___x_1358_; uint8_t v___x_1359_; 
v___x_1358_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1356_);
v___x_1359_ = l_Lean_Expr_isApp(v___x_1358_);
if (v___x_1359_ == 0)
{
lean_dec_ref(v___x_1358_);
lean_dec_ref(v___x_1356_);
lean_dec_ref(v___x_1354_);
lean_dec_ref(v___x_1352_);
v___y_1328_ = v_a_1322_;
v___y_1329_ = v_a_1323_;
v___y_1330_ = v_a_1324_;
v___y_1331_ = v_a_1325_;
goto v___jp_1327_;
}
else
{
lean_object* v___x_1360_; uint8_t v___x_1361_; 
v___x_1360_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1358_);
lean_dec_ref(v___x_1358_);
v___x_1361_ = l_Lean_Expr_isApp(v___x_1360_);
if (v___x_1361_ == 0)
{
lean_dec_ref(v___x_1360_);
lean_dec_ref(v___x_1356_);
lean_dec_ref(v___x_1354_);
lean_dec_ref(v___x_1352_);
v___y_1328_ = v_a_1322_;
v___y_1329_ = v_a_1323_;
v___y_1330_ = v_a_1324_;
v___y_1331_ = v_a_1325_;
goto v___jp_1327_;
}
else
{
lean_object* v___x_1362_; lean_object* v___x_1363_; uint8_t v___x_1364_; 
v___x_1362_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1360_);
v___x_1363_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__4));
v___x_1364_ = l_Lean_Expr_isConstOf(v___x_1362_, v___x_1363_);
lean_dec_ref(v___x_1362_);
if (v___x_1364_ == 0)
{
lean_dec_ref(v___x_1360_);
lean_dec_ref(v___x_1356_);
lean_dec_ref(v___x_1354_);
lean_dec_ref(v___x_1352_);
v___y_1328_ = v_a_1322_;
v___y_1329_ = v_a_1323_;
v___y_1330_ = v_a_1324_;
v___y_1331_ = v_a_1325_;
goto v___jp_1327_;
}
else
{
lean_object* v_arg_1365_; lean_object* v_arg_1366_; lean_object* v_arg_1367_; lean_object* v_arg_1368_; lean_object* v___y_1369_; uint8_t v___y_1370_; 
lean_dec_ref(v_e_1321_);
v_arg_1365_ = lean_ctor_get(v___x_1352_, 1);
lean_inc_ref(v_arg_1365_);
lean_dec_ref(v___x_1352_);
v_arg_1366_ = lean_ctor_get(v___x_1354_, 1);
lean_inc_ref(v_arg_1366_);
lean_dec_ref(v___x_1354_);
v_arg_1367_ = lean_ctor_get(v___x_1356_, 1);
lean_inc_ref(v_arg_1367_);
lean_dec_ref(v___x_1356_);
v_arg_1368_ = lean_ctor_get(v___x_1360_, 1);
lean_inc_ref(v_arg_1368_);
lean_dec_ref(v___x_1360_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_arg_1368_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_);
v___y_1369_ = _res.v0;
v___y_1370_ = _res.v1;
}
if (v___y_1370_ == 0)
{
lean_object* v___x_1371_; uint8_t v___x_1372_; 
v___x_1371_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__1));
v___x_1372_ = l_Lean_Expr_isConstOf(v___y_1369_, v___x_1371_);
lean_dec(v___y_1369_);
if (v___x_1372_ == 0)
{
lean_object* v___x_1373_; uint8_t v_tag_1374_; 
lean_dec_ref(v_arg_1367_);
lean_dec_ref(v_arg_1366_);
lean_dec_ref(v_arg_1365_);
v___x_1373_ = lean_box(0);
v_tag_1374_ = 0;
struct lean_results_1 _res = {v___x_1373_, v_tag_1374_};
return _res;
}
else
{
lean_object* v___x_1375_; 
v___x_1375_ = l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f(v_arg_1366_);
lean_dec_ref(v_arg_1366_);
if (lean_obj_tag(v___x_1375_) == 1)
{
lean_object* v_val_1376_; lean_object* v___y_1377_; uint8_t v___y_1378_; 
v_val_1376_ = lean_ctor_get(v___x_1375_, 0);
lean_inc(v_val_1376_);
lean_dec_ref_known(v___x_1375_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_1367_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_);
v___y_1377_ = _res.v0;
v___y_1378_ = _res.v1;
}
lean_dec_ref(v_arg_1367_);
if (v___y_1378_ == 0)
{
if (!lean_is_scalar(v___y_1377_))
{
lean_object* v_val_1381_; lean_object* v___y_1382_; uint8_t v___y_1383_; 
v_val_1381_ = lean_ctor_get(v___y_1377_, 0);
lean_inc(v_val_1381_);
lean_dec_ref_known(v___y_1377_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_1365_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_);
v___y_1382_ = _res.v0;
v___y_1383_ = _res.v1;
}
lean_dec_ref(v_arg_1365_);
if (v___y_1383_ == 0)
{
if (!lean_is_scalar(v___y_1382_))
{
lean_object* v_val_1386_; lean_object* v___x_1388_; uint8_t v_isShared_1389_; uint8_t v_isSharedCheck_1397_; 
v_val_1386_ = lean_ctor_get(v___y_1382_, 0);
v_isSharedCheck_1397_ = !lean_is_exclusive(v___y_1382_);
if (v_isSharedCheck_1397_ == 0)
{
v___x_1388_ = v___y_1382_;
v_isShared_1389_ = v_isSharedCheck_1397_;
goto v_resetjp_1387_;
}
else
{
lean_inc(v_val_1386_);
lean_dec(v___y_1382_);
v___x_1388_ = lean_box(0);
v_isShared_1389_ = v_isSharedCheck_1397_;
goto v_resetjp_1387_;
}
v_resetjp_1387_:
{
uint8_t v___x_1390_; double v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1394_; 
v___x_1390_ = lean_unbox(v_val_1376_);
lean_dec(v_val_1376_);
v___x_1391_ = l_Float_ofScientific(v_val_1381_, v___x_1390_, v_val_1386_);
v___x_1392_ = lean_box_float(v___x_1391_);
if (v_isShared_1389_ == 0)
{
lean_ctor_set(v___x_1388_, 0, v___x_1392_);
v___x_1394_ = v___x_1388_;
goto v_reusejp_1393_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v___x_1392_);
v___x_1394_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1393_;
}
v_reusejp_1393_:
{
uint8_t v_tag_1395_; 
v_tag_1395_ = 0;
struct lean_results_1 _res = {v___x_1394_, v_tag_1395_};
return _res;
}
}
}
else
{
lean_object* v___x_1384_; uint8_t v_tag_1385_; 
lean_dec(v_val_1381_);
lean_dec(v_val_1376_);
v___x_1384_ = lean_box(0);
v_tag_1385_ = 0;
struct lean_results_1 _res = {v___x_1384_, v_tag_1385_};
return _res;
}
}
else
{
uint8_t v_tag_1398_; 
lean_dec(v_val_1381_);
lean_dec(v_val_1376_);
v_tag_1398_ = 1;
struct lean_results_1 _res = {v___y_1382_, v_tag_1398_};
return _res;
}
}
else
{
lean_object* v___x_1379_; uint8_t v_tag_1380_; 
lean_dec(v_val_1376_);
lean_dec_ref(v_arg_1365_);
v___x_1379_ = lean_box(0);
v_tag_1380_ = 0;
struct lean_results_1 _res = {v___x_1379_, v_tag_1380_};
return _res;
}
}
else
{
uint8_t v_tag_1399_; 
lean_dec(v_val_1376_);
lean_dec_ref(v_arg_1365_);
v_tag_1399_ = 1;
struct lean_results_1 _res = {v___y_1377_, v_tag_1399_};
return _res;
}
}
else
{
lean_object* v___x_1400_; uint8_t v_tag_1401_; 
lean_dec(v___x_1375_);
lean_dec_ref(v_arg_1367_);
lean_dec_ref(v_arg_1365_);
v___x_1400_ = lean_box(0);
v_tag_1401_ = 0;
struct lean_results_1 _res = {v___x_1400_, v_tag_1401_};
return _res;
}
}
}
else
{
uint8_t v_tag_1402_; 
lean_dec_ref(v_arg_1367_);
lean_dec_ref(v_arg_1366_);
lean_dec_ref(v_arg_1365_);
v_tag_1402_ = 1;
struct lean_results_1 _res = {v___y_1369_, v_tag_1402_};
return _res;
}
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1403_; 
lean_dec_ref(v_e_1321_);
v_tag_1403_ = 1;
struct lean_results_1 _res = {v___y_1350_, v_tag_1403_};
return _res;
}
v___jp_1327_:
{
lean_object* v___x_1332_; lean_object* v___y_1333_; uint8_t v___y_1334_; 
v___x_1332_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_1321_, v___x_1332_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v___y_1333_ = _res.v0;
v___y_1334_ = _res.v1;
}
if (v___y_1334_ == 0)
{
if (!lean_is_scalar(v___y_1333_))
{
lean_object* v_val_1337_; lean_object* v___x_1339_; uint8_t v_isShared_1340_; uint8_t v_isSharedCheck_1348_; 
v_val_1337_ = lean_ctor_get(v___y_1333_, 0);
v_isSharedCheck_1348_ = !lean_is_exclusive(v___y_1333_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1339_ = v___y_1333_;
v_isShared_1340_ = v_isSharedCheck_1348_;
goto v_resetjp_1338_;
}
else
{
lean_inc(v_val_1337_);
lean_dec(v___y_1333_);
v___x_1339_ = lean_box(0);
v_isShared_1340_ = v_isSharedCheck_1348_;
goto v_resetjp_1338_;
}
v_resetjp_1338_:
{
lean_object* v_fst_1341_; double v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1345_; 
v_fst_1341_ = lean_ctor_get(v_val_1337_, 0);
lean_inc(v_fst_1341_);
lean_dec(v_val_1337_);
v___x_1342_ = lean_float_of_nat(v_fst_1341_);
lean_dec(v_fst_1341_);
v___x_1343_ = lean_box_float(v___x_1342_);
if (v_isShared_1340_ == 0)
{
lean_ctor_set(v___x_1339_, 0, v___x_1343_);
v___x_1345_ = v___x_1339_;
goto v_reusejp_1344_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v___x_1343_);
v___x_1345_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1344_;
}
v_reusejp_1344_:
{
uint8_t v_tag_1346_; 
v_tag_1346_ = 0;
struct lean_results_1 _res = {v___x_1345_, v_tag_1346_};
return _res;
}
}
}
else
{
lean_object* v___x_1335_; uint8_t v_tag_1336_; 
v___x_1335_ = lean_box(0);
v_tag_1336_ = 0;
struct lean_results_1 _res = {v___x_1335_, v_tag_1336_};
return _res;
}
}
else
{
uint8_t v_tag_1349_; 
v_tag_1349_ = 1;
struct lean_results_1 _res = {v___y_1333_, v_tag_1349_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___boxed(lean_object* v_e_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_){
_start:
{
lean_object* v_res_1410_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f(v_e_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_);
v_res_1410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1410_, 0, _res.v0);
}
lean_dec(v_a_1408_);
lean_dec_ref(v_a_1407_);
lean_dec(v_a_1406_);
lean_dec_ref(v_a_1405_);
return v_res_1410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFloatValue_x3f(lean_object* v_e_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_){
_start:
{
lean_object* v___y_1420_; uint8_t v___y_1421_; 
lean_inc_ref(v_e_1411_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f(v_e_1411_, v_a_1412_, v_a_1413_, v_a_1414_, v_a_1415_);
v___y_1420_ = _res.v0;
v___y_1421_ = _res.v1;
}
if (v___y_1421_ == 0)
{
if (lean_obj_tag(v___y_1420_) == 1)
{
lean_dec_ref(v_e_1411_);
struct lean_results_1 _res = {v___y_1420_, v___y_1421_};
return _res;
}
else
{
lean_object* v___y_1422_; uint8_t v___y_1423_; 
lean_dec(v___y_1420_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1411_, v_a_1413_);
v___y_1422_ = _res.v0;
v___y_1423_ = _res.v1;
}
if (v___y_1423_ == 0)
{
lean_object* v___x_1424_; uint8_t v___x_1425_; 
v___x_1424_ = l_Lean_Expr_cleanupAnnotations(v___y_1422_);
lean_dec(v___y_1422_);
v___x_1425_ = l_Lean_Expr_isApp(v___x_1424_);
if (v___x_1425_ == 0)
{
lean_dec_ref(v___x_1424_);
goto v___jp_1417_;
}
else
{
lean_object* v___x_1426_; uint8_t v___x_1427_; 
v___x_1426_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1424_);
v___x_1427_ = l_Lean_Expr_isApp(v___x_1426_);
if (v___x_1427_ == 0)
{
lean_dec_ref(v___x_1426_);
lean_dec_ref(v___x_1424_);
goto v___jp_1417_;
}
else
{
lean_object* v___x_1428_; uint8_t v___x_1429_; 
v___x_1428_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1426_);
lean_dec_ref(v___x_1426_);
v___x_1429_ = l_Lean_Expr_isApp(v___x_1428_);
if (v___x_1429_ == 0)
{
lean_dec_ref(v___x_1428_);
lean_dec_ref(v___x_1424_);
goto v___jp_1417_;
}
else
{
lean_object* v___x_1430_; lean_object* v___x_1431_; uint8_t v___x_1432_; 
v___x_1430_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1428_);
lean_dec_ref(v___x_1428_);
v___x_1431_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__4));
v___x_1432_ = l_Lean_Expr_isConstOf(v___x_1430_, v___x_1431_);
lean_dec_ref(v___x_1430_);
if (v___x_1432_ == 0)
{
lean_dec_ref(v___x_1424_);
goto v___jp_1417_;
}
else
{
lean_object* v_arg_1433_; lean_object* v___y_1434_; uint8_t v___y_1435_; 
v_arg_1433_ = lean_ctor_get(v___x_1424_, 1);
lean_inc_ref(v_arg_1433_);
lean_dec_ref(v___x_1424_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f(v_arg_1433_, v_a_1412_, v_a_1413_, v_a_1414_, v_a_1415_);
v___y_1434_ = _res.v0;
v___y_1435_ = _res.v1;
}
if (v___y_1435_ == 0)
{
if (lean_obj_tag(v___y_1434_) == 1)
{
lean_object* v_val_1436_; lean_object* v___x_1438_; uint8_t v_isShared_1439_; uint8_t v_isSharedCheck_1447_; 
v_val_1436_ = lean_ctor_get(v___y_1434_, 0);
v_isSharedCheck_1447_ = !lean_is_exclusive(v___y_1434_);
if (v_isSharedCheck_1447_ == 0)
{
v___x_1438_ = v___y_1434_;
v_isShared_1439_ = v_isSharedCheck_1447_;
goto v_resetjp_1437_;
}
else
{
lean_inc(v_val_1436_);
lean_dec(v___y_1434_);
v___x_1438_ = lean_box(0);
v_isShared_1439_ = v_isSharedCheck_1447_;
goto v_resetjp_1437_;
}
v_resetjp_1437_:
{
double v___x_1440_; double v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1444_; 
v___x_1440_ = lean_unbox_float(v_val_1436_);
lean_dec(v_val_1436_);
v___x_1441_ = lean_float_negate(v___x_1440_);
v___x_1442_ = lean_box_float(v___x_1441_);
if (v_isShared_1439_ == 0)
{
lean_ctor_set(v___x_1438_, 0, v___x_1442_);
v___x_1444_ = v___x_1438_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1446_; 
v_reuseFailAlloc_1446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1446_, 0, v___x_1442_);
v___x_1444_ = v_reuseFailAlloc_1446_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
uint8_t v_tag_1445_; 
v_tag_1445_ = 0;
struct lean_results_1 _res = {v___x_1444_, v_tag_1445_};
return _res;
}
}
}
else
{
lean_object* v___x_1448_; uint8_t v_tag_1449_; 
lean_dec(v___y_1434_);
v___x_1448_ = lean_box(0);
v_tag_1449_ = 0;
struct lean_results_1 _res = {v___x_1448_, v_tag_1449_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1434_, v___y_1435_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1450_; 
v_tag_1450_ = 1;
struct lean_results_1 _res = {v___y_1422_, v_tag_1450_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_1411_);
struct lean_results_1 _res = {v___y_1420_, v___y_1421_};
return _res;
}
v___jp_1417_:
{
lean_object* v___x_1418_; uint8_t v_tag_1419_; 
v___x_1418_ = lean_box(0);
v_tag_1419_ = 0;
struct lean_results_1 _res = {v___x_1418_, v_tag_1419_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFloatValue_x3f___boxed(lean_object* v_e_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_){
_start:
{
lean_object* v_res_1457_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFloatValue_x3f(v_e_1451_, v_a_1452_, v_a_1453_, v_a_1454_, v_a_1455_);
v_res_1457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1457_, 0, _res.v0);
}
lean_dec(v_a_1455_);
lean_dec_ref(v_a_1454_);
lean_dec(v_a_1453_);
lean_dec_ref(v_a_1452_);
return v_res_1457_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f(lean_object* v_e_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_){
_start:
{
lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; lean_object* v___y_1490_; uint8_t v___y_1491_; 
lean_inc_ref(v_e_1461_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1461_, v_a_1463_);
v___y_1490_ = _res.v0;
v___y_1491_ = _res.v1;
}
if (v___y_1491_ == 0)
{
lean_object* v___x_1492_; uint8_t v___x_1493_; 
v___x_1492_ = l_Lean_Expr_cleanupAnnotations(v___y_1490_);
lean_dec(v___y_1490_);
v___x_1493_ = l_Lean_Expr_isApp(v___x_1492_);
if (v___x_1493_ == 0)
{
lean_dec_ref(v___x_1492_);
v___y_1468_ = v_a_1462_;
v___y_1469_ = v_a_1463_;
v___y_1470_ = v_a_1464_;
v___y_1471_ = v_a_1465_;
goto v___jp_1467_;
}
else
{
lean_object* v___x_1494_; uint8_t v___x_1495_; 
v___x_1494_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1492_);
v___x_1495_ = l_Lean_Expr_isApp(v___x_1494_);
if (v___x_1495_ == 0)
{
lean_dec_ref(v___x_1494_);
lean_dec_ref(v___x_1492_);
v___y_1468_ = v_a_1462_;
v___y_1469_ = v_a_1463_;
v___y_1470_ = v_a_1464_;
v___y_1471_ = v_a_1465_;
goto v___jp_1467_;
}
else
{
lean_object* v___x_1496_; uint8_t v___x_1497_; 
v___x_1496_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1494_);
v___x_1497_ = l_Lean_Expr_isApp(v___x_1496_);
if (v___x_1497_ == 0)
{
lean_dec_ref(v___x_1496_);
lean_dec_ref(v___x_1494_);
lean_dec_ref(v___x_1492_);
v___y_1468_ = v_a_1462_;
v___y_1469_ = v_a_1463_;
v___y_1470_ = v_a_1464_;
v___y_1471_ = v_a_1465_;
goto v___jp_1467_;
}
else
{
lean_object* v___x_1498_; uint8_t v___x_1499_; 
v___x_1498_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1496_);
v___x_1499_ = l_Lean_Expr_isApp(v___x_1498_);
if (v___x_1499_ == 0)
{
lean_dec_ref(v___x_1498_);
lean_dec_ref(v___x_1496_);
lean_dec_ref(v___x_1494_);
lean_dec_ref(v___x_1492_);
v___y_1468_ = v_a_1462_;
v___y_1469_ = v_a_1463_;
v___y_1470_ = v_a_1464_;
v___y_1471_ = v_a_1465_;
goto v___jp_1467_;
}
else
{
lean_object* v___x_1500_; uint8_t v___x_1501_; 
v___x_1500_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1498_);
lean_dec_ref(v___x_1498_);
v___x_1501_ = l_Lean_Expr_isApp(v___x_1500_);
if (v___x_1501_ == 0)
{
lean_dec_ref(v___x_1500_);
lean_dec_ref(v___x_1496_);
lean_dec_ref(v___x_1494_);
lean_dec_ref(v___x_1492_);
v___y_1468_ = v_a_1462_;
v___y_1469_ = v_a_1463_;
v___y_1470_ = v_a_1464_;
v___y_1471_ = v_a_1465_;
goto v___jp_1467_;
}
else
{
lean_object* v___x_1502_; lean_object* v___x_1503_; uint8_t v___x_1504_; 
v___x_1502_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1500_);
v___x_1503_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__4));
v___x_1504_ = l_Lean_Expr_isConstOf(v___x_1502_, v___x_1503_);
lean_dec_ref(v___x_1502_);
if (v___x_1504_ == 0)
{
lean_dec_ref(v___x_1500_);
lean_dec_ref(v___x_1496_);
lean_dec_ref(v___x_1494_);
lean_dec_ref(v___x_1492_);
v___y_1468_ = v_a_1462_;
v___y_1469_ = v_a_1463_;
v___y_1470_ = v_a_1464_;
v___y_1471_ = v_a_1465_;
goto v___jp_1467_;
}
else
{
lean_object* v_arg_1505_; lean_object* v_arg_1506_; lean_object* v_arg_1507_; lean_object* v_arg_1508_; lean_object* v___y_1509_; uint8_t v___y_1510_; 
lean_dec_ref(v_e_1461_);
v_arg_1505_ = lean_ctor_get(v___x_1492_, 1);
lean_inc_ref(v_arg_1505_);
lean_dec_ref(v___x_1492_);
v_arg_1506_ = lean_ctor_get(v___x_1494_, 1);
lean_inc_ref(v_arg_1506_);
lean_dec_ref(v___x_1494_);
v_arg_1507_ = lean_ctor_get(v___x_1496_, 1);
lean_inc_ref(v_arg_1507_);
lean_dec_ref(v___x_1496_);
v_arg_1508_ = lean_ctor_get(v___x_1500_, 1);
lean_inc_ref(v_arg_1508_);
lean_dec_ref(v___x_1500_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_arg_1508_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_);
v___y_1509_ = _res.v0;
v___y_1510_ = _res.v1;
}
if (v___y_1510_ == 0)
{
lean_object* v___x_1511_; uint8_t v___x_1512_; 
v___x_1511_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__1));
v___x_1512_ = l_Lean_Expr_isConstOf(v___y_1509_, v___x_1511_);
lean_dec(v___y_1509_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; uint8_t v_tag_1514_; 
lean_dec_ref(v_arg_1507_);
lean_dec_ref(v_arg_1506_);
lean_dec_ref(v_arg_1505_);
v___x_1513_ = lean_box(0);
v_tag_1514_ = 0;
struct lean_results_1 _res = {v___x_1513_, v_tag_1514_};
return _res;
}
else
{
lean_object* v___x_1515_; 
v___x_1515_ = l___private_Lean_Meta_LitValues_0__Lean_Meta_getBoolLit_x3f(v_arg_1506_);
lean_dec_ref(v_arg_1506_);
if (lean_obj_tag(v___x_1515_) == 1)
{
lean_object* v_val_1516_; lean_object* v___y_1517_; uint8_t v___y_1518_; 
v_val_1516_ = lean_ctor_get(v___x_1515_, 0);
lean_inc(v_val_1516_);
lean_dec_ref_known(v___x_1515_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_1507_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
lean_dec_ref(v_arg_1507_);
if (v___y_1518_ == 0)
{
if (!lean_is_scalar(v___y_1517_))
{
lean_object* v_val_1521_; lean_object* v___y_1522_; uint8_t v___y_1523_; 
v_val_1521_ = lean_ctor_get(v___y_1517_, 0);
lean_inc(v_val_1521_);
lean_dec_ref_known(v___y_1517_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_1505_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_);
v___y_1522_ = _res.v0;
v___y_1523_ = _res.v1;
}
lean_dec_ref(v_arg_1505_);
if (v___y_1523_ == 0)
{
if (!lean_is_scalar(v___y_1522_))
{
lean_object* v_val_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1537_; 
v_val_1526_ = lean_ctor_get(v___y_1522_, 0);
v_isSharedCheck_1537_ = !lean_is_exclusive(v___y_1522_);
if (v_isSharedCheck_1537_ == 0)
{
v___x_1528_ = v___y_1522_;
v_isShared_1529_ = v_isSharedCheck_1537_;
goto v_resetjp_1527_;
}
else
{
lean_inc(v_val_1526_);
lean_dec(v___y_1522_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1537_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
uint8_t v___x_1530_; float v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1534_; 
v___x_1530_ = lean_unbox(v_val_1516_);
lean_dec(v_val_1516_);
v___x_1531_ = l_Float32_ofScientific(v_val_1521_, v___x_1530_, v_val_1526_);
v___x_1532_ = lean_box_float32(v___x_1531_);
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 0, v___x_1532_);
v___x_1534_ = v___x_1528_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1536_; 
v_reuseFailAlloc_1536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1536_, 0, v___x_1532_);
v___x_1534_ = v_reuseFailAlloc_1536_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
uint8_t v_tag_1535_; 
v_tag_1535_ = 0;
struct lean_results_1 _res = {v___x_1534_, v_tag_1535_};
return _res;
}
}
}
else
{
lean_object* v___x_1524_; uint8_t v_tag_1525_; 
lean_dec(v_val_1521_);
lean_dec(v_val_1516_);
v___x_1524_ = lean_box(0);
v_tag_1525_ = 0;
struct lean_results_1 _res = {v___x_1524_, v_tag_1525_};
return _res;
}
}
else
{
uint8_t v_tag_1538_; 
lean_dec(v_val_1521_);
lean_dec(v_val_1516_);
v_tag_1538_ = 1;
struct lean_results_1 _res = {v___y_1522_, v_tag_1538_};
return _res;
}
}
else
{
lean_object* v___x_1519_; uint8_t v_tag_1520_; 
lean_dec(v_val_1516_);
lean_dec_ref(v_arg_1505_);
v___x_1519_ = lean_box(0);
v_tag_1520_ = 0;
struct lean_results_1 _res = {v___x_1519_, v_tag_1520_};
return _res;
}
}
else
{
uint8_t v_tag_1539_; 
lean_dec(v_val_1516_);
lean_dec_ref(v_arg_1505_);
v_tag_1539_ = 1;
struct lean_results_1 _res = {v___y_1517_, v_tag_1539_};
return _res;
}
}
else
{
lean_object* v___x_1540_; uint8_t v_tag_1541_; 
lean_dec(v___x_1515_);
lean_dec_ref(v_arg_1507_);
lean_dec_ref(v_arg_1505_);
v___x_1540_ = lean_box(0);
v_tag_1541_ = 0;
struct lean_results_1 _res = {v___x_1540_, v_tag_1541_};
return _res;
}
}
}
else
{
uint8_t v_tag_1542_; 
lean_dec_ref(v_arg_1507_);
lean_dec_ref(v_arg_1506_);
lean_dec_ref(v_arg_1505_);
v_tag_1542_ = 1;
struct lean_results_1 _res = {v___y_1509_, v_tag_1542_};
return _res;
}
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1543_; 
lean_dec_ref(v_e_1461_);
v_tag_1543_ = 1;
struct lean_results_1 _res = {v___y_1490_, v_tag_1543_};
return _res;
}
v___jp_1467_:
{
lean_object* v___x_1472_; lean_object* v___y_1473_; uint8_t v___y_1474_; 
v___x_1472_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_getOfNatValue_x3f(v_e_1461_, v___x_1472_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
v___y_1473_ = _res.v0;
v___y_1474_ = _res.v1;
}
if (v___y_1474_ == 0)
{
if (!lean_is_scalar(v___y_1473_))
{
lean_object* v_val_1477_; lean_object* v___x_1479_; uint8_t v_isShared_1480_; uint8_t v_isSharedCheck_1488_; 
v_val_1477_ = lean_ctor_get(v___y_1473_, 0);
v_isSharedCheck_1488_ = !lean_is_exclusive(v___y_1473_);
if (v_isSharedCheck_1488_ == 0)
{
v___x_1479_ = v___y_1473_;
v_isShared_1480_ = v_isSharedCheck_1488_;
goto v_resetjp_1478_;
}
else
{
lean_inc(v_val_1477_);
lean_dec(v___y_1473_);
v___x_1479_ = lean_box(0);
v_isShared_1480_ = v_isSharedCheck_1488_;
goto v_resetjp_1478_;
}
v_resetjp_1478_:
{
lean_object* v_fst_1481_; float v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1485_; 
v_fst_1481_ = lean_ctor_get(v_val_1477_, 0);
lean_inc(v_fst_1481_);
lean_dec(v_val_1477_);
v___x_1482_ = lean_float32_of_nat(v_fst_1481_);
lean_dec(v_fst_1481_);
v___x_1483_ = lean_box_float32(v___x_1482_);
if (v_isShared_1480_ == 0)
{
lean_ctor_set(v___x_1479_, 0, v___x_1483_);
v___x_1485_ = v___x_1479_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v___x_1483_);
v___x_1485_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
uint8_t v_tag_1486_; 
v_tag_1486_ = 0;
struct lean_results_1 _res = {v___x_1485_, v_tag_1486_};
return _res;
}
}
}
else
{
lean_object* v___x_1475_; uint8_t v_tag_1476_; 
v___x_1475_ = lean_box(0);
v_tag_1476_ = 0;
struct lean_results_1 _res = {v___x_1475_, v_tag_1476_};
return _res;
}
}
else
{
uint8_t v_tag_1489_; 
v_tag_1489_ = 1;
struct lean_results_1 _res = {v___y_1473_, v_tag_1489_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___boxed(lean_object* v_e_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_){
_start:
{
lean_object* v_res_1550_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f(v_e_1544_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_);
v_res_1550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1550_, 0, _res.v0);
}
lean_dec(v_a_1548_);
lean_dec_ref(v_a_1547_);
lean_dec(v_a_1546_);
lean_dec_ref(v_a_1545_);
return v_res_1550_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getFloat32Value_x3f(lean_object* v_e_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_){
_start:
{
lean_object* v___y_1560_; uint8_t v___y_1561_; 
lean_inc_ref(v_e_1551_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f(v_e_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_);
v___y_1560_ = _res.v0;
v___y_1561_ = _res.v1;
}
if (v___y_1561_ == 0)
{
if (lean_obj_tag(v___y_1560_) == 1)
{
lean_dec_ref(v_e_1551_);
struct lean_results_1 _res = {v___y_1560_, v___y_1561_};
return _res;
}
else
{
lean_object* v___y_1562_; uint8_t v___y_1563_; 
lean_dec(v___y_1560_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1551_, v_a_1553_);
v___y_1562_ = _res.v0;
v___y_1563_ = _res.v1;
}
if (v___y_1563_ == 0)
{
lean_object* v___x_1564_; uint8_t v___x_1565_; 
v___x_1564_ = l_Lean_Expr_cleanupAnnotations(v___y_1562_);
lean_dec(v___y_1562_);
v___x_1565_ = l_Lean_Expr_isApp(v___x_1564_);
if (v___x_1565_ == 0)
{
lean_dec_ref(v___x_1564_);
goto v___jp_1557_;
}
else
{
lean_object* v___x_1566_; uint8_t v___x_1567_; 
v___x_1566_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1564_);
v___x_1567_ = l_Lean_Expr_isApp(v___x_1566_);
if (v___x_1567_ == 0)
{
lean_dec_ref(v___x_1566_);
lean_dec_ref(v___x_1564_);
goto v___jp_1557_;
}
else
{
lean_object* v___x_1568_; uint8_t v___x_1569_; 
v___x_1568_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1566_);
lean_dec_ref(v___x_1566_);
v___x_1569_ = l_Lean_Expr_isApp(v___x_1568_);
if (v___x_1569_ == 0)
{
lean_dec_ref(v___x_1568_);
lean_dec_ref(v___x_1564_);
goto v___jp_1557_;
}
else
{
lean_object* v___x_1570_; lean_object* v___x_1571_; uint8_t v___x_1572_; 
v___x_1570_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1568_);
lean_dec_ref(v___x_1568_);
v___x_1571_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__4));
v___x_1572_ = l_Lean_Expr_isConstOf(v___x_1570_, v___x_1571_);
lean_dec_ref(v___x_1570_);
if (v___x_1572_ == 0)
{
lean_dec_ref(v___x_1564_);
goto v___jp_1557_;
}
else
{
lean_object* v_arg_1573_; lean_object* v___y_1574_; uint8_t v___y_1575_; 
v_arg_1573_ = lean_ctor_get(v___x_1564_, 1);
lean_inc_ref(v_arg_1573_);
lean_dec_ref(v___x_1564_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f(v_arg_1573_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_);
v___y_1574_ = _res.v0;
v___y_1575_ = _res.v1;
}
if (v___y_1575_ == 0)
{
if (lean_obj_tag(v___y_1574_) == 1)
{
lean_object* v_val_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1587_; 
v_val_1576_ = lean_ctor_get(v___y_1574_, 0);
v_isSharedCheck_1587_ = !lean_is_exclusive(v___y_1574_);
if (v_isSharedCheck_1587_ == 0)
{
v___x_1578_ = v___y_1574_;
v_isShared_1579_ = v_isSharedCheck_1587_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_val_1576_);
lean_dec(v___y_1574_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1587_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
float v___x_1580_; float v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1584_; 
v___x_1580_ = lean_unbox_float32(v_val_1576_);
lean_dec(v_val_1576_);
v___x_1581_ = lean_float32_negate(v___x_1580_);
v___x_1582_ = lean_box_float32(v___x_1581_);
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 0, v___x_1582_);
v___x_1584_ = v___x_1578_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v___x_1582_);
v___x_1584_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
uint8_t v_tag_1585_; 
v_tag_1585_ = 0;
struct lean_results_1 _res = {v___x_1584_, v_tag_1585_};
return _res;
}
}
}
else
{
lean_object* v___x_1588_; uint8_t v_tag_1589_; 
lean_dec(v___y_1574_);
v___x_1588_ = lean_box(0);
v_tag_1589_ = 0;
struct lean_results_1 _res = {v___x_1588_, v_tag_1589_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1574_, v___y_1575_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1590_; 
v_tag_1590_ = 1;
struct lean_results_1 _res = {v___y_1562_, v_tag_1590_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_1551_);
struct lean_results_1 _res = {v___y_1560_, v___y_1561_};
return _res;
}
v___jp_1557_:
{
lean_object* v___x_1558_; uint8_t v_tag_1559_; 
v___x_1558_ = lean_box(0);
v_tag_1559_ = 0;
struct lean_results_1 _res = {v___x_1558_, v_tag_1559_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getFloat32Value_x3f___boxed(lean_object* v_e_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_){
_start:
{
lean_object* v_res_1597_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFloat32Value_x3f(v_e_1591_, v_a_1592_, v_a_1593_, v_a_1594_, v_a_1595_);
v_res_1597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1597_, 0, _res.v0);
}
lean_dec(v_a_1595_);
lean_dec_ref(v_a_1594_);
lean_dec(v_a_1593_);
lean_dec_ref(v_a_1592_);
return v_res_1597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_floatLitValuesEq_x3f(lean_object* v_a_1598_, lean_object* v_b_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_){
_start:
{
lean_object* v___y_1609_; lean_object* v___y_1610_; lean_object* v___y_1611_; lean_object* v___y_1612_; lean_object* v___y_1635_; uint8_t v___y_1636_; 
lean_inc_ref(v_a_1598_);
{
struct lean_results_1 _res = l_Lean_Meta_getFloatValue_x3f(v_a_1598_, v_a_1600_, v_a_1601_, v_a_1602_, v_a_1603_);
v___y_1635_ = _res.v0;
v___y_1636_ = _res.v1;
}
if (v___y_1636_ == 0)
{
if (lean_obj_tag(v___y_1635_) == 1)
{
lean_object* v_val_1637_; lean_object* v___y_1638_; uint8_t v___y_1639_; 
v_val_1637_ = lean_ctor_get(v___y_1635_, 0);
lean_inc(v_val_1637_);
lean_dec_ref_known(v___y_1635_, 1);
lean_inc_ref(v_b_1599_);
{
struct lean_results_1 _res = l_Lean_Meta_getFloatValue_x3f(v_b_1599_, v_a_1600_, v_a_1601_, v_a_1602_, v_a_1603_);
v___y_1638_ = _res.v0;
v___y_1639_ = _res.v1;
}
if (v___y_1639_ == 0)
{
if (lean_obj_tag(v___y_1638_) == 1)
{
lean_object* v_val_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1654_; 
lean_dec_ref(v_b_1599_);
lean_dec_ref(v_a_1598_);
v_val_1640_ = lean_ctor_get(v___y_1638_, 0);
v_isSharedCheck_1654_ = !lean_is_exclusive(v___y_1638_);
if (v_isSharedCheck_1654_ == 0)
{
v___x_1642_ = v___y_1638_;
v_isShared_1643_ = v_isSharedCheck_1654_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_val_1640_);
lean_dec(v___y_1638_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1654_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
double v___x_1644_; uint64_t v___x_1645_; double v___x_1646_; uint64_t v___x_1647_; uint8_t v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1651_; 
v___x_1644_ = lean_unbox_float(v_val_1637_);
lean_dec(v_val_1637_);
v___x_1645_ = lean_float_to_bits(v___x_1644_);
v___x_1646_ = lean_unbox_float(v_val_1640_);
lean_dec(v_val_1640_);
v___x_1647_ = lean_float_to_bits(v___x_1646_);
v___x_1648_ = lean_uint64_dec_eq(v___x_1645_, v___x_1647_);
v___x_1649_ = lean_box(v___x_1648_);
if (v_isShared_1643_ == 0)
{
lean_ctor_set(v___x_1642_, 0, v___x_1649_);
v___x_1651_ = v___x_1642_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v___x_1649_);
v___x_1651_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
uint8_t v_tag_1652_; 
v_tag_1652_ = 0;
struct lean_results_1 _res = {v___x_1651_, v_tag_1652_};
return _res;
}
}
}
else
{
lean_dec(v___y_1638_);
lean_dec(v_val_1637_);
v___y_1609_ = v_a_1600_;
v___y_1610_ = v_a_1601_;
v___y_1611_ = v_a_1602_;
v___y_1612_ = v_a_1603_;
goto v___jp_1608_;
}
}
else
{
uint8_t v_tag_1655_; 
lean_dec(v_val_1637_);
lean_dec_ref(v_b_1599_);
lean_dec_ref(v_a_1598_);
v_tag_1655_ = 1;
struct lean_results_1 _res = {v___y_1638_, v_tag_1655_};
return _res;
}
}
else
{
lean_dec(v___y_1635_);
v___y_1609_ = v_a_1600_;
v___y_1610_ = v_a_1601_;
v___y_1611_ = v_a_1602_;
v___y_1612_ = v_a_1603_;
goto v___jp_1608_;
}
}
else
{
uint8_t v_tag_1656_; 
lean_dec_ref(v_b_1599_);
lean_dec_ref(v_a_1598_);
v_tag_1656_ = 1;
struct lean_results_1 _res = {v___y_1635_, v_tag_1656_};
return _res;
}
v___jp_1605_:
{
lean_object* v___x_1606_; uint8_t v_tag_1607_; 
v___x_1606_ = lean_box(0);
v_tag_1607_ = 0;
struct lean_results_1 _res = {v___x_1606_, v_tag_1607_};
return _res;
}
v___jp_1608_:
{
lean_object* v___y_1613_; uint8_t v___y_1614_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFloat32Value_x3f(v_a_1598_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_);
v___y_1613_ = _res.v0;
v___y_1614_ = _res.v1;
}
if (v___y_1614_ == 0)
{
if (lean_obj_tag(v___y_1613_) == 1)
{
lean_object* v_val_1615_; lean_object* v___y_1616_; uint8_t v___y_1617_; 
v_val_1615_ = lean_ctor_get(v___y_1613_, 0);
lean_inc(v_val_1615_);
lean_dec_ref_known(v___y_1613_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getFloat32Value_x3f(v_b_1599_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_);
v___y_1616_ = _res.v0;
v___y_1617_ = _res.v1;
}
if (v___y_1617_ == 0)
{
if (lean_obj_tag(v___y_1616_) == 1)
{
lean_object* v_val_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1632_; 
v_val_1618_ = lean_ctor_get(v___y_1616_, 0);
v_isSharedCheck_1632_ = !lean_is_exclusive(v___y_1616_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1620_ = v___y_1616_;
v_isShared_1621_ = v_isSharedCheck_1632_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_val_1618_);
lean_dec(v___y_1616_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1632_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
float v___x_1622_; uint32_t v___x_1623_; float v___x_1624_; uint32_t v___x_1625_; uint8_t v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1629_; 
v___x_1622_ = lean_unbox_float32(v_val_1615_);
lean_dec(v_val_1615_);
v___x_1623_ = lean_float32_to_bits(v___x_1622_);
v___x_1624_ = lean_unbox_float32(v_val_1618_);
lean_dec(v_val_1618_);
v___x_1625_ = lean_float32_to_bits(v___x_1624_);
v___x_1626_ = lean_uint32_dec_eq(v___x_1623_, v___x_1625_);
v___x_1627_ = lean_box(v___x_1626_);
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 0, v___x_1627_);
v___x_1629_ = v___x_1620_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v___x_1627_);
v___x_1629_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
uint8_t v_tag_1630_; 
v_tag_1630_ = 0;
struct lean_results_1 _res = {v___x_1629_, v_tag_1630_};
return _res;
}
}
}
else
{
lean_dec(v___y_1616_);
lean_dec(v_val_1615_);
goto v___jp_1605_;
}
}
else
{
uint8_t v_tag_1633_; 
lean_dec(v_val_1615_);
v_tag_1633_ = 1;
struct lean_results_1 _res = {v___y_1616_, v_tag_1633_};
return _res;
}
}
else
{
lean_dec(v___y_1613_);
lean_dec_ref(v_b_1599_);
goto v___jp_1605_;
}
}
else
{
uint8_t v_tag_1634_; 
lean_dec_ref(v_b_1599_);
v_tag_1634_ = 1;
struct lean_results_1 _res = {v___y_1613_, v_tag_1634_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_floatLitValuesEq_x3f___boxed(lean_object* v_a_1657_, lean_object* v_b_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_){
_start:
{
lean_object* v_res_1664_; 
{
struct lean_results_1 _res = l_Lean_Meta_floatLitValuesEq_x3f(v_a_1657_, v_b_1658_, v_a_1659_, v_a_1660_, v_a_1661_, v_a_1662_);
v_res_1664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1664_, 0, _res.v0);
}
lean_dec(v_a_1662_);
lean_dec_ref(v_a_1661_);
lean_dec(v_a_1660_);
lean_dec_ref(v_a_1659_);
return v_res_1664_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___redArg(lean_object* v_e_1665_, lean_object* v___y_1666_){
_start:
{
uint8_t v___x_1668_; 
v___x_1668_ = l_Lean_Expr_hasMVar(v_e_1665_);
if (v___x_1668_ == 0)
{
uint8_t v_tag_1669_; 
v_tag_1669_ = 0;
struct lean_results_1 _res = {v_e_1665_, v_tag_1669_};
return _res;
}
else
{
lean_object* v___x_1670_; lean_object* v_mctx_1671_; lean_object* v___x_1672_; lean_object* v_fst_1673_; lean_object* v_snd_1674_; lean_object* v___x_1675_; lean_object* v_cache_1676_; lean_object* v_zetaDeltaFVarIds_1677_; lean_object* v_postponed_1678_; lean_object* v_diag_1679_; lean_object* v___x_1681_; uint8_t v_isShared_1682_; uint8_t v_isSharedCheck_1688_; 
v___x_1670_ = lean_st_ref_get(v___y_1666_);
v_mctx_1671_ = lean_ctor_get(v___x_1670_, 0);
lean_inc_ref(v_mctx_1671_);
lean_dec(v___x_1670_);
v___x_1672_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1665_, v_mctx_1671_);
v_fst_1673_ = lean_ctor_get(v___x_1672_, 0);
lean_inc(v_fst_1673_);
v_snd_1674_ = lean_ctor_get(v___x_1672_, 1);
lean_inc(v_snd_1674_);
lean_dec_ref(v___x_1672_);
v___x_1675_ = lean_st_ref_take(v___y_1666_);
v_cache_1676_ = lean_ctor_get(v___x_1675_, 1);
v_zetaDeltaFVarIds_1677_ = lean_ctor_get(v___x_1675_, 2);
v_postponed_1678_ = lean_ctor_get(v___x_1675_, 3);
v_diag_1679_ = lean_ctor_get(v___x_1675_, 4);
v_isSharedCheck_1688_ = !lean_is_exclusive(v___x_1675_);
if (v_isSharedCheck_1688_ == 0)
{
lean_object* v_unused_1689_; 
v_unused_1689_ = lean_ctor_get(v___x_1675_, 0);
lean_dec(v_unused_1689_);
v___x_1681_ = v___x_1675_;
v_isShared_1682_ = v_isSharedCheck_1688_;
goto v_resetjp_1680_;
}
else
{
lean_inc(v_diag_1679_);
lean_inc(v_postponed_1678_);
lean_inc(v_zetaDeltaFVarIds_1677_);
lean_inc(v_cache_1676_);
lean_dec(v___x_1675_);
v___x_1681_ = lean_box(0);
v_isShared_1682_ = v_isSharedCheck_1688_;
goto v_resetjp_1680_;
}
v_resetjp_1680_:
{
lean_object* v___x_1684_; 
if (v_isShared_1682_ == 0)
{
lean_ctor_set(v___x_1681_, 0, v_snd_1674_);
v___x_1684_ = v___x_1681_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1687_, 0, v_snd_1674_);
lean_ctor_set(v_reuseFailAlloc_1687_, 1, v_cache_1676_);
lean_ctor_set(v_reuseFailAlloc_1687_, 2, v_zetaDeltaFVarIds_1677_);
lean_ctor_set(v_reuseFailAlloc_1687_, 3, v_postponed_1678_);
lean_ctor_set(v_reuseFailAlloc_1687_, 4, v_diag_1679_);
v___x_1684_ = v_reuseFailAlloc_1687_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
lean_object* v___x_1685_; uint8_t v_tag_1686_; 
v___x_1685_ = lean_st_ref_put(v___y_1666_, v___x_1684_);
v_tag_1686_ = 0;
struct lean_results_1 _res = {v_fst_1673_, v_tag_1686_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___redArg___boxed(lean_object* v_e_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_){
_start:
{
lean_object* v_res_1693_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___redArg(v_e_1690_, v___y_1691_);
v_res_1693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1693_, 0, _res.v0);
}
lean_dec(v___y_1691_);
return v_res_1693_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0(lean_object* v_e_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___redArg(v_e_1694_, v___y_1696_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___boxed(lean_object* v_e_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_){
_start:
{
lean_object* v_res_1708_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0(v_e_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_);
v_res_1708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1708_, 0, _res.v0);
}
lean_dec(v___y_1706_);
lean_dec_ref(v___y_1705_);
lean_dec(v___y_1704_);
lean_dec_ref(v___y_1703_);
return v_res_1708_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__0(void){
_start:
{
lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1709_ = lean_unsigned_to_nat(0u);
v___x_1710_ = lean_nat_to_int(v___x_1709_);
return v___x_1710_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__1(void){
_start:
{
lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___x_1711_ = lean_unsigned_to_nat(0u);
v___x_1712_ = l_Lean_Level_ofNat(v___x_1711_);
return v___x_1712_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__2(void){
_start:
{
lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1713_ = lean_box(0);
v___x_1714_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__1, &l_Lean_Meta_normLitValue___closed__1_once, _init_l_Lean_Meta_normLitValue___closed__1);
v___x_1715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1714_);
lean_ctor_set(v___x_1715_, 1, v___x_1713_);
return v___x_1715_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__3(void){
_start:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; 
v___x_1716_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__2, &l_Lean_Meta_normLitValue___closed__2_once, _init_l_Lean_Meta_normLitValue___closed__2);
v___x_1717_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__4));
v___x_1718_ = l_Lean_Expr_const___override(v___x_1717_, v___x_1716_);
return v___x_1718_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__4(void){
_start:
{
lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; 
v___x_1719_ = lean_box(0);
v___x_1720_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__1));
v___x_1721_ = l_Lean_Expr_const___override(v___x_1720_, v___x_1719_);
return v___x_1721_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__7(void){
_start:
{
lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
v___x_1726_ = lean_box(0);
v___x_1727_ = ((lean_object*)(l_Lean_Meta_normLitValue___closed__6));
v___x_1728_ = l_Lean_Expr_const___override(v___x_1727_, v___x_1726_);
return v___x_1728_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__8(void){
_start:
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
v___x_1729_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__2, &l_Lean_Meta_normLitValue___closed__2_once, _init_l_Lean_Meta_normLitValue___closed__2);
v___x_1730_ = ((lean_object*)(l_Lean_Meta_getOfNatValue_x3f___closed__2));
v___x_1731_ = l_Lean_Expr_const___override(v___x_1730_, v___x_1729_);
return v___x_1731_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__9(void){
_start:
{
lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; 
v___x_1732_ = lean_box(0);
v___x_1733_ = ((lean_object*)(l_Lean_Meta_getFinValue_x3f___closed__1));
v___x_1734_ = l_Lean_mkConst(v___x_1733_, v___x_1732_);
return v___x_1734_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__12(void){
_start:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1739_ = lean_box(0);
v___x_1740_ = ((lean_object*)(l_Lean_Meta_normLitValue___closed__11));
v___x_1741_ = l_Lean_Expr_const___override(v___x_1740_, v___x_1739_);
return v___x_1741_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__15(void){
_start:
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1746_ = lean_box(0);
v___x_1747_ = ((lean_object*)(l_Lean_Meta_normLitValue___closed__14));
v___x_1748_ = l_Lean_Expr_const___override(v___x_1747_, v___x_1746_);
return v___x_1748_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__16(void){
_start:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; 
v___x_1749_ = lean_box(0);
v___x_1750_ = ((lean_object*)(l_Lean_Meta_getBitVecValue_x3f___closed__2));
v___x_1751_ = l_Lean_Expr_const___override(v___x_1750_, v___x_1749_);
return v___x_1751_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__17(void){
_start:
{
lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1752_ = lean_box(0);
v___x_1753_ = ((lean_object*)(l_Lean_Meta_getCharValue_x3f___closed__1));
v___x_1754_ = l_Lean_mkConst(v___x_1753_, v___x_1752_);
return v___x_1754_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__18(void){
_start:
{
lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v___x_1755_ = lean_box(0);
v___x_1756_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__20));
v___x_1757_ = l_Lean_mkConst(v___x_1756_, v___x_1755_);
return v___x_1757_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__20(void){
_start:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; 
v___x_1761_ = lean_box(0);
v___x_1762_ = ((lean_object*)(l_Lean_Meta_normLitValue___closed__19));
v___x_1763_ = l_Lean_Expr_const___override(v___x_1762_, v___x_1761_);
return v___x_1763_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__21(void){
_start:
{
lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; 
v___x_1764_ = lean_box(0);
v___x_1765_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__18));
v___x_1766_ = l_Lean_mkConst(v___x_1765_, v___x_1764_);
return v___x_1766_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__23(void){
_start:
{
lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; 
v___x_1770_ = lean_box(0);
v___x_1771_ = ((lean_object*)(l_Lean_Meta_normLitValue___closed__22));
v___x_1772_ = l_Lean_Expr_const___override(v___x_1771_, v___x_1770_);
return v___x_1772_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__24(void){
_start:
{
lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1773_ = lean_box(0);
v___x_1774_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__16));
v___x_1775_ = l_Lean_mkConst(v___x_1774_, v___x_1773_);
return v___x_1775_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__26(void){
_start:
{
lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; 
v___x_1779_ = lean_box(0);
v___x_1780_ = ((lean_object*)(l_Lean_Meta_normLitValue___closed__25));
v___x_1781_ = l_Lean_Expr_const___override(v___x_1780_, v___x_1779_);
return v___x_1781_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__27(void){
_start:
{
lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
v___x_1782_ = lean_box(0);
v___x_1783_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__14));
v___x_1784_ = l_Lean_mkConst(v___x_1783_, v___x_1782_);
return v___x_1784_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__29(void){
_start:
{
lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; 
v___x_1788_ = lean_box(0);
v___x_1789_ = ((lean_object*)(l_Lean_Meta_normLitValue___closed__28));
v___x_1790_ = l_Lean_Expr_const___override(v___x_1789_, v___x_1788_);
return v___x_1790_;
}
}
static uint8_t _init_l_Lean_Meta_normLitValue___closed__30(void){
_start:
{
lean_object* v___x_1791_; uint8_t v___x_1792_; 
v___x_1791_ = lean_unsigned_to_nat(0u);
v___x_1792_ = lean_int8_of_nat(v___x_1791_);
return v___x_1792_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__31(void){
_start:
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___x_1793_ = lean_box(0);
v___x_1794_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__12));
v___x_1795_ = l_Lean_Expr_const___override(v___x_1794_, v___x_1793_);
return v___x_1795_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__34(void){
_start:
{
lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; 
v___x_1800_ = lean_box(0);
v___x_1801_ = ((lean_object*)(l_Lean_Meta_normLitValue___closed__33));
v___x_1802_ = l_Lean_Expr_const___override(v___x_1801_, v___x_1800_);
return v___x_1802_;
}
}
static uint16_t _init_l_Lean_Meta_normLitValue___closed__35(void){
_start:
{
lean_object* v___x_1803_; uint16_t v___x_1804_; 
v___x_1803_ = lean_unsigned_to_nat(0u);
v___x_1804_ = lean_int16_of_nat(v___x_1803_);
return v___x_1804_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__36(void){
_start:
{
lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1805_ = lean_box(0);
v___x_1806_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__10));
v___x_1807_ = l_Lean_Expr_const___override(v___x_1806_, v___x_1805_);
return v___x_1807_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__38(void){
_start:
{
lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; 
v___x_1811_ = lean_box(0);
v___x_1812_ = ((lean_object*)(l_Lean_Meta_normLitValue___closed__37));
v___x_1813_ = l_Lean_Expr_const___override(v___x_1812_, v___x_1811_);
return v___x_1813_;
}
}
static uint32_t _init_l_Lean_Meta_normLitValue___closed__39(void){
_start:
{
lean_object* v___x_1814_; uint32_t v___x_1815_; 
v___x_1814_ = lean_unsigned_to_nat(0u);
v___x_1815_ = lean_int32_of_nat(v___x_1814_);
return v___x_1815_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__40(void){
_start:
{
lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; 
v___x_1816_ = lean_box(0);
v___x_1817_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__8));
v___x_1818_ = l_Lean_Expr_const___override(v___x_1817_, v___x_1816_);
return v___x_1818_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__42(void){
_start:
{
lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; 
v___x_1822_ = lean_box(0);
v___x_1823_ = ((lean_object*)(l_Lean_Meta_normLitValue___closed__41));
v___x_1824_ = l_Lean_Expr_const___override(v___x_1823_, v___x_1822_);
return v___x_1824_;
}
}
static uint64_t _init_l_Lean_Meta_normLitValue___closed__43(void){
_start:
{
lean_object* v___x_1825_; uint64_t v___x_1826_; 
v___x_1825_ = lean_unsigned_to_nat(0u);
v___x_1826_ = lean_int64_of_nat(v___x_1825_);
return v___x_1826_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__44(void){
_start:
{
lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___x_1827_ = lean_box(0);
v___x_1828_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__6));
v___x_1829_ = l_Lean_Expr_const___override(v___x_1828_, v___x_1827_);
return v___x_1829_;
}
}
static lean_object* _init_l_Lean_Meta_normLitValue___closed__46(void){
_start:
{
lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; 
v___x_1833_ = lean_box(0);
v___x_1834_ = ((lean_object*)(l_Lean_Meta_normLitValue___closed__45));
v___x_1835_ = l_Lean_Expr_const___override(v___x_1834_, v___x_1833_);
return v___x_1835_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_normLitValue(lean_object* v_e_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_){
_start:
{
lean_object* v___y_1842_; uint8_t v___y_1843_; lean_object* v___y_1844_; uint8_t v___y_1845_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___redArg(v_e_1836_, v_a_1838_);
v___y_1842_ = _res.v0;
v___y_1843_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_1844_ = _res.v0;
v___y_1845_ = _res.v1;
}
if (v___y_1845_ == 0)
{
if (lean_obj_tag(v___y_1844_) == 1)
{
lean_object* v_val_1846_; lean_object* v___x_1847_; uint8_t v_tag_1848_; 
lean_dec(v___y_1842_);
v_val_1846_ = lean_ctor_get(v___y_1844_, 0);
lean_inc(v_val_1846_);
lean_dec_ref_known(v___y_1844_, 1);
v___x_1847_ = l_Lean_mkNatLit(v_val_1846_);
v_tag_1848_ = 0;
struct lean_results_1 _res = {v___x_1847_, v_tag_1848_};
return _res;
}
else
{
lean_object* v___y_1849_; uint8_t v___y_1850_; 
lean_dec(v___y_1844_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_1849_ = _res.v0;
v___y_1850_ = _res.v1;
}
if (v___y_1850_ == 0)
{
if (lean_obj_tag(v___y_1849_) == 1)
{
lean_object* v_val_1851_; lean_object* v___x_1852_; uint8_t v___x_1853_; 
lean_dec(v___y_1842_);
v_val_1851_ = lean_ctor_get(v___y_1849_, 0);
lean_inc(v_val_1851_);
lean_dec_ref_known(v___y_1849_, 1);
v___x_1852_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__0, &l_Lean_Meta_normLitValue___closed__0_once, _init_l_Lean_Meta_normLitValue___closed__0);
v___x_1853_ = lean_int_dec_le(v___x_1852_, v_val_1851_);
if (v___x_1853_ == 0)
{
lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; uint8_t v_tag_1861_; 
v___x_1854_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__3, &l_Lean_Meta_normLitValue___closed__3_once, _init_l_Lean_Meta_normLitValue___closed__3);
v___x_1855_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__4, &l_Lean_Meta_normLitValue___closed__4_once, _init_l_Lean_Meta_normLitValue___closed__4);
v___x_1856_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__7, &l_Lean_Meta_normLitValue___closed__7_once, _init_l_Lean_Meta_normLitValue___closed__7);
v___x_1857_ = lean_int_neg(v_val_1851_);
lean_dec(v_val_1851_);
v___x_1858_ = l_Int_toNat(v___x_1857_);
lean_dec(v___x_1857_);
v___x_1859_ = l_Lean_instToExprInt_mkNat(v___x_1858_);
v___x_1860_ = l_Lean_mkApp3(v___x_1854_, v___x_1855_, v___x_1856_, v___x_1859_);
v_tag_1861_ = 0;
struct lean_results_1 _res = {v___x_1860_, v_tag_1861_};
return _res;
}
else
{
lean_object* v___x_1862_; lean_object* v___x_1863_; uint8_t v_tag_1864_; 
v___x_1862_ = l_Int_toNat(v_val_1851_);
lean_dec(v_val_1851_);
v___x_1863_ = l_Lean_instToExprInt_mkNat(v___x_1862_);
v_tag_1864_ = 0;
struct lean_results_1 _res = {v___x_1863_, v_tag_1864_};
return _res;
}
}
else
{
lean_object* v___y_1865_; uint8_t v___y_1866_; 
lean_dec(v___y_1849_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getFinValue_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_1865_ = _res.v0;
v___y_1866_ = _res.v1;
}
if (v___y_1866_ == 0)
{
if (lean_obj_tag(v___y_1865_) == 1)
{
lean_object* v_val_1867_; lean_object* v_fst_1868_; lean_object* v_snd_1869_; lean_object* v_r_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; uint8_t v_tag_1883_; 
lean_dec(v___y_1842_);
v_val_1867_ = lean_ctor_get(v___y_1865_, 0);
lean_inc(v_val_1867_);
lean_dec_ref_known(v___y_1865_, 1);
v_fst_1868_ = lean_ctor_get(v_val_1867_, 0);
lean_inc_n(v_fst_1868_, 2);
v_snd_1869_ = lean_ctor_get(v_val_1867_, 1);
lean_inc(v_snd_1869_);
lean_dec(v_val_1867_);
v_r_1870_ = l_Lean_mkRawNatLit(v_snd_1869_);
v___x_1871_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__8, &l_Lean_Meta_normLitValue___closed__8_once, _init_l_Lean_Meta_normLitValue___closed__8);
v___x_1872_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__9, &l_Lean_Meta_normLitValue___closed__9_once, _init_l_Lean_Meta_normLitValue___closed__9);
v___x_1873_ = l_Lean_mkNatLit(v_fst_1868_);
lean_inc_ref(v___x_1873_);
v___x_1874_ = l_Lean_Expr_app___override(v___x_1872_, v___x_1873_);
v___x_1875_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__12, &l_Lean_Meta_normLitValue___closed__12_once, _init_l_Lean_Meta_normLitValue___closed__12);
v___x_1876_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__15, &l_Lean_Meta_normLitValue___closed__15_once, _init_l_Lean_Meta_normLitValue___closed__15);
v___x_1877_ = lean_unsigned_to_nat(1u);
v___x_1878_ = lean_nat_sub(v_fst_1868_, v___x_1877_);
lean_dec(v_fst_1868_);
v___x_1879_ = l_Lean_mkNatLit(v___x_1878_);
v___x_1880_ = l_Lean_Expr_app___override(v___x_1876_, v___x_1879_);
lean_inc_ref(v_r_1870_);
v___x_1881_ = l_Lean_mkApp3(v___x_1875_, v___x_1873_, v___x_1880_, v_r_1870_);
v___x_1882_ = l_Lean_mkApp3(v___x_1871_, v___x_1874_, v_r_1870_, v___x_1881_);
v_tag_1883_ = 0;
struct lean_results_1 _res = {v___x_1882_, v_tag_1883_};
return _res;
}
else
{
lean_object* v___y_1884_; uint8_t v___y_1885_; 
lean_dec(v___y_1865_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_1884_ = _res.v0;
v___y_1885_ = _res.v1;
}
if (v___y_1885_ == 0)
{
if (lean_obj_tag(v___y_1884_) == 1)
{
lean_object* v_val_1886_; lean_object* v_fst_1887_; lean_object* v_snd_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; uint8_t v_tag_1893_; 
lean_dec(v___y_1842_);
v_val_1886_ = lean_ctor_get(v___y_1884_, 0);
lean_inc(v_val_1886_);
lean_dec_ref_known(v___y_1884_, 1);
v_fst_1887_ = lean_ctor_get(v_val_1886_, 0);
lean_inc(v_fst_1887_);
v_snd_1888_ = lean_ctor_get(v_val_1886_, 1);
lean_inc(v_snd_1888_);
lean_dec(v_val_1886_);
v___x_1889_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__16, &l_Lean_Meta_normLitValue___closed__16_once, _init_l_Lean_Meta_normLitValue___closed__16);
v___x_1890_ = l_Lean_mkNatLit(v_fst_1887_);
v___x_1891_ = l_Lean_mkNatLit(v_snd_1888_);
v___x_1892_ = l_Lean_mkAppB(v___x_1889_, v___x_1890_, v___x_1891_);
v_tag_1893_ = 0;
struct lean_results_1 _res = {v___x_1892_, v_tag_1893_};
return _res;
}
else
{
lean_object* v___x_1894_; 
lean_dec(v___y_1884_);
lean_inc(v___y_1842_);
v___x_1894_ = l_Lean_Meta_getStringValue_x3f(v___y_1842_);
if (lean_obj_tag(v___x_1894_) == 1)
{
lean_object* v_val_1895_; lean_object* v___x_1896_; uint8_t v_tag_1897_; 
lean_dec(v___y_1842_);
v_val_1895_ = lean_ctor_get(v___x_1894_, 0);
lean_inc(v_val_1895_);
lean_dec_ref_known(v___x_1894_, 1);
v___x_1896_ = l_Lean_mkStrLit(v_val_1895_);
v_tag_1897_ = 0;
struct lean_results_1 _res = {v___x_1896_, v_tag_1897_};
return _res;
}
else
{
lean_object* v___x_1898_; 
lean_dec(v___x_1894_);
lean_inc(v___y_1842_);
v___x_1898_ = l_Lean_Meta_getByteArrayValue_x3f(v___y_1842_);
if (lean_obj_tag(v___x_1898_) == 1)
{
lean_object* v_val_1899_; lean_object* v___x_1901_; uint8_t v_isShared_1902_; uint8_t v_isSharedCheck_1908_; 
lean_dec(v___y_1842_);
v_val_1899_ = lean_ctor_get(v___x_1898_, 0);
v_isSharedCheck_1908_ = !lean_is_exclusive(v___x_1898_);
if (v_isSharedCheck_1908_ == 0)
{
v___x_1901_ = v___x_1898_;
v_isShared_1902_ = v_isSharedCheck_1908_;
goto v_resetjp_1900_;
}
else
{
lean_inc(v_val_1899_);
lean_dec(v___x_1898_);
v___x_1901_ = lean_box(0);
v_isShared_1902_ = v_isSharedCheck_1908_;
goto v_resetjp_1900_;
}
v_resetjp_1900_:
{
lean_object* v___x_1904_; 
if (v_isShared_1902_ == 0)
{
lean_ctor_set_tag(v___x_1901_, 2);
v___x_1904_ = v___x_1901_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1907_; 
v_reuseFailAlloc_1907_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1907_, 0, v_val_1899_);
v___x_1904_ = v_reuseFailAlloc_1907_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
lean_object* v___x_1905_; uint8_t v_tag_1906_; 
v___x_1905_ = l_Lean_Expr_lit___override(v___x_1904_);
v_tag_1906_ = 0;
struct lean_results_1 _res = {v___x_1905_, v_tag_1906_};
return _res;
}
}
}
else
{
lean_object* v___y_1909_; uint8_t v___y_1910_; 
lean_dec(v___x_1898_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getCharValue_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_1909_ = _res.v0;
v___y_1910_ = _res.v1;
}
if (v___y_1910_ == 0)
{
if (lean_obj_tag(v___y_1909_) == 1)
{
lean_object* v_val_1911_; lean_object* v___x_1912_; uint32_t v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; uint8_t v_tag_1917_; 
lean_dec(v___y_1842_);
v_val_1911_ = lean_ctor_get(v___y_1909_, 0);
lean_inc(v_val_1911_);
lean_dec_ref_known(v___y_1909_, 1);
v___x_1912_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__17, &l_Lean_Meta_normLitValue___closed__17_once, _init_l_Lean_Meta_normLitValue___closed__17);
v___x_1913_ = lean_unbox_uint32(v_val_1911_);
lean_dec(v_val_1911_);
v___x_1914_ = lean_uint32_to_nat(v___x_1913_);
v___x_1915_ = l_Lean_mkRawNatLit(v___x_1914_);
v___x_1916_ = l_Lean_Expr_app___override(v___x_1912_, v___x_1915_);
v_tag_1917_ = 0;
struct lean_results_1 _res = {v___x_1916_, v_tag_1917_};
return _res;
}
else
{
lean_object* v___y_1918_; uint8_t v___y_1919_; 
lean_dec(v___y_1909_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt8Value_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_1918_ = _res.v0;
v___y_1919_ = _res.v1;
}
if (v___y_1919_ == 0)
{
if (lean_obj_tag(v___y_1918_) == 1)
{
lean_object* v_val_1920_; uint8_t v___x_1921_; lean_object* v___x_1922_; lean_object* v_r_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; uint8_t v_tag_1929_; 
lean_dec(v___y_1842_);
v_val_1920_ = lean_ctor_get(v___y_1918_, 0);
lean_inc(v_val_1920_);
lean_dec_ref_known(v___y_1918_, 1);
v___x_1921_ = lean_unbox(v_val_1920_);
lean_dec(v_val_1920_);
v___x_1922_ = lean_uint8_to_nat(v___x_1921_);
v_r_1923_ = l_Lean_mkRawNatLit(v___x_1922_);
v___x_1924_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__8, &l_Lean_Meta_normLitValue___closed__8_once, _init_l_Lean_Meta_normLitValue___closed__8);
v___x_1925_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__18, &l_Lean_Meta_normLitValue___closed__18_once, _init_l_Lean_Meta_normLitValue___closed__18);
v___x_1926_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__20, &l_Lean_Meta_normLitValue___closed__20_once, _init_l_Lean_Meta_normLitValue___closed__20);
lean_inc_ref(v_r_1923_);
v___x_1927_ = l_Lean_Expr_app___override(v___x_1926_, v_r_1923_);
v___x_1928_ = l_Lean_mkApp3(v___x_1924_, v___x_1925_, v_r_1923_, v___x_1927_);
v_tag_1929_ = 0;
struct lean_results_1 _res = {v___x_1928_, v_tag_1929_};
return _res;
}
else
{
lean_object* v___y_1930_; uint8_t v___y_1931_; 
lean_dec(v___y_1918_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt16Value_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_1930_ = _res.v0;
v___y_1931_ = _res.v1;
}
if (v___y_1931_ == 0)
{
if (lean_obj_tag(v___y_1930_) == 1)
{
lean_object* v_val_1932_; uint16_t v___x_1933_; lean_object* v___x_1934_; lean_object* v_r_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; uint8_t v_tag_1941_; 
lean_dec(v___y_1842_);
v_val_1932_ = lean_ctor_get(v___y_1930_, 0);
lean_inc(v_val_1932_);
lean_dec_ref_known(v___y_1930_, 1);
v___x_1933_ = lean_unbox(v_val_1932_);
lean_dec(v_val_1932_);
v___x_1934_ = lean_uint16_to_nat(v___x_1933_);
v_r_1935_ = l_Lean_mkRawNatLit(v___x_1934_);
v___x_1936_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__8, &l_Lean_Meta_normLitValue___closed__8_once, _init_l_Lean_Meta_normLitValue___closed__8);
v___x_1937_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__21, &l_Lean_Meta_normLitValue___closed__21_once, _init_l_Lean_Meta_normLitValue___closed__21);
v___x_1938_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__23, &l_Lean_Meta_normLitValue___closed__23_once, _init_l_Lean_Meta_normLitValue___closed__23);
lean_inc_ref(v_r_1935_);
v___x_1939_ = l_Lean_Expr_app___override(v___x_1938_, v_r_1935_);
v___x_1940_ = l_Lean_mkApp3(v___x_1936_, v___x_1937_, v_r_1935_, v___x_1939_);
v_tag_1941_ = 0;
struct lean_results_1 _res = {v___x_1940_, v_tag_1941_};
return _res;
}
else
{
lean_object* v___y_1942_; uint8_t v___y_1943_; 
lean_dec(v___y_1930_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt32Value_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_1942_ = _res.v0;
v___y_1943_ = _res.v1;
}
if (v___y_1943_ == 0)
{
if (lean_obj_tag(v___y_1942_) == 1)
{
lean_object* v_val_1944_; uint32_t v___x_1945_; lean_object* v___x_1946_; lean_object* v_r_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; uint8_t v_tag_1953_; 
lean_dec(v___y_1842_);
v_val_1944_ = lean_ctor_get(v___y_1942_, 0);
lean_inc(v_val_1944_);
lean_dec_ref_known(v___y_1942_, 1);
v___x_1945_ = lean_unbox_uint32(v_val_1944_);
lean_dec(v_val_1944_);
v___x_1946_ = lean_uint32_to_nat(v___x_1945_);
v_r_1947_ = l_Lean_mkRawNatLit(v___x_1946_);
v___x_1948_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__8, &l_Lean_Meta_normLitValue___closed__8_once, _init_l_Lean_Meta_normLitValue___closed__8);
v___x_1949_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__24, &l_Lean_Meta_normLitValue___closed__24_once, _init_l_Lean_Meta_normLitValue___closed__24);
v___x_1950_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__26, &l_Lean_Meta_normLitValue___closed__26_once, _init_l_Lean_Meta_normLitValue___closed__26);
lean_inc_ref(v_r_1947_);
v___x_1951_ = l_Lean_Expr_app___override(v___x_1950_, v_r_1947_);
v___x_1952_ = l_Lean_mkApp3(v___x_1948_, v___x_1949_, v_r_1947_, v___x_1951_);
v_tag_1953_ = 0;
struct lean_results_1 _res = {v___x_1952_, v_tag_1953_};
return _res;
}
else
{
lean_object* v___y_1954_; uint8_t v___y_1955_; 
lean_dec(v___y_1942_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt64Value_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_1954_ = _res.v0;
v___y_1955_ = _res.v1;
}
if (v___y_1955_ == 0)
{
if (lean_obj_tag(v___y_1954_) == 1)
{
lean_object* v_val_1956_; uint64_t v___x_1957_; lean_object* v___x_1958_; lean_object* v_r_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; uint8_t v_tag_1965_; 
lean_dec(v___y_1842_);
v_val_1956_ = lean_ctor_get(v___y_1954_, 0);
lean_inc(v_val_1956_);
lean_dec_ref_known(v___y_1954_, 1);
v___x_1957_ = lean_unbox_uint64(v_val_1956_);
lean_dec(v_val_1956_);
v___x_1958_ = lean_uint64_to_nat(v___x_1957_);
v_r_1959_ = l_Lean_mkRawNatLit(v___x_1958_);
v___x_1960_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__8, &l_Lean_Meta_normLitValue___closed__8_once, _init_l_Lean_Meta_normLitValue___closed__8);
v___x_1961_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__27, &l_Lean_Meta_normLitValue___closed__27_once, _init_l_Lean_Meta_normLitValue___closed__27);
v___x_1962_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__29, &l_Lean_Meta_normLitValue___closed__29_once, _init_l_Lean_Meta_normLitValue___closed__29);
lean_inc_ref(v_r_1959_);
v___x_1963_ = l_Lean_Expr_app___override(v___x_1962_, v_r_1959_);
v___x_1964_ = l_Lean_mkApp3(v___x_1960_, v___x_1961_, v_r_1959_, v___x_1963_);
v_tag_1965_ = 0;
struct lean_results_1 _res = {v___x_1964_, v_tag_1965_};
return _res;
}
else
{
lean_object* v___y_1966_; uint8_t v___y_1967_; 
lean_dec(v___y_1954_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt8Value_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_1966_ = _res.v0;
v___y_1967_ = _res.v1;
}
if (v___y_1967_ == 0)
{
if (lean_obj_tag(v___y_1966_) == 1)
{
lean_object* v_val_1968_; uint8_t v___x_1969_; uint8_t v___x_1970_; uint8_t v___x_1971_; 
lean_dec(v___y_1842_);
v_val_1968_ = lean_ctor_get(v___y_1966_, 0);
lean_inc(v_val_1968_);
lean_dec_ref_known(v___y_1966_, 1);
v___x_1969_ = lean_uint8_once(&l_Lean_Meta_normLitValue___closed__30, &l_Lean_Meta_normLitValue___closed__30_once, _init_l_Lean_Meta_normLitValue___closed__30);
v___x_1970_ = lean_unbox(v_val_1968_);
v___x_1971_ = lean_int8_dec_le(v___x_1969_, v___x_1970_);
if (v___x_1971_ == 0)
{
lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; uint8_t v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; uint8_t v_tag_1981_; 
v___x_1972_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__3, &l_Lean_Meta_normLitValue___closed__3_once, _init_l_Lean_Meta_normLitValue___closed__3);
v___x_1973_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__31, &l_Lean_Meta_normLitValue___closed__31_once, _init_l_Lean_Meta_normLitValue___closed__31);
v___x_1974_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__34, &l_Lean_Meta_normLitValue___closed__34_once, _init_l_Lean_Meta_normLitValue___closed__34);
v___x_1975_ = lean_unbox(v_val_1968_);
lean_dec(v_val_1968_);
v___x_1976_ = lean_int8_to_int(v___x_1975_);
v___x_1977_ = lean_int_neg(v___x_1976_);
v___x_1978_ = l_Int_toNat(v___x_1977_);
lean_dec(v___x_1977_);
v___x_1979_ = l_Lean_instToExprInt8_mkNat(v___x_1978_);
v___x_1980_ = l_Lean_mkApp3(v___x_1972_, v___x_1973_, v___x_1974_, v___x_1979_);
v_tag_1981_ = 0;
struct lean_results_1 _res = {v___x_1980_, v_tag_1981_};
return _res;
}
else
{
uint8_t v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; uint8_t v_tag_1986_; 
v___x_1982_ = lean_unbox(v_val_1968_);
lean_dec(v_val_1968_);
v___x_1983_ = lean_int8_to_int(v___x_1982_);
v___x_1984_ = l_Int_toNat(v___x_1983_);
v___x_1985_ = l_Lean_instToExprInt8_mkNat(v___x_1984_);
v_tag_1986_ = 0;
struct lean_results_1 _res = {v___x_1985_, v_tag_1986_};
return _res;
}
}
else
{
lean_object* v___y_1987_; uint8_t v___y_1988_; 
lean_dec(v___y_1966_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt16Value_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_1987_ = _res.v0;
v___y_1988_ = _res.v1;
}
if (v___y_1988_ == 0)
{
if (lean_obj_tag(v___y_1987_) == 1)
{
lean_object* v_val_1989_; uint16_t v___x_1990_; uint16_t v___x_1991_; uint8_t v___x_1992_; 
lean_dec(v___y_1842_);
v_val_1989_ = lean_ctor_get(v___y_1987_, 0);
lean_inc(v_val_1989_);
lean_dec_ref_known(v___y_1987_, 1);
v___x_1990_ = lean_uint16_once(&l_Lean_Meta_normLitValue___closed__35, &l_Lean_Meta_normLitValue___closed__35_once, _init_l_Lean_Meta_normLitValue___closed__35);
v___x_1991_ = lean_unbox(v_val_1989_);
v___x_1992_ = lean_int16_dec_le(v___x_1990_, v___x_1991_);
if (v___x_1992_ == 0)
{
lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; uint16_t v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; uint8_t v_tag_2002_; 
v___x_1993_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__3, &l_Lean_Meta_normLitValue___closed__3_once, _init_l_Lean_Meta_normLitValue___closed__3);
v___x_1994_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__36, &l_Lean_Meta_normLitValue___closed__36_once, _init_l_Lean_Meta_normLitValue___closed__36);
v___x_1995_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__38, &l_Lean_Meta_normLitValue___closed__38_once, _init_l_Lean_Meta_normLitValue___closed__38);
v___x_1996_ = lean_unbox(v_val_1989_);
lean_dec(v_val_1989_);
v___x_1997_ = lean_int16_to_int(v___x_1996_);
v___x_1998_ = lean_int_neg(v___x_1997_);
v___x_1999_ = l_Int_toNat(v___x_1998_);
lean_dec(v___x_1998_);
v___x_2000_ = l_Lean_instToExprInt16_mkNat(v___x_1999_);
v___x_2001_ = l_Lean_mkApp3(v___x_1993_, v___x_1994_, v___x_1995_, v___x_2000_);
v_tag_2002_ = 0;
struct lean_results_1 _res = {v___x_2001_, v_tag_2002_};
return _res;
}
else
{
uint16_t v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; uint8_t v_tag_2007_; 
v___x_2003_ = lean_unbox(v_val_1989_);
lean_dec(v_val_1989_);
v___x_2004_ = lean_int16_to_int(v___x_2003_);
v___x_2005_ = l_Int_toNat(v___x_2004_);
v___x_2006_ = l_Lean_instToExprInt16_mkNat(v___x_2005_);
v_tag_2007_ = 0;
struct lean_results_1 _res = {v___x_2006_, v_tag_2007_};
return _res;
}
}
else
{
lean_object* v___y_2008_; uint8_t v___y_2009_; 
lean_dec(v___y_1987_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt32Value_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_2008_ = _res.v0;
v___y_2009_ = _res.v1;
}
if (v___y_2009_ == 0)
{
if (lean_obj_tag(v___y_2008_) == 1)
{
lean_object* v_val_2010_; uint32_t v___x_2011_; uint32_t v___x_2012_; uint8_t v___x_2013_; 
lean_dec(v___y_1842_);
v_val_2010_ = lean_ctor_get(v___y_2008_, 0);
lean_inc(v_val_2010_);
lean_dec_ref_known(v___y_2008_, 1);
v___x_2011_ = lean_uint32_once(&l_Lean_Meta_normLitValue___closed__39, &l_Lean_Meta_normLitValue___closed__39_once, _init_l_Lean_Meta_normLitValue___closed__39);
v___x_2012_ = lean_unbox_uint32(v_val_2010_);
v___x_2013_ = lean_int32_dec_le(v___x_2011_, v___x_2012_);
if (v___x_2013_ == 0)
{
lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; uint32_t v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; uint8_t v_tag_2023_; 
v___x_2014_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__3, &l_Lean_Meta_normLitValue___closed__3_once, _init_l_Lean_Meta_normLitValue___closed__3);
v___x_2015_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__40, &l_Lean_Meta_normLitValue___closed__40_once, _init_l_Lean_Meta_normLitValue___closed__40);
v___x_2016_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__42, &l_Lean_Meta_normLitValue___closed__42_once, _init_l_Lean_Meta_normLitValue___closed__42);
v___x_2017_ = lean_unbox_uint32(v_val_2010_);
lean_dec(v_val_2010_);
v___x_2018_ = lean_int32_to_int(v___x_2017_);
v___x_2019_ = lean_int_neg(v___x_2018_);
lean_dec(v___x_2018_);
v___x_2020_ = l_Int_toNat(v___x_2019_);
lean_dec(v___x_2019_);
v___x_2021_ = l_Lean_instToExprInt32_mkNat(v___x_2020_);
v___x_2022_ = l_Lean_mkApp3(v___x_2014_, v___x_2015_, v___x_2016_, v___x_2021_);
v_tag_2023_ = 0;
struct lean_results_1 _res = {v___x_2022_, v_tag_2023_};
return _res;
}
else
{
uint32_t v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; uint8_t v_tag_2028_; 
v___x_2024_ = lean_unbox_uint32(v_val_2010_);
lean_dec(v_val_2010_);
v___x_2025_ = lean_int32_to_int(v___x_2024_);
v___x_2026_ = l_Int_toNat(v___x_2025_);
lean_dec(v___x_2025_);
v___x_2027_ = l_Lean_instToExprInt32_mkNat(v___x_2026_);
v_tag_2028_ = 0;
struct lean_results_1 _res = {v___x_2027_, v_tag_2028_};
return _res;
}
}
else
{
lean_object* v___y_2029_; uint8_t v___y_2030_; 
lean_dec(v___y_2008_);
lean_inc(v___y_1842_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt64Value_x3f(v___y_1842_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v___y_2029_ = _res.v0;
v___y_2030_ = _res.v1;
}
if (v___y_2030_ == 0)
{
if (lean_obj_tag(v___y_2029_) == 1)
{
lean_object* v_val_2031_; uint64_t v___x_2032_; uint64_t v___x_2033_; uint8_t v___x_2034_; 
lean_dec(v___y_1842_);
v_val_2031_ = lean_ctor_get(v___y_2029_, 0);
lean_inc(v_val_2031_);
lean_dec_ref_known(v___y_2029_, 1);
v___x_2032_ = lean_uint64_once(&l_Lean_Meta_normLitValue___closed__43, &l_Lean_Meta_normLitValue___closed__43_once, _init_l_Lean_Meta_normLitValue___closed__43);
v___x_2033_ = lean_unbox_uint64(v_val_2031_);
v___x_2034_ = lean_int64_dec_le(v___x_2032_, v___x_2033_);
if (v___x_2034_ == 0)
{
lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; uint64_t v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; uint8_t v_tag_2044_; 
v___x_2035_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__3, &l_Lean_Meta_normLitValue___closed__3_once, _init_l_Lean_Meta_normLitValue___closed__3);
v___x_2036_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__44, &l_Lean_Meta_normLitValue___closed__44_once, _init_l_Lean_Meta_normLitValue___closed__44);
v___x_2037_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__46, &l_Lean_Meta_normLitValue___closed__46_once, _init_l_Lean_Meta_normLitValue___closed__46);
v___x_2038_ = lean_unbox_uint64(v_val_2031_);
lean_dec(v_val_2031_);
v___x_2039_ = lean_int64_to_int_sint(v___x_2038_);
v___x_2040_ = lean_int_neg(v___x_2039_);
lean_dec(v___x_2039_);
v___x_2041_ = l_Int_toNat(v___x_2040_);
lean_dec(v___x_2040_);
v___x_2042_ = l_Lean_instToExprInt64_mkNat(v___x_2041_);
v___x_2043_ = l_Lean_mkApp3(v___x_2035_, v___x_2036_, v___x_2037_, v___x_2042_);
v_tag_2044_ = 0;
struct lean_results_1 _res = {v___x_2043_, v_tag_2044_};
return _res;
}
else
{
uint64_t v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; uint8_t v_tag_2049_; 
v___x_2045_ = lean_unbox_uint64(v_val_2031_);
lean_dec(v_val_2031_);
v___x_2046_ = lean_int64_to_int_sint(v___x_2045_);
v___x_2047_ = l_Int_toNat(v___x_2046_);
lean_dec(v___x_2046_);
v___x_2048_ = l_Lean_instToExprInt64_mkNat(v___x_2047_);
v_tag_2049_ = 0;
struct lean_results_1 _res = {v___x_2048_, v_tag_2049_};
return _res;
}
}
else
{
uint8_t v_tag_2050_; 
lean_dec(v___y_2029_);
v_tag_2050_ = 0;
struct lean_results_1 _res = {v___y_1842_, v_tag_2050_};
return _res;
}
}
else
{
uint8_t v_tag_2051_; 
lean_dec(v___y_1842_);
v_tag_2051_ = 1;
struct lean_results_1 _res = {v___y_2029_, v_tag_2051_};
return _res;
}
}
}
else
{
uint8_t v_tag_2052_; 
lean_dec(v___y_1842_);
v_tag_2052_ = 1;
struct lean_results_1 _res = {v___y_2008_, v_tag_2052_};
return _res;
}
}
}
else
{
uint8_t v_tag_2053_; 
lean_dec(v___y_1842_);
v_tag_2053_ = 1;
struct lean_results_1 _res = {v___y_1987_, v_tag_2053_};
return _res;
}
}
}
else
{
uint8_t v_tag_2054_; 
lean_dec(v___y_1842_);
v_tag_2054_ = 1;
struct lean_results_1 _res = {v___y_1966_, v_tag_2054_};
return _res;
}
}
}
else
{
uint8_t v_tag_2055_; 
lean_dec(v___y_1842_);
v_tag_2055_ = 1;
struct lean_results_1 _res = {v___y_1954_, v_tag_2055_};
return _res;
}
}
}
else
{
uint8_t v_tag_2056_; 
lean_dec(v___y_1842_);
v_tag_2056_ = 1;
struct lean_results_1 _res = {v___y_1942_, v_tag_2056_};
return _res;
}
}
}
else
{
uint8_t v_tag_2057_; 
lean_dec(v___y_1842_);
v_tag_2057_ = 1;
struct lean_results_1 _res = {v___y_1930_, v_tag_2057_};
return _res;
}
}
}
else
{
uint8_t v_tag_2058_; 
lean_dec(v___y_1842_);
v_tag_2058_ = 1;
struct lean_results_1 _res = {v___y_1918_, v_tag_2058_};
return _res;
}
}
}
else
{
uint8_t v_tag_2059_; 
lean_dec(v___y_1842_);
v_tag_2059_ = 1;
struct lean_results_1 _res = {v___y_1909_, v_tag_2059_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2060_; 
lean_dec(v___y_1842_);
v_tag_2060_ = 1;
struct lean_results_1 _res = {v___y_1884_, v_tag_2060_};
return _res;
}
}
}
else
{
uint8_t v_tag_2061_; 
lean_dec(v___y_1842_);
v_tag_2061_ = 1;
struct lean_results_1 _res = {v___y_1865_, v_tag_2061_};
return _res;
}
}
}
else
{
uint8_t v_tag_2062_; 
lean_dec(v___y_1842_);
v_tag_2062_ = 1;
struct lean_results_1 _res = {v___y_1849_, v_tag_2062_};
return _res;
}
}
}
else
{
uint8_t v_tag_2063_; 
lean_dec(v___y_1842_);
v_tag_2063_ = 1;
struct lean_results_1 _res = {v___y_1844_, v_tag_2063_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_normLitValue___boxed(lean_object* v_e_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_){
_start:
{
lean_object* v_res_2070_; 
{
struct lean_results_1 _res = l_Lean_Meta_normLitValue(v_e_2064_, v_a_2065_, v_a_2066_, v_a_2067_, v_a_2068_);
v_res_2070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2070_, 0, _res.v0);
}
lean_dec(v_a_2068_);
lean_dec_ref(v_a_2067_);
lean_dec(v_a_2066_);
lean_dec_ref(v_a_2065_);
return v_res_2070_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs(lean_object* v_m_2077_, lean_object* v_s_2078_, lean_object* v_exp_2079_, lean_object* v_a_2080_, lean_object* v_a_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_){
_start:
{
lean_object* v_s_2091_; lean_object* v___x_2092_; uint8_t v___x_2093_; 
v_s_2091_ = l_Lean_Expr_consumeMData(v_s_2078_);
v___x_2092_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__0));
v___x_2093_ = l_Lean_Expr_isConstOf(v_s_2091_, v___x_2092_);
if (v___x_2093_ == 0)
{
lean_object* v___x_2094_; uint8_t v___x_2095_; 
v___x_2094_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___closed__1));
v___x_2095_ = l_Lean_Expr_isConstOf(v_s_2091_, v___x_2094_);
lean_dec_ref(v_s_2091_);
if (v___x_2095_ == 0)
{
uint8_t v_tag_2096_; lean_object* v___x_2097_; 
v_tag_2096_ = 0;
v___x_2097_ = lean_box(v___x_2095_);
struct lean_results_1 _res = {v___x_2097_, v_tag_2096_};
return _res;
}
else
{
goto v___jp_2085_;
}
}
else
{
lean_dec_ref(v_s_2091_);
goto v___jp_2085_;
}
v___jp_2085_:
{
lean_object* v___y_2086_; uint8_t v___y_2087_; 
{
struct lean_results_1 _res = l_Lean_Meta_isNatValue(v_m_2077_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_);
v___y_2086_ = _res.v0;
v___y_2087_ = _res.v1;
}
if (v___y_2087_ == 0)
{
uint8_t v___x_2088_; 
v___x_2088_ = lean_unbox(v___y_2086_);
if (v___x_2088_ == 0)
{
struct lean_results_1 _res = {v___y_2086_, v___y_2087_};
return _res;
}
else
{
lean_dec(v___y_2086_);
return l_Lean_Meta_isNatValue(v_exp_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_);
}
}
else
{
struct lean_results_1 _res = {v___y_2086_, v___y_2087_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs___boxed(lean_object* v_m_2098_, lean_object* v_s_2099_, lean_object* v_exp_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_, lean_object* v_a_2104_, lean_object* v_a_2105_){
_start:
{
lean_object* v_res_2106_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs(v_m_2098_, v_s_2099_, v_exp_2100_, v_a_2101_, v_a_2102_, v_a_2103_, v_a_2104_);
v_res_2106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2106_, 0, _res.v0);
}
lean_dec(v_a_2104_);
lean_dec_ref(v_a_2103_);
lean_dec(v_a_2102_);
lean_dec_ref(v_a_2101_);
lean_dec_ref(v_exp_2100_);
lean_dec_ref(v_s_2099_);
lean_dec_ref(v_m_2098_);
return v_res_2106_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitValue(lean_object* v_type_2107_, lean_object* v_m_2108_, lean_object* v_s_2109_, lean_object* v_exp_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_){
_start:
{
lean_object* v___y_2116_; uint8_t v___y_2117_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_type_2107_, v_a_2111_, v_a_2112_, v_a_2113_, v_a_2114_);
v___y_2116_ = _res.v0;
v___y_2117_ = _res.v1;
}
if (v___y_2117_ == 0)
{
lean_object* v___x_2118_; uint8_t v___x_2119_; 
v___x_2118_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__1));
v___x_2119_ = l_Lean_Expr_isConstOf(v___y_2116_, v___x_2118_);
if (v___x_2119_ == 0)
{
lean_object* v___x_2120_; uint8_t v___x_2121_; 
v___x_2120_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__1));
v___x_2121_ = l_Lean_Expr_isConstOf(v___y_2116_, v___x_2120_);
if (v___x_2121_ == 0)
{
lean_object* v___x_2122_; uint8_t v___x_2123_; 
v___x_2122_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__1));
v___x_2123_ = l_Lean_Expr_isConstOf(v___y_2116_, v___x_2122_);
lean_dec(v___y_2116_);
if (v___x_2123_ == 0)
{
uint8_t v_tag_2124_; lean_object* v___x_2125_; 
v_tag_2124_ = 0;
v___x_2125_ = lean_box(v___x_2123_);
struct lean_results_1 _res = {v___x_2125_, v_tag_2124_};
return _res;
}
else
{
return l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs(v_m_2108_, v_s_2109_, v_exp_2110_, v_a_2111_, v_a_2112_, v_a_2113_, v_a_2114_);
}
}
else
{
lean_dec(v___y_2116_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs(v_m_2108_, v_s_2109_, v_exp_2110_, v_a_2111_, v_a_2112_, v_a_2113_, v_a_2114_);
}
}
else
{
lean_dec(v___y_2116_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitArgs(v_m_2108_, v_s_2109_, v_exp_2110_, v_a_2111_, v_a_2112_, v_a_2113_, v_a_2114_);
}
}
else
{
uint8_t v_tag_2132_; 
v_tag_2132_ = 1;
struct lean_results_1 _res = {v___y_2116_, v_tag_2132_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitValue___boxed(lean_object* v_type_2133_, lean_object* v_m_2134_, lean_object* v_s_2135_, lean_object* v_exp_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_){
_start:
{
lean_object* v_res_2142_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitValue(v_type_2133_, v_m_2134_, v_s_2135_, v_exp_2136_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_);
v_res_2142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2142_, 0, _res.v0);
}
lean_dec(v_a_2140_);
lean_dec_ref(v_a_2139_);
lean_dec(v_a_2138_);
lean_dec_ref(v_a_2137_);
lean_dec_ref(v_exp_2136_);
lean_dec_ref(v_s_2135_);
lean_dec_ref(v_m_2134_);
return v_res_2142_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatLitValue(lean_object* v_type_2143_, lean_object* v_n_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_){
_start:
{
lean_object* v___x_2150_; uint8_t v___x_2151_; 
v___x_2150_ = l_Lean_Expr_consumeMData(v_n_2144_);
v___x_2151_ = l_Lean_Expr_isRawNatLit(v___x_2150_);
lean_dec_ref(v___x_2150_);
if (v___x_2151_ == 0)
{
uint8_t v_tag_2152_; lean_object* v___x_2153_; 
lean_dec_ref(v_type_2143_);
v_tag_2152_ = 0;
v___x_2153_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2153_, v_tag_2152_};
return _res;
}
else
{
lean_object* v___y_2154_; uint8_t v___y_2155_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_type_2143_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_);
v___y_2154_ = _res.v0;
v___y_2155_ = _res.v1;
}
if (v___y_2155_ == 0)
{
lean_object* v___x_2156_; 
v___x_2156_ = l_Lean_Expr_getAppFn(v___y_2154_);
if (lean_ptr_tag(v___x_2156_) == 4)
{
lean_object* v_declName_2157_; lean_object* v___x_2158_; uint8_t v___x_2159_; 
v_declName_2157_ = lean_ctor_get(v___x_2156_, 0);
lean_inc(v_declName_2157_);
lean_dec_ref_known(v___x_2156_, 2);
v___x_2158_ = ((lean_object*)(l_Lean_Meta_getNatValue_x3f___closed__1));
v___x_2159_ = lean_name_eq(v_declName_2157_, v___x_2158_);
if (v___x_2159_ == 0)
{
lean_object* v___x_2160_; uint8_t v___x_2161_; 
v___x_2160_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__1));
v___x_2161_ = lean_name_eq(v_declName_2157_, v___x_2160_);
if (v___x_2161_ == 0)
{
lean_object* v___x_2162_; uint8_t v___x_2163_; 
v___x_2162_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__1));
v___x_2163_ = lean_name_eq(v_declName_2157_, v___x_2162_);
if (v___x_2163_ == 0)
{
lean_object* v___x_2164_; uint8_t v___x_2165_; 
v___x_2164_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__1));
v___x_2165_ = lean_name_eq(v_declName_2157_, v___x_2164_);
if (v___x_2165_ == 0)
{
lean_object* v___x_2166_; uint8_t v___x_2167_; 
v___x_2166_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__1));
v___x_2167_ = lean_name_eq(v_declName_2157_, v___x_2166_);
if (v___x_2167_ == 0)
{
lean_object* v___x_2168_; uint8_t v___x_2169_; 
v___x_2168_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__20));
v___x_2169_ = lean_name_eq(v_declName_2157_, v___x_2168_);
if (v___x_2169_ == 0)
{
lean_object* v___x_2170_; uint8_t v___x_2171_; 
v___x_2170_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__18));
v___x_2171_ = lean_name_eq(v_declName_2157_, v___x_2170_);
if (v___x_2171_ == 0)
{
lean_object* v___x_2172_; uint8_t v___x_2173_; 
v___x_2172_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__16));
v___x_2173_ = lean_name_eq(v_declName_2157_, v___x_2172_);
if (v___x_2173_ == 0)
{
lean_object* v___x_2174_; uint8_t v___x_2175_; 
v___x_2174_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__14));
v___x_2175_ = lean_name_eq(v_declName_2157_, v___x_2174_);
if (v___x_2175_ == 0)
{
lean_object* v___x_2176_; uint8_t v___x_2177_; 
v___x_2176_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__12));
v___x_2177_ = lean_name_eq(v_declName_2157_, v___x_2176_);
if (v___x_2177_ == 0)
{
lean_object* v___x_2178_; uint8_t v___x_2179_; 
v___x_2178_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__10));
v___x_2179_ = lean_name_eq(v_declName_2157_, v___x_2178_);
if (v___x_2179_ == 0)
{
lean_object* v___x_2180_; uint8_t v___x_2181_; 
v___x_2180_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__8));
v___x_2181_ = lean_name_eq(v_declName_2157_, v___x_2180_);
if (v___x_2181_ == 0)
{
lean_object* v___x_2182_; uint8_t v___x_2183_; 
v___x_2182_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__6));
v___x_2183_ = lean_name_eq(v_declName_2157_, v___x_2182_);
if (v___x_2183_ == 0)
{
lean_object* v___x_2184_; uint8_t v___x_2185_; 
v___x_2184_ = ((lean_object*)(l_Lean_Meta_getFinValue_x3f___closed__1));
v___x_2185_ = lean_name_eq(v_declName_2157_, v___x_2184_);
if (v___x_2185_ == 0)
{
lean_object* v___x_2186_; uint8_t v___x_2187_; 
v___x_2186_ = ((lean_object*)(l_Lean_Meta_getBitVecValue_x3f___closed__1));
v___x_2187_ = lean_name_eq(v_declName_2157_, v___x_2186_);
lean_dec(v_declName_2157_);
if (v___x_2187_ == 0)
{
uint8_t v_tag_2188_; lean_object* v___x_2189_; 
lean_dec(v___y_2154_);
v_tag_2188_ = 0;
v___x_2189_ = lean_box(v___x_2187_);
struct lean_results_1 _res = {v___x_2189_, v_tag_2188_};
return _res;
}
else
{
lean_object* v___x_2190_; lean_object* v___y_2191_; uint8_t v___y_2192_; 
v___x_2190_ = l_Lean_Expr_appArg_x21(v___y_2154_);
lean_dec(v___y_2154_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_2190_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_);
v___y_2191_ = _res.v0;
v___y_2192_ = _res.v1;
}
if (v___y_2192_ == 0)
{
lean_object* v___y_2193_; uint8_t v___y_2194_; 
{
struct lean_results_1 _res = l_Lean_Meta_isNatValue(v___y_2191_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_);
v___y_2193_ = _res.v0;
v___y_2194_ = _res.v1;
}
lean_dec(v___y_2191_);
struct lean_results_1 _res = {v___y_2193_, v___y_2194_};
return _res;
}
else
{
uint8_t v_tag_2195_; 
v_tag_2195_ = 1;
struct lean_results_1 _res = {v___y_2191_, v_tag_2195_};
return _res;
}
}
}
else
{
lean_object* v___x_2196_; lean_object* v___y_2197_; uint8_t v___y_2198_; 
lean_dec(v_declName_2157_);
v___x_2196_ = l_Lean_Expr_appArg_x21(v___y_2154_);
lean_dec(v___y_2154_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_2196_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_);
v___y_2197_ = _res.v0;
v___y_2198_ = _res.v1;
}
if (v___y_2198_ == 0)
{
lean_object* v___y_2199_; uint8_t v___y_2200_; 
{
struct lean_results_1 _res = l_Lean_Meta_isNonZeroNatValue(v___y_2197_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_);
v___y_2199_ = _res.v0;
v___y_2200_ = _res.v1;
}
lean_dec(v___y_2197_);
struct lean_results_1 _res = {v___y_2199_, v___y_2200_};
return _res;
}
else
{
uint8_t v_tag_2201_; 
v_tag_2201_ = 1;
struct lean_results_1 _res = {v___y_2197_, v_tag_2201_};
return _res;
}
}
}
else
{
uint8_t v_tag_2202_; lean_object* v___x_2203_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2202_ = 0;
v___x_2203_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2203_, v_tag_2202_};
return _res;
}
}
else
{
uint8_t v_tag_2204_; lean_object* v___x_2205_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2204_ = 0;
v___x_2205_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2205_, v_tag_2204_};
return _res;
}
}
else
{
uint8_t v_tag_2206_; lean_object* v___x_2207_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2206_ = 0;
v___x_2207_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2207_, v_tag_2206_};
return _res;
}
}
else
{
uint8_t v_tag_2208_; lean_object* v___x_2209_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2208_ = 0;
v___x_2209_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2209_, v_tag_2208_};
return _res;
}
}
else
{
uint8_t v_tag_2210_; lean_object* v___x_2211_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2210_ = 0;
v___x_2211_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2211_, v_tag_2210_};
return _res;
}
}
else
{
uint8_t v_tag_2212_; lean_object* v___x_2213_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2212_ = 0;
v___x_2213_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2213_, v_tag_2212_};
return _res;
}
}
else
{
uint8_t v_tag_2214_; lean_object* v___x_2215_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2214_ = 0;
v___x_2215_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2215_, v_tag_2214_};
return _res;
}
}
else
{
uint8_t v_tag_2216_; lean_object* v___x_2217_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2216_ = 0;
v___x_2217_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2217_, v_tag_2216_};
return _res;
}
}
else
{
uint8_t v_tag_2218_; lean_object* v___x_2219_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2218_ = 0;
v___x_2219_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2219_, v_tag_2218_};
return _res;
}
}
else
{
uint8_t v_tag_2220_; lean_object* v___x_2221_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2220_ = 0;
v___x_2221_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2221_, v_tag_2220_};
return _res;
}
}
else
{
uint8_t v_tag_2222_; lean_object* v___x_2223_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2222_ = 0;
v___x_2223_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2223_, v_tag_2222_};
return _res;
}
}
else
{
uint8_t v_tag_2224_; lean_object* v___x_2225_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2224_ = 0;
v___x_2225_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2225_, v_tag_2224_};
return _res;
}
}
else
{
uint8_t v_tag_2226_; lean_object* v___x_2227_; 
lean_dec(v_declName_2157_);
lean_dec(v___y_2154_);
v_tag_2226_ = 0;
v___x_2227_ = lean_box(v___x_2151_);
struct lean_results_1 _res = {v___x_2227_, v_tag_2226_};
return _res;
}
}
else
{
uint8_t v___x_2228_; uint8_t v_tag_2229_; lean_object* v___x_2230_; 
lean_dec_ref(v___x_2156_);
lean_dec(v___y_2154_);
v___x_2228_ = 0;
v_tag_2229_ = 0;
v___x_2230_ = lean_box(v___x_2228_);
struct lean_results_1 _res = {v___x_2230_, v_tag_2229_};
return _res;
}
}
else
{
uint8_t v_tag_2231_; 
v_tag_2231_ = 1;
struct lean_results_1 _res = {v___y_2154_, v_tag_2231_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatLitValue___boxed(lean_object* v_type_2232_, lean_object* v_n_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_){
_start:
{
lean_object* v_res_2239_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatLitValue(v_type_2232_, v_n_2233_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_);
v_res_2239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2239_, 0, _res.v0);
}
lean_dec(v_a_2237_);
lean_dec_ref(v_a_2236_);
lean_dec(v_a_2235_);
lean_dec_ref(v_a_2234_);
lean_dec_ref(v_n_2233_);
return v_res_2239_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isNegLitValue(lean_object* v_a_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_){
_start:
{
lean_object* v___y_2250_; uint8_t v___y_2251_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_a_2240_, v_a_2242_);
v___y_2250_ = _res.v0;
v___y_2251_ = _res.v1;
}
if (v___y_2251_ == 0)
{
lean_object* v___x_2252_; uint8_t v___x_2253_; 
v___x_2252_ = l_Lean_Expr_cleanupAnnotations(v___y_2250_);
lean_dec(v___y_2250_);
v___x_2253_ = l_Lean_Expr_isApp(v___x_2252_);
if (v___x_2253_ == 0)
{
lean_dec_ref(v___x_2252_);
goto v___jp_2246_;
}
else
{
lean_object* v___x_2254_; uint8_t v___x_2255_; 
v___x_2254_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2252_);
v___x_2255_ = l_Lean_Expr_isApp(v___x_2254_);
if (v___x_2255_ == 0)
{
lean_dec_ref(v___x_2254_);
lean_dec_ref(v___x_2252_);
goto v___jp_2246_;
}
else
{
lean_object* v___x_2256_; uint8_t v___x_2257_; 
v___x_2256_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2254_);
v___x_2257_ = l_Lean_Expr_isApp(v___x_2256_);
if (v___x_2257_ == 0)
{
lean_dec_ref(v___x_2256_);
lean_dec_ref(v___x_2254_);
lean_dec_ref(v___x_2252_);
goto v___jp_2246_;
}
else
{
lean_object* v_arg_2258_; lean_object* v_arg_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; uint8_t v___x_2262_; 
v_arg_2258_ = lean_ctor_get(v___x_2254_, 1);
lean_inc_ref(v_arg_2258_);
lean_dec_ref(v___x_2254_);
v_arg_2259_ = lean_ctor_get(v___x_2256_, 1);
lean_inc_ref(v_arg_2259_);
v___x_2260_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2256_);
lean_dec_ref(v___x_2256_);
v___x_2261_ = ((lean_object*)(l_Lean_Meta_getOfNatValue_x3f___closed__2));
v___x_2262_ = l_Lean_Expr_isConstOf(v___x_2260_, v___x_2261_);
if (v___x_2262_ == 0)
{
uint8_t v___x_2263_; 
v___x_2263_ = l_Lean_Expr_isApp(v___x_2260_);
if (v___x_2263_ == 0)
{
lean_dec_ref(v___x_2260_);
lean_dec_ref(v_arg_2259_);
lean_dec_ref(v_arg_2258_);
lean_dec_ref(v___x_2252_);
goto v___jp_2246_;
}
else
{
lean_object* v___x_2264_; uint8_t v___x_2265_; 
v___x_2264_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2260_);
lean_dec_ref(v___x_2260_);
v___x_2265_ = l_Lean_Expr_isApp(v___x_2264_);
if (v___x_2265_ == 0)
{
lean_dec_ref(v___x_2264_);
lean_dec_ref(v_arg_2259_);
lean_dec_ref(v_arg_2258_);
lean_dec_ref(v___x_2252_);
goto v___jp_2246_;
}
else
{
lean_object* v___x_2266_; lean_object* v___x_2267_; uint8_t v___x_2268_; 
v___x_2266_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2264_);
v___x_2267_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__4));
v___x_2268_ = l_Lean_Expr_isConstOf(v___x_2266_, v___x_2267_);
lean_dec_ref(v___x_2266_);
if (v___x_2268_ == 0)
{
lean_dec_ref(v___x_2264_);
lean_dec_ref(v_arg_2259_);
lean_dec_ref(v_arg_2258_);
lean_dec_ref(v___x_2252_);
goto v___jp_2246_;
}
else
{
lean_object* v_arg_2269_; lean_object* v_arg_2270_; lean_object* v___y_2271_; uint8_t v___y_2272_; 
v_arg_2269_ = lean_ctor_get(v___x_2252_, 1);
lean_inc_ref(v_arg_2269_);
lean_dec_ref(v___x_2252_);
v_arg_2270_ = lean_ctor_get(v___x_2264_, 1);
lean_inc_ref(v_arg_2270_);
lean_dec_ref(v___x_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitValue(v_arg_2270_, v_arg_2259_, v_arg_2258_, v_arg_2269_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_);
v___y_2271_ = _res.v0;
v___y_2272_ = _res.v1;
}
lean_dec_ref(v_arg_2269_);
lean_dec_ref(v_arg_2258_);
lean_dec_ref(v_arg_2259_);
struct lean_results_1 _res = {v___y_2271_, v___y_2272_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2273_; uint8_t v___x_2274_; 
lean_dec_ref(v___x_2260_);
lean_dec_ref(v___x_2252_);
v___x_2273_ = l_Lean_Expr_consumeMData(v_arg_2258_);
lean_dec_ref(v_arg_2258_);
v___x_2274_ = l_Lean_Expr_isRawNatLit(v___x_2273_);
lean_dec_ref(v___x_2273_);
if (v___x_2274_ == 0)
{
uint8_t v_tag_2275_; lean_object* v___x_2276_; 
lean_dec_ref(v_arg_2259_);
v_tag_2275_ = 0;
v___x_2276_ = lean_box(v___x_2274_);
struct lean_results_1 _res = {v___x_2276_, v_tag_2275_};
return _res;
}
else
{
lean_object* v___y_2277_; uint8_t v___y_2278_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_arg_2259_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_);
v___y_2277_ = _res.v0;
v___y_2278_ = _res.v1;
}
if (v___y_2278_ == 0)
{
lean_object* v___x_2279_; 
v___x_2279_ = l_Lean_Expr_getAppFn(v___y_2277_);
lean_dec(v___y_2277_);
if (lean_ptr_tag(v___x_2279_) == 4)
{
lean_object* v_declName_2280_; lean_object* v___x_2281_; uint8_t v___x_2282_; 
v_declName_2280_ = lean_ctor_get(v___x_2279_, 0);
lean_inc(v_declName_2280_);
lean_dec_ref_known(v___x_2279_, 2);
v___x_2281_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__1));
v___x_2282_ = lean_name_eq(v_declName_2280_, v___x_2281_);
if (v___x_2282_ == 0)
{
lean_object* v___x_2283_; uint8_t v___x_2284_; 
v___x_2283_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__1));
v___x_2284_ = lean_name_eq(v_declName_2280_, v___x_2283_);
if (v___x_2284_ == 0)
{
lean_object* v___x_2285_; uint8_t v___x_2286_; 
v___x_2285_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloatLit_x3f___closed__1));
v___x_2286_ = lean_name_eq(v_declName_2280_, v___x_2285_);
if (v___x_2286_ == 0)
{
lean_object* v___x_2287_; uint8_t v___x_2288_; 
v___x_2287_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getFloat32Lit_x3f___closed__1));
v___x_2288_ = lean_name_eq(v_declName_2280_, v___x_2287_);
if (v___x_2288_ == 0)
{
lean_object* v___x_2289_; uint8_t v___x_2290_; 
v___x_2289_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__12));
v___x_2290_ = lean_name_eq(v_declName_2280_, v___x_2289_);
if (v___x_2290_ == 0)
{
lean_object* v___x_2291_; uint8_t v___x_2292_; 
v___x_2291_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__10));
v___x_2292_ = lean_name_eq(v_declName_2280_, v___x_2291_);
if (v___x_2292_ == 0)
{
lean_object* v___x_2293_; uint8_t v___x_2294_; 
v___x_2293_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__8));
v___x_2294_ = lean_name_eq(v_declName_2280_, v___x_2293_);
if (v___x_2294_ == 0)
{
lean_object* v___x_2295_; uint8_t v___x_2296_; uint8_t v_tag_2297_; lean_object* v___x_2298_; 
v___x_2295_ = ((lean_object*)(l_Lean_Meta_getLitValueModulus_x3f___closed__6));
v___x_2296_ = lean_name_eq(v_declName_2280_, v___x_2295_);
lean_dec(v_declName_2280_);
v_tag_2297_ = 0;
v___x_2298_ = lean_box(v___x_2296_);
struct lean_results_1 _res = {v___x_2298_, v_tag_2297_};
return _res;
}
else
{
uint8_t v_tag_2299_; lean_object* v___x_2300_; 
lean_dec(v_declName_2280_);
v_tag_2299_ = 0;
v___x_2300_ = lean_box(v___x_2262_);
struct lean_results_1 _res = {v___x_2300_, v_tag_2299_};
return _res;
}
}
else
{
uint8_t v_tag_2301_; lean_object* v___x_2302_; 
lean_dec(v_declName_2280_);
v_tag_2301_ = 0;
v___x_2302_ = lean_box(v___x_2262_);
struct lean_results_1 _res = {v___x_2302_, v_tag_2301_};
return _res;
}
}
else
{
uint8_t v_tag_2303_; lean_object* v___x_2304_; 
lean_dec(v_declName_2280_);
v_tag_2303_ = 0;
v___x_2304_ = lean_box(v___x_2262_);
struct lean_results_1 _res = {v___x_2304_, v_tag_2303_};
return _res;
}
}
else
{
uint8_t v_tag_2305_; lean_object* v___x_2306_; 
lean_dec(v_declName_2280_);
v_tag_2305_ = 0;
v___x_2306_ = lean_box(v___x_2262_);
struct lean_results_1 _res = {v___x_2306_, v_tag_2305_};
return _res;
}
}
else
{
uint8_t v_tag_2307_; lean_object* v___x_2308_; 
lean_dec(v_declName_2280_);
v_tag_2307_ = 0;
v___x_2308_ = lean_box(v___x_2262_);
struct lean_results_1 _res = {v___x_2308_, v_tag_2307_};
return _res;
}
}
else
{
uint8_t v_tag_2309_; lean_object* v___x_2310_; 
lean_dec(v_declName_2280_);
v_tag_2309_ = 0;
v___x_2310_ = lean_box(v___x_2262_);
struct lean_results_1 _res = {v___x_2310_, v_tag_2309_};
return _res;
}
}
else
{
uint8_t v_tag_2311_; lean_object* v___x_2312_; 
lean_dec(v_declName_2280_);
v_tag_2311_ = 0;
v___x_2312_ = lean_box(v___x_2262_);
struct lean_results_1 _res = {v___x_2312_, v_tag_2311_};
return _res;
}
}
else
{
uint8_t v___x_2313_; uint8_t v_tag_2314_; lean_object* v___x_2315_; 
lean_dec_ref(v___x_2279_);
v___x_2313_ = 0;
v_tag_2314_ = 0;
v___x_2315_ = lean_box(v___x_2313_);
struct lean_results_1 _res = {v___x_2315_, v_tag_2314_};
return _res;
}
}
else
{
uint8_t v_tag_2316_; 
v_tag_2316_ = 1;
struct lean_results_1 _res = {v___y_2277_, v_tag_2316_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_2317_; 
v_tag_2317_ = 1;
struct lean_results_1 _res = {v___y_2250_, v_tag_2317_};
return _res;
}
v___jp_2246_:
{
uint8_t v___x_2247_; uint8_t v_tag_2248_; lean_object* v___x_2249_; 
v___x_2247_ = 0;
v_tag_2248_ = 0;
v___x_2249_ = lean_box(v___x_2247_);
struct lean_results_1 _res = {v___x_2249_, v_tag_2248_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isNegLitValue___boxed(lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_){
_start:
{
lean_object* v_res_2324_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isNegLitValue(v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
v_res_2324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2324_, 0, _res.v0);
}
lean_dec(v_a_2322_);
lean_dec_ref(v_a_2321_);
lean_dec(v_a_2320_);
lean_dec_ref(v_a_2319_);
return v_res_2324_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue_isRatOfNat(lean_object* v_e_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_){
_start:
{
lean_object* v___x_2335_; uint8_t v___x_2336_; 
v___x_2335_ = l_Lean_Expr_cleanupAnnotations(v_e_2325_);
v___x_2336_ = l_Lean_Expr_isApp(v___x_2335_);
if (v___x_2336_ == 0)
{
lean_dec_ref(v___x_2335_);
goto v___jp_2331_;
}
else
{
lean_object* v___x_2337_; uint8_t v___x_2338_; 
v___x_2337_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2335_);
lean_dec_ref(v___x_2335_);
v___x_2338_ = l_Lean_Expr_isApp(v___x_2337_);
if (v___x_2338_ == 0)
{
lean_dec_ref(v___x_2337_);
goto v___jp_2331_;
}
else
{
lean_object* v___x_2339_; uint8_t v___x_2340_; 
v___x_2339_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2337_);
v___x_2340_ = l_Lean_Expr_isApp(v___x_2339_);
if (v___x_2340_ == 0)
{
lean_dec_ref(v___x_2339_);
lean_dec_ref(v___x_2337_);
goto v___jp_2331_;
}
else
{
lean_object* v___x_2341_; lean_object* v___x_2342_; uint8_t v___x_2343_; 
v___x_2341_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2339_);
v___x_2342_ = ((lean_object*)(l_Lean_Meta_getOfNatValue_x3f___closed__2));
v___x_2343_ = l_Lean_Expr_isConstOf(v___x_2341_, v___x_2342_);
lean_dec_ref(v___x_2341_);
if (v___x_2343_ == 0)
{
lean_dec_ref(v___x_2339_);
lean_dec_ref(v___x_2337_);
goto v___jp_2331_;
}
else
{
lean_object* v_arg_2344_; lean_object* v___x_2345_; uint8_t v___x_2346_; 
v_arg_2344_ = lean_ctor_get(v___x_2337_, 1);
lean_inc_ref(v_arg_2344_);
lean_dec_ref(v___x_2337_);
v___x_2345_ = l_Lean_Expr_consumeMData(v_arg_2344_);
lean_dec_ref(v_arg_2344_);
v___x_2346_ = l_Lean_Expr_isRawNatLit(v___x_2345_);
lean_dec_ref(v___x_2345_);
if (v___x_2346_ == 0)
{
uint8_t v_tag_2347_; lean_object* v___x_2348_; 
lean_dec_ref(v___x_2339_);
v_tag_2347_ = 0;
v___x_2348_ = lean_box(v___x_2346_);
struct lean_results_1 _res = {v___x_2348_, v_tag_2347_};
return _res;
}
else
{
lean_object* v_arg_2349_; lean_object* v___y_2350_; uint8_t v___y_2351_; 
v_arg_2349_ = lean_ctor_get(v___x_2339_, 1);
lean_inc_ref(v_arg_2349_);
lean_dec_ref(v___x_2339_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_arg_2349_, v_a_2326_, v_a_2327_, v_a_2328_, v_a_2329_);
v___y_2350_ = _res.v0;
v___y_2351_ = _res.v1;
}
if (v___y_2351_ == 0)
{
lean_object* v___x_2352_; lean_object* v___x_2353_; uint8_t v___x_2354_; uint8_t v_tag_2355_; lean_object* v___x_2356_; 
v___x_2352_ = l_Lean_Expr_getAppFn(v___y_2350_);
lean_dec(v___y_2350_);
v___x_2353_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__1));
v___x_2354_ = l_Lean_Expr_isConstOf(v___x_2352_, v___x_2353_);
lean_dec_ref(v___x_2352_);
v_tag_2355_ = 0;
v___x_2356_ = lean_box(v___x_2354_);
struct lean_results_1 _res = {v___x_2356_, v_tag_2355_};
return _res;
}
else
{
uint8_t v_tag_2357_; 
v_tag_2357_ = 1;
struct lean_results_1 _res = {v___y_2350_, v_tag_2357_};
return _res;
}
}
}
}
}
}
v___jp_2331_:
{
uint8_t v___x_2332_; uint8_t v_tag_2333_; lean_object* v___x_2334_; 
v___x_2332_ = 0;
v_tag_2333_ = 0;
v___x_2334_ = lean_box(v___x_2332_);
struct lean_results_1 _res = {v___x_2334_, v_tag_2333_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue_isRatOfNat___boxed(lean_object* v_e_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_, lean_object* v_a_2362_, lean_object* v_a_2363_){
_start:
{
lean_object* v_res_2364_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue_isRatOfNat(v_e_2358_, v_a_2359_, v_a_2360_, v_a_2361_, v_a_2362_);
v_res_2364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2364_, 0, _res.v0);
}
lean_dec(v_a_2362_);
lean_dec_ref(v_a_2361_);
lean_dec(v_a_2360_);
lean_dec_ref(v_a_2359_);
lean_dec_ref(v_e_2358_);
return v_res_2364_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue(lean_object* v_a_2365_, lean_object* v_b_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_){
_start:
{
lean_object* v___y_2373_; lean_object* v___x_2379_; uint8_t v___x_2380_; 
v___x_2379_ = l_Lean_Expr_cleanupAnnotations(v_a_2365_);
v___x_2380_ = l_Lean_Expr_isApp(v___x_2379_);
if (v___x_2380_ == 0)
{
lean_dec_ref(v___x_2379_);
v___y_2373_ = v_a_2365_;
goto v___jp_2372_;
}
else
{
lean_object* v___x_2381_; uint8_t v___x_2382_; 
v___x_2381_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2379_);
v___x_2382_ = l_Lean_Expr_isApp(v___x_2381_);
if (v___x_2382_ == 0)
{
lean_dec_ref(v___x_2381_);
lean_dec_ref(v___x_2379_);
v___y_2373_ = v_a_2365_;
goto v___jp_2372_;
}
else
{
lean_object* v___x_2383_; uint8_t v___x_2384_; 
v___x_2383_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2381_);
lean_dec_ref(v___x_2381_);
v___x_2384_ = l_Lean_Expr_isApp(v___x_2383_);
if (v___x_2384_ == 0)
{
lean_dec_ref(v___x_2383_);
lean_dec_ref(v___x_2379_);
v___y_2373_ = v_a_2365_;
goto v___jp_2372_;
}
else
{
lean_object* v___x_2385_; lean_object* v___x_2386_; uint8_t v___x_2387_; 
v___x_2385_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2383_);
lean_dec_ref(v___x_2383_);
v___x_2386_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__4));
v___x_2387_ = l_Lean_Expr_isConstOf(v___x_2385_, v___x_2386_);
lean_dec_ref(v___x_2385_);
if (v___x_2387_ == 0)
{
lean_dec_ref(v___x_2379_);
v___y_2373_ = v_a_2365_;
goto v___jp_2372_;
}
else
{
lean_object* v_arg_2388_; 
lean_dec_ref(v_a_2365_);
v_arg_2388_ = lean_ctor_get(v___x_2379_, 1);
lean_inc_ref(v_arg_2388_);
lean_dec_ref(v___x_2379_);
v___y_2373_ = v_arg_2388_;
goto v___jp_2372_;
}
}
}
}
v___jp_2372_:
{
lean_object* v___y_2374_; uint8_t v___y_2375_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue_isRatOfNat(v___y_2373_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2374_ = _res.v0;
v___y_2375_ = _res.v1;
}
lean_dec_ref(v___y_2373_);
if (v___y_2375_ == 0)
{
uint8_t v___x_2376_; 
v___x_2376_ = lean_unbox(v___y_2374_);
if (v___x_2376_ == 0)
{
struct lean_results_1 _res = {v___y_2374_, v___y_2375_};
return _res;
}
else
{
lean_dec(v___y_2374_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue_isRatOfNat(v_b_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
}
}
else
{
struct lean_results_1 _res = {v___y_2374_, v___y_2375_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue___boxed(lean_object* v_a_2389_, lean_object* v_b_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_, lean_object* v_a_2393_, lean_object* v_a_2394_, lean_object* v_a_2395_){
_start:
{
lean_object* v_res_2396_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue(v_a_2389_, v_b_2390_, v_a_2391_, v_a_2392_, v_a_2393_, v_a_2394_);
v_res_2396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2396_, 0, _res.v0);
}
lean_dec(v_a_2394_);
lean_dec_ref(v_a_2393_);
lean_dec(v_a_2392_);
lean_dec_ref(v_a_2391_);
lean_dec_ref(v_b_2390_);
return v_res_2396_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isLitValue(lean_object* v_e_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_){
_start:
{
lean_object* v_w_2404_; lean_object* v_v_2405_; lean_object* v___y_2406_; lean_object* v___y_2407_; lean_object* v___y_2408_; lean_object* v___y_2409_; lean_object* v___y_2415_; uint8_t v___y_2416_; lean_object* v___y_2418_; lean_object* v___y_2419_; lean_object* v___y_2420_; lean_object* v___y_2421_; lean_object* v___y_2485_; lean_object* v___y_2486_; lean_object* v___y_2487_; lean_object* v___y_2488_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___redArg(v_e_2397_, v_a_2399_);
v___y_2415_ = _res.v0;
v___y_2416_ = _res.v1;
}
if (lean_obj_tag(v___y_2415_) == 9)
{
lean_object* v_a_2493_; 
v_a_2493_ = lean_ctor_get(v___y_2415_, 0);
if (lean_ptr_tag(v_a_2493_) == 1)
{
uint8_t v___x_2494_; uint8_t v_tag_2495_; lean_object* v___x_2496_; 
lean_dec_ref_known(v___y_2415_, 1);
v___x_2494_ = 1;
v_tag_2495_ = 0;
v___x_2496_ = lean_box(v___x_2494_);
struct lean_results_1 _res = {v___x_2496_, v_tag_2495_};
return _res;
}
else
{
v___y_2485_ = v_a_2398_;
v___y_2486_ = v_a_2399_;
v___y_2487_ = v_a_2400_;
v___y_2488_ = v_a_2401_;
goto v___jp_2484_;
}
}
else
{
v___y_2485_ = v_a_2398_;
v___y_2486_ = v_a_2399_;
v___y_2487_ = v_a_2400_;
v___y_2488_ = v_a_2401_;
goto v___jp_2484_;
}
v___jp_2403_:
{
lean_object* v___y_2410_; uint8_t v___y_2411_; 
{
struct lean_results_1 _res = l_Lean_Meta_isNatValue(v_w_2404_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_);
v___y_2410_ = _res.v0;
v___y_2411_ = _res.v1;
}
lean_dec_ref(v_w_2404_);
if (v___y_2411_ == 0)
{
uint8_t v___x_2412_; 
v___x_2412_ = lean_unbox(v___y_2410_);
if (v___x_2412_ == 0)
{
lean_dec_ref(v_v_2405_);
struct lean_results_1 _res = {v___y_2410_, v___y_2411_};
return _res;
}
else
{
lean_object* v___y_2413_; uint8_t v___y_2414_; 
lean_dec(v___y_2410_);
{
struct lean_results_1 _res = l_Lean_Meta_isNatValue(v_v_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_);
v___y_2413_ = _res.v0;
v___y_2414_ = _res.v1;
}
lean_dec_ref(v_v_2405_);
struct lean_results_1 _res = {v___y_2413_, v___y_2414_};
return _res;
}
}
else
{
lean_dec_ref(v_v_2405_);
struct lean_results_1 _res = {v___y_2410_, v___y_2411_};
return _res;
}
}
v___jp_2417_:
{
lean_object* v___x_2422_; uint8_t v___x_2423_; 
v___x_2422_ = l_Lean_Expr_consumeMData(v___y_2415_);
v___x_2423_ = l_Lean_Expr_isRawNatLit(v___x_2422_);
lean_dec_ref(v___x_2422_);
if (v___x_2423_ == 0)
{
lean_object* v___y_2424_; uint8_t v___y_2425_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v___y_2415_, v___y_2419_);
v___y_2424_ = _res.v0;
v___y_2425_ = _res.v1;
}
if (v___y_2425_ == 0)
{
lean_object* v___x_2426_; uint8_t v___x_2427_; 
v___x_2426_ = l_Lean_Expr_cleanupAnnotations(v___y_2424_);
lean_dec(v___y_2424_);
v___x_2427_ = l_Lean_Expr_isApp(v___x_2426_);
if (v___x_2427_ == 0)
{
uint8_t v_tag_2428_; lean_object* v___x_2429_; 
lean_dec_ref(v___x_2426_);
v_tag_2428_ = 0;
v___x_2429_ = lean_box(v___x_2423_);
struct lean_results_1 _res = {v___x_2429_, v_tag_2428_};
return _res;
}
else
{
lean_object* v_arg_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; uint8_t v___x_2433_; 
v_arg_2430_ = lean_ctor_get(v___x_2426_, 1);
lean_inc_ref(v_arg_2430_);
v___x_2431_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2426_);
lean_dec_ref(v___x_2426_);
v___x_2432_ = ((lean_object*)(l_Lean_Meta_getCharValue_x3f___closed__1));
v___x_2433_ = l_Lean_Expr_isConstOf(v___x_2431_, v___x_2432_);
if (v___x_2433_ == 0)
{
uint8_t v___x_2434_; 
v___x_2434_ = l_Lean_Expr_isApp(v___x_2431_);
if (v___x_2434_ == 0)
{
uint8_t v_tag_2435_; lean_object* v___x_2436_; 
lean_dec_ref(v___x_2431_);
lean_dec_ref(v_arg_2430_);
v_tag_2435_ = 0;
v___x_2436_ = lean_box(v___x_2423_);
struct lean_results_1 _res = {v___x_2436_, v_tag_2435_};
return _res;
}
else
{
lean_object* v_arg_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; uint8_t v___x_2440_; 
v_arg_2437_ = lean_ctor_get(v___x_2431_, 1);
lean_inc_ref(v_arg_2437_);
v___x_2438_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2431_);
lean_dec_ref(v___x_2431_);
v___x_2439_ = ((lean_object*)(l_Lean_Meta_getBitVecValue_x3f___closed__2));
v___x_2440_ = l_Lean_Expr_isConstOf(v___x_2438_, v___x_2439_);
if (v___x_2440_ == 0)
{
uint8_t v___x_2441_; 
v___x_2441_ = l_Lean_Expr_isApp(v___x_2438_);
if (v___x_2441_ == 0)
{
uint8_t v_tag_2442_; lean_object* v___x_2443_; 
lean_dec_ref(v___x_2438_);
lean_dec_ref(v_arg_2437_);
lean_dec_ref(v_arg_2430_);
v_tag_2442_ = 0;
v___x_2443_ = lean_box(v___x_2423_);
struct lean_results_1 _res = {v___x_2443_, v_tag_2442_};
return _res;
}
else
{
lean_object* v_arg_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; uint8_t v___x_2447_; 
v_arg_2444_ = lean_ctor_get(v___x_2438_, 1);
lean_inc_ref(v_arg_2444_);
v___x_2445_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2438_);
lean_dec_ref(v___x_2438_);
v___x_2446_ = ((lean_object*)(l_Lean_Meta_getBitVecValue_x3f___closed__4));
v___x_2447_ = l_Lean_Expr_isConstOf(v___x_2445_, v___x_2446_);
if (v___x_2447_ == 0)
{
lean_object* v___x_2448_; uint8_t v___x_2449_; 
v___x_2448_ = ((lean_object*)(l_Lean_Meta_getIntValue_x3f___closed__4));
v___x_2449_ = l_Lean_Expr_isConstOf(v___x_2445_, v___x_2448_);
if (v___x_2449_ == 0)
{
lean_object* v___x_2450_; uint8_t v___x_2451_; 
v___x_2450_ = ((lean_object*)(l_Lean_Meta_getOfNatValue_x3f___closed__2));
v___x_2451_ = l_Lean_Expr_isConstOf(v___x_2445_, v___x_2450_);
if (v___x_2451_ == 0)
{
uint8_t v___x_2452_; 
v___x_2452_ = l_Lean_Expr_isApp(v___x_2445_);
if (v___x_2452_ == 0)
{
uint8_t v_tag_2453_; lean_object* v___x_2454_; 
lean_dec_ref(v___x_2445_);
lean_dec_ref(v_arg_2444_);
lean_dec_ref(v_arg_2437_);
lean_dec_ref(v_arg_2430_);
v_tag_2453_ = 0;
v___x_2454_ = lean_box(v___x_2423_);
struct lean_results_1 _res = {v___x_2454_, v_tag_2453_};
return _res;
}
else
{
lean_object* v___x_2455_; uint8_t v___x_2456_; 
v___x_2455_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2445_);
lean_dec_ref(v___x_2445_);
v___x_2456_ = l_Lean_Expr_isApp(v___x_2455_);
if (v___x_2456_ == 0)
{
uint8_t v_tag_2457_; lean_object* v___x_2458_; 
lean_dec_ref(v___x_2455_);
lean_dec_ref(v_arg_2444_);
lean_dec_ref(v_arg_2437_);
lean_dec_ref(v_arg_2430_);
v_tag_2457_ = 0;
v___x_2458_ = lean_box(v___x_2423_);
struct lean_results_1 _res = {v___x_2458_, v_tag_2457_};
return _res;
}
else
{
lean_object* v___x_2459_; lean_object* v___x_2460_; uint8_t v___x_2461_; 
v___x_2459_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2455_);
v___x_2460_ = ((lean_object*)(l___private_Lean_Meta_LitValues_0__Lean_Meta_getRatLit_x3f___closed__4));
v___x_2461_ = l_Lean_Expr_isConstOf(v___x_2459_, v___x_2460_);
if (v___x_2461_ == 0)
{
uint8_t v___x_2462_; 
lean_dec_ref(v___x_2455_);
lean_dec_ref(v_arg_2444_);
v___x_2462_ = l_Lean_Expr_isApp(v___x_2459_);
if (v___x_2462_ == 0)
{
uint8_t v_tag_2463_; lean_object* v___x_2464_; 
lean_dec_ref(v___x_2459_);
lean_dec_ref(v_arg_2437_);
lean_dec_ref(v_arg_2430_);
v_tag_2463_ = 0;
v___x_2464_ = lean_box(v___x_2423_);
struct lean_results_1 _res = {v___x_2464_, v_tag_2463_};
return _res;
}
else
{
lean_object* v___x_2465_; lean_object* v___x_2466_; uint8_t v___x_2467_; 
v___x_2465_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2459_);
lean_dec_ref(v___x_2459_);
v___x_2466_ = ((lean_object*)(l_Lean_Meta_getRatValue_x3f___closed__2));
v___x_2467_ = l_Lean_Expr_isConstOf(v___x_2465_, v___x_2466_);
lean_dec_ref(v___x_2465_);
if (v___x_2467_ == 0)
{
uint8_t v_tag_2468_; lean_object* v___x_2469_; 
lean_dec_ref(v_arg_2437_);
lean_dec_ref(v_arg_2430_);
v_tag_2468_ = 0;
v___x_2469_ = lean_box(v___x_2423_);
struct lean_results_1 _res = {v___x_2469_, v_tag_2468_};
return _res;
}
else
{
lean_object* v___y_2470_; uint8_t v___y_2471_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isRatDivLitValue(v_arg_2437_, v_arg_2430_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
v___y_2470_ = _res.v0;
v___y_2471_ = _res.v1;
}
lean_dec_ref(v_arg_2430_);
struct lean_results_1 _res = {v___y_2470_, v___y_2471_};
return _res;
}
}
}
else
{
lean_object* v_arg_2472_; lean_object* v___y_2473_; uint8_t v___y_2474_; 
lean_dec_ref(v___x_2459_);
v_arg_2472_ = lean_ctor_get(v___x_2455_, 1);
lean_inc_ref(v_arg_2472_);
lean_dec_ref(v___x_2455_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfScientificLitValue(v_arg_2472_, v_arg_2444_, v_arg_2437_, v_arg_2430_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
v___y_2473_ = _res.v0;
v___y_2474_ = _res.v1;
}
lean_dec_ref(v_arg_2430_);
lean_dec_ref(v_arg_2437_);
lean_dec_ref(v_arg_2444_);
struct lean_results_1 _res = {v___y_2473_, v___y_2474_};
return _res;
}
}
}
}
else
{
lean_object* v___y_2475_; uint8_t v___y_2476_; 
lean_dec_ref(v___x_2445_);
lean_dec_ref(v_arg_2430_);
{
struct lean_results_1 _res = l___private_Lean_Meta_LitValues_0__Lean_Meta_isOfNatLitValue(v_arg_2444_, v_arg_2437_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
v___y_2475_ = _res.v0;
v___y_2476_ = _res.v1;
}
lean_dec_ref(v_arg_2437_);
struct lean_results_1 _res = {v___y_2475_, v___y_2476_};
return _res;
}
}
else
{
lean_dec_ref(v___x_2445_);
lean_dec_ref(v_arg_2444_);
lean_dec_ref(v_arg_2437_);
return l___private_Lean_Meta_LitValues_0__Lean_Meta_isNegLitValue(v_arg_2430_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
}
}
else
{
lean_dec_ref(v___x_2445_);
lean_dec_ref(v_arg_2430_);
v_w_2404_ = v_arg_2444_;
v_v_2405_ = v_arg_2437_;
v___y_2406_ = v___y_2418_;
v___y_2407_ = v___y_2419_;
v___y_2408_ = v___y_2420_;
v___y_2409_ = v___y_2421_;
goto v___jp_2403_;
}
}
}
else
{
lean_dec_ref(v___x_2438_);
v_w_2404_ = v_arg_2437_;
v_v_2405_ = v_arg_2430_;
v___y_2406_ = v___y_2418_;
v___y_2407_ = v___y_2419_;
v___y_2408_ = v___y_2420_;
v___y_2409_ = v___y_2421_;
goto v___jp_2403_;
}
}
}
else
{
lean_object* v___y_2479_; uint8_t v___y_2480_; 
lean_dec_ref(v___x_2431_);
{
struct lean_results_1 _res = l_Lean_Meta_isNatValue(v_arg_2430_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
v___y_2479_ = _res.v0;
v___y_2480_ = _res.v1;
}
lean_dec_ref(v_arg_2430_);
struct lean_results_1 _res = {v___y_2479_, v___y_2480_};
return _res;
}
}
}
else
{
uint8_t v_tag_2481_; 
v_tag_2481_ = 1;
struct lean_results_1 _res = {v___y_2424_, v_tag_2481_};
return _res;
}
}
else
{
uint8_t v_tag_2482_; lean_object* v___x_2483_; 
lean_dec(v___y_2415_);
v_tag_2482_ = 0;
v___x_2483_ = lean_box(v___x_2423_);
struct lean_results_1 _res = {v___x_2483_, v_tag_2482_};
return _res;
}
}
v___jp_2484_:
{
if (lean_obj_tag(v___y_2415_) == 9)
{
lean_object* v_a_2489_; 
v_a_2489_ = lean_ctor_get(v___y_2415_, 0);
if (lean_ptr_tag(v_a_2489_) == 2)
{
uint8_t v___x_2490_; uint8_t v_tag_2491_; lean_object* v___x_2492_; 
lean_dec_ref_known(v___y_2415_, 1);
v___x_2490_ = 1;
v_tag_2491_ = 0;
v___x_2492_ = lean_box(v___x_2490_);
struct lean_results_1 _res = {v___x_2492_, v_tag_2491_};
return _res;
}
else
{
v___y_2418_ = v___y_2485_;
v___y_2419_ = v___y_2486_;
v___y_2420_ = v___y_2487_;
v___y_2421_ = v___y_2488_;
goto v___jp_2417_;
}
}
else
{
v___y_2418_ = v___y_2485_;
v___y_2419_ = v___y_2486_;
v___y_2420_ = v___y_2487_;
v___y_2421_ = v___y_2488_;
goto v___jp_2417_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isLitValue___boxed(lean_object* v_e_2497_, lean_object* v_a_2498_, lean_object* v_a_2499_, lean_object* v_a_2500_, lean_object* v_a_2501_, lean_object* v_a_2502_){
_start:
{
lean_object* v_res_2503_; 
{
struct lean_results_1 _res = l_Lean_Meta_isLitValue(v_e_2497_, v_a_2498_, v_a_2499_, v_a_2500_, v_a_2501_);
v_res_2503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2503_, 0, _res.v0);
}
lean_dec(v_a_2501_);
lean_dec_ref(v_a_2500_);
lean_dec(v_a_2499_);
lean_dec_ref(v_a_2498_);
return v_res_2503_;
}
}
static lean_object* _init_l_Lean_Meta_litToCtor___closed__2(void){
_start:
{
lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2508_ = lean_box(0);
v___x_2509_ = ((lean_object*)(l_Lean_Meta_litToCtor___closed__1));
v___x_2510_ = l_Lean_mkConst(v___x_2509_, v___x_2508_);
return v___x_2510_;
}
}
static lean_object* _init_l_Lean_Meta_litToCtor___closed__5(void){
_start:
{
lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; 
v___x_2515_ = lean_box(0);
v___x_2516_ = ((lean_object*)(l_Lean_Meta_litToCtor___closed__4));
v___x_2517_ = l_Lean_mkConst(v___x_2516_, v___x_2515_);
return v___x_2517_;
}
}
static lean_object* _init_l_Lean_Meta_litToCtor___closed__7(void){
_start:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; 
v___x_2521_ = lean_box(0);
v___x_2522_ = ((lean_object*)(l_Lean_Meta_litToCtor___closed__6));
v___x_2523_ = l_Lean_mkConst(v___x_2522_, v___x_2521_);
return v___x_2523_;
}
}
static lean_object* _init_l_Lean_Meta_litToCtor___closed__10(void){
_start:
{
lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; 
v___x_2528_ = lean_box(0);
v___x_2529_ = ((lean_object*)(l_Lean_Meta_litToCtor___closed__9));
v___x_2530_ = l_Lean_mkConst(v___x_2529_, v___x_2528_);
return v___x_2530_;
}
}
static lean_object* _init_l_Lean_Meta_litToCtor___closed__11(void){
_start:
{
lean_object* v___x_2531_; lean_object* v___x_2532_; 
v___x_2531_ = lean_unsigned_to_nat(1u);
v___x_2532_ = lean_nat_to_int(v___x_2531_);
return v___x_2532_;
}
}
static lean_object* _init_l_Lean_Meta_litToCtor___closed__15(void){
_start:
{
lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; 
v___x_2538_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__2, &l_Lean_Meta_normLitValue___closed__2_once, _init_l_Lean_Meta_normLitValue___closed__2);
v___x_2539_ = ((lean_object*)(l_Lean_Meta_litToCtor___closed__14));
v___x_2540_ = l_Lean_mkConst(v___x_2539_, v___x_2538_);
return v___x_2540_;
}
}
static lean_object* _init_l_Lean_Meta_litToCtor___closed__16(void){
_start:
{
lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; 
v___x_2541_ = lean_box(0);
v___x_2542_ = ((lean_object*)(l_Lean_Meta_getNatValue_x3f___closed__1));
v___x_2543_ = l_Lean_mkConst(v___x_2542_, v___x_2541_);
return v___x_2543_;
}
}
static lean_object* _init_l_Lean_Meta_litToCtor___closed__19(void){
_start:
{
lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; 
v___x_2547_ = lean_box(0);
v___x_2548_ = ((lean_object*)(l_Lean_Meta_litToCtor___closed__18));
v___x_2549_ = l_Lean_mkConst(v___x_2548_, v___x_2547_);
return v___x_2549_;
}
}
static lean_object* _init_l_Lean_Meta_litToCtor___closed__22(void){
_start:
{
lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; 
v___x_2553_ = lean_box(0);
v___x_2554_ = ((lean_object*)(l_Lean_Meta_litToCtor___closed__21));
v___x_2555_ = l_Lean_mkConst(v___x_2554_, v___x_2553_);
return v___x_2555_;
}
}
static lean_object* _init_l_Lean_Meta_litToCtor___closed__25(void){
_start:
{
lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; 
v___x_2560_ = lean_box(0);
v___x_2561_ = ((lean_object*)(l_Lean_Meta_litToCtor___closed__24));
v___x_2562_ = l_Lean_mkConst(v___x_2561_, v___x_2560_);
return v___x_2562_;
}
}
static lean_object* _init_l_Lean_Meta_litToCtor___closed__28(void){
_start:
{
lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; 
v___x_2567_ = lean_box(0);
v___x_2568_ = ((lean_object*)(l_Lean_Meta_litToCtor___closed__27));
v___x_2569_ = l_Lean_mkConst(v___x_2568_, v___x_2567_);
return v___x_2569_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_litToCtor(lean_object* v_e_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_){
_start:
{
lean_object* v___y_2576_; uint8_t v___y_2577_; lean_object* v___y_2578_; uint8_t v___y_2579_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___redArg(v_e_2570_, v_a_2572_);
v___y_2576_ = _res.v0;
v___y_2577_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___y_2576_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_);
v___y_2578_ = _res.v0;
v___y_2579_ = _res.v1;
}
if (v___y_2579_ == 0)
{
if (lean_obj_tag(v___y_2578_) == 1)
{
lean_object* v_val_2580_; lean_object* v___x_2581_; uint8_t v___x_2582_; 
lean_dec(v___y_2576_);
v_val_2580_ = lean_ctor_get(v___y_2578_, 0);
lean_inc(v_val_2580_);
lean_dec_ref_known(v___y_2578_, 1);
v___x_2581_ = lean_unsigned_to_nat(0u);
v___x_2582_ = lean_nat_dec_eq(v_val_2580_, v___x_2581_);
if (v___x_2582_ == 0)
{
lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; uint8_t v_tag_2588_; 
v___x_2583_ = lean_obj_once(&l_Lean_Meta_litToCtor___closed__2, &l_Lean_Meta_litToCtor___closed__2_once, _init_l_Lean_Meta_litToCtor___closed__2);
v___x_2584_ = lean_unsigned_to_nat(1u);
v___x_2585_ = lean_nat_sub(v_val_2580_, v___x_2584_);
lean_dec(v_val_2580_);
v___x_2586_ = l_Lean_mkNatLit(v___x_2585_);
v___x_2587_ = l_Lean_Expr_app___override(v___x_2583_, v___x_2586_);
v_tag_2588_ = 0;
struct lean_results_1 _res = {v___x_2587_, v_tag_2588_};
return _res;
}
else
{
lean_object* v___x_2589_; uint8_t v_tag_2590_; 
lean_dec(v_val_2580_);
v___x_2589_ = lean_obj_once(&l_Lean_Meta_litToCtor___closed__5, &l_Lean_Meta_litToCtor___closed__5_once, _init_l_Lean_Meta_litToCtor___closed__5);
v_tag_2590_ = 0;
struct lean_results_1 _res = {v___x_2589_, v_tag_2590_};
return _res;
}
}
else
{
lean_object* v___y_2591_; uint8_t v___y_2592_; 
lean_dec(v___y_2578_);
lean_inc(v___y_2576_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v___y_2576_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_);
v___y_2591_ = _res.v0;
v___y_2592_ = _res.v1;
}
if (v___y_2592_ == 0)
{
if (lean_obj_tag(v___y_2591_) == 1)
{
lean_object* v_val_2593_; lean_object* v___x_2594_; uint8_t v___x_2595_; 
lean_dec(v___y_2576_);
v_val_2593_ = lean_ctor_get(v___y_2591_, 0);
lean_inc(v_val_2593_);
lean_dec_ref_known(v___y_2591_, 1);
v___x_2594_ = lean_obj_once(&l_Lean_Meta_normLitValue___closed__0, &l_Lean_Meta_normLitValue___closed__0_once, _init_l_Lean_Meta_normLitValue___closed__0);
v___x_2595_ = lean_int_dec_lt(v_val_2593_, v___x_2594_);
if (v___x_2595_ == 0)
{
lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; uint8_t v_tag_2600_; 
v___x_2596_ = lean_obj_once(&l_Lean_Meta_litToCtor___closed__7, &l_Lean_Meta_litToCtor___closed__7_once, _init_l_Lean_Meta_litToCtor___closed__7);
v___x_2597_ = l_Int_toNat(v_val_2593_);
lean_dec(v_val_2593_);
v___x_2598_ = l_Lean_mkNatLit(v___x_2597_);
v___x_2599_ = l_Lean_Expr_app___override(v___x_2596_, v___x_2598_);
v_tag_2600_ = 0;
struct lean_results_1 _res = {v___x_2599_, v_tag_2600_};
return _res;
}
else
{
lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; uint8_t v_tag_2608_; 
v___x_2601_ = lean_obj_once(&l_Lean_Meta_litToCtor___closed__10, &l_Lean_Meta_litToCtor___closed__10_once, _init_l_Lean_Meta_litToCtor___closed__10);
v___x_2602_ = lean_obj_once(&l_Lean_Meta_litToCtor___closed__11, &l_Lean_Meta_litToCtor___closed__11_once, _init_l_Lean_Meta_litToCtor___closed__11);
v___x_2603_ = lean_int_add(v_val_2593_, v___x_2602_);
lean_dec(v_val_2593_);
v___x_2604_ = lean_int_neg(v___x_2603_);
lean_dec(v___x_2603_);
v___x_2605_ = l_Int_toNat(v___x_2604_);
lean_dec(v___x_2604_);
v___x_2606_ = l_Lean_mkNatLit(v___x_2605_);
v___x_2607_ = l_Lean_Expr_app___override(v___x_2601_, v___x_2606_);
v_tag_2608_ = 0;
struct lean_results_1 _res = {v___x_2607_, v_tag_2608_};
return _res;
}
}
else
{
lean_object* v___y_2609_; uint8_t v___y_2610_; 
lean_dec(v___y_2591_);
lean_inc(v___y_2576_);
{
struct lean_results_1 _res = l_Lean_Meta_getFinValue_x3f(v___y_2576_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_);
v___y_2609_ = _res.v0;
v___y_2610_ = _res.v1;
}
if (v___y_2610_ == 0)
{
if (lean_obj_tag(v___y_2609_) == 1)
{
lean_object* v_val_2611_; lean_object* v_fst_2612_; lean_object* v_snd_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; uint8_t v_tag_2627_; 
lean_dec(v___y_2576_);
v_val_2611_ = lean_ctor_get(v___y_2609_, 0);
lean_inc(v_val_2611_);
lean_dec_ref_known(v___y_2609_, 1);
v_fst_2612_ = lean_ctor_get(v_val_2611_, 0);
lean_inc(v_fst_2612_);
v_snd_2613_ = lean_ctor_get(v_val_2611_, 1);
lean_inc(v_snd_2613_);
lean_dec(v_val_2611_);
v___x_2614_ = l_Lean_mkNatLit(v_snd_2613_);
v___x_2615_ = l_Lean_mkNatLit(v_fst_2612_);
v___x_2616_ = lean_obj_once(&l_Lean_Meta_litToCtor___closed__15, &l_Lean_Meta_litToCtor___closed__15_once, _init_l_Lean_Meta_litToCtor___closed__15);
v___x_2617_ = lean_obj_once(&l_Lean_Meta_litToCtor___closed__16, &l_Lean_Meta_litToCtor___closed__16_once, _init_l_Lean_Meta_litToCtor___closed__16);
v___x_2618_ = lean_obj_once(&l_Lean_Meta_litToCtor___closed__19, &l_Lean_Meta_litToCtor___closed__19_once, _init_l_Lean_Meta_litToCtor___closed__19);
lean_inc_ref_n(v___x_2615_, 2);
lean_inc_ref_n(v___x_2614_, 2);
v___x_2619_ = l_Lean_mkApp4(v___x_2616_, v___x_2617_, v___x_2618_, v___x_2614_, v___x_2615_);
v___x_2620_ = lean_obj_once(&l_Lean_Meta_litToCtor___closed__22, &l_Lean_Meta_litToCtor___closed__22_once, _init_l_Lean_Meta_litToCtor___closed__22);
v___x_2621_ = lean_obj_once(&l_Lean_Meta_litToCtor___closed__25, &l_Lean_Meta_litToCtor___closed__25_once, _init_l_Lean_Meta_litToCtor___closed__25);
v___x_2622_ = l_Lean_mkAppB(v___x_2621_, v___x_2614_, v___x_2615_);
v___x_2623_ = l_Lean_eagerReflBoolTrue;
v___x_2624_ = l_Lean_mkApp3(v___x_2620_, v___x_2619_, v___x_2622_, v___x_2623_);
v___x_2625_ = lean_obj_once(&l_Lean_Meta_litToCtor___closed__28, &l_Lean_Meta_litToCtor___closed__28_once, _init_l_Lean_Meta_litToCtor___closed__28);
v___x_2626_ = l_Lean_mkApp3(v___x_2625_, v___x_2615_, v___x_2614_, v___x_2624_);
v_tag_2627_ = 0;
struct lean_results_1 _res = {v___x_2626_, v_tag_2627_};
return _res;
}
else
{
uint8_t v_tag_2628_; 
lean_dec(v___y_2609_);
v_tag_2628_ = 0;
struct lean_results_1 _res = {v___y_2576_, v_tag_2628_};
return _res;
}
}
else
{
uint8_t v_tag_2629_; 
lean_dec(v___y_2576_);
v_tag_2629_ = 1;
struct lean_results_1 _res = {v___y_2609_, v_tag_2629_};
return _res;
}
}
}
else
{
uint8_t v_tag_2630_; 
lean_dec(v___y_2576_);
v_tag_2630_ = 1;
struct lean_results_1 _res = {v___y_2591_, v_tag_2630_};
return _res;
}
}
}
else
{
uint8_t v_tag_2631_; 
lean_dec(v___y_2576_);
v_tag_2631_ = 1;
struct lean_results_1 _res = {v___y_2578_, v_tag_2631_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_litToCtor___boxed(lean_object* v_e_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_){
_start:
{
lean_object* v_res_2638_; 
{
struct lean_results_1 _res = l_Lean_Meta_litToCtor(v_e_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_);
v_res_2638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2638_, 0, _res.v0);
}
lean_dec(v_a_2636_);
lean_dec_ref(v_a_2635_);
lean_dec(v_a_2634_);
lean_dec_ref(v_a_2633_);
return v_res_2638_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0(lean_object* v_fst_2641_, lean_object* v_snd_2642_, lean_object* v_x_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_){
_start:
{
lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; uint8_t v_tag_2653_; 
v___x_2649_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0___closed__0));
v___x_2650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2650_, 0, v_fst_2641_);
lean_ctor_set(v___x_2650_, 1, v_snd_2642_);
v___x_2651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2651_, 0, v___x_2649_);
lean_ctor_set(v___x_2651_, 1, v___x_2650_);
v___x_2652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2652_, 0, v___x_2651_);
v_tag_2653_ = 0;
struct lean_results_1 _res = {v___x_2652_, v_tag_2653_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0___boxed(lean_object* v_fst_2654_, lean_object* v_snd_2655_, lean_object* v_x_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_){
_start:
{
lean_object* v_res_2662_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0(v_fst_2654_, v_snd_2655_, v_x_2656_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_);
v_res_2662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2662_, 0, _res.v0);
}
lean_dec(v___y_2660_);
lean_dec_ref(v___y_2659_);
lean_dec(v___y_2658_);
lean_dec_ref(v___y_2657_);
return v_res_2662_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg(lean_object* v_f_2674_, lean_object* v_a_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_){
_start:
{
lean_object* v___y_2682_; lean_object* v_snd_2691_; lean_object* v___x_2693_; uint8_t v_isShared_2694_; uint8_t v_isSharedCheck_2755_; 
v_snd_2691_ = lean_ctor_get(v_a_2675_, 1);
v_isSharedCheck_2755_ = !lean_is_exclusive(v_a_2675_);
if (v_isSharedCheck_2755_ == 0)
{
lean_object* v_unused_2756_; 
v_unused_2756_ = lean_ctor_get(v_a_2675_, 0);
lean_dec(v_unused_2756_);
v___x_2693_ = v_a_2675_;
v_isShared_2694_ = v_isSharedCheck_2755_;
goto v_resetjp_2692_;
}
else
{
lean_inc(v_snd_2691_);
lean_dec(v_a_2675_);
v___x_2693_ = lean_box(0);
v_isShared_2694_ = v_isSharedCheck_2755_;
goto v_resetjp_2692_;
}
v___jp_2681_:
{
if (lean_ptr_tag(v___y_2682_) == 0)
{
lean_object* v_a_2683_; 
v_a_2683_ = lean_ctor_get(v___y_2682_, 0);
lean_inc(v_a_2683_);
lean_dec_ref_known(v___y_2682_, 1);
if (lean_obj_tag(v_a_2683_) == 0)
{
lean_object* v_a_2684_; uint8_t v_tag_2685_; 
lean_dec_ref(v_f_2674_);
v_a_2684_ = lean_ctor_get(v_a_2683_, 0);
lean_inc(v_a_2684_);
lean_dec_ref_known(v_a_2683_, 1);
v_tag_2685_ = 0;
struct lean_results_1 _res = {v_a_2684_, v_tag_2685_};
return _res;
}
else
{
lean_object* v_a_2686_; 
v_a_2686_ = lean_ctor_get(v_a_2683_, 0);
lean_inc(v_a_2686_);
lean_dec_ref_known(v_a_2683_, 1);
v_a_2675_ = v_a_2686_;
goto _start;
}
}
else
{
lean_object* v_a_2689_; uint8_t v_tag_2690_; 
lean_dec_ref(v_f_2674_);
v_a_2689_ = lean_ctor_get(v___y_2682_, 0);
lean_inc(v_a_2689_);
lean_dec_ref_known(v___y_2682_, 1);
v_tag_2690_ = 1;
struct lean_results_1 _res = {v_a_2689_, v_tag_2690_};
return _res;
}
}
v_resetjp_2692_:
{
lean_object* v_fst_2695_; lean_object* v_snd_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2754_; 
v_fst_2695_ = lean_ctor_get(v_snd_2691_, 0);
v_snd_2696_ = lean_ctor_get(v_snd_2691_, 1);
v_isSharedCheck_2754_ = !lean_is_exclusive(v_snd_2691_);
if (v_isSharedCheck_2754_ == 0)
{
v___x_2698_ = v_snd_2691_;
v_isShared_2699_ = v_isSharedCheck_2754_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_snd_2696_);
lean_inc(v_fst_2695_);
lean_dec(v_snd_2691_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2754_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
lean_object* v___x_2700_; lean_object* v___y_2701_; uint8_t v___y_2702_; 
v___x_2700_ = lean_box(0);
lean_inc(v_fst_2695_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_fst_2695_, v___y_2677_);
v___y_2701_ = _res.v0;
v___y_2702_ = _res.v1;
}
if (v___y_2702_ == 0)
{
lean_object* v___x_2703_; uint8_t v___x_2704_; 
v___x_2703_ = l_Lean_Expr_cleanupAnnotations(v___y_2701_);
lean_dec(v___y_2701_);
v___x_2704_ = l_Lean_Expr_isApp(v___x_2703_);
if (v___x_2704_ == 0)
{
lean_object* v___x_2705_; lean_object* v___x_2706_; 
lean_dec_ref(v___x_2703_);
lean_del_object(v___x_2698_);
lean_del_object(v___x_2693_);
v___x_2705_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0(v_fst_2695_, v_snd_2696_, v___x_2705_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_);
v___x_2706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2706_, 0, _res.v0);
}
v___y_2682_ = v___x_2706_;
goto v___jp_2681_;
}
else
{
lean_object* v___x_2707_; lean_object* v___x_2708_; uint8_t v___x_2709_; 
v___x_2707_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2703_);
v___x_2708_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__2));
v___x_2709_ = l_Lean_Expr_isConstOf(v___x_2707_, v___x_2708_);
if (v___x_2709_ == 0)
{
uint8_t v___x_2710_; 
v___x_2710_ = l_Lean_Expr_isApp(v___x_2707_);
if (v___x_2710_ == 0)
{
lean_object* v___x_2711_; lean_object* v___x_2712_; 
lean_dec_ref(v___x_2707_);
lean_dec_ref(v___x_2703_);
lean_del_object(v___x_2698_);
lean_del_object(v___x_2693_);
v___x_2711_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0(v_fst_2695_, v_snd_2696_, v___x_2711_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_);
v___x_2712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2712_, 0, _res.v0);
}
v___y_2682_ = v___x_2712_;
goto v___jp_2681_;
}
else
{
lean_object* v___x_2713_; uint8_t v___x_2714_; 
v___x_2713_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2707_);
v___x_2714_ = l_Lean_Expr_isApp(v___x_2713_);
if (v___x_2714_ == 0)
{
lean_object* v___x_2715_; lean_object* v___x_2716_; 
lean_dec_ref(v___x_2713_);
lean_dec_ref(v___x_2707_);
lean_dec_ref(v___x_2703_);
lean_del_object(v___x_2698_);
lean_del_object(v___x_2693_);
v___x_2715_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0(v_fst_2695_, v_snd_2696_, v___x_2715_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_);
v___x_2716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2716_, 0, _res.v0);
}
v___y_2682_ = v___x_2716_;
goto v___jp_2681_;
}
else
{
lean_object* v___x_2717_; lean_object* v___x_2718_; uint8_t v___x_2719_; 
v___x_2717_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2713_);
lean_dec_ref(v___x_2713_);
v___x_2718_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__4));
v___x_2719_ = l_Lean_Expr_isConstOf(v___x_2717_, v___x_2718_);
lean_dec_ref(v___x_2717_);
if (v___x_2719_ == 0)
{
lean_object* v___x_2720_; lean_object* v___x_2721_; 
lean_dec_ref(v___x_2707_);
lean_dec_ref(v___x_2703_);
lean_del_object(v___x_2698_);
lean_del_object(v___x_2693_);
v___x_2720_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___lam__0(v_fst_2695_, v_snd_2696_, v___x_2720_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_);
v___x_2721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2721_, 0, _res.v0);
}
v___y_2682_ = v___x_2721_;
goto v___jp_2681_;
}
else
{
lean_object* v_arg_2722_; lean_object* v_arg_2723_; lean_object* v___x_2724_; 
v_arg_2722_ = lean_ctor_get(v___x_2703_, 1);
lean_inc_ref(v_arg_2722_);
lean_dec_ref(v___x_2703_);
v_arg_2723_ = lean_ctor_get(v___x_2707_, 1);
lean_inc_ref(v_arg_2723_);
lean_dec_ref(v___x_2707_);
lean_inc_ref(v_f_2674_);
lean_inc(v___y_2679_);
lean_inc_ref(v___y_2678_);
lean_inc(v___y_2677_);
lean_inc_ref(v___y_2676_);
v___x_2724_ = lean_apply_6(v_f_2674_, v_arg_2723_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_, lean_box(0));
if (lean_ptr_tag(v___x_2724_) == 0)
{
lean_object* v_a_2725_; 
v_a_2725_ = lean_ctor_get(v___x_2724_, 0);
lean_inc(v_a_2725_);
lean_dec_ref_known(v___x_2724_, 1);
if (lean_obj_tag(v_a_2725_) == 1)
{
lean_object* v_val_2726_; lean_object* v___x_2727_; lean_object* v___x_2729_; 
lean_dec(v_fst_2695_);
v_val_2726_ = lean_ctor_get(v_a_2725_, 0);
lean_inc(v_val_2726_);
lean_dec_ref_known(v_a_2725_, 1);
v___x_2727_ = lean_array_push(v_snd_2696_, v_val_2726_);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 1, v___x_2727_);
lean_ctor_set(v___x_2698_, 0, v_arg_2722_);
v___x_2729_ = v___x_2698_;
goto v_reusejp_2728_;
}
else
{
lean_object* v_reuseFailAlloc_2735_; 
v_reuseFailAlloc_2735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2735_, 0, v_arg_2722_);
lean_ctor_set(v_reuseFailAlloc_2735_, 1, v___x_2727_);
v___x_2729_ = v_reuseFailAlloc_2735_;
goto v_reusejp_2728_;
}
v_reusejp_2728_:
{
lean_object* v___x_2731_; 
if (v_isShared_2694_ == 0)
{
lean_ctor_set(v___x_2693_, 1, v___x_2729_);
lean_ctor_set(v___x_2693_, 0, v___x_2700_);
v___x_2731_ = v___x_2693_;
goto v_reusejp_2730_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v___x_2700_);
lean_ctor_set(v_reuseFailAlloc_2734_, 1, v___x_2729_);
v___x_2731_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2730_;
}
v_reusejp_2730_:
{
v_a_2675_ = v___x_2731_;
goto _start;
}
}
}
else
{
lean_object* v___x_2736_; lean_object* v___x_2738_; 
lean_dec(v_a_2725_);
lean_dec_ref(v_arg_2722_);
lean_dec_ref(v_f_2674_);
v___x_2736_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___closed__5));
if (v_isShared_2699_ == 0)
{
v___x_2738_ = v___x_2698_;
goto v_reusejp_2737_;
}
else
{
lean_object* v_reuseFailAlloc_2743_; 
v_reuseFailAlloc_2743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2743_, 0, v_fst_2695_);
lean_ctor_set(v_reuseFailAlloc_2743_, 1, v_snd_2696_);
v___x_2738_ = v_reuseFailAlloc_2743_;
goto v_reusejp_2737_;
}
v_reusejp_2737_:
{
lean_object* v___x_2740_; 
if (v_isShared_2694_ == 0)
{
lean_ctor_set(v___x_2693_, 1, v___x_2738_);
lean_ctor_set(v___x_2693_, 0, v___x_2736_);
v___x_2740_ = v___x_2693_;
goto v_reusejp_2739_;
}
else
{
lean_object* v_reuseFailAlloc_2742_; 
v_reuseFailAlloc_2742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2742_, 0, v___x_2736_);
lean_ctor_set(v_reuseFailAlloc_2742_, 1, v___x_2738_);
v___x_2740_ = v_reuseFailAlloc_2742_;
goto v_reusejp_2739_;
}
v_reusejp_2739_:
{
uint8_t v_tag_2741_; 
v_tag_2741_ = 0;
struct lean_results_1 _res = {v___x_2740_, v_tag_2741_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2744_; uint8_t v_tag_2745_; 
lean_dec_ref(v_arg_2722_);
lean_del_object(v___x_2698_);
lean_dec(v_snd_2696_);
lean_dec(v_fst_2695_);
lean_del_object(v___x_2693_);
lean_dec_ref(v_f_2674_);
v_a_2744_ = lean_ctor_get(v___x_2724_, 0);
lean_inc(v_a_2744_);
lean_dec_ref_known(v___x_2724_, 1);
v_tag_2745_ = 1;
struct lean_results_1 _res = {v_a_2744_, v_tag_2745_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2747_; 
lean_dec_ref(v___x_2707_);
lean_dec_ref(v___x_2703_);
lean_dec_ref(v_f_2674_);
if (v_isShared_2699_ == 0)
{
v___x_2747_ = v___x_2698_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2752_; 
v_reuseFailAlloc_2752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2752_, 0, v_fst_2695_);
lean_ctor_set(v_reuseFailAlloc_2752_, 1, v_snd_2696_);
v___x_2747_ = v_reuseFailAlloc_2752_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
lean_object* v___x_2749_; 
if (v_isShared_2694_ == 0)
{
lean_ctor_set(v___x_2693_, 1, v___x_2747_);
lean_ctor_set(v___x_2693_, 0, v___x_2700_);
v___x_2749_ = v___x_2693_;
goto v_reusejp_2748_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v___x_2700_);
lean_ctor_set(v_reuseFailAlloc_2751_, 1, v___x_2747_);
v___x_2749_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2748_;
}
v_reusejp_2748_:
{
uint8_t v_tag_2750_; 
v_tag_2750_ = 0;
struct lean_results_1 _res = {v___x_2749_, v_tag_2750_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2753_; 
lean_del_object(v___x_2698_);
lean_dec(v_snd_2696_);
lean_dec(v_fst_2695_);
lean_del_object(v___x_2693_);
lean_dec_ref(v_f_2674_);
v_tag_2753_ = 1;
struct lean_results_1 _res = {v___y_2701_, v_tag_2753_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg___boxed(lean_object* v_f_2757_, lean_object* v_a_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_, lean_object* v___y_2763_){
_start:
{
lean_object* v_res_2764_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg(v_f_2757_, v_a_2758_, v___y_2759_, v___y_2760_, v___y_2761_, v___y_2762_);
v_res_2764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2764_, 0, _res.v0);
}
lean_dec(v___y_2762_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2760_);
lean_dec_ref(v___y_2759_);
return v_res_2764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getListLitOf_x3f___redArg(lean_object* v_e_2767_, lean_object* v_f_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_){
_start:
{
lean_object* v___x_2774_; lean_object* v___y_2775_; uint8_t v___y_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___y_2781_; uint8_t v___y_2782_; 
v___x_2774_ = l_Lean_Expr_consumeMData(v_e_2767_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___redArg(v___x_2774_, v_a_2770_);
v___y_2775_ = _res.v0;
v___y_2776_ = _res.v1;
}
v___x_2777_ = ((lean_object*)(l_Lean_Meta_getListLitOf_x3f___redArg___closed__0));
v___x_2778_ = lean_box(0);
v___x_2779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2779_, 0, v___y_2775_);
lean_ctor_set(v___x_2779_, 1, v___x_2777_);
v___x_2780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2778_);
lean_ctor_set(v___x_2780_, 1, v___x_2779_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg(v_f_2768_, v___x_2780_, v_a_2769_, v_a_2770_, v_a_2771_, v_a_2772_);
v___y_2781_ = _res.v0;
v___y_2782_ = _res.v1;
}
if (v___y_2782_ == 0)
{
lean_object* v_fst_2783_; 
v_fst_2783_ = lean_ctor_get(v___y_2781_, 0);
if (!lean_is_scalar(v_fst_2783_))
{
lean_object* v_val_2788_; uint8_t v_tag_2789_; 
lean_inc_ref(v_fst_2783_);
lean_dec(v___y_2781_);
v_val_2788_ = lean_ctor_get(v_fst_2783_, 0);
lean_inc(v_val_2788_);
lean_dec_ref_known(v_fst_2783_, 1);
v_tag_2789_ = 0;
struct lean_results_1 _res = {v_val_2788_, v_tag_2789_};
return _res;
}
else
{
lean_object* v_snd_2784_; lean_object* v_snd_2785_; lean_object* v___x_2786_; uint8_t v_tag_2787_; 
v_snd_2784_ = lean_ctor_get(v___y_2781_, 1);
lean_inc(v_snd_2784_);
lean_dec(v___y_2781_);
v_snd_2785_ = lean_ctor_get(v_snd_2784_, 1);
lean_inc(v_snd_2785_);
lean_dec(v_snd_2784_);
v___x_2786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2786_, 0, v_snd_2785_);
v_tag_2787_ = 0;
struct lean_results_1 _res = {v___x_2786_, v_tag_2787_};
return _res;
}
}
else
{
uint8_t v_tag_2790_; 
v_tag_2790_ = 1;
struct lean_results_1 _res = {v___y_2781_, v_tag_2790_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getListLitOf_x3f___redArg___boxed(lean_object* v_e_2791_, lean_object* v_f_2792_, lean_object* v_a_2793_, lean_object* v_a_2794_, lean_object* v_a_2795_, lean_object* v_a_2796_, lean_object* v_a_2797_){
_start:
{
lean_object* v_res_2798_; 
{
struct lean_results_1 _res = l_Lean_Meta_getListLitOf_x3f___redArg(v_e_2791_, v_f_2792_, v_a_2793_, v_a_2794_, v_a_2795_, v_a_2796_);
v_res_2798_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2798_, 0, _res.v0);
}
lean_dec(v_a_2796_);
lean_dec_ref(v_a_2795_);
lean_dec(v_a_2794_);
lean_dec_ref(v_a_2793_);
lean_dec_ref(v_e_2791_);
return v_res_2798_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getListLitOf_x3f(lean_object* v_00_u03b1_2799_, lean_object* v_e_2800_, lean_object* v_f_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_){
_start:
{
return l_Lean_Meta_getListLitOf_x3f___redArg(v_e_2800_, v_f_2801_, v_a_2802_, v_a_2803_, v_a_2804_, v_a_2805_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getListLitOf_x3f___boxed(lean_object* v_00_u03b1_2809_, lean_object* v_e_2810_, lean_object* v_f_2811_, lean_object* v_a_2812_, lean_object* v_a_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_){
_start:
{
lean_object* v_res_2817_; 
{
struct lean_results_1 _res = l_Lean_Meta_getListLitOf_x3f(v_00_u03b1_2809_, v_e_2810_, v_f_2811_, v_a_2812_, v_a_2813_, v_a_2814_, v_a_2815_);
v_res_2817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2817_, 0, _res.v0);
}
lean_dec(v_a_2815_);
lean_dec_ref(v_a_2814_);
lean_dec(v_a_2813_);
lean_dec_ref(v_a_2812_);
lean_dec_ref(v_e_2810_);
return v_res_2817_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0(lean_object* v_00_u03b1_2818_, lean_object* v_f_2819_, lean_object* v_inst_2820_, lean_object* v_a_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___redArg(v_f_2819_, v_a_2821_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0___boxed(lean_object* v_00_u03b1_2829_, lean_object* v_f_2830_, lean_object* v_inst_2831_, lean_object* v_a_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_){
_start:
{
lean_object* v_res_2838_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_getListLitOf_x3f_spec__0(v_00_u03b1_2829_, v_f_2830_, v_inst_2831_, v_a_2832_, v___y_2833_, v___y_2834_, v___y_2835_, v___y_2836_);
v_res_2838_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2838_, 0, _res.v0);
}
lean_dec(v___y_2836_);
lean_dec_ref(v___y_2835_);
lean_dec(v___y_2834_);
lean_dec_ref(v___y_2833_);
return v_res_2838_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getListLit_x3f___lam__0(lean_object* v_s_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_){
_start:
{
lean_object* v___x_2845_; uint8_t v_tag_2846_; 
v___x_2845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2845_, 0, v_s_2839_);
v_tag_2846_ = 0;
struct lean_results_1 _res = {v___x_2845_, v_tag_2846_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getListLit_x3f___lam__0___boxed(lean_object* v_s_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_, lean_object* v___y_2852_){
_start:
{
lean_object* v_res_2853_; 
{
struct lean_results_1 _res = l_Lean_Meta_getListLit_x3f___lam__0(v_s_2847_, v___y_2848_, v___y_2849_, v___y_2850_, v___y_2851_);
v_res_2853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2853_, 0, _res.v0);
}
lean_dec(v___y_2851_);
lean_dec_ref(v___y_2850_);
lean_dec(v___y_2849_);
lean_dec_ref(v___y_2848_);
return v_res_2853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getListLit_x3f(lean_object* v_e_2855_, lean_object* v_a_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_){
_start:
{
lean_object* v___f_2861_; 
v___f_2861_ = ((lean_object*)(l_Lean_Meta_getListLit_x3f___closed__0));
return l_Lean_Meta_getListLitOf_x3f___redArg(v_e_2855_, v___f_2861_, v_a_2856_, v_a_2857_, v_a_2858_, v_a_2859_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getListLit_x3f___boxed(lean_object* v_e_2864_, lean_object* v_a_2865_, lean_object* v_a_2866_, lean_object* v_a_2867_, lean_object* v_a_2868_, lean_object* v_a_2869_){
_start:
{
lean_object* v_res_2870_; 
{
struct lean_results_1 _res = l_Lean_Meta_getListLit_x3f(v_e_2864_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_);
v_res_2870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2870_, 0, _res.v0);
}
lean_dec(v_a_2868_);
lean_dec_ref(v_a_2867_);
lean_dec(v_a_2866_);
lean_dec_ref(v_a_2865_);
lean_dec_ref(v_e_2864_);
return v_res_2870_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getArrayLitOf_x3f___redArg(lean_object* v_e_2875_, lean_object* v_f_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_){
_start:
{
lean_object* v___x_2885_; lean_object* v___y_2886_; uint8_t v___y_2887_; lean_object* v___y_2888_; uint8_t v___y_2889_; 
v___x_2885_ = l_Lean_Expr_consumeMData(v_e_2875_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_normLitValue_spec__0___redArg(v___x_2885_, v_a_2878_);
v___y_2886_ = _res.v0;
v___y_2887_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v___y_2886_, v_a_2878_);
v___y_2888_ = _res.v0;
v___y_2889_ = _res.v1;
}
if (v___y_2889_ == 0)
{
lean_object* v___x_2890_; uint8_t v___x_2891_; 
v___x_2890_ = l_Lean_Expr_cleanupAnnotations(v___y_2888_);
lean_dec(v___y_2888_);
v___x_2891_ = l_Lean_Expr_isApp(v___x_2890_);
if (v___x_2891_ == 0)
{
lean_dec_ref(v___x_2890_);
lean_dec_ref(v_f_2876_);
goto v___jp_2882_;
}
else
{
lean_object* v___x_2892_; uint8_t v___x_2893_; 
v___x_2892_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2890_);
v___x_2893_ = l_Lean_Expr_isApp(v___x_2892_);
if (v___x_2893_ == 0)
{
lean_dec_ref(v___x_2892_);
lean_dec_ref(v___x_2890_);
lean_dec_ref(v_f_2876_);
goto v___jp_2882_;
}
else
{
lean_object* v___x_2894_; lean_object* v___x_2895_; uint8_t v___x_2896_; 
v___x_2894_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2892_);
lean_dec_ref(v___x_2892_);
v___x_2895_ = ((lean_object*)(l_Lean_Meta_getArrayLitOf_x3f___redArg___closed__1));
v___x_2896_ = l_Lean_Expr_isConstOf(v___x_2894_, v___x_2895_);
lean_dec_ref(v___x_2894_);
if (v___x_2896_ == 0)
{
lean_dec_ref(v___x_2890_);
lean_dec_ref(v_f_2876_);
goto v___jp_2882_;
}
else
{
lean_object* v_arg_2897_; lean_object* v___y_2898_; uint8_t v___y_2899_; 
v_arg_2897_ = lean_ctor_get(v___x_2890_, 1);
lean_inc_ref(v_arg_2897_);
lean_dec_ref(v___x_2890_);
{
struct lean_results_1 _res = l_Lean_Meta_getListLitOf_x3f___redArg(v_arg_2897_, v_f_2876_, v_a_2877_, v_a_2878_, v_a_2879_, v_a_2880_);
v___y_2898_ = _res.v0;
v___y_2899_ = _res.v1;
}
lean_dec_ref(v_arg_2897_);
struct lean_results_1 _res = {v___y_2898_, v___y_2899_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2900_; 
lean_dec_ref(v_f_2876_);
v_tag_2900_ = 1;
struct lean_results_1 _res = {v___y_2888_, v_tag_2900_};
return _res;
}
v___jp_2882_:
{
lean_object* v___x_2883_; uint8_t v_tag_2884_; 
v___x_2883_ = lean_box(0);
v_tag_2884_ = 0;
struct lean_results_1 _res = {v___x_2883_, v_tag_2884_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getArrayLitOf_x3f___redArg___boxed(lean_object* v_e_2901_, lean_object* v_f_2902_, lean_object* v_a_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_){
_start:
{
lean_object* v_res_2908_; 
{
struct lean_results_1 _res = l_Lean_Meta_getArrayLitOf_x3f___redArg(v_e_2901_, v_f_2902_, v_a_2903_, v_a_2904_, v_a_2905_, v_a_2906_);
v_res_2908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2908_, 0, _res.v0);
}
lean_dec(v_a_2906_);
lean_dec_ref(v_a_2905_);
lean_dec(v_a_2904_);
lean_dec_ref(v_a_2903_);
lean_dec_ref(v_e_2901_);
return v_res_2908_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getArrayLitOf_x3f(lean_object* v_00_u03b1_2909_, lean_object* v_e_2910_, lean_object* v_f_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_, lean_object* v_a_2914_, lean_object* v_a_2915_){
_start:
{
return l_Lean_Meta_getArrayLitOf_x3f___redArg(v_e_2910_, v_f_2911_, v_a_2912_, v_a_2913_, v_a_2914_, v_a_2915_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getArrayLitOf_x3f___boxed(lean_object* v_00_u03b1_2919_, lean_object* v_e_2920_, lean_object* v_f_2921_, lean_object* v_a_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_, lean_object* v_a_2925_, lean_object* v_a_2926_){
_start:
{
lean_object* v_res_2927_; 
{
struct lean_results_1 _res = l_Lean_Meta_getArrayLitOf_x3f(v_00_u03b1_2919_, v_e_2920_, v_f_2921_, v_a_2922_, v_a_2923_, v_a_2924_, v_a_2925_);
v_res_2927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2927_, 0, _res.v0);
}
lean_dec(v_a_2925_);
lean_dec_ref(v_a_2924_);
lean_dec(v_a_2923_);
lean_dec_ref(v_a_2922_);
lean_dec_ref(v_e_2920_);
return v_res_2927_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getArrayLit_x3f(lean_object* v_e_2928_, lean_object* v_a_2929_, lean_object* v_a_2930_, lean_object* v_a_2931_, lean_object* v_a_2932_){
_start:
{
lean_object* v___f_2934_; 
v___f_2934_ = ((lean_object*)(l_Lean_Meta_getListLit_x3f___closed__0));
return l_Lean_Meta_getArrayLitOf_x3f___redArg(v_e_2928_, v___f_2934_, v_a_2929_, v_a_2930_, v_a_2931_, v_a_2932_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getArrayLit_x3f___boxed(lean_object* v_e_2937_, lean_object* v_a_2938_, lean_object* v_a_2939_, lean_object* v_a_2940_, lean_object* v_a_2941_, lean_object* v_a_2942_){
_start:
{
lean_object* v_res_2943_; 
{
struct lean_results_1 _res = l_Lean_Meta_getArrayLit_x3f(v_e_2937_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_);
v_res_2943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2943_, 0, _res.v0);
}
lean_dec(v_a_2941_);
lean_dec_ref(v_a_2940_);
lean_dec(v_a_2939_);
lean_dec_ref(v_a_2938_);
lean_dec_ref(v_e_2937_);
return v_res_2943_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_SafeExponentiation(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_LitValues(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_SafeExponentiation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_LitValues(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Lean_Util_SafeExponentiation(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_LitValues(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_SafeExponentiation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_LitValues(builtin);
}
#ifdef __cplusplus
}
#endif
