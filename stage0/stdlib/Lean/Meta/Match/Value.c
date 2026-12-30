// Lean compiler output
// Module: Lean.Meta.Match.Value
// Imports: public import Lean.Meta.LitValues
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
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_log2(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFloatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_float_to_bits(double);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFloat32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t lean_float32_to_bits(float);
lean_object* lean_uint32_to_nat(uint32_t);
uint32_t lean_int32_of_nat(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
uint16_t lean_int16_of_nat(lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFinValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getBitVecValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getStringValue_x3f(lean_object*);
lean_object* l_Lean_Meta_getByteArrayValue_x3f(lean_object*);
struct lean_results_1 l_Lean_Meta_getCharValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getUInt8Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getUInt16Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getUInt32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getUInt64Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getInt8Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getInt16Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getInt32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getInt64Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
float l_Float32_ofScientific(lean_object*, uint8_t, lean_object*);
float lean_float32_negate(float);
double l_Float_ofScientific(lean_object*, uint8_t, lean_object*);
double lean_float_negate(double);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object*);
lean_object* l_Lean_Expr_nat_x3f(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
double lean_float_of_nat(lean_object*);
float lean_float32_of_nat(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_instToExprInt_mkNat(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int8_of_int(lean_object*);
uint8_t lean_int8_of_nat(lean_object*);
uint8_t lean_int8_dec_le(uint8_t, uint8_t);
lean_object* lean_int8_to_int(uint8_t);
lean_object* l_Lean_instToExprInt8_mkNat(lean_object*);
uint16_t lean_int16_of_int(lean_object*);
uint8_t lean_int16_dec_le(uint16_t, uint16_t);
lean_object* lean_int16_to_int(uint16_t);
lean_object* l_Lean_instToExprInt16_mkNat(lean_object*);
uint32_t lean_int32_of_int(lean_object*);
uint8_t lean_int32_dec_le(uint32_t, uint32_t);
lean_object* lean_int32_to_int(uint32_t);
lean_object* l_Lean_instToExprInt32_mkNat(lean_object*);
uint64_t lean_int64_of_int(lean_object*);
uint64_t lean_int64_of_nat(lean_object*);
uint8_t lean_int64_dec_le(uint64_t, uint64_t);
lean_object* lean_int64_to_int_sint(uint64_t);
lean_object* l_Lean_instToExprInt64_mkNat(lean_object*);
uint8_t l_Lean_Expr_isLit(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_uint8_of_nat(lean_object*);
lean_object* lean_uint8_to_nat(uint8_t);
uint16_t lean_uint16_of_nat(lean_object*);
lean_object* lean_uint16_to_nat(uint16_t);
uint32_t lean_uint32_of_nat(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint32_t l_Char_ofNat(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatchValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatchValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Float"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ofBits"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 69, 114, 85, 163, 177, 220, 67)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__1_value),LEAN_SCALAR_PTR_LITERAL(34, 142, 56, 46, 8, 221, 246, 128)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey(double);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Float32"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 232, 182, 48, 64, 193, 160, 231)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__1_value),LEAN_SCALAR_PTR_LITERAL(100, 203, 214, 18, 203, 3, 136, 149)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key(float);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 105, 192, 171, 214, 131, 43, 105)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int64"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instOfNat"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 100, 38, 50, 157, 43, 83, 90)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 121, 108, 245, 111, 40, 94, 171)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int32"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__3 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__3_value),LEAN_SCALAR_PTR_LITERAL(202, 24, 245, 188, 10, 96, 206, 241)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(248, 229, 193, 13, 61, 199, 64, 179)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__4 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int16"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__5 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__5_value),LEAN_SCALAR_PTR_LITERAL(61, 121, 89, 120, 57, 100, 28, 22)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(27, 135, 2, 47, 242, 43, 34, 57)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__6 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Int8"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__7 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__7_value),LEAN_SCALAR_PTR_LITERAL(17, 171, 155, 218, 43, 77, 1, 67)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(127, 27, 42, 230, 33, 195, 2, 213)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__8 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(29, 68, 253, 199, 38, 151, 242, 146)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__9 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__10;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__11 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__12 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__11_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__12_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__13 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__13_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__14;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__17 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__17_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__18 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__18_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__19;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__20 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__20_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__17_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__21_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__20_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__21 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__21_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__22;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__23;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__7_value),LEAN_SCALAR_PTR_LITERAL(17, 171, 155, 218, 43, 77, 1, 67)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__24 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__24_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__25;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instNeg"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__26 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__26_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__7_value),LEAN_SCALAR_PTR_LITERAL(17, 171, 155, 218, 43, 77, 1, 67)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__27_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__26_value),LEAN_SCALAR_PTR_LITERAL(50, 136, 113, 74, 244, 2, 252, 64)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__27 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__27_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__28;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__29;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__5_value),LEAN_SCALAR_PTR_LITERAL(61, 121, 89, 120, 57, 100, 28, 22)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__30 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__30_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__31;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__32_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__5_value),LEAN_SCALAR_PTR_LITERAL(61, 121, 89, 120, 57, 100, 28, 22)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__32_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__26_value),LEAN_SCALAR_PTR_LITERAL(62, 21, 130, 152, 152, 188, 226, 171)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__32 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__32_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__33;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static uint32_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__34;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__3_value),LEAN_SCALAR_PTR_LITERAL(202, 24, 245, 188, 10, 96, 206, 241)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__35 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__35_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__36;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__3_value),LEAN_SCALAR_PTR_LITERAL(202, 24, 245, 188, 10, 96, 206, 241)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__37_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__26_value),LEAN_SCALAR_PTR_LITERAL(133, 86, 165, 75, 15, 11, 161, 233)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__37 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__37_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__38;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__39;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 100, 38, 50, 157, 43, 83, 90)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__40 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__40_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__41;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__42_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 100, 38, 50, 157, 43, 83, 90)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__42_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__26_value),LEAN_SCALAR_PTR_LITERAL(24, 152, 19, 102, 101, 167, 71, 92)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__42 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__42_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__43;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__1_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Char"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(18, 67, 155, 167, 151, 71, 146, 196)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__1_value),LEAN_SCALAR_PTR_LITERAL(27, 51, 10, 169, 25, 67, 44, 251)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ofNatLT"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 44, 243, 4, 118, 78, 150, 28)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(8, 204, 85, 89, 36, 115, 101, 7)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__8 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(112, 78, 205, 187, 174, 188, 116, 224)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__9 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__10 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__10_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(100, 85, 82, 103, 43, 170, 82, 231)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__11 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__12 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__12_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(106, 22, 191, 22, 91, 53, 63, 20)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__13 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "instOfNatNat"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__14 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__14_value),LEAN_SCALAR_PTR_LITERAL(217, 8, 172, 44, 179, 254, 147, 95)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__15 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(150, 78, 79, 56, 149, 110, 212, 28)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__16 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fin"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__17 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 84, 52, 176, 228, 163, 228, 83)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__18 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__18_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__20 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__20_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__21;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__22;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__23 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__23_value;
static const lean_string_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instNeZeroSucc"};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__24 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__24_value;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__23_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__25_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__24_value),LEAN_SCALAR_PTR_LITERAL(163, 205, 35, 215, 215, 220, 7, 150)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__25 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__25_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__26;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__12_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__27 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__27_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__28;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__29;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__10_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__30 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__30_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__31;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__32;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__33 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__33_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__34;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__35;
static const lean_ctor_object l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__36 = (const lean_object*)&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__36_value;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__37;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__38;
static lean_once_cell_t l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__39;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getCanonicalMatchValue_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatchValueKey_x3f___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_getMatchValueKey_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "instOfScientificFloat"};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(82, 123, 216, 36, 35, 229, 1, 112)}};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_getMatchValueKey_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "instOfScientificFloat32"};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__2_value;
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(218, 155, 144, 230, 254, 107, 145, 81)}};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__3_value;
static const lean_string_object l_Lean_Meta_getMatchValueKey_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "OfScientific"};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__4_value;
static const lean_string_object l_Lean_Meta_getMatchValueKey_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ofScientific"};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__5_value;
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(1, 219, 72, 84, 44, 38, 226, 47)}};
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(101, 32, 126, 239, 82, 155, 222, 105)}};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__6 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__6_value;
static const lean_string_object l_Lean_Meta_getMatchValueKey_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__7_value;
static const lean_string_object l_Lean_Meta_getMatchValueKey_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__8 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__8_value;
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__9_value_aux_0),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__9 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__9_value;
static const lean_string_object l_Lean_Meta_getMatchValueKey_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__10 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__10_value;
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__10_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__11 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__11_value;
static const lean_string_object l_Lean_Meta_getMatchValueKey_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "instOfNatFloat32"};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__12 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__12_value;
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__12_value),LEAN_SCALAR_PTR_LITERAL(11, 217, 239, 63, 228, 156, 58, 48)}};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__13 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__13_value;
static const lean_string_object l_Lean_Meta_getMatchValueKey_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instOfNatFloat"};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__14 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__14_value;
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__14_value),LEAN_SCALAR_PTR_LITERAL(37, 145, 55, 188, 82, 75, 103, 178)}};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__15 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__15_value;
static const lean_string_object l_Lean_Meta_getMatchValueKey_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "instNegFloat"};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__16 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__16_value;
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__16_value),LEAN_SCALAR_PTR_LITERAL(100, 238, 9, 162, 60, 111, 244, 172)}};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__17 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__17_value;
static const lean_string_object l_Lean_Meta_getMatchValueKey_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instNegFloat32"};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__18 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__18_value;
static const lean_ctor_object l_Lean_Meta_getMatchValueKey_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__18_value),LEAN_SCALAR_PTR_LITERAL(189, 157, 46, 238, 114, 84, 165, 71)}};
static const lean_object* l_Lean_Meta_getMatchValueKey_x3f___closed__19 = (const lean_object*)&l_Lean_Meta_getMatchValueKey_x3f___closed__19_value;
LEAN_EXPORT lean_object* l_Lean_Meta_getMatchValueKey_x3f(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_normMatchValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_normMatchValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
uint8_t v_tag_5_; 
v_tag_5_ = 0;
struct lean_results_1 _res = {v_e_1_, v_tag_5_};
return _res;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1_, v_mctx_7_);
v_fst_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fst_9_);
v_snd_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_snd_10_);
lean_dec_ref(v___x_8_);
v___x_11_ = lean_st_ref_take(v___y_2_);
v_cache_12_ = lean_ctor_get(v___x_11_, 1);
v_zetaDeltaFVarIds_13_ = lean_ctor_get(v___x_11_, 2);
v_postponed_14_ = lean_ctor_get(v___x_11_, 3);
v_diag_15_ = lean_ctor_get(v___x_11_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_24_ == 0)
{
lean_object* v_unused_25_; 
v_unused_25_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_25_);
v___x_17_ = v___x_11_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_diag_15_);
lean_inc(v_postponed_14_);
lean_inc(v_zetaDeltaFVarIds_13_);
lean_inc(v_cache_12_);
lean_dec(v___x_11_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v_snd_10_);
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_snd_10_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_cache_12_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_zetaDeltaFVarIds_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v_postponed_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v_diag_15_);
v___x_20_ = v_reuseFailAlloc_23_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fst_9_, v_tag_22_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg(v_e_30_, v___y_32_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___boxed(lean_object* v_e_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0(v_e_38_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
return v_res_44_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatchValue(lean_object* v_e_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_){
_start:
{
lean_object* v___y_51_; uint8_t v___y_52_; lean_object* v___y_53_; uint8_t v___y_54_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg(v_e_45_, v_a_47_);
v___y_51_ = _res.v0;
v___y_52_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_53_ = _res.v0;
v___y_54_ = _res.v1;
}
if (v___y_54_ == 0)
{
if (!lean_is_scalar(v___y_53_))
{
uint8_t v___x_135_; uint8_t v_tag_136_; lean_object* v___x_137_; 
lean_dec_ref_known(v___y_53_, 1);
lean_dec(v___y_51_);
v___x_135_ = 1;
v_tag_136_ = 0;
v___x_137_ = lean_box(v___x_135_);
struct lean_results_1 _res = {v___x_137_, v_tag_136_};
return _res;
}
else
{
uint8_t v___x_55_; uint8_t v___x_56_; lean_object* v___y_57_; uint8_t v___y_58_; 
v___x_55_ = 0;
v___x_56_ = 1;
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_57_ = _res.v0;
v___y_58_ = _res.v1;
}
if (v___y_58_ == 0)
{
if (!lean_is_scalar(v___y_57_))
{
uint8_t v_tag_132_; lean_object* v___x_133_; 
lean_dec_ref_known(v___y_57_, 1);
lean_dec(v___y_51_);
v_tag_132_ = 0;
v___x_133_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_133_, v_tag_132_};
return _res;
}
else
{
lean_object* v___y_59_; uint8_t v___y_60_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getFinValue_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_59_ = _res.v0;
v___y_60_ = _res.v1;
}
if (v___y_60_ == 0)
{
if (!lean_is_scalar(v___y_59_))
{
uint8_t v_tag_129_; lean_object* v___x_130_; 
lean_dec_ref_known(v___y_59_, 1);
lean_dec(v___y_51_);
v_tag_129_ = 0;
v___x_130_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_130_, v_tag_129_};
return _res;
}
else
{
lean_object* v___y_61_; uint8_t v___y_62_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_61_ = _res.v0;
v___y_62_ = _res.v1;
}
if (v___y_62_ == 0)
{
if (!lean_is_scalar(v___y_61_))
{
uint8_t v_tag_126_; lean_object* v___x_127_; 
lean_dec_ref_known(v___y_61_, 1);
lean_dec(v___y_51_);
v_tag_126_ = 0;
v___x_127_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_127_, v_tag_126_};
return _res;
}
else
{
lean_object* v___x_63_; 
lean_inc(v___y_51_);
v___x_63_ = l_Lean_Meta_getStringValue_x3f(v___y_51_);
if (!lean_is_scalar(v___x_63_))
{
uint8_t v_tag_124_; lean_object* v___x_125_; 
lean_dec_ref_known(v___x_63_, 1);
lean_dec(v___y_51_);
v_tag_124_ = 0;
v___x_125_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_125_, v_tag_124_};
return _res;
}
else
{
lean_object* v___x_64_; 
lean_inc(v___y_51_);
v___x_64_ = l_Lean_Meta_getByteArrayValue_x3f(v___y_51_);
if (!lean_is_scalar(v___x_64_))
{
uint8_t v_tag_122_; lean_object* v___x_123_; 
lean_dec_ref_known(v___x_64_, 1);
lean_dec(v___y_51_);
v_tag_122_ = 0;
v___x_123_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_123_, v_tag_122_};
return _res;
}
else
{
lean_object* v___y_65_; uint8_t v___y_66_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getCharValue_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_65_ = _res.v0;
v___y_66_ = _res.v1;
}
if (v___y_66_ == 0)
{
if (!lean_is_scalar(v___y_65_))
{
uint8_t v_tag_119_; lean_object* v___x_120_; 
lean_dec_ref_known(v___y_65_, 1);
lean_dec(v___y_51_);
v_tag_119_ = 0;
v___x_120_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_120_, v_tag_119_};
return _res;
}
else
{
lean_object* v___y_67_; uint8_t v___y_68_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt8Value_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_67_ = _res.v0;
v___y_68_ = _res.v1;
}
if (v___y_68_ == 0)
{
if (!lean_is_scalar(v___y_67_))
{
uint8_t v_tag_116_; lean_object* v___x_117_; 
lean_dec_ref_known(v___y_67_, 1);
lean_dec(v___y_51_);
v_tag_116_ = 0;
v___x_117_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_117_, v_tag_116_};
return _res;
}
else
{
lean_object* v___y_69_; uint8_t v___y_70_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt16Value_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_69_ = _res.v0;
v___y_70_ = _res.v1;
}
if (v___y_70_ == 0)
{
if (!lean_is_scalar(v___y_69_))
{
uint8_t v_tag_113_; lean_object* v___x_114_; 
lean_dec_ref_known(v___y_69_, 1);
lean_dec(v___y_51_);
v_tag_113_ = 0;
v___x_114_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_114_, v_tag_113_};
return _res;
}
else
{
lean_object* v___y_71_; uint8_t v___y_72_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt32Value_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_71_ = _res.v0;
v___y_72_ = _res.v1;
}
if (v___y_72_ == 0)
{
if (!lean_is_scalar(v___y_71_))
{
uint8_t v_tag_110_; lean_object* v___x_111_; 
lean_dec_ref_known(v___y_71_, 1);
lean_dec(v___y_51_);
v_tag_110_ = 0;
v___x_111_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_111_, v_tag_110_};
return _res;
}
else
{
lean_object* v___y_73_; uint8_t v___y_74_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt64Value_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_73_ = _res.v0;
v___y_74_ = _res.v1;
}
if (v___y_74_ == 0)
{
if (!lean_is_scalar(v___y_73_))
{
uint8_t v_tag_107_; lean_object* v___x_108_; 
lean_dec_ref_known(v___y_73_, 1);
lean_dec(v___y_51_);
v_tag_107_ = 0;
v___x_108_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_108_, v_tag_107_};
return _res;
}
else
{
lean_object* v___y_75_; uint8_t v___y_76_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt8Value_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_75_ = _res.v0;
v___y_76_ = _res.v1;
}
if (v___y_76_ == 0)
{
if (!lean_is_scalar(v___y_75_))
{
uint8_t v_tag_104_; lean_object* v___x_105_; 
lean_dec_ref_known(v___y_75_, 1);
lean_dec(v___y_51_);
v_tag_104_ = 0;
v___x_105_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_105_, v_tag_104_};
return _res;
}
else
{
lean_object* v___y_77_; uint8_t v___y_78_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt16Value_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
if (v___y_78_ == 0)
{
if (!lean_is_scalar(v___y_77_))
{
uint8_t v_tag_101_; lean_object* v___x_102_; 
lean_dec_ref_known(v___y_77_, 1);
lean_dec(v___y_51_);
v_tag_101_ = 0;
v___x_102_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_102_, v_tag_101_};
return _res;
}
else
{
lean_object* v___y_79_; uint8_t v___y_80_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt32Value_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_79_ = _res.v0;
v___y_80_ = _res.v1;
}
if (v___y_80_ == 0)
{
if (!lean_is_scalar(v___y_79_))
{
uint8_t v_tag_98_; lean_object* v___x_99_; 
lean_dec_ref_known(v___y_79_, 1);
lean_dec(v___y_51_);
v_tag_98_ = 0;
v___x_99_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_99_, v_tag_98_};
return _res;
}
else
{
lean_object* v___y_81_; uint8_t v___y_82_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt64Value_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_81_ = _res.v0;
v___y_82_ = _res.v1;
}
if (v___y_82_ == 0)
{
if (!lean_is_scalar(v___y_81_))
{
uint8_t v_tag_95_; lean_object* v___x_96_; 
lean_dec_ref_known(v___y_81_, 1);
lean_dec(v___y_51_);
v_tag_95_ = 0;
v___x_96_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_96_, v_tag_95_};
return _res;
}
else
{
lean_object* v___y_83_; uint8_t v___y_84_; 
lean_inc(v___y_51_);
{
struct lean_results_1 _res = l_Lean_Meta_getFloatValue_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_83_ = _res.v0;
v___y_84_ = _res.v1;
}
if (v___y_84_ == 0)
{
if (!lean_is_scalar(v___y_83_))
{
uint8_t v_tag_92_; lean_object* v___x_93_; 
lean_dec_ref_known(v___y_83_, 1);
lean_dec(v___y_51_);
v_tag_92_ = 0;
v___x_93_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_93_, v_tag_92_};
return _res;
}
else
{
lean_object* v___y_85_; uint8_t v___y_86_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFloat32Value_x3f(v___y_51_, v_a_46_, v_a_47_, v_a_48_, v_a_49_);
v___y_85_ = _res.v0;
v___y_86_ = _res.v1;
}
if (v___y_86_ == 0)
{
if (!lean_is_scalar(v___y_85_))
{
uint8_t v_tag_89_; lean_object* v___x_90_; 
lean_dec_ref_known(v___y_85_, 1);
v_tag_89_ = 0;
v___x_90_ = lean_box(v___x_56_);
struct lean_results_1 _res = {v___x_90_, v_tag_89_};
return _res;
}
else
{
uint8_t v_tag_87_; lean_object* v___x_88_; 
v_tag_87_ = 0;
v___x_88_ = lean_box(v___x_55_);
struct lean_results_1 _res = {v___x_88_, v_tag_87_};
return _res;
}
}
else
{
uint8_t v_tag_91_; 
v_tag_91_ = 1;
struct lean_results_1 _res = {v___y_85_, v_tag_91_};
return _res;
}
}
}
else
{
uint8_t v_tag_94_; 
lean_dec(v___y_51_);
v_tag_94_ = 1;
struct lean_results_1 _res = {v___y_83_, v_tag_94_};
return _res;
}
}
}
else
{
uint8_t v_tag_97_; 
lean_dec(v___y_51_);
v_tag_97_ = 1;
struct lean_results_1 _res = {v___y_81_, v_tag_97_};
return _res;
}
}
}
else
{
uint8_t v_tag_100_; 
lean_dec(v___y_51_);
v_tag_100_ = 1;
struct lean_results_1 _res = {v___y_79_, v_tag_100_};
return _res;
}
}
}
else
{
uint8_t v_tag_103_; 
lean_dec(v___y_51_);
v_tag_103_ = 1;
struct lean_results_1 _res = {v___y_77_, v_tag_103_};
return _res;
}
}
}
else
{
uint8_t v_tag_106_; 
lean_dec(v___y_51_);
v_tag_106_ = 1;
struct lean_results_1 _res = {v___y_75_, v_tag_106_};
return _res;
}
}
}
else
{
uint8_t v_tag_109_; 
lean_dec(v___y_51_);
v_tag_109_ = 1;
struct lean_results_1 _res = {v___y_73_, v_tag_109_};
return _res;
}
}
}
else
{
uint8_t v_tag_112_; 
lean_dec(v___y_51_);
v_tag_112_ = 1;
struct lean_results_1 _res = {v___y_71_, v_tag_112_};
return _res;
}
}
}
else
{
uint8_t v_tag_115_; 
lean_dec(v___y_51_);
v_tag_115_ = 1;
struct lean_results_1 _res = {v___y_69_, v_tag_115_};
return _res;
}
}
}
else
{
uint8_t v_tag_118_; 
lean_dec(v___y_51_);
v_tag_118_ = 1;
struct lean_results_1 _res = {v___y_67_, v_tag_118_};
return _res;
}
}
}
else
{
uint8_t v_tag_121_; 
lean_dec(v___y_51_);
v_tag_121_ = 1;
struct lean_results_1 _res = {v___y_65_, v_tag_121_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_128_; 
lean_dec(v___y_51_);
v_tag_128_ = 1;
struct lean_results_1 _res = {v___y_61_, v_tag_128_};
return _res;
}
}
}
else
{
uint8_t v_tag_131_; 
lean_dec(v___y_51_);
v_tag_131_ = 1;
struct lean_results_1 _res = {v___y_59_, v_tag_131_};
return _res;
}
}
}
else
{
uint8_t v_tag_134_; 
lean_dec(v___y_51_);
v_tag_134_ = 1;
struct lean_results_1 _res = {v___y_57_, v_tag_134_};
return _res;
}
}
}
else
{
uint8_t v_tag_138_; 
lean_dec(v___y_51_);
v_tag_138_ = 1;
struct lean_results_1 _res = {v___y_53_, v_tag_138_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatchValue___boxed(lean_object* v_e_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_){
_start:
{
lean_object* v_res_145_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMatchValue(v_e_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_);
v_res_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_145_, 0, _res.v0);
}
lean_dec(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
return v_res_145_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__3(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_151_ = lean_box(0);
v___x_152_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__2));
v___x_153_ = l_Lean_mkConst(v___x_152_, v___x_151_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey(double v_x_154_){
_start:
{
lean_object* v___x_155_; uint64_t v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_155_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__3, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__3_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__3);
v___x_156_ = lean_float_to_bits(v_x_154_);
v___x_157_ = lean_uint64_to_nat(v___x_156_);
v___x_158_ = l_Lean_mkRawNatLit(v___x_157_);
v___x_159_ = l_Lean_Expr_app___override(v___x_155_, v___x_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___boxed(lean_object* v_x_160_){
_start:
{
double v_x_boxed_161_; lean_object* v_res_162_; 
v_x_boxed_161_ = lean_unbox_float(v_x_160_);
lean_dec_ref(v_x_160_);
v_res_162_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey(v_x_boxed_161_);
return v_res_162_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__2(void){
_start:
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_167_ = lean_box(0);
v___x_168_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__1));
v___x_169_ = l_Lean_mkConst(v___x_168_, v___x_167_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key(float v_x_170_){
_start:
{
lean_object* v___x_171_; uint32_t v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_171_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__2, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__2_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__2);
v___x_172_ = lean_float32_to_bits(v_x_170_);
v___x_173_ = lean_uint32_to_nat(v___x_172_);
v___x_174_ = l_Lean_mkRawNatLit(v___x_173_);
v___x_175_ = l_Lean_Expr_app___override(v___x_171_, v___x_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___boxed(lean_object* v_x_176_){
_start:
{
float v_x_boxed_177_; lean_object* v_res_178_; 
v_x_boxed_177_ = lean_unbox_float32(v_x_176_);
lean_dec_ref(v_x_176_);
v_res_178_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key(v_x_boxed_177_);
return v_res_178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(lean_object* v_e_179_){
_start:
{
lean_object* v___x_180_; 
lean_inc_ref(v_e_179_);
v___x_180_ = l_Lean_Expr_rawNatLit_x3f(v_e_179_);
if (lean_obj_tag(v___x_180_) == 1)
{
lean_dec_ref(v_e_179_);
return v___x_180_;
}
else
{
lean_object* v___x_181_; 
lean_dec(v___x_180_);
v___x_181_ = l_Lean_Expr_nat_x3f(v_e_179_);
if (!lean_is_scalar(v___x_181_))
{
lean_object* v_val_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v_val_182_ = lean_ctor_get(v___x_181_, 0);
lean_inc(v_val_182_);
v___x_183_ = l_Lean_mkNatLit(v_val_182_);
v___x_184_ = lean_expr_eqv(v_e_179_, v___x_183_);
lean_dec_ref(v___x_183_);
lean_dec_ref(v_e_179_);
if (v___x_184_ == 0)
{
lean_object* v___x_185_; 
lean_dec_ref_known(v___x_181_, 1);
v___x_185_ = lean_box(0);
return v___x_185_;
}
else
{
return v___x_181_;
}
}
else
{
lean_dec_ref(v_e_179_);
return v___x_181_;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__3(void){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_191_ = lean_box(0);
v___x_192_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__2));
v___x_193_ = l_Lean_mkConst(v___x_192_, v___x_191_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey(lean_object* v_w_194_, lean_object* v_n_195_){
_start:
{
lean_object* v___y_197_; lean_object* v___x_202_; uint8_t v___x_203_; 
v___x_202_ = lean_unsigned_to_nat(0u);
v___x_203_ = lean_nat_dec_eq(v_n_195_, v___x_202_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; uint8_t v___x_205_; 
v___x_204_ = lean_nat_log2(v_n_195_);
v___x_205_ = lean_nat_dec_lt(v___x_204_, v_w_194_);
lean_dec(v___x_204_);
if (v___x_205_ == 0)
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_206_ = lean_unsigned_to_nat(2u);
v___x_207_ = lean_nat_pow(v___x_206_, v_w_194_);
v___x_208_ = lean_nat_mod(v_n_195_, v___x_207_);
lean_dec(v___x_207_);
lean_dec(v_n_195_);
v___y_197_ = v___x_208_;
goto v___jp_196_;
}
else
{
v___y_197_ = v_n_195_;
goto v___jp_196_;
}
}
else
{
v___y_197_ = v_n_195_;
goto v___jp_196_;
}
v___jp_196_:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_198_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__3, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__3_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__3);
v___x_199_ = l_Lean_mkNatLit(v_w_194_);
v___x_200_ = l_Lean_mkNatLit(v___y_197_);
v___x_201_ = l_Lean_mkAppB(v___x_198_, v___x_199_, v___x_200_);
return v___x_201_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__10(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = lean_unsigned_to_nat(0u);
v___x_229_ = lean_nat_to_int(v___x_228_);
return v___x_229_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__14(void){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_235_ = lean_unsigned_to_nat(0u);
v___x_236_ = l_Lean_Level_ofNat(v___x_235_);
return v___x_236_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15(void){
_start:
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_237_ = lean_box(0);
v___x_238_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__14, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__14_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__14);
v___x_239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
lean_ctor_set(v___x_239_, 1, v___x_237_);
return v___x_239_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16(void){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_240_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15);
v___x_241_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__13));
v___x_242_ = l_Lean_Expr_const___override(v___x_241_, v___x_240_);
return v___x_242_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__19(void){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_246_ = lean_box(0);
v___x_247_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__18));
v___x_248_ = l_Lean_Expr_const___override(v___x_247_, v___x_246_);
return v___x_248_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__22(void){
_start:
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_253_ = lean_box(0);
v___x_254_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__21));
v___x_255_ = l_Lean_Expr_const___override(v___x_254_, v___x_253_);
return v___x_255_;
}
}
static uint8_t _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__23(void){
_start:
{
lean_object* v___x_256_; uint8_t v___x_257_; 
v___x_256_ = lean_unsigned_to_nat(0u);
v___x_257_ = lean_int8_of_nat(v___x_256_);
return v___x_257_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__25(void){
_start:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_260_ = lean_box(0);
v___x_261_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__24));
v___x_262_ = l_Lean_Expr_const___override(v___x_261_, v___x_260_);
return v___x_262_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__28(void){
_start:
{
lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_267_ = lean_box(0);
v___x_268_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__27));
v___x_269_ = l_Lean_Expr_const___override(v___x_268_, v___x_267_);
return v___x_269_;
}
}
static uint16_t _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__29(void){
_start:
{
lean_object* v___x_270_; uint16_t v___x_271_; 
v___x_270_ = lean_unsigned_to_nat(0u);
v___x_271_ = lean_int16_of_nat(v___x_270_);
return v___x_271_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__31(void){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_274_ = lean_box(0);
v___x_275_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__30));
v___x_276_ = l_Lean_Expr_const___override(v___x_275_, v___x_274_);
return v___x_276_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__33(void){
_start:
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_280_ = lean_box(0);
v___x_281_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__32));
v___x_282_ = l_Lean_Expr_const___override(v___x_281_, v___x_280_);
return v___x_282_;
}
}
static uint32_t _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__34(void){
_start:
{
lean_object* v___x_283_; uint32_t v___x_284_; 
v___x_283_ = lean_unsigned_to_nat(0u);
v___x_284_ = lean_int32_of_nat(v___x_283_);
return v___x_284_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__36(void){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_287_ = lean_box(0);
v___x_288_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__35));
v___x_289_ = l_Lean_Expr_const___override(v___x_288_, v___x_287_);
return v___x_289_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__38(void){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_293_ = lean_box(0);
v___x_294_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__37));
v___x_295_ = l_Lean_Expr_const___override(v___x_294_, v___x_293_);
return v___x_295_;
}
}
static uint64_t _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__39(void){
_start:
{
lean_object* v___x_296_; uint64_t v___x_297_; 
v___x_296_ = lean_unsigned_to_nat(0u);
v___x_297_ = lean_int64_of_nat(v___x_296_);
return v___x_297_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__41(void){
_start:
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_300_ = lean_box(0);
v___x_301_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__40));
v___x_302_ = l_Lean_Expr_const___override(v___x_301_, v___x_300_);
return v___x_302_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__43(void){
_start:
{
lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_306_ = lean_box(0);
v___x_307_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__42));
v___x_308_ = l_Lean_Expr_const___override(v___x_307_, v___x_306_);
return v___x_308_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed(lean_object* v_inst_309_, lean_object* v_i_310_){
_start:
{
lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_311_ = l_Lean_Expr_cleanupAnnotations(v_inst_309_);
v___x_312_ = l_Lean_Expr_isApp(v___x_311_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; 
lean_dec_ref(v___x_311_);
v___x_313_ = lean_box(0);
return v___x_313_;
}
else
{
lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_314_ = l_Lean_Expr_appFnCleanup___redArg(v___x_311_);
lean_dec_ref(v___x_311_);
v___x_315_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__2));
v___x_316_ = l_Lean_Expr_isConstOf(v___x_314_, v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_317_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__4));
v___x_318_ = l_Lean_Expr_isConstOf(v___x_314_, v___x_317_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_319_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__6));
v___x_320_ = l_Lean_Expr_isConstOf(v___x_314_, v___x_319_);
if (v___x_320_ == 0)
{
lean_object* v___x_321_; uint8_t v___x_322_; 
v___x_321_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__8));
v___x_322_ = l_Lean_Expr_isConstOf(v___x_314_, v___x_321_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; uint8_t v___x_324_; 
v___x_323_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__9));
v___x_324_ = l_Lean_Expr_isConstOf(v___x_314_, v___x_323_);
lean_dec_ref(v___x_314_);
if (v___x_324_ == 0)
{
lean_object* v___x_325_; 
v___x_325_ = lean_box(0);
return v___x_325_;
}
else
{
lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_326_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__10, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__10_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__10);
v___x_327_ = lean_int_dec_le(v___x_326_, v_i_310_);
if (v___x_327_ == 0)
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_328_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16);
v___x_329_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__19);
v___x_330_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__22, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__22_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__22);
v___x_331_ = lean_int_neg(v_i_310_);
v___x_332_ = l_Int_toNat(v___x_331_);
lean_dec(v___x_331_);
v___x_333_ = l_Lean_instToExprInt_mkNat(v___x_332_);
v___x_334_ = l_Lean_mkApp3(v___x_328_, v___x_329_, v___x_330_, v___x_333_);
v___x_335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
return v___x_335_;
}
else
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_336_ = l_Int_toNat(v_i_310_);
v___x_337_ = l_Lean_instToExprInt_mkNat(v___x_336_);
v___x_338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_338_, 0, v___x_337_);
return v___x_338_;
}
}
}
else
{
uint8_t v___x_339_; uint8_t v___x_340_; uint8_t v___x_341_; 
lean_dec_ref(v___x_314_);
v___x_339_ = lean_int8_of_int(v_i_310_);
v___x_340_ = lean_uint8_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__23, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__23_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__23);
v___x_341_ = lean_int8_dec_le(v___x_340_, v___x_339_);
if (v___x_341_ == 0)
{
lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_342_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16);
v___x_343_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__25, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__25_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__25);
v___x_344_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__28, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__28_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__28);
v___x_345_ = lean_int8_to_int(v___x_339_);
v___x_346_ = lean_int_neg(v___x_345_);
v___x_347_ = l_Int_toNat(v___x_346_);
lean_dec(v___x_346_);
v___x_348_ = l_Lean_instToExprInt8_mkNat(v___x_347_);
v___x_349_ = l_Lean_mkApp3(v___x_342_, v___x_343_, v___x_344_, v___x_348_);
v___x_350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
return v___x_350_;
}
else
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_351_ = lean_int8_to_int(v___x_339_);
v___x_352_ = l_Int_toNat(v___x_351_);
v___x_353_ = l_Lean_instToExprInt8_mkNat(v___x_352_);
v___x_354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_354_, 0, v___x_353_);
return v___x_354_;
}
}
}
else
{
uint16_t v___x_355_; uint16_t v___x_356_; uint8_t v___x_357_; 
lean_dec_ref(v___x_314_);
v___x_355_ = lean_int16_of_int(v_i_310_);
v___x_356_ = lean_uint16_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__29, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__29_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__29);
v___x_357_ = lean_int16_dec_le(v___x_356_, v___x_355_);
if (v___x_357_ == 0)
{
lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_358_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16);
v___x_359_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__31, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__31_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__31);
v___x_360_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__33, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__33_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__33);
v___x_361_ = lean_int16_to_int(v___x_355_);
v___x_362_ = lean_int_neg(v___x_361_);
v___x_363_ = l_Int_toNat(v___x_362_);
lean_dec(v___x_362_);
v___x_364_ = l_Lean_instToExprInt16_mkNat(v___x_363_);
v___x_365_ = l_Lean_mkApp3(v___x_358_, v___x_359_, v___x_360_, v___x_364_);
v___x_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_366_, 0, v___x_365_);
return v___x_366_;
}
else
{
lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v___x_367_ = lean_int16_to_int(v___x_355_);
v___x_368_ = l_Int_toNat(v___x_367_);
v___x_369_ = l_Lean_instToExprInt16_mkNat(v___x_368_);
v___x_370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
return v___x_370_;
}
}
}
else
{
uint32_t v___x_371_; uint32_t v___x_372_; uint8_t v___x_373_; 
lean_dec_ref(v___x_314_);
v___x_371_ = lean_int32_of_int(v_i_310_);
v___x_372_ = lean_uint32_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__34, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__34_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__34);
v___x_373_ = lean_int32_dec_le(v___x_372_, v___x_371_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_374_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16);
v___x_375_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__36, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__36_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__36);
v___x_376_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__38, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__38_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__38);
v___x_377_ = lean_int32_to_int(v___x_371_);
v___x_378_ = lean_int_neg(v___x_377_);
lean_dec(v___x_377_);
v___x_379_ = l_Int_toNat(v___x_378_);
lean_dec(v___x_378_);
v___x_380_ = l_Lean_instToExprInt32_mkNat(v___x_379_);
v___x_381_ = l_Lean_mkApp3(v___x_374_, v___x_375_, v___x_376_, v___x_380_);
v___x_382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_382_, 0, v___x_381_);
return v___x_382_;
}
else
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; 
v___x_383_ = lean_int32_to_int(v___x_371_);
v___x_384_ = l_Int_toNat(v___x_383_);
lean_dec(v___x_383_);
v___x_385_ = l_Lean_instToExprInt32_mkNat(v___x_384_);
v___x_386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_386_, 0, v___x_385_);
return v___x_386_;
}
}
}
else
{
uint64_t v___x_387_; uint64_t v___x_388_; uint8_t v___x_389_; 
lean_dec_ref(v___x_314_);
v___x_387_ = lean_int64_of_int(v_i_310_);
v___x_388_ = lean_uint64_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__39, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__39_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__39);
v___x_389_ = lean_int64_dec_le(v___x_388_, v___x_387_);
if (v___x_389_ == 0)
{
lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_390_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16);
v___x_391_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__41, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__41_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__41);
v___x_392_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__43, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__43_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__43);
v___x_393_ = lean_int64_to_int_sint(v___x_387_);
v___x_394_ = lean_int_neg(v___x_393_);
lean_dec(v___x_393_);
v___x_395_ = l_Int_toNat(v___x_394_);
lean_dec(v___x_394_);
v___x_396_ = l_Lean_instToExprInt64_mkNat(v___x_395_);
v___x_397_ = l_Lean_mkApp3(v___x_390_, v___x_391_, v___x_392_, v___x_396_);
v___x_398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
return v___x_398_;
}
else
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_399_ = lean_int64_to_int_sint(v___x_387_);
v___x_400_ = l_Int_toNat(v___x_399_);
lean_dec(v___x_399_);
v___x_401_ = l_Lean_instToExprInt64_mkNat(v___x_400_);
v___x_402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_402_, 0, v___x_401_);
return v___x_402_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___boxed(lean_object* v_inst_403_, lean_object* v_i_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed(v_inst_403_, v_i_404_);
lean_dec(v_i_404_);
lean_dec_ref(v_inst_403_);
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_spec__0(lean_object* v_a_406_){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = lean_nat_to_int(v_a_406_);
return v___x_407_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19(void){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_446_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15);
v___x_447_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1));
v___x_448_ = l_Lean_Expr_const___override(v___x_447_, v___x_446_);
return v___x_448_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__21(void){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_451_ = lean_box(0);
v___x_452_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__20));
v___x_453_ = l_Lean_mkConst(v___x_452_, v___x_451_);
return v___x_453_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__22(void){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_454_ = lean_box(0);
v___x_455_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__18));
v___x_456_ = l_Lean_Expr_const___override(v___x_455_, v___x_454_);
return v___x_456_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__26(void){
_start:
{
lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; 
v___x_462_ = lean_box(0);
v___x_463_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__25));
v___x_464_ = l_Lean_Expr_const___override(v___x_463_, v___x_462_);
return v___x_464_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__28(void){
_start:
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_467_ = lean_box(0);
v___x_468_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__27));
v___x_469_ = l_Lean_mkConst(v___x_468_, v___x_467_);
return v___x_469_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__29(void){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_470_ = lean_box(0);
v___x_471_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__13));
v___x_472_ = l_Lean_Expr_const___override(v___x_471_, v___x_470_);
return v___x_472_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__31(void){
_start:
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_475_ = lean_box(0);
v___x_476_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__30));
v___x_477_ = l_Lean_mkConst(v___x_476_, v___x_475_);
return v___x_477_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__32(void){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_478_ = lean_box(0);
v___x_479_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__11));
v___x_480_ = l_Lean_Expr_const___override(v___x_479_, v___x_478_);
return v___x_480_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__34(void){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_483_ = lean_box(0);
v___x_484_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__33));
v___x_485_ = l_Lean_mkConst(v___x_484_, v___x_483_);
return v___x_485_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__35(void){
_start:
{
lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_486_ = lean_box(0);
v___x_487_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__9));
v___x_488_ = l_Lean_Expr_const___override(v___x_487_, v___x_486_);
return v___x_488_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__37(void){
_start:
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_491_ = lean_box(0);
v___x_492_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__36));
v___x_493_ = l_Lean_mkConst(v___x_492_, v___x_491_);
return v___x_493_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__38(void){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_494_ = lean_box(0);
v___x_495_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__7));
v___x_496_ = l_Lean_Expr_const___override(v___x_495_, v___x_494_);
return v___x_496_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__39(void){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; 
v___x_497_ = lean_box(0);
v___x_498_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__3));
v___x_499_ = l_Lean_mkConst(v___x_498_, v___x_497_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f(lean_object* v_e_500_){
_start:
{
lean_object* v_w_502_; lean_object* v_v_503_; lean_object* v___y_519_; lean_object* v___y_542_; lean_object* v___y_543_; 
if (lean_ptr_tag(v_e_500_) == 9)
{
lean_object* v_a_715_; 
v_a_715_ = lean_ctor_get(v_e_500_, 0);
lean_inc_ref(v_a_715_);
if (lean_ptr_tag(v_a_715_) == 0)
{
lean_object* v_val_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_724_; 
lean_dec_ref_known(v_e_500_, 1);
v_val_716_ = lean_ctor_get(v_a_715_, 0);
v_isSharedCheck_724_ = !lean_is_exclusive(v_a_715_);
if (v_isSharedCheck_724_ == 0)
{
v___x_718_ = v_a_715_;
v_isShared_719_ = v_isSharedCheck_724_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_val_716_);
lean_dec(v_a_715_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_724_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v___x_720_; lean_object* v___x_722_; 
v___x_720_ = l_Lean_mkNatLit(v_val_716_);
if (v_isShared_719_ == 0)
{
lean_ctor_set_tag(v___x_718_, 1);
lean_ctor_set(v___x_718_, 0, v___x_720_);
v___x_722_ = v___x_718_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v___x_720_);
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
lean_dec_ref(v_a_715_);
goto v___jp_546_;
}
}
else
{
goto v___jp_546_;
}
v___jp_501_:
{
lean_object* v___x_504_; 
v___x_504_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_w_502_);
if (!lean_is_scalar(v___x_504_))
{
lean_object* v_val_506_; lean_object* v___x_507_; 
v_val_506_ = lean_ctor_get(v___x_504_, 0);
lean_inc(v_val_506_);
lean_dec_ref_known(v___x_504_, 1);
v___x_507_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_v_503_);
if (!lean_is_scalar(v___x_507_))
{
lean_object* v_val_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_517_; 
v_val_509_ = lean_ctor_get(v___x_507_, 0);
v_isSharedCheck_517_ = !lean_is_exclusive(v___x_507_);
if (v_isSharedCheck_517_ == 0)
{
v___x_511_ = v___x_507_;
v_isShared_512_ = v_isSharedCheck_517_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_val_509_);
lean_dec(v___x_507_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_517_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v___x_513_; lean_object* v___x_515_; 
v___x_513_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey(v_val_506_, v_val_509_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 0, v___x_513_);
v___x_515_ = v___x_511_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v___x_513_);
v___x_515_ = v_reuseFailAlloc_516_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
return v___x_515_;
}
}
}
else
{
lean_object* v___x_508_; 
lean_dec(v_val_506_);
v___x_508_ = lean_box(0);
return v___x_508_;
}
}
else
{
lean_object* v___x_505_; 
lean_dec_ref(v_v_503_);
v___x_505_ = lean_box(0);
return v___x_505_;
}
}
v___jp_518_:
{
lean_object* v___x_520_; uint8_t v___x_521_; 
v___x_520_ = l_Lean_Expr_cleanupAnnotations(v___y_519_);
lean_dec_ref(v___y_519_);
v___x_521_ = l_Lean_Expr_isApp(v___x_520_);
if (v___x_521_ == 0)
{
lean_object* v___x_522_; 
lean_dec_ref(v___x_520_);
v___x_522_ = lean_box(0);
return v___x_522_;
}
else
{
lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_523_ = l_Lean_Expr_appFnCleanup___redArg(v___x_520_);
v___x_524_ = l_Lean_Expr_isApp(v___x_523_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; 
lean_dec_ref(v___x_523_);
lean_dec_ref(v___x_520_);
v___x_525_ = lean_box(0);
return v___x_525_;
}
else
{
lean_object* v___x_526_; uint8_t v___x_527_; 
v___x_526_ = l_Lean_Expr_appFnCleanup___redArg(v___x_523_);
v___x_527_ = l_Lean_Expr_isApp(v___x_526_);
if (v___x_527_ == 0)
{
lean_object* v___x_528_; 
lean_dec_ref(v___x_526_);
lean_dec_ref(v___x_523_);
lean_dec_ref(v___x_520_);
v___x_528_ = lean_box(0);
return v___x_528_;
}
else
{
lean_object* v___x_529_; lean_object* v___x_530_; uint8_t v___x_531_; 
v___x_529_ = l_Lean_Expr_appFnCleanup___redArg(v___x_526_);
lean_dec_ref(v___x_526_);
v___x_530_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1));
v___x_531_ = l_Lean_Expr_isConstOf(v___x_529_, v___x_530_);
lean_dec_ref(v___x_529_);
if (v___x_531_ == 0)
{
lean_object* v___x_532_; 
lean_dec_ref(v___x_523_);
lean_dec_ref(v___x_520_);
v___x_532_ = lean_box(0);
return v___x_532_;
}
else
{
lean_object* v_arg_533_; lean_object* v___x_534_; 
v_arg_533_ = lean_ctor_get(v___x_523_, 1);
lean_inc_ref(v_arg_533_);
lean_dec_ref(v___x_523_);
v___x_534_ = l_Lean_Expr_rawNatLit_x3f(v_arg_533_);
if (!lean_is_scalar(v___x_534_))
{
lean_object* v_val_536_; lean_object* v_arg_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; 
v_val_536_ = lean_ctor_get(v___x_534_, 0);
lean_inc(v_val_536_);
lean_dec_ref_known(v___x_534_, 1);
v_arg_537_ = lean_ctor_get(v___x_520_, 1);
lean_inc_ref(v_arg_537_);
lean_dec_ref(v___x_520_);
v___x_538_ = lean_nat_to_int(v_val_536_);
v___x_539_ = lean_int_neg(v___x_538_);
lean_dec(v___x_538_);
v___x_540_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed(v_arg_537_, v___x_539_);
lean_dec(v___x_539_);
lean_dec_ref(v_arg_537_);
return v___x_540_;
}
else
{
lean_object* v___x_535_; 
lean_dec_ref(v___x_520_);
v___x_535_ = lean_box(0);
return v___x_535_;
}
}
}
}
}
}
v___jp_541_:
{
lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_544_ = lean_nat_to_int(v___y_543_);
v___x_545_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed(v___y_542_, v___x_544_);
lean_dec(v___x_544_);
lean_dec_ref(v___y_542_);
return v___x_545_;
}
v___jp_546_:
{
uint8_t v___x_547_; 
v___x_547_ = l_Lean_Expr_isLit(v_e_500_);
if (v___x_547_ == 0)
{
lean_object* v___x_548_; uint8_t v___x_549_; 
v___x_548_ = l_Lean_Expr_cleanupAnnotations(v_e_500_);
lean_dec_ref(v_e_500_);
v___x_549_ = l_Lean_Expr_isApp(v___x_548_);
if (v___x_549_ == 0)
{
lean_object* v___x_550_; 
lean_dec_ref(v___x_548_);
v___x_550_ = lean_box(0);
return v___x_550_;
}
else
{
lean_object* v_arg_551_; lean_object* v___x_552_; lean_object* v___x_553_; uint8_t v___x_554_; 
v_arg_551_ = lean_ctor_get(v___x_548_, 1);
lean_inc_ref(v_arg_551_);
v___x_552_ = l_Lean_Expr_appFnCleanup___redArg(v___x_548_);
lean_dec_ref(v___x_548_);
v___x_553_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__3));
v___x_554_ = l_Lean_Expr_isConstOf(v___x_552_, v___x_553_);
if (v___x_554_ == 0)
{
uint8_t v___x_555_; 
v___x_555_ = l_Lean_Expr_isApp(v___x_552_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; 
lean_dec_ref(v___x_552_);
lean_dec_ref(v_arg_551_);
v___x_556_ = lean_box(0);
return v___x_556_;
}
else
{
lean_object* v_arg_557_; lean_object* v___x_558_; lean_object* v___x_559_; uint8_t v___x_560_; 
v_arg_557_ = lean_ctor_get(v___x_552_, 1);
lean_inc_ref(v_arg_557_);
v___x_558_ = l_Lean_Expr_appFnCleanup___redArg(v___x_552_);
lean_dec_ref(v___x_552_);
v___x_559_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__2));
v___x_560_ = l_Lean_Expr_isConstOf(v___x_558_, v___x_559_);
if (v___x_560_ == 0)
{
uint8_t v___x_561_; 
v___x_561_ = l_Lean_Expr_isApp(v___x_558_);
if (v___x_561_ == 0)
{
lean_object* v___x_562_; 
lean_dec_ref(v___x_558_);
lean_dec_ref(v_arg_557_);
lean_dec_ref(v_arg_551_);
v___x_562_ = lean_box(0);
return v___x_562_;
}
else
{
lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v___x_563_ = l_Lean_Expr_appFnCleanup___redArg(v___x_558_);
v___x_564_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1));
v___x_565_ = l_Lean_Expr_isConstOf(v___x_563_, v___x_564_);
if (v___x_565_ == 0)
{
lean_object* v___x_566_; uint8_t v___x_567_; 
v___x_566_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__13));
v___x_567_ = l_Lean_Expr_isConstOf(v___x_563_, v___x_566_);
if (v___x_567_ == 0)
{
lean_object* v___x_568_; uint8_t v___x_569_; 
lean_dec_ref(v_arg_551_);
v___x_568_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__5));
v___x_569_ = l_Lean_Expr_isConstOf(v___x_563_, v___x_568_);
lean_dec_ref(v___x_563_);
if (v___x_569_ == 0)
{
lean_object* v___x_570_; 
lean_dec_ref(v___x_558_);
lean_dec_ref(v_arg_557_);
v___x_570_ = lean_box(0);
return v___x_570_;
}
else
{
lean_object* v_arg_571_; 
v_arg_571_ = lean_ctor_get(v___x_558_, 1);
lean_inc_ref(v_arg_571_);
lean_dec_ref(v___x_558_);
v_w_502_ = v_arg_571_;
v_v_503_ = v_arg_557_;
goto v___jp_501_;
}
}
else
{
lean_object* v___x_572_; uint8_t v___x_573_; 
lean_dec_ref(v___x_563_);
lean_dec_ref(v___x_558_);
v___x_572_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__21));
v___x_573_ = l_Lean_Expr_isConstOf(v_arg_557_, v___x_572_);
if (v___x_573_ == 0)
{
lean_object* v___x_574_; uint8_t v___x_575_; 
v___x_574_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__27));
v___x_575_ = l_Lean_Expr_isConstOf(v_arg_557_, v___x_574_);
if (v___x_575_ == 0)
{
lean_object* v___x_576_; uint8_t v___x_577_; 
v___x_576_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__32));
v___x_577_ = l_Lean_Expr_isConstOf(v_arg_557_, v___x_576_);
if (v___x_577_ == 0)
{
lean_object* v___x_578_; uint8_t v___x_579_; 
v___x_578_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__37));
v___x_579_ = l_Lean_Expr_isConstOf(v_arg_557_, v___x_578_);
if (v___x_579_ == 0)
{
lean_object* v___x_580_; uint8_t v___x_581_; 
v___x_580_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__42));
v___x_581_ = l_Lean_Expr_isConstOf(v_arg_557_, v___x_580_);
lean_dec_ref(v_arg_557_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; 
lean_dec_ref(v_arg_551_);
v___x_582_ = lean_box(0);
return v___x_582_;
}
else
{
v___y_519_ = v_arg_551_;
goto v___jp_518_;
}
}
else
{
lean_dec_ref(v_arg_557_);
v___y_519_ = v_arg_551_;
goto v___jp_518_;
}
}
else
{
lean_dec_ref(v_arg_557_);
v___y_519_ = v_arg_551_;
goto v___jp_518_;
}
}
else
{
lean_dec_ref(v_arg_557_);
v___y_519_ = v_arg_551_;
goto v___jp_518_;
}
}
else
{
lean_dec_ref(v_arg_557_);
v___y_519_ = v_arg_551_;
goto v___jp_518_;
}
}
}
else
{
lean_object* v___x_583_; 
lean_dec_ref(v___x_563_);
lean_dec_ref(v___x_558_);
v___x_583_ = l_Lean_Expr_rawNatLit_x3f(v_arg_557_);
if (!lean_is_scalar(v___x_583_))
{
lean_object* v_val_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_698_; 
v_val_585_ = lean_ctor_get(v___x_583_, 0);
v_isSharedCheck_698_ = !lean_is_exclusive(v___x_583_);
if (v_isSharedCheck_698_ == 0)
{
v___x_587_ = v___x_583_;
v_isShared_588_ = v_isSharedCheck_698_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_val_585_);
lean_dec(v___x_583_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_698_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
lean_object* v___x_589_; uint8_t v___x_590_; 
v___x_589_ = l_Lean_Expr_cleanupAnnotations(v_arg_551_);
v___x_590_ = l_Lean_Expr_isApp(v___x_589_);
if (v___x_590_ == 0)
{
lean_dec_ref(v___x_589_);
lean_del_object(v___x_587_);
v___y_542_ = v_arg_551_;
v___y_543_ = v_val_585_;
goto v___jp_541_;
}
else
{
lean_object* v___x_591_; lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_591_ = l_Lean_Expr_appFnCleanup___redArg(v___x_589_);
lean_dec_ref(v___x_589_);
v___x_592_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__7));
v___x_593_ = l_Lean_Expr_isConstOf(v___x_591_, v___x_592_);
if (v___x_593_ == 0)
{
lean_object* v___x_594_; uint8_t v___x_595_; 
v___x_594_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__9));
v___x_595_ = l_Lean_Expr_isConstOf(v___x_591_, v___x_594_);
if (v___x_595_ == 0)
{
lean_object* v___x_596_; uint8_t v___x_597_; 
v___x_596_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__11));
v___x_597_ = l_Lean_Expr_isConstOf(v___x_591_, v___x_596_);
if (v___x_597_ == 0)
{
lean_object* v___x_598_; uint8_t v___x_599_; 
v___x_598_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__13));
v___x_599_ = l_Lean_Expr_isConstOf(v___x_591_, v___x_598_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; uint8_t v___x_601_; 
v___x_600_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__15));
v___x_601_ = l_Lean_Expr_isConstOf(v___x_591_, v___x_600_);
if (v___x_601_ == 0)
{
uint8_t v___x_602_; 
lean_del_object(v___x_587_);
v___x_602_ = l_Lean_Expr_isApp(v___x_591_);
if (v___x_602_ == 0)
{
lean_dec_ref(v___x_591_);
v___y_542_ = v_arg_551_;
v___y_543_ = v_val_585_;
goto v___jp_541_;
}
else
{
lean_object* v___x_603_; lean_object* v___x_604_; uint8_t v___x_605_; 
v___x_603_ = l_Lean_Expr_appFnCleanup___redArg(v___x_591_);
v___x_604_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__16));
v___x_605_ = l_Lean_Expr_isConstOf(v___x_603_, v___x_604_);
if (v___x_605_ == 0)
{
uint8_t v___x_606_; 
lean_dec_ref(v___x_591_);
v___x_606_ = l_Lean_Expr_isApp(v___x_603_);
if (v___x_606_ == 0)
{
lean_dec_ref(v___x_603_);
v___y_542_ = v_arg_551_;
v___y_543_ = v_val_585_;
goto v___jp_541_;
}
else
{
lean_object* v___x_607_; lean_object* v___x_608_; uint8_t v___x_609_; 
v___x_607_ = l_Lean_Expr_appFnCleanup___redArg(v___x_603_);
v___x_608_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__18));
v___x_609_ = l_Lean_Expr_isConstOf(v___x_607_, v___x_608_);
lean_dec_ref(v___x_607_);
if (v___x_609_ == 0)
{
lean_dec_ref(v___x_603_);
v___y_542_ = v_arg_551_;
v___y_543_ = v_val_585_;
goto v___jp_541_;
}
else
{
lean_object* v_arg_610_; lean_object* v___x_611_; 
lean_dec_ref(v_arg_551_);
v_arg_610_ = lean_ctor_get(v___x_603_, 1);
lean_inc_ref(v_arg_610_);
lean_dec_ref(v___x_603_);
v___x_611_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_arg_610_);
if (!lean_is_scalar(v___x_611_))
{
lean_object* v_val_613_; lean_object* v___x_615_; uint8_t v_isShared_616_; uint8_t v_isSharedCheck_637_; 
v_val_613_ = lean_ctor_get(v___x_611_, 0);
v_isSharedCheck_637_ = !lean_is_exclusive(v___x_611_);
if (v_isSharedCheck_637_ == 0)
{
v___x_615_ = v___x_611_;
v_isShared_616_ = v_isSharedCheck_637_;
goto v_resetjp_614_;
}
else
{
lean_inc(v_val_613_);
lean_dec(v___x_611_);
v___x_615_ = lean_box(0);
v_isShared_616_ = v_isSharedCheck_637_;
goto v_resetjp_614_;
}
v_resetjp_614_:
{
lean_object* v___x_617_; uint8_t v___x_618_; 
v___x_617_ = lean_unsigned_to_nat(0u);
v___x_618_ = lean_nat_dec_lt(v___x_617_, v_val_613_);
if (v___x_618_ == 0)
{
lean_object* v___x_619_; 
lean_del_object(v___x_615_);
lean_dec(v_val_613_);
lean_dec(v_val_585_);
v___x_619_ = lean_box(0);
return v___x_619_;
}
else
{
lean_object* v___x_620_; lean_object* v_r_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_635_; 
v___x_620_ = lean_nat_mod(v_val_585_, v_val_613_);
lean_dec(v_val_585_);
v_r_621_ = l_Lean_mkRawNatLit(v___x_620_);
v___x_622_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19);
v___x_623_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__21, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__21_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__21);
lean_inc(v_val_613_);
v___x_624_ = l_Lean_mkNatLit(v_val_613_);
lean_inc_ref(v___x_624_);
v___x_625_ = l_Lean_Expr_app___override(v___x_623_, v___x_624_);
v___x_626_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__22, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__22_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__22);
v___x_627_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__26, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__26_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__26);
v___x_628_ = lean_unsigned_to_nat(1u);
v___x_629_ = lean_nat_sub(v_val_613_, v___x_628_);
lean_dec(v_val_613_);
v___x_630_ = l_Lean_mkNatLit(v___x_629_);
v___x_631_ = l_Lean_Expr_app___override(v___x_627_, v___x_630_);
lean_inc_ref(v_r_621_);
v___x_632_ = l_Lean_mkApp3(v___x_626_, v___x_624_, v___x_631_, v_r_621_);
v___x_633_ = l_Lean_mkApp3(v___x_622_, v___x_625_, v_r_621_, v___x_632_);
if (v_isShared_616_ == 0)
{
lean_ctor_set(v___x_615_, 0, v___x_633_);
v___x_635_ = v___x_615_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_636_; 
v_reuseFailAlloc_636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_636_, 0, v___x_633_);
v___x_635_ = v_reuseFailAlloc_636_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
return v___x_635_;
}
}
}
}
else
{
lean_object* v___x_612_; 
lean_dec(v_val_585_);
v___x_612_ = lean_box(0);
return v___x_612_;
}
}
}
}
else
{
lean_object* v_arg_638_; lean_object* v___x_639_; 
lean_dec_ref(v___x_603_);
lean_dec_ref(v_arg_551_);
v_arg_638_ = lean_ctor_get(v___x_591_, 1);
lean_inc_ref(v_arg_638_);
lean_dec_ref(v___x_591_);
v___x_639_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_arg_638_);
if (!lean_is_scalar(v___x_639_))
{
lean_object* v_val_641_; lean_object* v___x_643_; uint8_t v_isShared_644_; uint8_t v_isSharedCheck_649_; 
v_val_641_ = lean_ctor_get(v___x_639_, 0);
v_isSharedCheck_649_ = !lean_is_exclusive(v___x_639_);
if (v_isSharedCheck_649_ == 0)
{
v___x_643_ = v___x_639_;
v_isShared_644_ = v_isSharedCheck_649_;
goto v_resetjp_642_;
}
else
{
lean_inc(v_val_641_);
lean_dec(v___x_639_);
v___x_643_ = lean_box(0);
v_isShared_644_ = v_isSharedCheck_649_;
goto v_resetjp_642_;
}
v_resetjp_642_:
{
lean_object* v___x_645_; lean_object* v___x_647_; 
v___x_645_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey(v_val_641_, v_val_585_);
if (v_isShared_644_ == 0)
{
lean_ctor_set(v___x_643_, 0, v___x_645_);
v___x_647_ = v___x_643_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_645_);
v___x_647_ = v_reuseFailAlloc_648_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
return v___x_647_;
}
}
}
else
{
lean_object* v___x_640_; 
lean_dec(v_val_585_);
v___x_640_ = lean_box(0);
return v___x_640_;
}
}
}
}
else
{
lean_object* v___x_650_; lean_object* v___x_652_; 
lean_dec_ref(v___x_591_);
lean_dec_ref(v_arg_551_);
v___x_650_ = l_Lean_mkNatLit(v_val_585_);
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 0, v___x_650_);
v___x_652_ = v___x_587_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v___x_650_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
return v___x_652_;
}
}
}
else
{
uint8_t v___x_654_; lean_object* v___x_655_; lean_object* v_r_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_663_; 
lean_dec_ref(v___x_591_);
lean_dec_ref(v_arg_551_);
v___x_654_ = lean_uint8_of_nat(v_val_585_);
lean_dec(v_val_585_);
v___x_655_ = lean_uint8_to_nat(v___x_654_);
v_r_656_ = l_Lean_mkRawNatLit(v___x_655_);
v___x_657_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19);
v___x_658_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__28, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__28_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__28);
v___x_659_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__29, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__29_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__29);
lean_inc_ref(v_r_656_);
v___x_660_ = l_Lean_Expr_app___override(v___x_659_, v_r_656_);
v___x_661_ = l_Lean_mkApp3(v___x_657_, v___x_658_, v_r_656_, v___x_660_);
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 0, v___x_661_);
v___x_663_ = v___x_587_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v___x_661_);
v___x_663_ = v_reuseFailAlloc_664_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
return v___x_663_;
}
}
}
else
{
uint16_t v___x_665_; lean_object* v___x_666_; lean_object* v_r_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_674_; 
lean_dec_ref(v___x_591_);
lean_dec_ref(v_arg_551_);
v___x_665_ = lean_uint16_of_nat(v_val_585_);
lean_dec(v_val_585_);
v___x_666_ = lean_uint16_to_nat(v___x_665_);
v_r_667_ = l_Lean_mkRawNatLit(v___x_666_);
v___x_668_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19);
v___x_669_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__31, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__31_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__31);
v___x_670_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__32, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__32_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__32);
lean_inc_ref(v_r_667_);
v___x_671_ = l_Lean_Expr_app___override(v___x_670_, v_r_667_);
v___x_672_ = l_Lean_mkApp3(v___x_668_, v___x_669_, v_r_667_, v___x_671_);
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 0, v___x_672_);
v___x_674_ = v___x_587_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_672_);
v___x_674_ = v_reuseFailAlloc_675_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
return v___x_674_;
}
}
}
else
{
uint32_t v___x_676_; lean_object* v___x_677_; lean_object* v_r_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_685_; 
lean_dec_ref(v___x_591_);
lean_dec_ref(v_arg_551_);
v___x_676_ = lean_uint32_of_nat(v_val_585_);
lean_dec(v_val_585_);
v___x_677_ = lean_uint32_to_nat(v___x_676_);
v_r_678_ = l_Lean_mkRawNatLit(v___x_677_);
v___x_679_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19);
v___x_680_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__34, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__34_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__34);
v___x_681_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__35, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__35_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__35);
lean_inc_ref(v_r_678_);
v___x_682_ = l_Lean_Expr_app___override(v___x_681_, v_r_678_);
v___x_683_ = l_Lean_mkApp3(v___x_679_, v___x_680_, v_r_678_, v___x_682_);
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 0, v___x_683_);
v___x_685_ = v___x_587_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_686_; 
v_reuseFailAlloc_686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_686_, 0, v___x_683_);
v___x_685_ = v_reuseFailAlloc_686_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
return v___x_685_;
}
}
}
else
{
uint64_t v___x_687_; lean_object* v___x_688_; lean_object* v_r_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_696_; 
lean_dec_ref(v___x_591_);
lean_dec_ref(v_arg_551_);
v___x_687_ = lean_uint64_of_nat(v_val_585_);
lean_dec(v_val_585_);
v___x_688_ = lean_uint64_to_nat(v___x_687_);
v_r_689_ = l_Lean_mkRawNatLit(v___x_688_);
v___x_690_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19);
v___x_691_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__37, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__37_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__37);
v___x_692_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__38, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__38_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__38);
lean_inc_ref(v_r_689_);
v___x_693_ = l_Lean_Expr_app___override(v___x_692_, v_r_689_);
v___x_694_ = l_Lean_mkApp3(v___x_690_, v___x_691_, v_r_689_, v___x_693_);
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 0, v___x_694_);
v___x_696_ = v___x_587_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v___x_694_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
}
}
}
else
{
lean_object* v___x_584_; 
lean_dec_ref(v_arg_551_);
v___x_584_ = lean_box(0);
return v___x_584_;
}
}
}
}
else
{
lean_dec_ref(v___x_558_);
v_w_502_ = v_arg_557_;
v_v_503_ = v_arg_551_;
goto v___jp_501_;
}
}
}
else
{
lean_object* v___x_699_; 
lean_dec_ref(v___x_552_);
v___x_699_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_arg_551_);
if (!lean_is_scalar(v___x_699_))
{
lean_object* v_val_701_; lean_object* v___x_703_; uint8_t v_isShared_704_; uint8_t v_isSharedCheck_713_; 
v_val_701_ = lean_ctor_get(v___x_699_, 0);
v_isSharedCheck_713_ = !lean_is_exclusive(v___x_699_);
if (v_isSharedCheck_713_ == 0)
{
v___x_703_ = v___x_699_;
v_isShared_704_ = v_isSharedCheck_713_;
goto v_resetjp_702_;
}
else
{
lean_inc(v_val_701_);
lean_dec(v___x_699_);
v___x_703_ = lean_box(0);
v_isShared_704_ = v_isSharedCheck_713_;
goto v_resetjp_702_;
}
v_resetjp_702_:
{
uint32_t v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_711_; 
v___x_705_ = l_Char_ofNat(v_val_701_);
lean_dec(v_val_701_);
v___x_706_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__39, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__39_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__39);
v___x_707_ = lean_uint32_to_nat(v___x_705_);
v___x_708_ = l_Lean_mkRawNatLit(v___x_707_);
v___x_709_ = l_Lean_Expr_app___override(v___x_706_, v___x_708_);
if (v_isShared_704_ == 0)
{
lean_ctor_set(v___x_703_, 0, v___x_709_);
v___x_711_ = v___x_703_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v___x_709_);
v___x_711_ = v_reuseFailAlloc_712_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
return v___x_711_;
}
}
}
else
{
lean_object* v___x_700_; 
v___x_700_ = lean_box(0);
return v___x_700_;
}
}
}
}
else
{
lean_object* v___x_714_; 
v___x_714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_714_, 0, v_e_500_);
return v___x_714_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getCanonicalMatchValue_x3f(lean_object* v_e_725_){
_start:
{
lean_object* v___x_726_; 
lean_inc_ref(v_e_725_);
v___x_726_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f(v_e_725_);
if (!lean_is_scalar(v___x_726_))
{
lean_object* v_val_727_; uint8_t v___x_728_; 
v_val_727_ = lean_ctor_get(v___x_726_, 0);
v___x_728_ = lean_expr_eqv(v_val_727_, v_e_725_);
lean_dec_ref(v_e_725_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; 
lean_dec_ref_known(v___x_726_, 1);
v___x_729_ = lean_box(0);
return v___x_729_;
}
else
{
return v___x_726_;
}
}
else
{
lean_dec_ref(v_e_725_);
return v___x_726_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatchValueKey_x3f___lam__0(lean_object* v_e_730_, lean_object* v_x_731_){
_start:
{
lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_732_ = lean_box(0);
v___x_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_733_, 0, v___x_732_);
lean_ctor_set(v___x_733_, 1, v_e_730_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatchValueKey_x3f(lean_object* v_e_766_){
_start:
{
float v___y_768_; double v___y_772_; float v___y_776_; double v___y_780_; lean_object* v___y_784_; uint8_t v___y_785_; lean_object* v___y_786_; lean_object* v___y_787_; uint8_t v_s_788_; lean_object* v___y_799_; uint8_t v___y_800_; lean_object* v___y_856_; lean_object* v_val_859_; lean_object* v_snd_860_; lean_object* v___y_867_; lean_object* v___x_874_; 
lean_inc_ref(v_e_766_);
v___x_874_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f(v_e_766_);
if (lean_obj_tag(v___x_874_) == 1)
{
lean_dec_ref(v_e_766_);
return v___x_874_;
}
else
{
lean_object* v___x_875_; uint8_t v___x_876_; 
lean_dec(v___x_874_);
v___x_875_ = l_Lean_Expr_cleanupAnnotations(v_e_766_);
v___x_876_ = l_Lean_Expr_isApp(v___x_875_);
if (v___x_876_ == 0)
{
lean_object* v___x_877_; lean_object* v___x_878_; 
lean_dec_ref(v___x_875_);
v___x_877_ = lean_box(0);
v___x_878_ = l_Lean_Meta_getMatchValueKey_x3f___lam__0(v_e_766_, v___x_877_);
v___y_867_ = v___x_878_;
goto v___jp_866_;
}
else
{
lean_object* v___x_879_; uint8_t v___x_880_; 
v___x_879_ = l_Lean_Expr_appFnCleanup___redArg(v___x_875_);
v___x_880_ = l_Lean_Expr_isApp(v___x_879_);
if (v___x_880_ == 0)
{
lean_object* v___x_881_; lean_object* v___x_882_; 
lean_dec_ref(v___x_879_);
lean_dec_ref(v___x_875_);
v___x_881_ = lean_box(0);
v___x_882_ = l_Lean_Meta_getMatchValueKey_x3f___lam__0(v_e_766_, v___x_881_);
v___y_867_ = v___x_882_;
goto v___jp_866_;
}
else
{
lean_object* v___x_883_; uint8_t v___x_884_; 
v___x_883_ = l_Lean_Expr_appFnCleanup___redArg(v___x_879_);
v___x_884_ = l_Lean_Expr_isApp(v___x_883_);
if (v___x_884_ == 0)
{
lean_object* v___x_885_; lean_object* v___x_886_; 
lean_dec_ref(v___x_883_);
lean_dec_ref(v___x_879_);
lean_dec_ref(v___x_875_);
v___x_885_ = lean_box(0);
v___x_886_ = l_Lean_Meta_getMatchValueKey_x3f___lam__0(v_e_766_, v___x_885_);
v___y_867_ = v___x_886_;
goto v___jp_866_;
}
else
{
lean_object* v___x_887_; lean_object* v___x_888_; uint8_t v___x_889_; 
v___x_887_ = l_Lean_Expr_appFnCleanup___redArg(v___x_883_);
lean_dec_ref(v___x_883_);
v___x_888_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__13));
v___x_889_ = l_Lean_Expr_isConstOf(v___x_887_, v___x_888_);
lean_dec_ref(v___x_887_);
if (v___x_889_ == 0)
{
lean_object* v___x_890_; lean_object* v___x_891_; 
lean_dec_ref(v___x_879_);
lean_dec_ref(v___x_875_);
v___x_890_ = lean_box(0);
v___x_891_ = l_Lean_Meta_getMatchValueKey_x3f___lam__0(v_e_766_, v___x_890_);
v___y_867_ = v___x_891_;
goto v___jp_866_;
}
else
{
lean_object* v_arg_892_; lean_object* v_arg_893_; 
lean_dec_ref(v_e_766_);
v_arg_892_ = lean_ctor_get(v___x_875_, 1);
lean_inc_ref(v_arg_892_);
lean_dec_ref(v___x_875_);
v_arg_893_ = lean_ctor_get(v___x_879_, 1);
lean_inc_ref(v_arg_893_);
lean_dec_ref(v___x_879_);
v_val_859_ = v_arg_893_;
v_snd_860_ = v_arg_892_;
goto v___jp_858_;
}
}
}
}
}
v___jp_767_:
{
lean_object* v___x_769_; lean_object* v___x_770_; 
v___x_769_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key(v___y_768_);
v___x_770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_770_, 0, v___x_769_);
return v___x_770_;
}
v___jp_771_:
{
lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_773_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey(v___y_772_);
v___x_774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
return v___x_774_;
}
v___jp_775_:
{
lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_777_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key(v___y_776_);
v___x_778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
return v___x_778_;
}
v___jp_779_:
{
lean_object* v___x_781_; lean_object* v___x_782_; 
v___x_781_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey(v___y_780_);
v___x_782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_782_, 0, v___x_781_);
return v___x_782_;
}
v___jp_783_:
{
lean_object* v___x_789_; uint8_t v___x_790_; 
v___x_789_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__1));
v___x_790_ = l_Lean_Expr_isConstOf(v___y_786_, v___x_789_);
if (v___x_790_ == 0)
{
lean_object* v___x_791_; uint8_t v___x_792_; 
v___x_791_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__3));
v___x_792_ = l_Lean_Expr_isConstOf(v___y_786_, v___x_791_);
lean_dec_ref(v___y_786_);
if (v___x_792_ == 0)
{
lean_object* v___x_793_; 
lean_dec(v___y_787_);
lean_dec(v___y_784_);
v___x_793_ = lean_box(0);
return v___x_793_;
}
else
{
float v___x_794_; 
v___x_794_ = l_Float32_ofScientific(v___y_784_, v_s_788_, v___y_787_);
if (v___y_785_ == 0)
{
v___y_776_ = v___x_794_;
goto v___jp_775_;
}
else
{
float v___x_795_; 
v___x_795_ = lean_float32_negate(v___x_794_);
v___y_776_ = v___x_795_;
goto v___jp_775_;
}
}
}
else
{
double v___x_796_; 
lean_dec_ref(v___y_786_);
v___x_796_ = l_Float_ofScientific(v___y_784_, v_s_788_, v___y_787_);
if (v___y_785_ == 0)
{
v___y_780_ = v___x_796_;
goto v___jp_779_;
}
else
{
double v___x_797_; 
v___x_797_ = lean_float_negate(v___x_796_);
v___y_780_ = v___x_797_;
goto v___jp_779_;
}
}
}
v___jp_798_:
{
lean_object* v___x_801_; uint8_t v___x_802_; 
v___x_801_ = l_Lean_Expr_cleanupAnnotations(v___y_799_);
lean_dec_ref(v___y_799_);
v___x_802_ = l_Lean_Expr_isApp(v___x_801_);
if (v___x_802_ == 0)
{
lean_object* v___x_803_; 
lean_dec_ref(v___x_801_);
v___x_803_ = lean_box(0);
return v___x_803_;
}
else
{
lean_object* v___x_804_; uint8_t v___x_805_; 
v___x_804_ = l_Lean_Expr_appFnCleanup___redArg(v___x_801_);
v___x_805_ = l_Lean_Expr_isApp(v___x_804_);
if (v___x_805_ == 0)
{
lean_object* v___x_806_; 
lean_dec_ref(v___x_804_);
lean_dec_ref(v___x_801_);
v___x_806_ = lean_box(0);
return v___x_806_;
}
else
{
lean_object* v___x_807_; uint8_t v___x_808_; 
v___x_807_ = l_Lean_Expr_appFnCleanup___redArg(v___x_804_);
v___x_808_ = l_Lean_Expr_isApp(v___x_807_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; 
lean_dec_ref(v___x_807_);
lean_dec_ref(v___x_804_);
lean_dec_ref(v___x_801_);
v___x_809_ = lean_box(0);
return v___x_809_;
}
else
{
lean_object* v_arg_810_; lean_object* v_arg_811_; lean_object* v___x_812_; lean_object* v___x_813_; uint8_t v___x_814_; 
v_arg_810_ = lean_ctor_get(v___x_801_, 1);
lean_inc_ref(v_arg_810_);
lean_dec_ref(v___x_801_);
v_arg_811_ = lean_ctor_get(v___x_804_, 1);
lean_inc_ref(v_arg_811_);
lean_dec_ref(v___x_804_);
v___x_812_ = l_Lean_Expr_appFnCleanup___redArg(v___x_807_);
v___x_813_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1));
v___x_814_ = l_Lean_Expr_isConstOf(v___x_812_, v___x_813_);
if (v___x_814_ == 0)
{
uint8_t v___x_815_; 
v___x_815_ = l_Lean_Expr_isApp(v___x_812_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; 
lean_dec_ref(v___x_812_);
lean_dec_ref(v_arg_811_);
lean_dec_ref(v_arg_810_);
lean_dec_ref(v___x_807_);
v___x_816_ = lean_box(0);
return v___x_816_;
}
else
{
lean_object* v___x_817_; uint8_t v___x_818_; 
v___x_817_ = l_Lean_Expr_appFnCleanup___redArg(v___x_812_);
v___x_818_ = l_Lean_Expr_isApp(v___x_817_);
if (v___x_818_ == 0)
{
lean_object* v___x_819_; 
lean_dec_ref(v___x_817_);
lean_dec_ref(v___x_812_);
lean_dec_ref(v_arg_811_);
lean_dec_ref(v_arg_810_);
lean_dec_ref(v___x_807_);
v___x_819_ = lean_box(0);
return v___x_819_;
}
else
{
lean_object* v___x_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
v___x_820_ = l_Lean_Expr_appFnCleanup___redArg(v___x_817_);
lean_dec_ref(v___x_817_);
v___x_821_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__6));
v___x_822_ = l_Lean_Expr_isConstOf(v___x_820_, v___x_821_);
lean_dec_ref(v___x_820_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; 
lean_dec_ref(v___x_812_);
lean_dec_ref(v_arg_811_);
lean_dec_ref(v_arg_810_);
lean_dec_ref(v___x_807_);
v___x_823_ = lean_box(0);
return v___x_823_;
}
else
{
lean_object* v_arg_824_; lean_object* v___x_825_; 
v_arg_824_ = lean_ctor_get(v___x_807_, 1);
lean_inc_ref(v_arg_824_);
lean_dec_ref(v___x_807_);
v___x_825_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_arg_824_);
if (!lean_is_scalar(v___x_825_))
{
lean_object* v_val_827_; lean_object* v___x_828_; 
v_val_827_ = lean_ctor_get(v___x_825_, 0);
lean_inc(v_val_827_);
lean_dec_ref_known(v___x_825_, 1);
v___x_828_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_arg_810_);
if (!lean_is_scalar(v___x_828_))
{
lean_object* v_val_830_; lean_object* v_arg_831_; lean_object* v___x_832_; uint8_t v___x_833_; 
v_val_830_ = lean_ctor_get(v___x_828_, 0);
lean_inc(v_val_830_);
lean_dec_ref_known(v___x_828_, 1);
v_arg_831_ = lean_ctor_get(v___x_812_, 1);
lean_inc_ref(v_arg_831_);
lean_dec_ref(v___x_812_);
v___x_832_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__9));
v___x_833_ = l_Lean_Expr_isConstOf(v_arg_811_, v___x_832_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_834_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__11));
v___x_835_ = l_Lean_Expr_isConstOf(v_arg_811_, v___x_834_);
lean_dec_ref(v_arg_811_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; 
lean_dec_ref(v_arg_831_);
lean_dec(v_val_830_);
lean_dec(v_val_827_);
v___x_836_ = lean_box(0);
return v___x_836_;
}
else
{
v___y_784_ = v_val_827_;
v___y_785_ = v___y_800_;
v___y_786_ = v_arg_831_;
v___y_787_ = v_val_830_;
v_s_788_ = v___x_833_;
goto v___jp_783_;
}
}
else
{
lean_dec_ref(v_arg_811_);
v___y_784_ = v_val_827_;
v___y_785_ = v___y_800_;
v___y_786_ = v_arg_831_;
v___y_787_ = v_val_830_;
v_s_788_ = v___x_822_;
goto v___jp_783_;
}
}
else
{
lean_object* v___x_829_; 
lean_dec(v_val_827_);
lean_dec_ref(v___x_812_);
lean_dec_ref(v_arg_811_);
v___x_829_ = lean_box(0);
return v___x_829_;
}
}
else
{
lean_object* v___x_826_; 
lean_dec_ref(v___x_812_);
lean_dec_ref(v_arg_811_);
lean_dec_ref(v_arg_810_);
v___x_826_ = lean_box(0);
return v___x_826_;
}
}
}
}
}
else
{
lean_object* v___x_837_; 
lean_dec_ref(v___x_812_);
lean_dec_ref(v___x_807_);
v___x_837_ = l_Lean_Expr_rawNatLit_x3f(v_arg_811_);
if (!lean_is_scalar(v___x_837_))
{
lean_object* v_val_839_; lean_object* v___x_840_; uint8_t v___x_841_; 
v_val_839_ = lean_ctor_get(v___x_837_, 0);
lean_inc(v_val_839_);
lean_dec_ref_known(v___x_837_, 1);
v___x_840_ = l_Lean_Expr_cleanupAnnotations(v_arg_810_);
lean_dec_ref(v_arg_810_);
v___x_841_ = l_Lean_Expr_isApp(v___x_840_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; 
lean_dec_ref(v___x_840_);
lean_dec(v_val_839_);
v___x_842_ = lean_box(0);
return v___x_842_;
}
else
{
lean_object* v___x_843_; lean_object* v___x_844_; uint8_t v___x_845_; 
v___x_843_ = l_Lean_Expr_appFnCleanup___redArg(v___x_840_);
lean_dec_ref(v___x_840_);
v___x_844_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__13));
v___x_845_ = l_Lean_Expr_isConstOf(v___x_843_, v___x_844_);
if (v___x_845_ == 0)
{
lean_object* v___x_846_; uint8_t v___x_847_; 
v___x_846_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__15));
v___x_847_ = l_Lean_Expr_isConstOf(v___x_843_, v___x_846_);
lean_dec_ref(v___x_843_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; 
lean_dec(v_val_839_);
v___x_848_ = lean_box(0);
return v___x_848_;
}
else
{
if (v___y_800_ == 0)
{
double v___x_849_; 
v___x_849_ = lean_float_of_nat(v_val_839_);
lean_dec(v_val_839_);
v___y_772_ = v___x_849_;
goto v___jp_771_;
}
else
{
double v___x_850_; double v___x_851_; 
v___x_850_ = lean_float_of_nat(v_val_839_);
lean_dec(v_val_839_);
v___x_851_ = lean_float_negate(v___x_850_);
v___y_772_ = v___x_851_;
goto v___jp_771_;
}
}
}
else
{
lean_dec_ref(v___x_843_);
if (v___y_800_ == 0)
{
float v___x_852_; 
v___x_852_ = lean_float32_of_nat(v_val_839_);
lean_dec(v_val_839_);
v___y_768_ = v___x_852_;
goto v___jp_767_;
}
else
{
float v___x_853_; float v___x_854_; 
v___x_853_ = lean_float32_of_nat(v_val_839_);
lean_dec(v_val_839_);
v___x_854_ = lean_float32_negate(v___x_853_);
v___y_768_ = v___x_854_;
goto v___jp_767_;
}
}
}
}
else
{
lean_object* v___x_838_; 
lean_dec_ref(v_arg_810_);
v___x_838_ = lean_box(0);
return v___x_838_;
}
}
}
}
}
}
v___jp_855_:
{
uint8_t v___x_857_; 
v___x_857_ = 1;
v___y_799_ = v___y_856_;
v___y_800_ = v___x_857_;
goto v___jp_798_;
}
v___jp_858_:
{
lean_object* v___x_861_; uint8_t v___x_862_; 
v___x_861_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__17));
v___x_862_ = l_Lean_Expr_isConstOf(v_val_859_, v___x_861_);
if (v___x_862_ == 0)
{
lean_object* v___x_863_; uint8_t v___x_864_; 
v___x_863_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__19));
v___x_864_ = l_Lean_Expr_isConstOf(v_val_859_, v___x_863_);
lean_dec_ref(v_val_859_);
if (v___x_864_ == 0)
{
lean_object* v___x_865_; 
lean_dec_ref(v_snd_860_);
v___x_865_ = lean_box(0);
return v___x_865_;
}
else
{
v___y_856_ = v_snd_860_;
goto v___jp_855_;
}
}
else
{
lean_dec_ref(v_val_859_);
v___y_856_ = v_snd_860_;
goto v___jp_855_;
}
}
v___jp_866_:
{
lean_object* v_fst_868_; 
v_fst_868_ = lean_ctor_get(v___y_867_, 0);
if (lean_obj_tag(v_fst_868_) == 1)
{
lean_object* v_snd_869_; lean_object* v_val_870_; 
lean_inc_ref(v_fst_868_);
v_snd_869_ = lean_ctor_get(v___y_867_, 1);
lean_inc(v_snd_869_);
lean_dec_ref(v___y_867_);
v_val_870_ = lean_ctor_get(v_fst_868_, 0);
lean_inc(v_val_870_);
lean_dec_ref_known(v_fst_868_, 1);
v_val_859_ = v_val_870_;
v_snd_860_ = v_snd_869_;
goto v___jp_858_;
}
else
{
if (!lean_is_scalar(v_fst_868_))
{
lean_object* v_snd_873_; 
v_snd_873_ = lean_ctor_get(v___y_867_, 1);
lean_inc(v_snd_873_);
lean_dec_ref(v___y_867_);
v___y_856_ = v_snd_873_;
goto v___jp_855_;
}
else
{
lean_object* v_snd_871_; uint8_t v___x_872_; 
v_snd_871_ = lean_ctor_get(v___y_867_, 1);
lean_inc(v_snd_871_);
lean_dec_ref(v___y_867_);
v___x_872_ = 0;
v___y_799_ = v_snd_871_;
v___y_800_ = v___x_872_;
goto v___jp_798_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_normMatchValue(lean_object* v_e_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_){
_start:
{
lean_object* v___y_900_; uint8_t v___y_901_; 
lean_inc_ref(v_e_894_);
{
struct lean_results_1 _res = l_Lean_Meta_getFloatValue_x3f(v_e_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_900_ = _res.v0;
v___y_901_ = _res.v1;
}
if (v___y_901_ == 0)
{
if (lean_obj_tag(v___y_900_) == 1)
{
lean_object* v_val_902_; double v___x_903_; lean_object* v___x_904_; uint8_t v_tag_905_; 
lean_dec_ref(v_e_894_);
v_val_902_ = lean_ctor_get(v___y_900_, 0);
lean_inc(v_val_902_);
lean_dec_ref_known(v___y_900_, 1);
v___x_903_ = lean_unbox_float(v_val_902_);
lean_dec(v_val_902_);
v___x_904_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey(v___x_903_);
v_tag_905_ = 0;
struct lean_results_1 _res = {v___x_904_, v_tag_905_};
return _res;
}
else
{
lean_object* v___y_906_; uint8_t v___y_907_; 
lean_dec(v___y_900_);
lean_inc_ref(v_e_894_);
{
struct lean_results_1 _res = l_Lean_Meta_getFloat32Value_x3f(v_e_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_906_ = _res.v0;
v___y_907_ = _res.v1;
}
if (v___y_907_ == 0)
{
if (lean_obj_tag(v___y_906_) == 1)
{
lean_object* v_val_908_; float v___x_909_; lean_object* v___x_910_; uint8_t v_tag_911_; 
lean_dec_ref(v_e_894_);
v_val_908_ = lean_ctor_get(v___y_906_, 0);
lean_inc(v_val_908_);
lean_dec_ref_known(v___y_906_, 1);
v___x_909_ = lean_unbox_float32(v_val_908_);
lean_dec(v_val_908_);
v___x_910_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key(v___x_909_);
v_tag_911_ = 0;
struct lean_results_1 _res = {v___x_910_, v_tag_911_};
return _res;
}
else
{
uint8_t v_tag_912_; 
lean_dec(v___y_906_);
v_tag_912_ = 0;
struct lean_results_1 _res = {v_e_894_, v_tag_912_};
return _res;
}
}
else
{
uint8_t v_tag_913_; 
lean_dec_ref(v_e_894_);
v_tag_913_ = 1;
struct lean_results_1 _res = {v___y_906_, v_tag_913_};
return _res;
}
}
}
else
{
uint8_t v_tag_914_; 
lean_dec_ref(v_e_894_);
v_tag_914_ = 1;
struct lean_results_1 _res = {v___y_900_, v_tag_914_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_normMatchValue___boxed(lean_object* v_e_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_){
_start:
{
lean_object* v_res_921_; 
{
struct lean_results_1 _res = l_Lean_Meta_normMatchValue(v_e_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_);
v_res_921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_921_, 0, _res.v0);
}
lean_dec(v_a_919_);
lean_dec_ref(v_a_918_);
lean_dec(v_a_917_);
lean_dec_ref(v_a_916_);
return v_res_921_;
}
}
lean_object* runtime_initialize_Lean_Meta_LitValues(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Match_Value(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Match_Value(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_LitValues(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Match_Value(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Match_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Match_Value(builtin);
}
#ifdef __cplusplus
}
#endif
