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
lean_object* l_Lean_Meta_getFloatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_float_to_bits(double);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getFloat32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t lean_float32_to_bits(float);
lean_object* lean_uint32_to_nat(uint32_t);
uint32_t lean_int32_of_nat(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
uint16_t lean_int16_of_nat(lean_object*);
lean_object* l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getFinValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getBitVecValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getStringValue_x3f(lean_object*);
lean_object* l_Lean_Meta_getByteArrayValue_x3f(lean_object*);
lean_object* l_Lean_Meta_getCharValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getUInt8Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getUInt16Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getUInt32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getUInt64Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getInt8Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getInt16Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getInt32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getInt64Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatchValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_normMatchValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_normMatchValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
lean_object* v___x_5_; 
v___x_5_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5_, 0, v_e_1_);
return v___x_5_;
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
lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v___x_22_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_22_, 0, v_fst_9_);
return v___x_22_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg(v_e_26_, v___y_27_);
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg(v_e_30_, v___y_32_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___boxed(lean_object* v_e_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0(v_e_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatchValue(lean_object* v_e_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
lean_object* v___x_50_; lean_object* v_a_51_; lean_object* v___x_52_; 
v___x_50_ = l_Lean_instantiateMVars___at___00Lean_Meta_isMatchValue_spec__0___redArg(v_e_44_, v_a_46_);
v_a_51_ = lean_ctor_get(v___x_50_, 0);
lean_inc(v_a_51_);
lean_dec_ref(v___x_50_);
v___x_52_ = l_Lean_Meta_getNatValue_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_52_) == 0)
{
lean_object* v_a_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_330_; 
v_a_53_ = lean_ctor_get(v___x_52_, 0);
v_isSharedCheck_330_ = !lean_is_exclusive(v___x_52_);
if (v_isSharedCheck_330_ == 0)
{
v___x_55_ = v___x_52_;
v_isShared_56_ = v_isSharedCheck_330_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_a_53_);
lean_dec(v___x_52_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_330_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
if (!lean_is_scalar(v_a_53_))
{
uint8_t v___x_325_; lean_object* v___x_326_; lean_object* v___x_328_; 
lean_dec_ref_known(v_a_53_, 1);
lean_dec(v_a_51_);
v___x_325_ = 1;
v___x_326_ = lean_box(v___x_325_);
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 0, v___x_326_);
v___x_328_ = v___x_55_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v___x_326_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
else
{
uint8_t v___x_57_; uint8_t v___x_58_; lean_object* v___x_59_; 
lean_del_object(v___x_55_);
v___x_57_ = 0;
v___x_58_ = 1;
lean_inc(v_a_51_);
v___x_59_ = l_Lean_Meta_getIntValue_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_59_) == 0)
{
lean_object* v_a_60_; lean_object* v___x_62_; uint8_t v_isShared_63_; uint8_t v_isSharedCheck_316_; 
v_a_60_ = lean_ctor_get(v___x_59_, 0);
v_isSharedCheck_316_ = !lean_is_exclusive(v___x_59_);
if (v_isSharedCheck_316_ == 0)
{
v___x_62_ = v___x_59_;
v_isShared_63_ = v_isSharedCheck_316_;
goto v_resetjp_61_;
}
else
{
lean_inc(v_a_60_);
lean_dec(v___x_59_);
v___x_62_ = lean_box(0);
v_isShared_63_ = v_isSharedCheck_316_;
goto v_resetjp_61_;
}
v_resetjp_61_:
{
if (!lean_is_scalar(v_a_60_))
{
lean_object* v___x_312_; lean_object* v___x_314_; 
lean_dec_ref_known(v_a_60_, 1);
lean_dec(v_a_51_);
v___x_312_ = lean_box(v___x_58_);
if (v_isShared_63_ == 0)
{
lean_ctor_set(v___x_62_, 0, v___x_312_);
v___x_314_ = v___x_62_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v___x_312_);
v___x_314_ = v_reuseFailAlloc_315_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
return v___x_314_;
}
}
else
{
lean_object* v___x_64_; 
lean_del_object(v___x_62_);
lean_inc(v_a_51_);
v___x_64_ = l_Lean_Meta_getFinValue_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_64_) == 0)
{
lean_object* v_a_65_; lean_object* v___x_67_; uint8_t v_isShared_68_; uint8_t v_isSharedCheck_303_; 
v_a_65_ = lean_ctor_get(v___x_64_, 0);
v_isSharedCheck_303_ = !lean_is_exclusive(v___x_64_);
if (v_isSharedCheck_303_ == 0)
{
v___x_67_ = v___x_64_;
v_isShared_68_ = v_isSharedCheck_303_;
goto v_resetjp_66_;
}
else
{
lean_inc(v_a_65_);
lean_dec(v___x_64_);
v___x_67_ = lean_box(0);
v_isShared_68_ = v_isSharedCheck_303_;
goto v_resetjp_66_;
}
v_resetjp_66_:
{
if (!lean_is_scalar(v_a_65_))
{
lean_object* v___x_299_; lean_object* v___x_301_; 
lean_dec_ref_known(v_a_65_, 1);
lean_dec(v_a_51_);
v___x_299_ = lean_box(v___x_58_);
if (v_isShared_68_ == 0)
{
lean_ctor_set(v___x_67_, 0, v___x_299_);
v___x_301_ = v___x_67_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_299_);
v___x_301_ = v_reuseFailAlloc_302_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
return v___x_301_;
}
}
else
{
lean_object* v___x_69_; 
lean_del_object(v___x_67_);
lean_inc(v_a_51_);
v___x_69_ = l_Lean_Meta_getBitVecValue_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_69_) == 0)
{
lean_object* v_a_70_; lean_object* v___x_72_; uint8_t v_isShared_73_; uint8_t v_isSharedCheck_290_; 
v_a_70_ = lean_ctor_get(v___x_69_, 0);
v_isSharedCheck_290_ = !lean_is_exclusive(v___x_69_);
if (v_isSharedCheck_290_ == 0)
{
v___x_72_ = v___x_69_;
v_isShared_73_ = v_isSharedCheck_290_;
goto v_resetjp_71_;
}
else
{
lean_inc(v_a_70_);
lean_dec(v___x_69_);
v___x_72_ = lean_box(0);
v_isShared_73_ = v_isSharedCheck_290_;
goto v_resetjp_71_;
}
v_resetjp_71_:
{
if (!lean_is_scalar(v_a_70_))
{
lean_object* v___x_286_; lean_object* v___x_288_; 
lean_dec_ref_known(v_a_70_, 1);
lean_dec(v_a_51_);
v___x_286_ = lean_box(v___x_58_);
if (v_isShared_73_ == 0)
{
lean_ctor_set(v___x_72_, 0, v___x_286_);
v___x_288_ = v___x_72_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v___x_286_);
v___x_288_ = v_reuseFailAlloc_289_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
return v___x_288_;
}
}
else
{
lean_object* v___x_74_; 
lean_inc(v_a_51_);
v___x_74_ = l_Lean_Meta_getStringValue_x3f(v_a_51_);
if (!lean_is_scalar(v___x_74_))
{
lean_object* v___x_282_; lean_object* v___x_284_; 
lean_dec_ref_known(v___x_74_, 1);
lean_dec(v_a_51_);
v___x_282_ = lean_box(v___x_58_);
if (v_isShared_73_ == 0)
{
lean_ctor_set(v___x_72_, 0, v___x_282_);
v___x_284_ = v___x_72_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___x_282_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
else
{
lean_object* v___x_75_; 
lean_inc(v_a_51_);
v___x_75_ = l_Lean_Meta_getByteArrayValue_x3f(v_a_51_);
if (!lean_is_scalar(v___x_75_))
{
lean_object* v___x_278_; lean_object* v___x_280_; 
lean_dec_ref_known(v___x_75_, 1);
lean_dec(v_a_51_);
v___x_278_ = lean_box(v___x_58_);
if (v_isShared_73_ == 0)
{
lean_ctor_set(v___x_72_, 0, v___x_278_);
v___x_280_ = v___x_72_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v___x_278_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
return v___x_280_;
}
}
else
{
lean_object* v___x_76_; 
lean_del_object(v___x_72_);
lean_inc(v_a_51_);
v___x_76_ = l_Lean_Meta_getCharValue_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_76_) == 0)
{
lean_object* v_a_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_269_; 
v_a_77_ = lean_ctor_get(v___x_76_, 0);
v_isSharedCheck_269_ = !lean_is_exclusive(v___x_76_);
if (v_isSharedCheck_269_ == 0)
{
v___x_79_ = v___x_76_;
v_isShared_80_ = v_isSharedCheck_269_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_a_77_);
lean_dec(v___x_76_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_269_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
if (!lean_is_scalar(v_a_77_))
{
lean_object* v___x_265_; lean_object* v___x_267_; 
lean_dec_ref_known(v_a_77_, 1);
lean_dec(v_a_51_);
v___x_265_ = lean_box(v___x_58_);
if (v_isShared_80_ == 0)
{
lean_ctor_set(v___x_79_, 0, v___x_265_);
v___x_267_ = v___x_79_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v___x_265_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
return v___x_267_;
}
}
else
{
lean_object* v___x_81_; 
lean_del_object(v___x_79_);
lean_inc(v_a_51_);
v___x_81_ = l_Lean_Meta_getUInt8Value_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_81_) == 0)
{
lean_object* v_a_82_; lean_object* v___x_84_; uint8_t v_isShared_85_; uint8_t v_isSharedCheck_256_; 
v_a_82_ = lean_ctor_get(v___x_81_, 0);
v_isSharedCheck_256_ = !lean_is_exclusive(v___x_81_);
if (v_isSharedCheck_256_ == 0)
{
v___x_84_ = v___x_81_;
v_isShared_85_ = v_isSharedCheck_256_;
goto v_resetjp_83_;
}
else
{
lean_inc(v_a_82_);
lean_dec(v___x_81_);
v___x_84_ = lean_box(0);
v_isShared_85_ = v_isSharedCheck_256_;
goto v_resetjp_83_;
}
v_resetjp_83_:
{
if (!lean_is_scalar(v_a_82_))
{
lean_object* v___x_252_; lean_object* v___x_254_; 
lean_dec_ref_known(v_a_82_, 1);
lean_dec(v_a_51_);
v___x_252_ = lean_box(v___x_58_);
if (v_isShared_85_ == 0)
{
lean_ctor_set(v___x_84_, 0, v___x_252_);
v___x_254_ = v___x_84_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_252_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
else
{
lean_object* v___x_86_; 
lean_del_object(v___x_84_);
lean_inc(v_a_51_);
v___x_86_ = l_Lean_Meta_getUInt16Value_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_86_) == 0)
{
lean_object* v_a_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_243_; 
v_a_87_ = lean_ctor_get(v___x_86_, 0);
v_isSharedCheck_243_ = !lean_is_exclusive(v___x_86_);
if (v_isSharedCheck_243_ == 0)
{
v___x_89_ = v___x_86_;
v_isShared_90_ = v_isSharedCheck_243_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_a_87_);
lean_dec(v___x_86_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_243_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
if (!lean_is_scalar(v_a_87_))
{
lean_object* v___x_239_; lean_object* v___x_241_; 
lean_dec_ref_known(v_a_87_, 1);
lean_dec(v_a_51_);
v___x_239_ = lean_box(v___x_58_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 0, v___x_239_);
v___x_241_ = v___x_89_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v___x_239_);
v___x_241_ = v_reuseFailAlloc_242_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
return v___x_241_;
}
}
else
{
lean_object* v___x_91_; 
lean_del_object(v___x_89_);
lean_inc(v_a_51_);
v___x_91_ = l_Lean_Meta_getUInt32Value_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_91_) == 0)
{
lean_object* v_a_92_; lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_230_; 
v_a_92_ = lean_ctor_get(v___x_91_, 0);
v_isSharedCheck_230_ = !lean_is_exclusive(v___x_91_);
if (v_isSharedCheck_230_ == 0)
{
v___x_94_ = v___x_91_;
v_isShared_95_ = v_isSharedCheck_230_;
goto v_resetjp_93_;
}
else
{
lean_inc(v_a_92_);
lean_dec(v___x_91_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_230_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
if (!lean_is_scalar(v_a_92_))
{
lean_object* v___x_226_; lean_object* v___x_228_; 
lean_dec_ref_known(v_a_92_, 1);
lean_dec(v_a_51_);
v___x_226_ = lean_box(v___x_58_);
if (v_isShared_95_ == 0)
{
lean_ctor_set(v___x_94_, 0, v___x_226_);
v___x_228_ = v___x_94_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v___x_226_);
v___x_228_ = v_reuseFailAlloc_229_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
return v___x_228_;
}
}
else
{
lean_object* v___x_96_; 
lean_del_object(v___x_94_);
lean_inc(v_a_51_);
v___x_96_ = l_Lean_Meta_getUInt64Value_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_96_) == 0)
{
lean_object* v_a_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_217_; 
v_a_97_ = lean_ctor_get(v___x_96_, 0);
v_isSharedCheck_217_ = !lean_is_exclusive(v___x_96_);
if (v_isSharedCheck_217_ == 0)
{
v___x_99_ = v___x_96_;
v_isShared_100_ = v_isSharedCheck_217_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_a_97_);
lean_dec(v___x_96_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_217_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
if (!lean_is_scalar(v_a_97_))
{
lean_object* v___x_213_; lean_object* v___x_215_; 
lean_dec_ref_known(v_a_97_, 1);
lean_dec(v_a_51_);
v___x_213_ = lean_box(v___x_58_);
if (v_isShared_100_ == 0)
{
lean_ctor_set(v___x_99_, 0, v___x_213_);
v___x_215_ = v___x_99_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_213_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
else
{
lean_object* v___x_101_; 
lean_del_object(v___x_99_);
lean_inc(v_a_51_);
v___x_101_ = l_Lean_Meta_getInt8Value_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_101_) == 0)
{
lean_object* v_a_102_; lean_object* v___x_104_; uint8_t v_isShared_105_; uint8_t v_isSharedCheck_204_; 
v_a_102_ = lean_ctor_get(v___x_101_, 0);
v_isSharedCheck_204_ = !lean_is_exclusive(v___x_101_);
if (v_isSharedCheck_204_ == 0)
{
v___x_104_ = v___x_101_;
v_isShared_105_ = v_isSharedCheck_204_;
goto v_resetjp_103_;
}
else
{
lean_inc(v_a_102_);
lean_dec(v___x_101_);
v___x_104_ = lean_box(0);
v_isShared_105_ = v_isSharedCheck_204_;
goto v_resetjp_103_;
}
v_resetjp_103_:
{
if (!lean_is_scalar(v_a_102_))
{
lean_object* v___x_200_; lean_object* v___x_202_; 
lean_dec_ref_known(v_a_102_, 1);
lean_dec(v_a_51_);
v___x_200_ = lean_box(v___x_58_);
if (v_isShared_105_ == 0)
{
lean_ctor_set(v___x_104_, 0, v___x_200_);
v___x_202_ = v___x_104_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_200_);
v___x_202_ = v_reuseFailAlloc_203_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
return v___x_202_;
}
}
else
{
lean_object* v___x_106_; 
lean_del_object(v___x_104_);
lean_inc(v_a_51_);
v___x_106_ = l_Lean_Meta_getInt16Value_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_106_) == 0)
{
lean_object* v_a_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_191_; 
v_a_107_ = lean_ctor_get(v___x_106_, 0);
v_isSharedCheck_191_ = !lean_is_exclusive(v___x_106_);
if (v_isSharedCheck_191_ == 0)
{
v___x_109_ = v___x_106_;
v_isShared_110_ = v_isSharedCheck_191_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_a_107_);
lean_dec(v___x_106_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_191_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
if (!lean_is_scalar(v_a_107_))
{
lean_object* v___x_187_; lean_object* v___x_189_; 
lean_dec_ref_known(v_a_107_, 1);
lean_dec(v_a_51_);
v___x_187_ = lean_box(v___x_58_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 0, v___x_187_);
v___x_189_ = v___x_109_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_187_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
else
{
lean_object* v___x_111_; 
lean_del_object(v___x_109_);
lean_inc(v_a_51_);
v___x_111_ = l_Lean_Meta_getInt32Value_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_111_) == 0)
{
lean_object* v_a_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_178_; 
v_a_112_ = lean_ctor_get(v___x_111_, 0);
v_isSharedCheck_178_ = !lean_is_exclusive(v___x_111_);
if (v_isSharedCheck_178_ == 0)
{
v___x_114_ = v___x_111_;
v_isShared_115_ = v_isSharedCheck_178_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_a_112_);
lean_dec(v___x_111_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_178_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
if (!lean_is_scalar(v_a_112_))
{
lean_object* v___x_174_; lean_object* v___x_176_; 
lean_dec_ref_known(v_a_112_, 1);
lean_dec(v_a_51_);
v___x_174_ = lean_box(v___x_58_);
if (v_isShared_115_ == 0)
{
lean_ctor_set(v___x_114_, 0, v___x_174_);
v___x_176_ = v___x_114_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v___x_174_);
v___x_176_ = v_reuseFailAlloc_177_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
return v___x_176_;
}
}
else
{
lean_object* v___x_116_; 
lean_del_object(v___x_114_);
lean_inc(v_a_51_);
v___x_116_ = l_Lean_Meta_getInt64Value_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_116_) == 0)
{
lean_object* v_a_117_; lean_object* v___x_119_; uint8_t v_isShared_120_; uint8_t v_isSharedCheck_165_; 
v_a_117_ = lean_ctor_get(v___x_116_, 0);
v_isSharedCheck_165_ = !lean_is_exclusive(v___x_116_);
if (v_isSharedCheck_165_ == 0)
{
v___x_119_ = v___x_116_;
v_isShared_120_ = v_isSharedCheck_165_;
goto v_resetjp_118_;
}
else
{
lean_inc(v_a_117_);
lean_dec(v___x_116_);
v___x_119_ = lean_box(0);
v_isShared_120_ = v_isSharedCheck_165_;
goto v_resetjp_118_;
}
v_resetjp_118_:
{
if (!lean_is_scalar(v_a_117_))
{
lean_object* v___x_161_; lean_object* v___x_163_; 
lean_dec_ref_known(v_a_117_, 1);
lean_dec(v_a_51_);
v___x_161_ = lean_box(v___x_58_);
if (v_isShared_120_ == 0)
{
lean_ctor_set(v___x_119_, 0, v___x_161_);
v___x_163_ = v___x_119_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___x_161_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
else
{
lean_object* v___x_121_; 
lean_del_object(v___x_119_);
lean_inc(v_a_51_);
v___x_121_ = l_Lean_Meta_getFloatValue_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_121_) == 0)
{
lean_object* v_a_122_; lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_152_; 
v_a_122_ = lean_ctor_get(v___x_121_, 0);
v_isSharedCheck_152_ = !lean_is_exclusive(v___x_121_);
if (v_isSharedCheck_152_ == 0)
{
v___x_124_ = v___x_121_;
v_isShared_125_ = v_isSharedCheck_152_;
goto v_resetjp_123_;
}
else
{
lean_inc(v_a_122_);
lean_dec(v___x_121_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_152_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
if (!lean_is_scalar(v_a_122_))
{
lean_object* v___x_148_; lean_object* v___x_150_; 
lean_dec_ref_known(v_a_122_, 1);
lean_dec(v_a_51_);
v___x_148_ = lean_box(v___x_58_);
if (v_isShared_125_ == 0)
{
lean_ctor_set(v___x_124_, 0, v___x_148_);
v___x_150_ = v___x_124_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v___x_148_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
else
{
lean_object* v___x_126_; 
lean_del_object(v___x_124_);
v___x_126_ = l_Lean_Meta_getFloat32Value_x3f(v_a_51_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
if (lean_ptr_tag(v___x_126_) == 0)
{
lean_object* v_a_127_; lean_object* v___x_129_; uint8_t v_isShared_130_; uint8_t v_isSharedCheck_139_; 
v_a_127_ = lean_ctor_get(v___x_126_, 0);
v_isSharedCheck_139_ = !lean_is_exclusive(v___x_126_);
if (v_isSharedCheck_139_ == 0)
{
v___x_129_ = v___x_126_;
v_isShared_130_ = v_isSharedCheck_139_;
goto v_resetjp_128_;
}
else
{
lean_inc(v_a_127_);
lean_dec(v___x_126_);
v___x_129_ = lean_box(0);
v_isShared_130_ = v_isSharedCheck_139_;
goto v_resetjp_128_;
}
v_resetjp_128_:
{
if (!lean_is_scalar(v_a_127_))
{
lean_object* v___x_135_; lean_object* v___x_137_; 
lean_dec_ref_known(v_a_127_, 1);
v___x_135_ = lean_box(v___x_58_);
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 0, v___x_135_);
v___x_137_ = v___x_129_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v___x_135_);
v___x_137_ = v_reuseFailAlloc_138_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
return v___x_137_;
}
}
else
{
lean_object* v___x_131_; lean_object* v___x_133_; 
v___x_131_ = lean_box(v___x_57_);
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 0, v___x_131_);
v___x_133_ = v___x_129_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_131_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
}
}
else
{
lean_object* v_a_140_; lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_147_; 
v_a_140_ = lean_ctor_get(v___x_126_, 0);
v_isSharedCheck_147_ = !lean_is_exclusive(v___x_126_);
if (v_isSharedCheck_147_ == 0)
{
v___x_142_ = v___x_126_;
v_isShared_143_ = v_isSharedCheck_147_;
goto v_resetjp_141_;
}
else
{
lean_inc(v_a_140_);
lean_dec(v___x_126_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_147_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
lean_object* v___x_145_; 
if (v_isShared_143_ == 0)
{
v___x_145_ = v___x_142_;
goto v_reusejp_144_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_a_140_);
v___x_145_ = v_reuseFailAlloc_146_;
goto v_reusejp_144_;
}
v_reusejp_144_:
{
return v___x_145_;
}
}
}
}
}
}
else
{
lean_object* v_a_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_160_; 
lean_dec(v_a_51_);
v_a_153_ = lean_ctor_get(v___x_121_, 0);
v_isSharedCheck_160_ = !lean_is_exclusive(v___x_121_);
if (v_isSharedCheck_160_ == 0)
{
v___x_155_ = v___x_121_;
v_isShared_156_ = v_isSharedCheck_160_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_a_153_);
lean_dec(v___x_121_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_160_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_158_; 
if (v_isShared_156_ == 0)
{
v___x_158_ = v___x_155_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v_a_153_);
v___x_158_ = v_reuseFailAlloc_159_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
return v___x_158_;
}
}
}
}
}
}
else
{
lean_object* v_a_166_; lean_object* v___x_168_; uint8_t v_isShared_169_; uint8_t v_isSharedCheck_173_; 
lean_dec(v_a_51_);
v_a_166_ = lean_ctor_get(v___x_116_, 0);
v_isSharedCheck_173_ = !lean_is_exclusive(v___x_116_);
if (v_isSharedCheck_173_ == 0)
{
v___x_168_ = v___x_116_;
v_isShared_169_ = v_isSharedCheck_173_;
goto v_resetjp_167_;
}
else
{
lean_inc(v_a_166_);
lean_dec(v___x_116_);
v___x_168_ = lean_box(0);
v_isShared_169_ = v_isSharedCheck_173_;
goto v_resetjp_167_;
}
v_resetjp_167_:
{
lean_object* v___x_171_; 
if (v_isShared_169_ == 0)
{
v___x_171_ = v___x_168_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v_a_166_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
return v___x_171_;
}
}
}
}
}
}
else
{
lean_object* v_a_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_186_; 
lean_dec(v_a_51_);
v_a_179_ = lean_ctor_get(v___x_111_, 0);
v_isSharedCheck_186_ = !lean_is_exclusive(v___x_111_);
if (v_isSharedCheck_186_ == 0)
{
v___x_181_ = v___x_111_;
v_isShared_182_ = v_isSharedCheck_186_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_a_179_);
lean_dec(v___x_111_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_186_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v___x_184_; 
if (v_isShared_182_ == 0)
{
v___x_184_ = v___x_181_;
goto v_reusejp_183_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v_a_179_);
v___x_184_ = v_reuseFailAlloc_185_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
return v___x_184_;
}
}
}
}
}
}
else
{
lean_object* v_a_192_; lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_199_; 
lean_dec(v_a_51_);
v_a_192_ = lean_ctor_get(v___x_106_, 0);
v_isSharedCheck_199_ = !lean_is_exclusive(v___x_106_);
if (v_isSharedCheck_199_ == 0)
{
v___x_194_ = v___x_106_;
v_isShared_195_ = v_isSharedCheck_199_;
goto v_resetjp_193_;
}
else
{
lean_inc(v_a_192_);
lean_dec(v___x_106_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_199_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
lean_object* v___x_197_; 
if (v_isShared_195_ == 0)
{
v___x_197_ = v___x_194_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v_a_192_);
v___x_197_ = v_reuseFailAlloc_198_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
return v___x_197_;
}
}
}
}
}
}
else
{
lean_object* v_a_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_212_; 
lean_dec(v_a_51_);
v_a_205_ = lean_ctor_get(v___x_101_, 0);
v_isSharedCheck_212_ = !lean_is_exclusive(v___x_101_);
if (v_isSharedCheck_212_ == 0)
{
v___x_207_ = v___x_101_;
v_isShared_208_ = v_isSharedCheck_212_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_a_205_);
lean_dec(v___x_101_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_212_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___x_210_; 
if (v_isShared_208_ == 0)
{
v___x_210_ = v___x_207_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v_a_205_);
v___x_210_ = v_reuseFailAlloc_211_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
return v___x_210_;
}
}
}
}
}
}
else
{
lean_object* v_a_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_225_; 
lean_dec(v_a_51_);
v_a_218_ = lean_ctor_get(v___x_96_, 0);
v_isSharedCheck_225_ = !lean_is_exclusive(v___x_96_);
if (v_isSharedCheck_225_ == 0)
{
v___x_220_ = v___x_96_;
v_isShared_221_ = v_isSharedCheck_225_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_a_218_);
lean_dec(v___x_96_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_225_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___x_223_; 
if (v_isShared_221_ == 0)
{
v___x_223_ = v___x_220_;
goto v_reusejp_222_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v_a_218_);
v___x_223_ = v_reuseFailAlloc_224_;
goto v_reusejp_222_;
}
v_reusejp_222_:
{
return v___x_223_;
}
}
}
}
}
}
else
{
lean_object* v_a_231_; lean_object* v___x_233_; uint8_t v_isShared_234_; uint8_t v_isSharedCheck_238_; 
lean_dec(v_a_51_);
v_a_231_ = lean_ctor_get(v___x_91_, 0);
v_isSharedCheck_238_ = !lean_is_exclusive(v___x_91_);
if (v_isSharedCheck_238_ == 0)
{
v___x_233_ = v___x_91_;
v_isShared_234_ = v_isSharedCheck_238_;
goto v_resetjp_232_;
}
else
{
lean_inc(v_a_231_);
lean_dec(v___x_91_);
v___x_233_ = lean_box(0);
v_isShared_234_ = v_isSharedCheck_238_;
goto v_resetjp_232_;
}
v_resetjp_232_:
{
lean_object* v___x_236_; 
if (v_isShared_234_ == 0)
{
v___x_236_ = v___x_233_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v_a_231_);
v___x_236_ = v_reuseFailAlloc_237_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
return v___x_236_;
}
}
}
}
}
}
else
{
lean_object* v_a_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_251_; 
lean_dec(v_a_51_);
v_a_244_ = lean_ctor_get(v___x_86_, 0);
v_isSharedCheck_251_ = !lean_is_exclusive(v___x_86_);
if (v_isSharedCheck_251_ == 0)
{
v___x_246_ = v___x_86_;
v_isShared_247_ = v_isSharedCheck_251_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_a_244_);
lean_dec(v___x_86_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_251_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v___x_249_; 
if (v_isShared_247_ == 0)
{
v___x_249_ = v___x_246_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v_a_244_);
v___x_249_ = v_reuseFailAlloc_250_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
return v___x_249_;
}
}
}
}
}
}
else
{
lean_object* v_a_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_264_; 
lean_dec(v_a_51_);
v_a_257_ = lean_ctor_get(v___x_81_, 0);
v_isSharedCheck_264_ = !lean_is_exclusive(v___x_81_);
if (v_isSharedCheck_264_ == 0)
{
v___x_259_ = v___x_81_;
v_isShared_260_ = v_isSharedCheck_264_;
goto v_resetjp_258_;
}
else
{
lean_inc(v_a_257_);
lean_dec(v___x_81_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_264_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v___x_262_; 
if (v_isShared_260_ == 0)
{
v___x_262_ = v___x_259_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v_a_257_);
v___x_262_ = v_reuseFailAlloc_263_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
return v___x_262_;
}
}
}
}
}
}
else
{
lean_object* v_a_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_277_; 
lean_dec(v_a_51_);
v_a_270_ = lean_ctor_get(v___x_76_, 0);
v_isSharedCheck_277_ = !lean_is_exclusive(v___x_76_);
if (v_isSharedCheck_277_ == 0)
{
v___x_272_ = v___x_76_;
v_isShared_273_ = v_isSharedCheck_277_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_a_270_);
lean_dec(v___x_76_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_277_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v___x_275_; 
if (v_isShared_273_ == 0)
{
v___x_275_ = v___x_272_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v_a_270_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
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
lean_object* v_a_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_298_; 
lean_dec(v_a_51_);
v_a_291_ = lean_ctor_get(v___x_69_, 0);
v_isSharedCheck_298_ = !lean_is_exclusive(v___x_69_);
if (v_isSharedCheck_298_ == 0)
{
v___x_293_ = v___x_69_;
v_isShared_294_ = v_isSharedCheck_298_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_a_291_);
lean_dec(v___x_69_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_298_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v___x_296_; 
if (v_isShared_294_ == 0)
{
v___x_296_ = v___x_293_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_a_291_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
}
}
}
}
else
{
lean_object* v_a_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_311_; 
lean_dec(v_a_51_);
v_a_304_ = lean_ctor_get(v___x_64_, 0);
v_isSharedCheck_311_ = !lean_is_exclusive(v___x_64_);
if (v_isSharedCheck_311_ == 0)
{
v___x_306_ = v___x_64_;
v_isShared_307_ = v_isSharedCheck_311_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_a_304_);
lean_dec(v___x_64_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_311_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_309_; 
if (v_isShared_307_ == 0)
{
v___x_309_ = v___x_306_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v_a_304_);
v___x_309_ = v_reuseFailAlloc_310_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
return v___x_309_;
}
}
}
}
}
}
else
{
lean_object* v_a_317_; lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_324_; 
lean_dec(v_a_51_);
v_a_317_ = lean_ctor_get(v___x_59_, 0);
v_isSharedCheck_324_ = !lean_is_exclusive(v___x_59_);
if (v_isSharedCheck_324_ == 0)
{
v___x_319_ = v___x_59_;
v_isShared_320_ = v_isSharedCheck_324_;
goto v_resetjp_318_;
}
else
{
lean_inc(v_a_317_);
lean_dec(v___x_59_);
v___x_319_ = lean_box(0);
v_isShared_320_ = v_isSharedCheck_324_;
goto v_resetjp_318_;
}
v_resetjp_318_:
{
lean_object* v___x_322_; 
if (v_isShared_320_ == 0)
{
v___x_322_ = v___x_319_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_a_317_);
v___x_322_ = v_reuseFailAlloc_323_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
return v___x_322_;
}
}
}
}
}
}
else
{
lean_object* v_a_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_338_; 
lean_dec(v_a_51_);
v_a_331_ = lean_ctor_get(v___x_52_, 0);
v_isSharedCheck_338_ = !lean_is_exclusive(v___x_52_);
if (v_isSharedCheck_338_ == 0)
{
v___x_333_ = v___x_52_;
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_a_331_);
lean_dec(v___x_52_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_336_; 
if (v_isShared_334_ == 0)
{
v___x_336_ = v___x_333_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v_a_331_);
v___x_336_ = v_reuseFailAlloc_337_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
return v___x_336_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatchValue___boxed(lean_object* v_e_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Lean_Meta_isMatchValue(v_e_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec(v_a_341_);
lean_dec_ref(v_a_340_);
return v_res_345_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__3(void){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_351_ = lean_box(0);
v___x_352_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__2));
v___x_353_ = l_Lean_mkConst(v___x_352_, v___x_351_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey(double v_x_354_){
_start:
{
lean_object* v___x_355_; uint64_t v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_355_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__3, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__3_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___closed__3);
v___x_356_ = lean_float_to_bits(v_x_354_);
v___x_357_ = lean_uint64_to_nat(v___x_356_);
v___x_358_ = l_Lean_mkRawNatLit(v___x_357_);
v___x_359_ = l_Lean_Expr_app___override(v___x_355_, v___x_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey___boxed(lean_object* v_x_360_){
_start:
{
double v_x_boxed_361_; lean_object* v_res_362_; 
v_x_boxed_361_ = lean_unbox_float(v_x_360_);
lean_dec_ref(v_x_360_);
v_res_362_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey(v_x_boxed_361_);
return v_res_362_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__2(void){
_start:
{
lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_367_ = lean_box(0);
v___x_368_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__1));
v___x_369_ = l_Lean_mkConst(v___x_368_, v___x_367_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key(float v_x_370_){
_start:
{
lean_object* v___x_371_; uint32_t v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_371_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__2, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__2_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___closed__2);
v___x_372_ = lean_float32_to_bits(v_x_370_);
v___x_373_ = lean_uint32_to_nat(v___x_372_);
v___x_374_ = l_Lean_mkRawNatLit(v___x_373_);
v___x_375_ = l_Lean_Expr_app___override(v___x_371_, v___x_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key___boxed(lean_object* v_x_376_){
_start:
{
float v_x_boxed_377_; lean_object* v_res_378_; 
v_x_boxed_377_ = lean_unbox_float32(v_x_376_);
lean_dec_ref(v_x_376_);
v_res_378_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key(v_x_boxed_377_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(lean_object* v_e_379_){
_start:
{
lean_object* v___x_380_; 
lean_inc_ref(v_e_379_);
v___x_380_ = l_Lean_Expr_rawNatLit_x3f(v_e_379_);
if (lean_obj_tag(v___x_380_) == 1)
{
lean_dec_ref(v_e_379_);
return v___x_380_;
}
else
{
lean_object* v___x_381_; 
lean_dec(v___x_380_);
v___x_381_ = l_Lean_Expr_nat_x3f(v_e_379_);
if (!lean_is_scalar(v___x_381_))
{
lean_object* v_val_382_; lean_object* v___x_383_; uint8_t v___x_384_; 
v_val_382_ = lean_ctor_get(v___x_381_, 0);
lean_inc(v_val_382_);
v___x_383_ = l_Lean_mkNatLit(v_val_382_);
v___x_384_ = lean_expr_eqv(v_e_379_, v___x_383_);
lean_dec_ref(v___x_383_);
lean_dec_ref(v_e_379_);
if (v___x_384_ == 0)
{
lean_object* v___x_385_; 
lean_dec_ref_known(v___x_381_, 1);
v___x_385_ = lean_box(0);
return v___x_385_;
}
else
{
return v___x_381_;
}
}
else
{
lean_dec_ref(v_e_379_);
return v___x_381_;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__3(void){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_391_ = lean_box(0);
v___x_392_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__2));
v___x_393_ = l_Lean_mkConst(v___x_392_, v___x_391_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey(lean_object* v_w_394_, lean_object* v_n_395_){
_start:
{
lean_object* v___y_397_; lean_object* v___x_402_; uint8_t v___x_403_; 
v___x_402_ = lean_unsigned_to_nat(0u);
v___x_403_ = lean_nat_dec_eq(v_n_395_, v___x_402_);
if (v___x_403_ == 0)
{
lean_object* v___x_404_; uint8_t v___x_405_; 
v___x_404_ = lean_nat_log2(v_n_395_);
v___x_405_ = lean_nat_dec_lt(v___x_404_, v_w_394_);
lean_dec(v___x_404_);
if (v___x_405_ == 0)
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_406_ = lean_unsigned_to_nat(2u);
v___x_407_ = lean_nat_pow(v___x_406_, v_w_394_);
v___x_408_ = lean_nat_mod(v_n_395_, v___x_407_);
lean_dec(v___x_407_);
lean_dec(v_n_395_);
v___y_397_ = v___x_408_;
goto v___jp_396_;
}
else
{
v___y_397_ = v_n_395_;
goto v___jp_396_;
}
}
else
{
v___y_397_ = v_n_395_;
goto v___jp_396_;
}
v___jp_396_:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_398_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__3, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__3_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__3);
v___x_399_ = l_Lean_mkNatLit(v_w_394_);
v___x_400_ = l_Lean_mkNatLit(v___y_397_);
v___x_401_ = l_Lean_mkAppB(v___x_398_, v___x_399_, v___x_400_);
return v___x_401_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__10(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = lean_nat_to_int(v___x_428_);
return v___x_429_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__14(void){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_435_ = lean_unsigned_to_nat(0u);
v___x_436_ = l_Lean_Level_ofNat(v___x_435_);
return v___x_436_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15(void){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_437_ = lean_box(0);
v___x_438_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__14, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__14_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__14);
v___x_439_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_438_);
lean_ctor_set(v___x_439_, 1, v___x_437_);
return v___x_439_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16(void){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
v___x_440_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15);
v___x_441_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__13));
v___x_442_ = l_Lean_Expr_const___override(v___x_441_, v___x_440_);
return v___x_442_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__19(void){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_446_ = lean_box(0);
v___x_447_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__18));
v___x_448_ = l_Lean_Expr_const___override(v___x_447_, v___x_446_);
return v___x_448_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__22(void){
_start:
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_453_ = lean_box(0);
v___x_454_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__21));
v___x_455_ = l_Lean_Expr_const___override(v___x_454_, v___x_453_);
return v___x_455_;
}
}
static uint8_t _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__23(void){
_start:
{
lean_object* v___x_456_; uint8_t v___x_457_; 
v___x_456_ = lean_unsigned_to_nat(0u);
v___x_457_ = lean_int8_of_nat(v___x_456_);
return v___x_457_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__25(void){
_start:
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_460_ = lean_box(0);
v___x_461_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__24));
v___x_462_ = l_Lean_Expr_const___override(v___x_461_, v___x_460_);
return v___x_462_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__28(void){
_start:
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_467_ = lean_box(0);
v___x_468_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__27));
v___x_469_ = l_Lean_Expr_const___override(v___x_468_, v___x_467_);
return v___x_469_;
}
}
static uint16_t _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__29(void){
_start:
{
lean_object* v___x_470_; uint16_t v___x_471_; 
v___x_470_ = lean_unsigned_to_nat(0u);
v___x_471_ = lean_int16_of_nat(v___x_470_);
return v___x_471_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__31(void){
_start:
{
lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_474_ = lean_box(0);
v___x_475_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__30));
v___x_476_ = l_Lean_Expr_const___override(v___x_475_, v___x_474_);
return v___x_476_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__33(void){
_start:
{
lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_480_ = lean_box(0);
v___x_481_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__32));
v___x_482_ = l_Lean_Expr_const___override(v___x_481_, v___x_480_);
return v___x_482_;
}
}
static uint32_t _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__34(void){
_start:
{
lean_object* v___x_483_; uint32_t v___x_484_; 
v___x_483_ = lean_unsigned_to_nat(0u);
v___x_484_ = lean_int32_of_nat(v___x_483_);
return v___x_484_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__36(void){
_start:
{
lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_487_ = lean_box(0);
v___x_488_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__35));
v___x_489_ = l_Lean_Expr_const___override(v___x_488_, v___x_487_);
return v___x_489_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__38(void){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_493_ = lean_box(0);
v___x_494_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__37));
v___x_495_ = l_Lean_Expr_const___override(v___x_494_, v___x_493_);
return v___x_495_;
}
}
static uint64_t _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__39(void){
_start:
{
lean_object* v___x_496_; uint64_t v___x_497_; 
v___x_496_ = lean_unsigned_to_nat(0u);
v___x_497_ = lean_int64_of_nat(v___x_496_);
return v___x_497_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__41(void){
_start:
{
lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
v___x_500_ = lean_box(0);
v___x_501_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__40));
v___x_502_ = l_Lean_Expr_const___override(v___x_501_, v___x_500_);
return v___x_502_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__43(void){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_506_ = lean_box(0);
v___x_507_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__42));
v___x_508_ = l_Lean_Expr_const___override(v___x_507_, v___x_506_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed(lean_object* v_inst_509_, lean_object* v_i_510_){
_start:
{
lean_object* v___x_511_; uint8_t v___x_512_; 
v___x_511_ = l_Lean_Expr_cleanupAnnotations(v_inst_509_);
v___x_512_ = l_Lean_Expr_isApp(v___x_511_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; 
lean_dec_ref(v___x_511_);
v___x_513_ = lean_box(0);
return v___x_513_;
}
else
{
lean_object* v___x_514_; lean_object* v___x_515_; uint8_t v___x_516_; 
v___x_514_ = l_Lean_Expr_appFnCleanup___redArg(v___x_511_);
lean_dec_ref(v___x_511_);
v___x_515_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__2));
v___x_516_ = l_Lean_Expr_isConstOf(v___x_514_, v___x_515_);
if (v___x_516_ == 0)
{
lean_object* v___x_517_; uint8_t v___x_518_; 
v___x_517_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__4));
v___x_518_ = l_Lean_Expr_isConstOf(v___x_514_, v___x_517_);
if (v___x_518_ == 0)
{
lean_object* v___x_519_; uint8_t v___x_520_; 
v___x_519_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__6));
v___x_520_ = l_Lean_Expr_isConstOf(v___x_514_, v___x_519_);
if (v___x_520_ == 0)
{
lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_521_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__8));
v___x_522_ = l_Lean_Expr_isConstOf(v___x_514_, v___x_521_);
if (v___x_522_ == 0)
{
lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_523_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__9));
v___x_524_ = l_Lean_Expr_isConstOf(v___x_514_, v___x_523_);
lean_dec_ref(v___x_514_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; 
v___x_525_ = lean_box(0);
return v___x_525_;
}
else
{
lean_object* v___x_526_; uint8_t v___x_527_; 
v___x_526_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__10, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__10_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__10);
v___x_527_ = lean_int_dec_le(v___x_526_, v_i_510_);
if (v___x_527_ == 0)
{
lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_528_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16);
v___x_529_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__19);
v___x_530_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__22, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__22_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__22);
v___x_531_ = lean_int_neg(v_i_510_);
v___x_532_ = l_Int_toNat(v___x_531_);
lean_dec(v___x_531_);
v___x_533_ = l_Lean_instToExprInt_mkNat(v___x_532_);
v___x_534_ = l_Lean_mkApp3(v___x_528_, v___x_529_, v___x_530_, v___x_533_);
v___x_535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_535_, 0, v___x_534_);
return v___x_535_;
}
else
{
lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
v___x_536_ = l_Int_toNat(v_i_510_);
v___x_537_ = l_Lean_instToExprInt_mkNat(v___x_536_);
v___x_538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_538_, 0, v___x_537_);
return v___x_538_;
}
}
}
else
{
uint8_t v___x_539_; uint8_t v___x_540_; uint8_t v___x_541_; 
lean_dec_ref(v___x_514_);
v___x_539_ = lean_int8_of_int(v_i_510_);
v___x_540_ = lean_uint8_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__23, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__23_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__23);
v___x_541_ = lean_int8_dec_le(v___x_540_, v___x_539_);
if (v___x_541_ == 0)
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_542_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16);
v___x_543_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__25, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__25_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__25);
v___x_544_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__28, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__28_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__28);
v___x_545_ = lean_int8_to_int(v___x_539_);
v___x_546_ = lean_int_neg(v___x_545_);
v___x_547_ = l_Int_toNat(v___x_546_);
lean_dec(v___x_546_);
v___x_548_ = l_Lean_instToExprInt8_mkNat(v___x_547_);
v___x_549_ = l_Lean_mkApp3(v___x_542_, v___x_543_, v___x_544_, v___x_548_);
v___x_550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_550_, 0, v___x_549_);
return v___x_550_;
}
else
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_551_ = lean_int8_to_int(v___x_539_);
v___x_552_ = l_Int_toNat(v___x_551_);
v___x_553_ = l_Lean_instToExprInt8_mkNat(v___x_552_);
v___x_554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
return v___x_554_;
}
}
}
else
{
uint16_t v___x_555_; uint16_t v___x_556_; uint8_t v___x_557_; 
lean_dec_ref(v___x_514_);
v___x_555_ = lean_int16_of_int(v_i_510_);
v___x_556_ = lean_uint16_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__29, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__29_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__29);
v___x_557_ = lean_int16_dec_le(v___x_556_, v___x_555_);
if (v___x_557_ == 0)
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_558_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16);
v___x_559_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__31, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__31_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__31);
v___x_560_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__33, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__33_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__33);
v___x_561_ = lean_int16_to_int(v___x_555_);
v___x_562_ = lean_int_neg(v___x_561_);
v___x_563_ = l_Int_toNat(v___x_562_);
lean_dec(v___x_562_);
v___x_564_ = l_Lean_instToExprInt16_mkNat(v___x_563_);
v___x_565_ = l_Lean_mkApp3(v___x_558_, v___x_559_, v___x_560_, v___x_564_);
v___x_566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_566_, 0, v___x_565_);
return v___x_566_;
}
else
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_567_ = lean_int16_to_int(v___x_555_);
v___x_568_ = l_Int_toNat(v___x_567_);
v___x_569_ = l_Lean_instToExprInt16_mkNat(v___x_568_);
v___x_570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
return v___x_570_;
}
}
}
else
{
uint32_t v___x_571_; uint32_t v___x_572_; uint8_t v___x_573_; 
lean_dec_ref(v___x_514_);
v___x_571_ = lean_int32_of_int(v_i_510_);
v___x_572_ = lean_uint32_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__34, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__34_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__34);
v___x_573_ = lean_int32_dec_le(v___x_572_, v___x_571_);
if (v___x_573_ == 0)
{
lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_574_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16);
v___x_575_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__36, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__36_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__36);
v___x_576_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__38, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__38_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__38);
v___x_577_ = lean_int32_to_int(v___x_571_);
v___x_578_ = lean_int_neg(v___x_577_);
lean_dec(v___x_577_);
v___x_579_ = l_Int_toNat(v___x_578_);
lean_dec(v___x_578_);
v___x_580_ = l_Lean_instToExprInt32_mkNat(v___x_579_);
v___x_581_ = l_Lean_mkApp3(v___x_574_, v___x_575_, v___x_576_, v___x_580_);
v___x_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
return v___x_582_;
}
else
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_583_ = lean_int32_to_int(v___x_571_);
v___x_584_ = l_Int_toNat(v___x_583_);
lean_dec(v___x_583_);
v___x_585_ = l_Lean_instToExprInt32_mkNat(v___x_584_);
v___x_586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_586_, 0, v___x_585_);
return v___x_586_;
}
}
}
else
{
uint64_t v___x_587_; uint64_t v___x_588_; uint8_t v___x_589_; 
lean_dec_ref(v___x_514_);
v___x_587_ = lean_int64_of_int(v_i_510_);
v___x_588_ = lean_uint64_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__39, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__39_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__39);
v___x_589_ = lean_int64_dec_le(v___x_588_, v___x_587_);
if (v___x_589_ == 0)
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_590_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__16);
v___x_591_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__41, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__41_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__41);
v___x_592_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__43, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__43_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__43);
v___x_593_ = lean_int64_to_int_sint(v___x_587_);
v___x_594_ = lean_int_neg(v___x_593_);
lean_dec(v___x_593_);
v___x_595_ = l_Int_toNat(v___x_594_);
lean_dec(v___x_594_);
v___x_596_ = l_Lean_instToExprInt64_mkNat(v___x_595_);
v___x_597_ = l_Lean_mkApp3(v___x_590_, v___x_591_, v___x_592_, v___x_596_);
v___x_598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_598_, 0, v___x_597_);
return v___x_598_;
}
else
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_599_ = lean_int64_to_int_sint(v___x_587_);
v___x_600_ = l_Int_toNat(v___x_599_);
lean_dec(v___x_599_);
v___x_601_ = l_Lean_instToExprInt64_mkNat(v___x_600_);
v___x_602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
return v___x_602_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___boxed(lean_object* v_inst_603_, lean_object* v_i_604_){
_start:
{
lean_object* v_res_605_; 
v_res_605_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed(v_inst_603_, v_i_604_);
lean_dec(v_i_604_);
lean_dec_ref(v_inst_603_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_spec__0(lean_object* v_a_606_){
_start:
{
lean_object* v___x_607_; 
v___x_607_ = lean_nat_to_int(v_a_606_);
return v___x_607_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19(void){
_start:
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_646_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__15);
v___x_647_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1));
v___x_648_ = l_Lean_Expr_const___override(v___x_647_, v___x_646_);
return v___x_648_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__21(void){
_start:
{
lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
v___x_651_ = lean_box(0);
v___x_652_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__20));
v___x_653_ = l_Lean_mkConst(v___x_652_, v___x_651_);
return v___x_653_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__22(void){
_start:
{
lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_654_ = lean_box(0);
v___x_655_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__18));
v___x_656_ = l_Lean_Expr_const___override(v___x_655_, v___x_654_);
return v___x_656_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__26(void){
_start:
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_662_ = lean_box(0);
v___x_663_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__25));
v___x_664_ = l_Lean_Expr_const___override(v___x_663_, v___x_662_);
return v___x_664_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__28(void){
_start:
{
lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_667_ = lean_box(0);
v___x_668_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__27));
v___x_669_ = l_Lean_mkConst(v___x_668_, v___x_667_);
return v___x_669_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__29(void){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
v___x_670_ = lean_box(0);
v___x_671_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__13));
v___x_672_ = l_Lean_Expr_const___override(v___x_671_, v___x_670_);
return v___x_672_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__31(void){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
v___x_675_ = lean_box(0);
v___x_676_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__30));
v___x_677_ = l_Lean_mkConst(v___x_676_, v___x_675_);
return v___x_677_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__32(void){
_start:
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_678_ = lean_box(0);
v___x_679_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__11));
v___x_680_ = l_Lean_Expr_const___override(v___x_679_, v___x_678_);
return v___x_680_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__34(void){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_683_ = lean_box(0);
v___x_684_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__33));
v___x_685_ = l_Lean_mkConst(v___x_684_, v___x_683_);
return v___x_685_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__35(void){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; 
v___x_686_ = lean_box(0);
v___x_687_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__9));
v___x_688_ = l_Lean_Expr_const___override(v___x_687_, v___x_686_);
return v___x_688_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__37(void){
_start:
{
lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; 
v___x_691_ = lean_box(0);
v___x_692_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__36));
v___x_693_ = l_Lean_mkConst(v___x_692_, v___x_691_);
return v___x_693_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__38(void){
_start:
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_694_ = lean_box(0);
v___x_695_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__7));
v___x_696_ = l_Lean_Expr_const___override(v___x_695_, v___x_694_);
return v___x_696_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__39(void){
_start:
{
lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_697_ = lean_box(0);
v___x_698_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__3));
v___x_699_ = l_Lean_mkConst(v___x_698_, v___x_697_);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f(lean_object* v_e_700_){
_start:
{
lean_object* v_w_702_; lean_object* v_v_703_; lean_object* v___y_719_; lean_object* v___y_742_; lean_object* v___y_743_; 
if (lean_ptr_tag(v_e_700_) == 9)
{
lean_object* v_a_915_; 
v_a_915_ = lean_ctor_get(v_e_700_, 0);
lean_inc_ref(v_a_915_);
if (lean_ptr_tag(v_a_915_) == 0)
{
lean_object* v_val_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_924_; 
lean_dec_ref_known(v_e_700_, 1);
v_val_916_ = lean_ctor_get(v_a_915_, 0);
v_isSharedCheck_924_ = !lean_is_exclusive(v_a_915_);
if (v_isSharedCheck_924_ == 0)
{
v___x_918_ = v_a_915_;
v_isShared_919_ = v_isSharedCheck_924_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_val_916_);
lean_dec(v_a_915_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_924_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_920_; lean_object* v___x_922_; 
v___x_920_ = l_Lean_mkNatLit(v_val_916_);
if (v_isShared_919_ == 0)
{
lean_ctor_set_tag(v___x_918_, 1);
lean_ctor_set(v___x_918_, 0, v___x_920_);
v___x_922_ = v___x_918_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_923_; 
v_reuseFailAlloc_923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_923_, 0, v___x_920_);
v___x_922_ = v_reuseFailAlloc_923_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
return v___x_922_;
}
}
}
else
{
lean_dec_ref(v_a_915_);
goto v___jp_746_;
}
}
else
{
goto v___jp_746_;
}
v___jp_701_:
{
lean_object* v___x_704_; 
v___x_704_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_w_702_);
if (!lean_is_scalar(v___x_704_))
{
lean_object* v_val_706_; lean_object* v___x_707_; 
v_val_706_ = lean_ctor_get(v___x_704_, 0);
lean_inc(v_val_706_);
lean_dec_ref_known(v___x_704_, 1);
v___x_707_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_v_703_);
if (!lean_is_scalar(v___x_707_))
{
lean_object* v_val_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_717_; 
v_val_709_ = lean_ctor_get(v___x_707_, 0);
v_isSharedCheck_717_ = !lean_is_exclusive(v___x_707_);
if (v_isSharedCheck_717_ == 0)
{
v___x_711_ = v___x_707_;
v_isShared_712_ = v_isSharedCheck_717_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_val_709_);
lean_dec(v___x_707_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_717_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v___x_713_; lean_object* v___x_715_; 
v___x_713_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey(v_val_706_, v_val_709_);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 0, v___x_713_);
v___x_715_ = v___x_711_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v___x_713_);
v___x_715_ = v_reuseFailAlloc_716_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
return v___x_715_;
}
}
}
else
{
lean_object* v___x_708_; 
lean_dec(v_val_706_);
v___x_708_ = lean_box(0);
return v___x_708_;
}
}
else
{
lean_object* v___x_705_; 
lean_dec_ref(v_v_703_);
v___x_705_ = lean_box(0);
return v___x_705_;
}
}
v___jp_718_:
{
lean_object* v___x_720_; uint8_t v___x_721_; 
v___x_720_ = l_Lean_Expr_cleanupAnnotations(v___y_719_);
lean_dec_ref(v___y_719_);
v___x_721_ = l_Lean_Expr_isApp(v___x_720_);
if (v___x_721_ == 0)
{
lean_object* v___x_722_; 
lean_dec_ref(v___x_720_);
v___x_722_ = lean_box(0);
return v___x_722_;
}
else
{
lean_object* v___x_723_; uint8_t v___x_724_; 
v___x_723_ = l_Lean_Expr_appFnCleanup___redArg(v___x_720_);
v___x_724_ = l_Lean_Expr_isApp(v___x_723_);
if (v___x_724_ == 0)
{
lean_object* v___x_725_; 
lean_dec_ref(v___x_723_);
lean_dec_ref(v___x_720_);
v___x_725_ = lean_box(0);
return v___x_725_;
}
else
{
lean_object* v___x_726_; uint8_t v___x_727_; 
v___x_726_ = l_Lean_Expr_appFnCleanup___redArg(v___x_723_);
v___x_727_ = l_Lean_Expr_isApp(v___x_726_);
if (v___x_727_ == 0)
{
lean_object* v___x_728_; 
lean_dec_ref(v___x_726_);
lean_dec_ref(v___x_723_);
lean_dec_ref(v___x_720_);
v___x_728_ = lean_box(0);
return v___x_728_;
}
else
{
lean_object* v___x_729_; lean_object* v___x_730_; uint8_t v___x_731_; 
v___x_729_ = l_Lean_Expr_appFnCleanup___redArg(v___x_726_);
lean_dec_ref(v___x_726_);
v___x_730_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1));
v___x_731_ = l_Lean_Expr_isConstOf(v___x_729_, v___x_730_);
lean_dec_ref(v___x_729_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; 
lean_dec_ref(v___x_723_);
lean_dec_ref(v___x_720_);
v___x_732_ = lean_box(0);
return v___x_732_;
}
else
{
lean_object* v_arg_733_; lean_object* v___x_734_; 
v_arg_733_ = lean_ctor_get(v___x_723_, 1);
lean_inc_ref(v_arg_733_);
lean_dec_ref(v___x_723_);
v___x_734_ = l_Lean_Expr_rawNatLit_x3f(v_arg_733_);
if (!lean_is_scalar(v___x_734_))
{
lean_object* v_val_736_; lean_object* v_arg_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
v_val_736_ = lean_ctor_get(v___x_734_, 0);
lean_inc(v_val_736_);
lean_dec_ref_known(v___x_734_, 1);
v_arg_737_ = lean_ctor_get(v___x_720_, 1);
lean_inc_ref(v_arg_737_);
lean_dec_ref(v___x_720_);
v___x_738_ = lean_nat_to_int(v_val_736_);
v___x_739_ = lean_int_neg(v___x_738_);
lean_dec(v___x_738_);
v___x_740_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed(v_arg_737_, v___x_739_);
lean_dec(v___x_739_);
lean_dec_ref(v_arg_737_);
return v___x_740_;
}
else
{
lean_object* v___x_735_; 
lean_dec_ref(v___x_720_);
v___x_735_ = lean_box(0);
return v___x_735_;
}
}
}
}
}
}
v___jp_741_:
{
lean_object* v___x_744_; lean_object* v___x_745_; 
v___x_744_ = lean_nat_to_int(v___y_742_);
v___x_745_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed(v___y_743_, v___x_744_);
lean_dec(v___x_744_);
lean_dec_ref(v___y_743_);
return v___x_745_;
}
v___jp_746_:
{
uint8_t v___x_747_; 
v___x_747_ = l_Lean_Expr_isLit(v_e_700_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; uint8_t v___x_749_; 
v___x_748_ = l_Lean_Expr_cleanupAnnotations(v_e_700_);
lean_dec_ref(v_e_700_);
v___x_749_ = l_Lean_Expr_isApp(v___x_748_);
if (v___x_749_ == 0)
{
lean_object* v___x_750_; 
lean_dec_ref(v___x_748_);
v___x_750_ = lean_box(0);
return v___x_750_;
}
else
{
lean_object* v_arg_751_; lean_object* v___x_752_; lean_object* v___x_753_; uint8_t v___x_754_; 
v_arg_751_ = lean_ctor_get(v___x_748_, 1);
lean_inc_ref(v_arg_751_);
v___x_752_ = l_Lean_Expr_appFnCleanup___redArg(v___x_748_);
lean_dec_ref(v___x_748_);
v___x_753_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__3));
v___x_754_ = l_Lean_Expr_isConstOf(v___x_752_, v___x_753_);
if (v___x_754_ == 0)
{
uint8_t v___x_755_; 
v___x_755_ = l_Lean_Expr_isApp(v___x_752_);
if (v___x_755_ == 0)
{
lean_object* v___x_756_; 
lean_dec_ref(v___x_752_);
lean_dec_ref(v_arg_751_);
v___x_756_ = lean_box(0);
return v___x_756_;
}
else
{
lean_object* v_arg_757_; lean_object* v___x_758_; lean_object* v___x_759_; uint8_t v___x_760_; 
v_arg_757_ = lean_ctor_get(v___x_752_, 1);
lean_inc_ref(v_arg_757_);
v___x_758_ = l_Lean_Expr_appFnCleanup___redArg(v___x_752_);
lean_dec_ref(v___x_752_);
v___x_759_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey___closed__2));
v___x_760_ = l_Lean_Expr_isConstOf(v___x_758_, v___x_759_);
if (v___x_760_ == 0)
{
uint8_t v___x_761_; 
v___x_761_ = l_Lean_Expr_isApp(v___x_758_);
if (v___x_761_ == 0)
{
lean_object* v___x_762_; 
lean_dec_ref(v___x_758_);
lean_dec_ref(v_arg_757_);
lean_dec_ref(v_arg_751_);
v___x_762_ = lean_box(0);
return v___x_762_;
}
else
{
lean_object* v___x_763_; lean_object* v___x_764_; uint8_t v___x_765_; 
v___x_763_ = l_Lean_Expr_appFnCleanup___redArg(v___x_758_);
v___x_764_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1));
v___x_765_ = l_Lean_Expr_isConstOf(v___x_763_, v___x_764_);
if (v___x_765_ == 0)
{
lean_object* v___x_766_; uint8_t v___x_767_; 
v___x_766_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__13));
v___x_767_ = l_Lean_Expr_isConstOf(v___x_763_, v___x_766_);
if (v___x_767_ == 0)
{
lean_object* v___x_768_; uint8_t v___x_769_; 
lean_dec_ref(v_arg_751_);
v___x_768_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__5));
v___x_769_ = l_Lean_Expr_isConstOf(v___x_763_, v___x_768_);
lean_dec_ref(v___x_763_);
if (v___x_769_ == 0)
{
lean_object* v___x_770_; 
lean_dec_ref(v___x_758_);
lean_dec_ref(v_arg_757_);
v___x_770_ = lean_box(0);
return v___x_770_;
}
else
{
lean_object* v_arg_771_; 
v_arg_771_ = lean_ctor_get(v___x_758_, 1);
lean_inc_ref(v_arg_771_);
lean_dec_ref(v___x_758_);
v_w_702_ = v_arg_771_;
v_v_703_ = v_arg_757_;
goto v___jp_701_;
}
}
else
{
lean_object* v___x_772_; uint8_t v___x_773_; 
lean_dec_ref(v___x_763_);
lean_dec_ref(v___x_758_);
v___x_772_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__21));
v___x_773_ = l_Lean_Expr_isConstOf(v_arg_757_, v___x_772_);
if (v___x_773_ == 0)
{
lean_object* v___x_774_; uint8_t v___x_775_; 
v___x_774_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__27));
v___x_775_ = l_Lean_Expr_isConstOf(v_arg_757_, v___x_774_);
if (v___x_775_ == 0)
{
lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_776_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__32));
v___x_777_ = l_Lean_Expr_isConstOf(v_arg_757_, v___x_776_);
if (v___x_777_ == 0)
{
lean_object* v___x_778_; uint8_t v___x_779_; 
v___x_778_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__37));
v___x_779_ = l_Lean_Expr_isConstOf(v_arg_757_, v___x_778_);
if (v___x_779_ == 0)
{
lean_object* v___x_780_; uint8_t v___x_781_; 
v___x_780_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__42));
v___x_781_ = l_Lean_Expr_isConstOf(v_arg_757_, v___x_780_);
lean_dec_ref(v_arg_757_);
if (v___x_781_ == 0)
{
lean_object* v___x_782_; 
lean_dec_ref(v_arg_751_);
v___x_782_ = lean_box(0);
return v___x_782_;
}
else
{
v___y_719_ = v_arg_751_;
goto v___jp_718_;
}
}
else
{
lean_dec_ref(v_arg_757_);
v___y_719_ = v_arg_751_;
goto v___jp_718_;
}
}
else
{
lean_dec_ref(v_arg_757_);
v___y_719_ = v_arg_751_;
goto v___jp_718_;
}
}
else
{
lean_dec_ref(v_arg_757_);
v___y_719_ = v_arg_751_;
goto v___jp_718_;
}
}
else
{
lean_dec_ref(v_arg_757_);
v___y_719_ = v_arg_751_;
goto v___jp_718_;
}
}
}
else
{
lean_object* v___x_783_; 
lean_dec_ref(v___x_763_);
lean_dec_ref(v___x_758_);
v___x_783_ = l_Lean_Expr_rawNatLit_x3f(v_arg_757_);
if (!lean_is_scalar(v___x_783_))
{
lean_object* v_val_785_; lean_object* v___x_787_; uint8_t v_isShared_788_; uint8_t v_isSharedCheck_898_; 
v_val_785_ = lean_ctor_get(v___x_783_, 0);
v_isSharedCheck_898_ = !lean_is_exclusive(v___x_783_);
if (v_isSharedCheck_898_ == 0)
{
v___x_787_ = v___x_783_;
v_isShared_788_ = v_isSharedCheck_898_;
goto v_resetjp_786_;
}
else
{
lean_inc(v_val_785_);
lean_dec(v___x_783_);
v___x_787_ = lean_box(0);
v_isShared_788_ = v_isSharedCheck_898_;
goto v_resetjp_786_;
}
v_resetjp_786_:
{
lean_object* v___x_789_; uint8_t v___x_790_; 
v___x_789_ = l_Lean_Expr_cleanupAnnotations(v_arg_751_);
v___x_790_ = l_Lean_Expr_isApp(v___x_789_);
if (v___x_790_ == 0)
{
lean_dec_ref(v___x_789_);
lean_del_object(v___x_787_);
v___y_742_ = v_val_785_;
v___y_743_ = v_arg_751_;
goto v___jp_741_;
}
else
{
lean_object* v___x_791_; lean_object* v___x_792_; uint8_t v___x_793_; 
v___x_791_ = l_Lean_Expr_appFnCleanup___redArg(v___x_789_);
lean_dec_ref(v___x_789_);
v___x_792_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__7));
v___x_793_ = l_Lean_Expr_isConstOf(v___x_791_, v___x_792_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; uint8_t v___x_795_; 
v___x_794_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__9));
v___x_795_ = l_Lean_Expr_isConstOf(v___x_791_, v___x_794_);
if (v___x_795_ == 0)
{
lean_object* v___x_796_; uint8_t v___x_797_; 
v___x_796_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__11));
v___x_797_ = l_Lean_Expr_isConstOf(v___x_791_, v___x_796_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; uint8_t v___x_799_; 
v___x_798_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__13));
v___x_799_ = l_Lean_Expr_isConstOf(v___x_791_, v___x_798_);
if (v___x_799_ == 0)
{
lean_object* v___x_800_; uint8_t v___x_801_; 
v___x_800_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__15));
v___x_801_ = l_Lean_Expr_isConstOf(v___x_791_, v___x_800_);
if (v___x_801_ == 0)
{
uint8_t v___x_802_; 
lean_del_object(v___x_787_);
v___x_802_ = l_Lean_Expr_isApp(v___x_791_);
if (v___x_802_ == 0)
{
lean_dec_ref(v___x_791_);
v___y_742_ = v_val_785_;
v___y_743_ = v_arg_751_;
goto v___jp_741_;
}
else
{
lean_object* v___x_803_; lean_object* v___x_804_; uint8_t v___x_805_; 
v___x_803_ = l_Lean_Expr_appFnCleanup___redArg(v___x_791_);
v___x_804_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__16));
v___x_805_ = l_Lean_Expr_isConstOf(v___x_803_, v___x_804_);
if (v___x_805_ == 0)
{
uint8_t v___x_806_; 
lean_dec_ref(v___x_791_);
v___x_806_ = l_Lean_Expr_isApp(v___x_803_);
if (v___x_806_ == 0)
{
lean_dec_ref(v___x_803_);
v___y_742_ = v_val_785_;
v___y_743_ = v_arg_751_;
goto v___jp_741_;
}
else
{
lean_object* v___x_807_; lean_object* v___x_808_; uint8_t v___x_809_; 
v___x_807_ = l_Lean_Expr_appFnCleanup___redArg(v___x_803_);
v___x_808_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__18));
v___x_809_ = l_Lean_Expr_isConstOf(v___x_807_, v___x_808_);
lean_dec_ref(v___x_807_);
if (v___x_809_ == 0)
{
lean_dec_ref(v___x_803_);
v___y_742_ = v_val_785_;
v___y_743_ = v_arg_751_;
goto v___jp_741_;
}
else
{
lean_object* v_arg_810_; lean_object* v___x_811_; 
lean_dec_ref(v_arg_751_);
v_arg_810_ = lean_ctor_get(v___x_803_, 1);
lean_inc_ref(v_arg_810_);
lean_dec_ref(v___x_803_);
v___x_811_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_arg_810_);
if (!lean_is_scalar(v___x_811_))
{
lean_object* v_val_813_; lean_object* v___x_815_; uint8_t v_isShared_816_; uint8_t v_isSharedCheck_837_; 
v_val_813_ = lean_ctor_get(v___x_811_, 0);
v_isSharedCheck_837_ = !lean_is_exclusive(v___x_811_);
if (v_isSharedCheck_837_ == 0)
{
v___x_815_ = v___x_811_;
v_isShared_816_ = v_isSharedCheck_837_;
goto v_resetjp_814_;
}
else
{
lean_inc(v_val_813_);
lean_dec(v___x_811_);
v___x_815_ = lean_box(0);
v_isShared_816_ = v_isSharedCheck_837_;
goto v_resetjp_814_;
}
v_resetjp_814_:
{
lean_object* v___x_817_; uint8_t v___x_818_; 
v___x_817_ = lean_unsigned_to_nat(0u);
v___x_818_ = lean_nat_dec_lt(v___x_817_, v_val_813_);
if (v___x_818_ == 0)
{
lean_object* v___x_819_; 
lean_del_object(v___x_815_);
lean_dec(v_val_813_);
lean_dec(v_val_785_);
v___x_819_ = lean_box(0);
return v___x_819_;
}
else
{
lean_object* v___x_820_; lean_object* v_r_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_835_; 
v___x_820_ = lean_nat_mod(v_val_785_, v_val_813_);
lean_dec(v_val_785_);
v_r_821_ = l_Lean_mkRawNatLit(v___x_820_);
v___x_822_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19);
v___x_823_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__21, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__21_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__21);
lean_inc(v_val_813_);
v___x_824_ = l_Lean_mkNatLit(v_val_813_);
lean_inc_ref(v___x_824_);
v___x_825_ = l_Lean_Expr_app___override(v___x_823_, v___x_824_);
v___x_826_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__22, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__22_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__22);
v___x_827_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__26, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__26_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__26);
v___x_828_ = lean_unsigned_to_nat(1u);
v___x_829_ = lean_nat_sub(v_val_813_, v___x_828_);
lean_dec(v_val_813_);
v___x_830_ = l_Lean_mkNatLit(v___x_829_);
v___x_831_ = l_Lean_Expr_app___override(v___x_827_, v___x_830_);
lean_inc_ref(v_r_821_);
v___x_832_ = l_Lean_mkApp3(v___x_826_, v___x_824_, v___x_831_, v_r_821_);
v___x_833_ = l_Lean_mkApp3(v___x_822_, v___x_825_, v_r_821_, v___x_832_);
if (v_isShared_816_ == 0)
{
lean_ctor_set(v___x_815_, 0, v___x_833_);
v___x_835_ = v___x_815_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v___x_833_);
v___x_835_ = v_reuseFailAlloc_836_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
return v___x_835_;
}
}
}
}
else
{
lean_object* v___x_812_; 
lean_dec(v_val_785_);
v___x_812_ = lean_box(0);
return v___x_812_;
}
}
}
}
else
{
lean_object* v_arg_838_; lean_object* v___x_839_; 
lean_dec_ref(v___x_803_);
lean_dec_ref(v_arg_751_);
v_arg_838_ = lean_ctor_get(v___x_791_, 1);
lean_inc_ref(v_arg_838_);
lean_dec_ref(v___x_791_);
v___x_839_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_arg_838_);
if (!lean_is_scalar(v___x_839_))
{
lean_object* v_val_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_849_; 
v_val_841_ = lean_ctor_get(v___x_839_, 0);
v_isSharedCheck_849_ = !lean_is_exclusive(v___x_839_);
if (v_isSharedCheck_849_ == 0)
{
v___x_843_ = v___x_839_;
v_isShared_844_ = v_isSharedCheck_849_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_val_841_);
lean_dec(v___x_839_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_849_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v___x_845_; lean_object* v___x_847_; 
v___x_845_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_bitVecKey(v_val_841_, v_val_785_);
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 0, v___x_845_);
v___x_847_ = v___x_843_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v___x_845_);
v___x_847_ = v_reuseFailAlloc_848_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
return v___x_847_;
}
}
}
else
{
lean_object* v___x_840_; 
lean_dec(v_val_785_);
v___x_840_ = lean_box(0);
return v___x_840_;
}
}
}
}
else
{
lean_object* v___x_850_; lean_object* v___x_852_; 
lean_dec_ref(v___x_791_);
lean_dec_ref(v_arg_751_);
v___x_850_ = l_Lean_mkNatLit(v_val_785_);
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 0, v___x_850_);
v___x_852_ = v___x_787_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v___x_850_);
v___x_852_ = v_reuseFailAlloc_853_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
return v___x_852_;
}
}
}
else
{
uint8_t v___x_854_; lean_object* v___x_855_; lean_object* v_r_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_863_; 
lean_dec_ref(v___x_791_);
lean_dec_ref(v_arg_751_);
v___x_854_ = lean_uint8_of_nat(v_val_785_);
lean_dec(v_val_785_);
v___x_855_ = lean_uint8_to_nat(v___x_854_);
v_r_856_ = l_Lean_mkRawNatLit(v___x_855_);
v___x_857_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19);
v___x_858_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__28, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__28_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__28);
v___x_859_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__29, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__29_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__29);
lean_inc_ref(v_r_856_);
v___x_860_ = l_Lean_Expr_app___override(v___x_859_, v_r_856_);
v___x_861_ = l_Lean_mkApp3(v___x_857_, v___x_858_, v_r_856_, v___x_860_);
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 0, v___x_861_);
v___x_863_ = v___x_787_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v___x_861_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
return v___x_863_;
}
}
}
else
{
uint16_t v___x_865_; lean_object* v___x_866_; lean_object* v_r_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_874_; 
lean_dec_ref(v___x_791_);
lean_dec_ref(v_arg_751_);
v___x_865_ = lean_uint16_of_nat(v_val_785_);
lean_dec(v_val_785_);
v___x_866_ = lean_uint16_to_nat(v___x_865_);
v_r_867_ = l_Lean_mkRawNatLit(v___x_866_);
v___x_868_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19);
v___x_869_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__31, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__31_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__31);
v___x_870_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__32, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__32_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__32);
lean_inc_ref(v_r_867_);
v___x_871_ = l_Lean_Expr_app___override(v___x_870_, v_r_867_);
v___x_872_ = l_Lean_mkApp3(v___x_868_, v___x_869_, v_r_867_, v___x_871_);
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 0, v___x_872_);
v___x_874_ = v___x_787_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v___x_872_);
v___x_874_ = v_reuseFailAlloc_875_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
return v___x_874_;
}
}
}
else
{
uint32_t v___x_876_; lean_object* v___x_877_; lean_object* v_r_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_885_; 
lean_dec_ref(v___x_791_);
lean_dec_ref(v_arg_751_);
v___x_876_ = lean_uint32_of_nat(v_val_785_);
lean_dec(v_val_785_);
v___x_877_ = lean_uint32_to_nat(v___x_876_);
v_r_878_ = l_Lean_mkRawNatLit(v___x_877_);
v___x_879_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19);
v___x_880_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__34, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__34_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__34);
v___x_881_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__35, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__35_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__35);
lean_inc_ref(v_r_878_);
v___x_882_ = l_Lean_Expr_app___override(v___x_881_, v_r_878_);
v___x_883_ = l_Lean_mkApp3(v___x_879_, v___x_880_, v_r_878_, v___x_882_);
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 0, v___x_883_);
v___x_885_ = v___x_787_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_886_; 
v_reuseFailAlloc_886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_886_, 0, v___x_883_);
v___x_885_ = v_reuseFailAlloc_886_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
return v___x_885_;
}
}
}
else
{
uint64_t v___x_887_; lean_object* v___x_888_; lean_object* v_r_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_896_; 
lean_dec_ref(v___x_791_);
lean_dec_ref(v_arg_751_);
v___x_887_ = lean_uint64_of_nat(v_val_785_);
lean_dec(v_val_785_);
v___x_888_ = lean_uint64_to_nat(v___x_887_);
v_r_889_ = l_Lean_mkRawNatLit(v___x_888_);
v___x_890_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__19);
v___x_891_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__37, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__37_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__37);
v___x_892_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__38, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__38_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__38);
lean_inc_ref(v_r_889_);
v___x_893_ = l_Lean_Expr_app___override(v___x_892_, v_r_889_);
v___x_894_ = l_Lean_mkApp3(v___x_890_, v___x_891_, v_r_889_, v___x_893_);
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 0, v___x_894_);
v___x_896_ = v___x_787_;
goto v_reusejp_895_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v___x_894_);
v___x_896_ = v_reuseFailAlloc_897_;
goto v_reusejp_895_;
}
v_reusejp_895_:
{
return v___x_896_;
}
}
}
}
}
else
{
lean_object* v___x_784_; 
lean_dec_ref(v_arg_751_);
v___x_784_ = lean_box(0);
return v___x_784_;
}
}
}
}
else
{
lean_dec_ref(v___x_758_);
v_w_702_ = v_arg_757_;
v_v_703_ = v_arg_751_;
goto v___jp_701_;
}
}
}
else
{
lean_object* v___x_899_; 
lean_dec_ref(v___x_752_);
v___x_899_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_arg_751_);
if (!lean_is_scalar(v___x_899_))
{
lean_object* v_val_901_; lean_object* v___x_903_; uint8_t v_isShared_904_; uint8_t v_isSharedCheck_913_; 
v_val_901_ = lean_ctor_get(v___x_899_, 0);
v_isSharedCheck_913_ = !lean_is_exclusive(v___x_899_);
if (v_isSharedCheck_913_ == 0)
{
v___x_903_ = v___x_899_;
v_isShared_904_ = v_isSharedCheck_913_;
goto v_resetjp_902_;
}
else
{
lean_inc(v_val_901_);
lean_dec(v___x_899_);
v___x_903_ = lean_box(0);
v_isShared_904_ = v_isSharedCheck_913_;
goto v_resetjp_902_;
}
v_resetjp_902_:
{
uint32_t v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_911_; 
v___x_905_ = l_Char_ofNat(v_val_901_);
lean_dec(v_val_901_);
v___x_906_ = lean_obj_once(&l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__39, &l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__39_once, _init_l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__39);
v___x_907_ = lean_uint32_to_nat(v___x_905_);
v___x_908_ = l_Lean_mkRawNatLit(v___x_907_);
v___x_909_ = l_Lean_Expr_app___override(v___x_906_, v___x_908_);
if (v_isShared_904_ == 0)
{
lean_ctor_set(v___x_903_, 0, v___x_909_);
v___x_911_ = v___x_903_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v___x_909_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
}
else
{
lean_object* v___x_900_; 
v___x_900_ = lean_box(0);
return v___x_900_;
}
}
}
}
else
{
lean_object* v___x_914_; 
v___x_914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_914_, 0, v_e_700_);
return v___x_914_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getCanonicalMatchValue_x3f(lean_object* v_e_925_){
_start:
{
lean_object* v___x_926_; 
lean_inc_ref(v_e_925_);
v___x_926_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f(v_e_925_);
if (!lean_is_scalar(v___x_926_))
{
lean_object* v_val_927_; uint8_t v___x_928_; 
v_val_927_ = lean_ctor_get(v___x_926_, 0);
v___x_928_ = lean_expr_eqv(v_val_927_, v_e_925_);
lean_dec_ref(v_e_925_);
if (v___x_928_ == 0)
{
lean_object* v___x_929_; 
lean_dec_ref_known(v___x_926_, 1);
v___x_929_ = lean_box(0);
return v___x_929_;
}
else
{
return v___x_926_;
}
}
else
{
lean_dec_ref(v_e_925_);
return v___x_926_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatchValueKey_x3f___lam__0(lean_object* v_e_930_, lean_object* v_x_931_){
_start:
{
lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_932_ = lean_box(0);
v___x_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
lean_ctor_set(v___x_933_, 1, v_e_930_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatchValueKey_x3f(lean_object* v_e_966_){
_start:
{
float v___y_968_; double v___y_972_; float v___y_976_; double v___y_980_; lean_object* v___y_984_; lean_object* v___y_985_; lean_object* v___y_986_; uint8_t v___y_987_; uint8_t v_s_988_; lean_object* v___y_999_; uint8_t v___y_1000_; lean_object* v___y_1056_; lean_object* v_val_1059_; lean_object* v_snd_1060_; lean_object* v___y_1067_; lean_object* v___x_1074_; 
lean_inc_ref(v_e_966_);
v___x_1074_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f(v_e_966_);
if (lean_obj_tag(v___x_1074_) == 1)
{
lean_dec_ref(v_e_966_);
return v___x_1074_;
}
else
{
lean_object* v___x_1075_; uint8_t v___x_1076_; 
lean_dec(v___x_1074_);
v___x_1075_ = l_Lean_Expr_cleanupAnnotations(v_e_966_);
v___x_1076_ = l_Lean_Expr_isApp(v___x_1075_);
if (v___x_1076_ == 0)
{
lean_object* v___x_1077_; lean_object* v___x_1078_; 
lean_dec_ref(v___x_1075_);
v___x_1077_ = lean_box(0);
v___x_1078_ = l_Lean_Meta_getMatchValueKey_x3f___lam__0(v_e_966_, v___x_1077_);
v___y_1067_ = v___x_1078_;
goto v___jp_1066_;
}
else
{
lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1079_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1075_);
v___x_1080_ = l_Lean_Expr_isApp(v___x_1079_);
if (v___x_1080_ == 0)
{
lean_object* v___x_1081_; lean_object* v___x_1082_; 
lean_dec_ref(v___x_1079_);
lean_dec_ref(v___x_1075_);
v___x_1081_ = lean_box(0);
v___x_1082_ = l_Lean_Meta_getMatchValueKey_x3f___lam__0(v_e_966_, v___x_1081_);
v___y_1067_ = v___x_1082_;
goto v___jp_1066_;
}
else
{
lean_object* v___x_1083_; uint8_t v___x_1084_; 
v___x_1083_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1079_);
v___x_1084_ = l_Lean_Expr_isApp(v___x_1083_);
if (v___x_1084_ == 0)
{
lean_object* v___x_1085_; lean_object* v___x_1086_; 
lean_dec_ref(v___x_1083_);
lean_dec_ref(v___x_1079_);
lean_dec_ref(v___x_1075_);
v___x_1085_ = lean_box(0);
v___x_1086_ = l_Lean_Meta_getMatchValueKey_x3f___lam__0(v_e_966_, v___x_1085_);
v___y_1067_ = v___x_1086_;
goto v___jp_1066_;
}
else
{
lean_object* v___x_1087_; lean_object* v___x_1088_; uint8_t v___x_1089_; 
v___x_1087_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1083_);
lean_dec_ref(v___x_1083_);
v___x_1088_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f_signed___closed__13));
v___x_1089_ = l_Lean_Expr_isConstOf(v___x_1087_, v___x_1088_);
lean_dec_ref(v___x_1087_);
if (v___x_1089_ == 0)
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
lean_dec_ref(v___x_1079_);
lean_dec_ref(v___x_1075_);
v___x_1090_ = lean_box(0);
v___x_1091_ = l_Lean_Meta_getMatchValueKey_x3f___lam__0(v_e_966_, v___x_1090_);
v___y_1067_ = v___x_1091_;
goto v___jp_1066_;
}
else
{
lean_object* v_arg_1092_; lean_object* v_arg_1093_; 
lean_dec_ref(v_e_966_);
v_arg_1092_ = lean_ctor_get(v___x_1075_, 1);
lean_inc_ref(v_arg_1092_);
lean_dec_ref(v___x_1075_);
v_arg_1093_ = lean_ctor_get(v___x_1079_, 1);
lean_inc_ref(v_arg_1093_);
lean_dec_ref(v___x_1079_);
v_val_1059_ = v_arg_1093_;
v_snd_1060_ = v_arg_1092_;
goto v___jp_1058_;
}
}
}
}
}
v___jp_967_:
{
lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_969_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key(v___y_968_);
v___x_970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_970_, 0, v___x_969_);
return v___x_970_;
}
v___jp_971_:
{
lean_object* v___x_973_; lean_object* v___x_974_; 
v___x_973_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey(v___y_972_);
v___x_974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_974_, 0, v___x_973_);
return v___x_974_;
}
v___jp_975_:
{
lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_977_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key(v___y_976_);
v___x_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_978_, 0, v___x_977_);
return v___x_978_;
}
v___jp_979_:
{
lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_981_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey(v___y_980_);
v___x_982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_982_, 0, v___x_981_);
return v___x_982_;
}
v___jp_983_:
{
lean_object* v___x_989_; uint8_t v___x_990_; 
v___x_989_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__1));
v___x_990_ = l_Lean_Expr_isConstOf(v___y_986_, v___x_989_);
if (v___x_990_ == 0)
{
lean_object* v___x_991_; uint8_t v___x_992_; 
v___x_991_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__3));
v___x_992_ = l_Lean_Expr_isConstOf(v___y_986_, v___x_991_);
lean_dec_ref(v___y_986_);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; 
lean_dec(v___y_985_);
lean_dec(v___y_984_);
v___x_993_ = lean_box(0);
return v___x_993_;
}
else
{
float v___x_994_; 
v___x_994_ = l_Float32_ofScientific(v___y_984_, v_s_988_, v___y_985_);
if (v___y_987_ == 0)
{
v___y_976_ = v___x_994_;
goto v___jp_975_;
}
else
{
float v___x_995_; 
v___x_995_ = lean_float32_negate(v___x_994_);
v___y_976_ = v___x_995_;
goto v___jp_975_;
}
}
}
else
{
double v___x_996_; 
lean_dec_ref(v___y_986_);
v___x_996_ = l_Float_ofScientific(v___y_984_, v_s_988_, v___y_985_);
if (v___y_987_ == 0)
{
v___y_980_ = v___x_996_;
goto v___jp_979_;
}
else
{
double v___x_997_; 
v___x_997_ = lean_float_negate(v___x_996_);
v___y_980_ = v___x_997_;
goto v___jp_979_;
}
}
}
v___jp_998_:
{
lean_object* v___x_1001_; uint8_t v___x_1002_; 
v___x_1001_ = l_Lean_Expr_cleanupAnnotations(v___y_999_);
lean_dec_ref(v___y_999_);
v___x_1002_ = l_Lean_Expr_isApp(v___x_1001_);
if (v___x_1002_ == 0)
{
lean_object* v___x_1003_; 
lean_dec_ref(v___x_1001_);
v___x_1003_ = lean_box(0);
return v___x_1003_;
}
else
{
lean_object* v___x_1004_; uint8_t v___x_1005_; 
v___x_1004_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1001_);
v___x_1005_ = l_Lean_Expr_isApp(v___x_1004_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; 
lean_dec_ref(v___x_1004_);
lean_dec_ref(v___x_1001_);
v___x_1006_ = lean_box(0);
return v___x_1006_;
}
else
{
lean_object* v___x_1007_; uint8_t v___x_1008_; 
v___x_1007_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1004_);
v___x_1008_ = l_Lean_Expr_isApp(v___x_1007_);
if (v___x_1008_ == 0)
{
lean_object* v___x_1009_; 
lean_dec_ref(v___x_1007_);
lean_dec_ref(v___x_1004_);
lean_dec_ref(v___x_1001_);
v___x_1009_ = lean_box(0);
return v___x_1009_;
}
else
{
lean_object* v_arg_1010_; lean_object* v_arg_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; 
v_arg_1010_ = lean_ctor_get(v___x_1001_, 1);
lean_inc_ref(v_arg_1010_);
lean_dec_ref(v___x_1001_);
v_arg_1011_ = lean_ctor_get(v___x_1004_, 1);
lean_inc_ref(v_arg_1011_);
lean_dec_ref(v___x_1004_);
v___x_1012_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1007_);
v___x_1013_ = ((lean_object*)(l___private_Lean_Meta_Match_Value_0__Lean_Meta_normMatchLiteral_x3f___closed__1));
v___x_1014_ = l_Lean_Expr_isConstOf(v___x_1012_, v___x_1013_);
if (v___x_1014_ == 0)
{
uint8_t v___x_1015_; 
v___x_1015_ = l_Lean_Expr_isApp(v___x_1012_);
if (v___x_1015_ == 0)
{
lean_object* v___x_1016_; 
lean_dec_ref(v___x_1012_);
lean_dec_ref(v_arg_1011_);
lean_dec_ref(v_arg_1010_);
lean_dec_ref(v___x_1007_);
v___x_1016_ = lean_box(0);
return v___x_1016_;
}
else
{
lean_object* v___x_1017_; uint8_t v___x_1018_; 
v___x_1017_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1012_);
v___x_1018_ = l_Lean_Expr_isApp(v___x_1017_);
if (v___x_1018_ == 0)
{
lean_object* v___x_1019_; 
lean_dec_ref(v___x_1017_);
lean_dec_ref(v___x_1012_);
lean_dec_ref(v_arg_1011_);
lean_dec_ref(v_arg_1010_);
lean_dec_ref(v___x_1007_);
v___x_1019_ = lean_box(0);
return v___x_1019_;
}
else
{
lean_object* v___x_1020_; lean_object* v___x_1021_; uint8_t v___x_1022_; 
v___x_1020_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1017_);
lean_dec_ref(v___x_1017_);
v___x_1021_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__6));
v___x_1022_ = l_Lean_Expr_isConstOf(v___x_1020_, v___x_1021_);
lean_dec_ref(v___x_1020_);
if (v___x_1022_ == 0)
{
lean_object* v___x_1023_; 
lean_dec_ref(v___x_1012_);
lean_dec_ref(v_arg_1011_);
lean_dec_ref(v_arg_1010_);
lean_dec_ref(v___x_1007_);
v___x_1023_ = lean_box(0);
return v___x_1023_;
}
else
{
lean_object* v_arg_1024_; lean_object* v___x_1025_; 
v_arg_1024_ = lean_ctor_get(v___x_1007_, 1);
lean_inc_ref(v_arg_1024_);
lean_dec_ref(v___x_1007_);
v___x_1025_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_arg_1024_);
if (!lean_is_scalar(v___x_1025_))
{
lean_object* v_val_1027_; lean_object* v___x_1028_; 
v_val_1027_ = lean_ctor_get(v___x_1025_, 0);
lean_inc(v_val_1027_);
lean_dec_ref_known(v___x_1025_, 1);
v___x_1028_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_natLit_x3f(v_arg_1010_);
if (!lean_is_scalar(v___x_1028_))
{
lean_object* v_val_1030_; lean_object* v_arg_1031_; lean_object* v___x_1032_; uint8_t v___x_1033_; 
v_val_1030_ = lean_ctor_get(v___x_1028_, 0);
lean_inc(v_val_1030_);
lean_dec_ref_known(v___x_1028_, 1);
v_arg_1031_ = lean_ctor_get(v___x_1012_, 1);
lean_inc_ref(v_arg_1031_);
lean_dec_ref(v___x_1012_);
v___x_1032_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__9));
v___x_1033_ = l_Lean_Expr_isConstOf(v_arg_1011_, v___x_1032_);
if (v___x_1033_ == 0)
{
lean_object* v___x_1034_; uint8_t v___x_1035_; 
v___x_1034_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__11));
v___x_1035_ = l_Lean_Expr_isConstOf(v_arg_1011_, v___x_1034_);
lean_dec_ref(v_arg_1011_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; 
lean_dec_ref(v_arg_1031_);
lean_dec(v_val_1030_);
lean_dec(v_val_1027_);
v___x_1036_ = lean_box(0);
return v___x_1036_;
}
else
{
v___y_984_ = v_val_1027_;
v___y_985_ = v_val_1030_;
v___y_986_ = v_arg_1031_;
v___y_987_ = v___y_1000_;
v_s_988_ = v___x_1033_;
goto v___jp_983_;
}
}
else
{
lean_dec_ref(v_arg_1011_);
v___y_984_ = v_val_1027_;
v___y_985_ = v_val_1030_;
v___y_986_ = v_arg_1031_;
v___y_987_ = v___y_1000_;
v_s_988_ = v___x_1022_;
goto v___jp_983_;
}
}
else
{
lean_object* v___x_1029_; 
lean_dec(v_val_1027_);
lean_dec_ref(v___x_1012_);
lean_dec_ref(v_arg_1011_);
v___x_1029_ = lean_box(0);
return v___x_1029_;
}
}
else
{
lean_object* v___x_1026_; 
lean_dec_ref(v___x_1012_);
lean_dec_ref(v_arg_1011_);
lean_dec_ref(v_arg_1010_);
v___x_1026_ = lean_box(0);
return v___x_1026_;
}
}
}
}
}
else
{
lean_object* v___x_1037_; 
lean_dec_ref(v___x_1012_);
lean_dec_ref(v___x_1007_);
v___x_1037_ = l_Lean_Expr_rawNatLit_x3f(v_arg_1011_);
if (!lean_is_scalar(v___x_1037_))
{
lean_object* v_val_1039_; lean_object* v___x_1040_; uint8_t v___x_1041_; 
v_val_1039_ = lean_ctor_get(v___x_1037_, 0);
lean_inc(v_val_1039_);
lean_dec_ref_known(v___x_1037_, 1);
v___x_1040_ = l_Lean_Expr_cleanupAnnotations(v_arg_1010_);
lean_dec_ref(v_arg_1010_);
v___x_1041_ = l_Lean_Expr_isApp(v___x_1040_);
if (v___x_1041_ == 0)
{
lean_object* v___x_1042_; 
lean_dec_ref(v___x_1040_);
lean_dec(v_val_1039_);
v___x_1042_ = lean_box(0);
return v___x_1042_;
}
else
{
lean_object* v___x_1043_; lean_object* v___x_1044_; uint8_t v___x_1045_; 
v___x_1043_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1040_);
lean_dec_ref(v___x_1040_);
v___x_1044_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__13));
v___x_1045_ = l_Lean_Expr_isConstOf(v___x_1043_, v___x_1044_);
if (v___x_1045_ == 0)
{
lean_object* v___x_1046_; uint8_t v___x_1047_; 
v___x_1046_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__15));
v___x_1047_ = l_Lean_Expr_isConstOf(v___x_1043_, v___x_1046_);
lean_dec_ref(v___x_1043_);
if (v___x_1047_ == 0)
{
lean_object* v___x_1048_; 
lean_dec(v_val_1039_);
v___x_1048_ = lean_box(0);
return v___x_1048_;
}
else
{
if (v___y_1000_ == 0)
{
double v___x_1049_; 
v___x_1049_ = lean_float_of_nat(v_val_1039_);
lean_dec(v_val_1039_);
v___y_972_ = v___x_1049_;
goto v___jp_971_;
}
else
{
double v___x_1050_; double v___x_1051_; 
v___x_1050_ = lean_float_of_nat(v_val_1039_);
lean_dec(v_val_1039_);
v___x_1051_ = lean_float_negate(v___x_1050_);
v___y_972_ = v___x_1051_;
goto v___jp_971_;
}
}
}
else
{
lean_dec_ref(v___x_1043_);
if (v___y_1000_ == 0)
{
float v___x_1052_; 
v___x_1052_ = lean_float32_of_nat(v_val_1039_);
lean_dec(v_val_1039_);
v___y_968_ = v___x_1052_;
goto v___jp_967_;
}
else
{
float v___x_1053_; float v___x_1054_; 
v___x_1053_ = lean_float32_of_nat(v_val_1039_);
lean_dec(v_val_1039_);
v___x_1054_ = lean_float32_negate(v___x_1053_);
v___y_968_ = v___x_1054_;
goto v___jp_967_;
}
}
}
}
else
{
lean_object* v___x_1038_; 
lean_dec_ref(v_arg_1010_);
v___x_1038_ = lean_box(0);
return v___x_1038_;
}
}
}
}
}
}
v___jp_1055_:
{
uint8_t v___x_1057_; 
v___x_1057_ = 1;
v___y_999_ = v___y_1056_;
v___y_1000_ = v___x_1057_;
goto v___jp_998_;
}
v___jp_1058_:
{
lean_object* v___x_1061_; uint8_t v___x_1062_; 
v___x_1061_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__17));
v___x_1062_ = l_Lean_Expr_isConstOf(v_val_1059_, v___x_1061_);
if (v___x_1062_ == 0)
{
lean_object* v___x_1063_; uint8_t v___x_1064_; 
v___x_1063_ = ((lean_object*)(l_Lean_Meta_getMatchValueKey_x3f___closed__19));
v___x_1064_ = l_Lean_Expr_isConstOf(v_val_1059_, v___x_1063_);
lean_dec_ref(v_val_1059_);
if (v___x_1064_ == 0)
{
lean_object* v___x_1065_; 
lean_dec_ref(v_snd_1060_);
v___x_1065_ = lean_box(0);
return v___x_1065_;
}
else
{
v___y_1056_ = v_snd_1060_;
goto v___jp_1055_;
}
}
else
{
lean_dec_ref(v_val_1059_);
v___y_1056_ = v_snd_1060_;
goto v___jp_1055_;
}
}
v___jp_1066_:
{
lean_object* v_fst_1068_; 
v_fst_1068_ = lean_ctor_get(v___y_1067_, 0);
if (lean_obj_tag(v_fst_1068_) == 1)
{
lean_object* v_snd_1069_; lean_object* v_val_1070_; 
lean_inc_ref(v_fst_1068_);
v_snd_1069_ = lean_ctor_get(v___y_1067_, 1);
lean_inc(v_snd_1069_);
lean_dec_ref(v___y_1067_);
v_val_1070_ = lean_ctor_get(v_fst_1068_, 0);
lean_inc(v_val_1070_);
lean_dec_ref_known(v_fst_1068_, 1);
v_val_1059_ = v_val_1070_;
v_snd_1060_ = v_snd_1069_;
goto v___jp_1058_;
}
else
{
if (!lean_is_scalar(v_fst_1068_))
{
lean_object* v_snd_1073_; 
v_snd_1073_ = lean_ctor_get(v___y_1067_, 1);
lean_inc(v_snd_1073_);
lean_dec_ref(v___y_1067_);
v___y_1056_ = v_snd_1073_;
goto v___jp_1055_;
}
else
{
lean_object* v_snd_1071_; uint8_t v___x_1072_; 
v_snd_1071_ = lean_ctor_get(v___y_1067_, 1);
lean_inc(v_snd_1071_);
lean_dec_ref(v___y_1067_);
v___x_1072_ = 0;
v___y_999_ = v_snd_1071_;
v___y_1000_ = v___x_1072_;
goto v___jp_998_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_normMatchValue(lean_object* v_e_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_){
_start:
{
lean_object* v___x_1100_; 
lean_inc_ref(v_e_1094_);
v___x_1100_ = l_Lean_Meta_getFloatValue_x3f(v_e_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_);
if (lean_ptr_tag(v___x_1100_) == 0)
{
lean_object* v_a_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1134_; 
v_a_1101_ = lean_ctor_get(v___x_1100_, 0);
v_isSharedCheck_1134_ = !lean_is_exclusive(v___x_1100_);
if (v_isSharedCheck_1134_ == 0)
{
v___x_1103_ = v___x_1100_;
v_isShared_1104_ = v_isSharedCheck_1134_;
goto v_resetjp_1102_;
}
else
{
lean_inc(v_a_1101_);
lean_dec(v___x_1100_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1134_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
if (lean_obj_tag(v_a_1101_) == 1)
{
lean_object* v_val_1105_; double v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1109_; 
lean_dec_ref(v_e_1094_);
v_val_1105_ = lean_ctor_get(v_a_1101_, 0);
lean_inc(v_val_1105_);
lean_dec_ref_known(v_a_1101_, 1);
v___x_1106_ = lean_unbox_float(v_val_1105_);
lean_dec(v_val_1105_);
v___x_1107_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_floatKey(v___x_1106_);
if (v_isShared_1104_ == 0)
{
lean_ctor_set(v___x_1103_, 0, v___x_1107_);
v___x_1109_ = v___x_1103_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1110_; 
v_reuseFailAlloc_1110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1110_, 0, v___x_1107_);
v___x_1109_ = v_reuseFailAlloc_1110_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
return v___x_1109_;
}
}
else
{
lean_object* v___x_1111_; 
lean_del_object(v___x_1103_);
lean_dec(v_a_1101_);
lean_inc_ref(v_e_1094_);
v___x_1111_ = l_Lean_Meta_getFloat32Value_x3f(v_e_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_);
if (lean_ptr_tag(v___x_1111_) == 0)
{
lean_object* v_a_1112_; lean_object* v___x_1114_; uint8_t v_isShared_1115_; uint8_t v_isSharedCheck_1125_; 
v_a_1112_ = lean_ctor_get(v___x_1111_, 0);
v_isSharedCheck_1125_ = !lean_is_exclusive(v___x_1111_);
if (v_isSharedCheck_1125_ == 0)
{
v___x_1114_ = v___x_1111_;
v_isShared_1115_ = v_isSharedCheck_1125_;
goto v_resetjp_1113_;
}
else
{
lean_inc(v_a_1112_);
lean_dec(v___x_1111_);
v___x_1114_ = lean_box(0);
v_isShared_1115_ = v_isSharedCheck_1125_;
goto v_resetjp_1113_;
}
v_resetjp_1113_:
{
if (lean_obj_tag(v_a_1112_) == 1)
{
lean_object* v_val_1116_; float v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1120_; 
lean_dec_ref(v_e_1094_);
v_val_1116_ = lean_ctor_get(v_a_1112_, 0);
lean_inc(v_val_1116_);
lean_dec_ref_known(v_a_1112_, 1);
v___x_1117_ = lean_unbox_float32(v_val_1116_);
lean_dec(v_val_1116_);
v___x_1118_ = l___private_Lean_Meta_Match_Value_0__Lean_Meta_float32Key(v___x_1117_);
if (v_isShared_1115_ == 0)
{
lean_ctor_set(v___x_1114_, 0, v___x_1118_);
v___x_1120_ = v___x_1114_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v___x_1118_);
v___x_1120_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
return v___x_1120_;
}
}
else
{
lean_object* v___x_1123_; 
lean_dec(v_a_1112_);
if (v_isShared_1115_ == 0)
{
lean_ctor_set(v___x_1114_, 0, v_e_1094_);
v___x_1123_ = v___x_1114_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1124_; 
v_reuseFailAlloc_1124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1124_, 0, v_e_1094_);
v___x_1123_ = v_reuseFailAlloc_1124_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
return v___x_1123_;
}
}
}
}
else
{
lean_object* v_a_1126_; lean_object* v___x_1128_; uint8_t v_isShared_1129_; uint8_t v_isSharedCheck_1133_; 
lean_dec_ref(v_e_1094_);
v_a_1126_ = lean_ctor_get(v___x_1111_, 0);
v_isSharedCheck_1133_ = !lean_is_exclusive(v___x_1111_);
if (v_isSharedCheck_1133_ == 0)
{
v___x_1128_ = v___x_1111_;
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
else
{
lean_inc(v_a_1126_);
lean_dec(v___x_1111_);
v___x_1128_ = lean_box(0);
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
v_resetjp_1127_:
{
lean_object* v___x_1131_; 
if (v_isShared_1129_ == 0)
{
v___x_1131_ = v___x_1128_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v_a_1126_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
}
}
}
}
else
{
lean_object* v_a_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1142_; 
lean_dec_ref(v_e_1094_);
v_a_1135_ = lean_ctor_get(v___x_1100_, 0);
v_isSharedCheck_1142_ = !lean_is_exclusive(v___x_1100_);
if (v_isSharedCheck_1142_ == 0)
{
v___x_1137_ = v___x_1100_;
v_isShared_1138_ = v_isSharedCheck_1142_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_a_1135_);
lean_dec(v___x_1100_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1142_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
lean_object* v___x_1140_; 
if (v_isShared_1138_ == 0)
{
v___x_1140_ = v___x_1137_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v_a_1135_);
v___x_1140_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
return v___x_1140_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_normMatchValue___boxed(lean_object* v_e_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_){
_start:
{
lean_object* v_res_1149_; 
v_res_1149_ = l_Lean_Meta_normMatchValue(v_e_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_);
lean_dec(v_a_1147_);
lean_dec_ref(v_a_1146_);
lean_dec(v_a_1145_);
lean_dec_ref(v_a_1144_);
return v_res_1149_;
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
