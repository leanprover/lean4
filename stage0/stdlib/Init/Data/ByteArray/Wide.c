// Lean compiler output
// Module: Init.Data.ByteArray.Wide
// Imports: public import Init.Data.ByteArray.Basic import Init.Data.String.Defs import Init.Data.UInt.Basic import Init.Omega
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
lean_object* l_BitVec_ofNat(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
lean_object* lean_uint8_to_nat(uint8_t);
lean_object* l_BitVec_append___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_BitVec_extractLsb_x27___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_uint8_of_nat_mk(lean_object*);
lean_object* lean_byte_array_fset(lean_object*, lean_object*, uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
static const lean_string_object l_ByteArray_getBitVecLE___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__0 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__0_value;
static const lean_string_object l_ByteArray_getBitVecLE___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__1 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__1_value;
static const lean_string_object l_ByteArray_getBitVecLE___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__2 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__2_value;
static const lean_string_object l_ByteArray_getBitVecLE___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__3 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__3_value;
static const lean_ctor_object l_ByteArray_getBitVecLE___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_ByteArray_getBitVecLE___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__4_value_aux_0),((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_ByteArray_getBitVecLE___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__4_value_aux_1),((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_ByteArray_getBitVecLE___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__4_value_aux_2),((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__4 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__4_value;
static const lean_array_object l_ByteArray_getBitVecLE___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__5 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__5_value;
static const lean_string_object l_ByteArray_getBitVecLE___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__6 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__6_value;
static const lean_ctor_object l_ByteArray_getBitVecLE___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_ByteArray_getBitVecLE___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__7_value_aux_0),((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_ByteArray_getBitVecLE___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__7_value_aux_1),((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_ByteArray_getBitVecLE___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__7_value_aux_2),((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__7 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__7_value;
static const lean_string_object l_ByteArray_getBitVecLE___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__8 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__8_value;
static const lean_ctor_object l_ByteArray_getBitVecLE___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__9 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__9_value;
static const lean_string_object l_ByteArray_getBitVecLE___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "tacticGet_elem_tactic"};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__10 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__10_value;
static const lean_ctor_object l_ByteArray_getBitVecLE___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(141, 31, 109, 153, 11, 229, 201, 51)}};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__11 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__11_value;
static const lean_string_object l_ByteArray_getBitVecLE___auto__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "get_elem_tactic"};
static const lean_object* l_ByteArray_getBitVecLE___auto__1___closed__12 = (const lean_object*)&l_ByteArray_getBitVecLE___auto__1___closed__12_value;
static lean_once_cell_t l_ByteArray_getBitVecLE___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_getBitVecLE___auto__1___closed__13;
static lean_once_cell_t l_ByteArray_getBitVecLE___auto__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_getBitVecLE___auto__1___closed__14;
static lean_once_cell_t l_ByteArray_getBitVecLE___auto__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_getBitVecLE___auto__1___closed__15;
static lean_once_cell_t l_ByteArray_getBitVecLE___auto__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_getBitVecLE___auto__1___closed__16;
static lean_once_cell_t l_ByteArray_getBitVecLE___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_getBitVecLE___auto__1___closed__17;
static lean_once_cell_t l_ByteArray_getBitVecLE___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_getBitVecLE___auto__1___closed__18;
static lean_once_cell_t l_ByteArray_getBitVecLE___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_getBitVecLE___auto__1___closed__19;
static lean_once_cell_t l_ByteArray_getBitVecLE___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_getBitVecLE___auto__1___closed__20;
static lean_once_cell_t l_ByteArray_getBitVecLE___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_getBitVecLE___auto__1___closed__21;
LEAN_EXPORT lean_object* l_ByteArray_getBitVecLE___auto__1;
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_ByteArray_getBitVecLE___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_getBitVecLE___redArg___closed__0;
LEAN_EXPORT lean_object* l_ByteArray_getBitVecLE___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getBitVecLE___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getBitVecLE(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getBitVecLE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getBitVecBE___auto__1;
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getBitVecBE___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getBitVecBE___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getBitVecBE(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getBitVecBE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setBitVecLE___auto__1;
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setBitVecLE___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setBitVecLE___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setBitVecLE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setBitVecLE___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setBitVecBE___auto__1;
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setBitVecBE___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setBitVecBE___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setBitVecBE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setBitVecBE___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt32LE___auto__1;
uint32_t lean_byte_array_uget_uint32_le(lean_object*, size_t);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt32LE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt32LE___auto__1;
lean_object* lean_byte_array_uset_uint32_le(lean_object*, size_t, uint32_t);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt32LE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt16LE___auto__1;
uint16_t lean_byte_array_uget_uint16_le(lean_object*, size_t);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt16LE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt16LE___auto__1;
lean_object* lean_byte_array_uset_uint16_le(lean_object*, size_t, uint16_t);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt16LE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt64LE___auto__1;
uint64_t lean_byte_array_uget_uint64_le(lean_object*, size_t);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt64LE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt64LE___auto__1;
lean_object* lean_byte_array_uset_uint64_le(lean_object*, size_t, uint64_t);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt64LE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt16LE___auto__1;
uint16_t lean_byte_array_fget_uint16_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt16LE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt16LE___auto__1;
lean_object* lean_byte_array_fset_uint16_le(lean_object*, lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt16LE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_ByteArray_getUInt16LE_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt16LE_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt16LE_x21(lean_object*, lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt16LE_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt32LE___auto__1;
uint32_t lean_byte_array_fget_uint32_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt32LE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt32LE___auto__1;
lean_object* lean_byte_array_fset_uint32_le(lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt32LE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt32LE_x21___boxed__const__1;
LEAN_EXPORT uint32_t l_ByteArray_getUInt32LE_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt32LE_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt32LE_x21(lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt32LE_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt64LE___auto__1;
uint64_t lean_byte_array_fget_uint64_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt64LE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt64LE___auto__1;
lean_object* lean_byte_array_fset_uint64_le(lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt64LE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_ByteArray_getUInt64LE_x21___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
LEAN_EXPORT const lean_object* l_ByteArray_getUInt64LE_x21___boxed__const__1 = (const lean_object*)&l_ByteArray_getUInt64LE_x21___boxed__const__1_value;
LEAN_EXPORT uint64_t l_ByteArray_getUInt64LE_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt64LE_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt64LE_x21(lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt64LE_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt16BE___auto__1;
uint16_t lean_byte_array_uget_uint16_be(lean_object*, size_t);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt16BE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt16BE___auto__1;
lean_object* lean_byte_array_uset_uint16_be(lean_object*, size_t, uint16_t);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt16BE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt16BE___auto__1;
uint16_t lean_byte_array_fget_uint16_be(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt16BE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt16BE___auto__1;
lean_object* lean_byte_array_fset_uint16_be(lean_object*, lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt16BE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_ByteArray_getUInt16BE_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt16BE_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt16BE_x21(lean_object*, lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt16BE_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt32BE___auto__1;
uint32_t lean_byte_array_uget_uint32_be(lean_object*, size_t);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt32BE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt32BE___auto__1;
lean_object* lean_byte_array_uset_uint32_be(lean_object*, size_t, uint32_t);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt32BE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt32BE___auto__1;
uint32_t lean_byte_array_fget_uint32_be(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt32BE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt32BE___auto__1;
lean_object* lean_byte_array_fset_uint32_be(lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt32BE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_ByteArray_getUInt32BE_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt32BE_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt32BE_x21(lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt32BE_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt64BE___auto__1;
uint64_t lean_byte_array_uget_uint64_be(lean_object*, size_t);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt64BE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt64BE___auto__1;
lean_object* lean_byte_array_uset_uint64_be(lean_object*, size_t, uint64_t);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt64BE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt64BE___auto__1;
uint64_t lean_byte_array_fget_uint64_be(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt64BE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt64BE___auto__1;
lean_object* lean_byte_array_fset_uint64_be(lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt64BE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_ByteArray_getUInt64BE_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_getUInt64BE_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_setUInt64BE_x21(lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_ByteArray_setUInt64BE_x21___boxed(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_ByteArray_getBitVecLE___auto__1___closed__13(void){
_start:
{
lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_25_ = ((lean_object*)(l_ByteArray_getBitVecLE___auto__1___closed__12));
v___x_26_ = l_Lean_mkAtom(v___x_25_);
return v___x_26_;
}
}
static lean_object* _init_l_ByteArray_getBitVecLE___auto__1___closed__14(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__13, &l_ByteArray_getBitVecLE___auto__1___closed__13_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__13);
v___x_28_ = ((lean_object*)(l_ByteArray_getBitVecLE___auto__1___closed__5));
v___x_29_ = lean_array_push(v___x_28_, v___x_27_);
return v___x_29_;
}
}
static lean_object* _init_l_ByteArray_getBitVecLE___auto__1___closed__15(void){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_30_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__14, &l_ByteArray_getBitVecLE___auto__1___closed__14_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__14);
v___x_31_ = ((lean_object*)(l_ByteArray_getBitVecLE___auto__1___closed__11));
v___x_32_ = lean_box(2);
v___x_33_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v___x_31_);
lean_ctor_set(v___x_33_, 2, v___x_30_);
return v___x_33_;
}
}
static lean_object* _init_l_ByteArray_getBitVecLE___auto__1___closed__16(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__15, &l_ByteArray_getBitVecLE___auto__1___closed__15_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__15);
v___x_35_ = ((lean_object*)(l_ByteArray_getBitVecLE___auto__1___closed__5));
v___x_36_ = lean_array_push(v___x_35_, v___x_34_);
return v___x_36_;
}
}
static lean_object* _init_l_ByteArray_getBitVecLE___auto__1___closed__17(void){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_37_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__16, &l_ByteArray_getBitVecLE___auto__1___closed__16_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__16);
v___x_38_ = ((lean_object*)(l_ByteArray_getBitVecLE___auto__1___closed__9));
v___x_39_ = lean_box(2);
v___x_40_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_40_, 0, v___x_39_);
lean_ctor_set(v___x_40_, 1, v___x_38_);
lean_ctor_set(v___x_40_, 2, v___x_37_);
return v___x_40_;
}
}
static lean_object* _init_l_ByteArray_getBitVecLE___auto__1___closed__18(void){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_41_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__17, &l_ByteArray_getBitVecLE___auto__1___closed__17_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__17);
v___x_42_ = ((lean_object*)(l_ByteArray_getBitVecLE___auto__1___closed__5));
v___x_43_ = lean_array_push(v___x_42_, v___x_41_);
return v___x_43_;
}
}
static lean_object* _init_l_ByteArray_getBitVecLE___auto__1___closed__19(void){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_44_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__18, &l_ByteArray_getBitVecLE___auto__1___closed__18_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__18);
v___x_45_ = ((lean_object*)(l_ByteArray_getBitVecLE___auto__1___closed__7));
v___x_46_ = lean_box(2);
v___x_47_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_47_, 0, v___x_46_);
lean_ctor_set(v___x_47_, 1, v___x_45_);
lean_ctor_set(v___x_47_, 2, v___x_44_);
return v___x_47_;
}
}
static lean_object* _init_l_ByteArray_getBitVecLE___auto__1___closed__20(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_48_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__19, &l_ByteArray_getBitVecLE___auto__1___closed__19_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__19);
v___x_49_ = ((lean_object*)(l_ByteArray_getBitVecLE___auto__1___closed__5));
v___x_50_ = lean_array_push(v___x_49_, v___x_48_);
return v___x_50_;
}
}
static lean_object* _init_l_ByteArray_getBitVecLE___auto__1___closed__21(void){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_51_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__20, &l_ByteArray_getBitVecLE___auto__1___closed__20_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__20);
v___x_52_ = ((lean_object*)(l_ByteArray_getBitVecLE___auto__1___closed__4));
v___x_53_ = lean_box(2);
v___x_54_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_54_, 0, v___x_53_);
lean_ctor_set(v___x_54_, 1, v___x_52_);
lean_ctor_set(v___x_54_, 2, v___x_51_);
return v___x_54_;
}
}
static lean_object* _init_l_ByteArray_getBitVecLE___auto__1(void){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go___redArg(lean_object* v_a_56_, lean_object* v_i_57_, lean_object* v_nbytes_58_, lean_object* v_k_59_, lean_object* v_acc_60_){
_start:
{
uint8_t v___x_61_; 
v___x_61_ = lean_nat_dec_lt(v_k_59_, v_nbytes_58_);
if (v___x_61_ == 0)
{
lean_dec(v_k_59_);
return v_acc_60_;
}
else
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; uint8_t v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_62_ = lean_unsigned_to_nat(1u);
v___x_63_ = lean_nat_add(v_k_59_, v___x_62_);
v___x_64_ = lean_unsigned_to_nat(8u);
v___x_65_ = lean_nat_mul(v___x_64_, v_k_59_);
v___x_66_ = lean_nat_add(v_i_57_, v_k_59_);
lean_dec(v_k_59_);
v___x_67_ = lean_byte_array_fget(v_a_56_, v___x_66_);
lean_dec(v___x_66_);
v___x_68_ = lean_uint8_to_nat(v___x_67_);
v___x_69_ = l_BitVec_append___redArg(v___x_65_, v___x_68_, v_acc_60_);
lean_dec(v_acc_60_);
lean_dec(v___x_68_);
lean_dec(v___x_65_);
v_k_59_ = v___x_63_;
v_acc_60_ = v___x_69_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go___redArg___boxed(lean_object* v_a_71_, lean_object* v_i_72_, lean_object* v_nbytes_73_, lean_object* v_k_74_, lean_object* v_acc_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go___redArg(v_a_71_, v_i_72_, v_nbytes_73_, v_k_74_, v_acc_75_);
lean_dec(v_nbytes_73_);
lean_dec(v_i_72_);
lean_dec_ref(v_a_71_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go(lean_object* v_a_77_, lean_object* v_i_78_, lean_object* v_nbytes_79_, lean_object* v_h_80_, lean_object* v_k_81_, lean_object* v_hk_82_, lean_object* v_acc_83_){
_start:
{
lean_object* v___x_84_; 
v___x_84_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go___redArg(v_a_77_, v_i_78_, v_nbytes_79_, v_k_81_, v_acc_83_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go___boxed(lean_object* v_a_85_, lean_object* v_i_86_, lean_object* v_nbytes_87_, lean_object* v_h_88_, lean_object* v_k_89_, lean_object* v_hk_90_, lean_object* v_acc_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go(v_a_85_, v_i_86_, v_nbytes_87_, v_h_88_, v_k_89_, v_hk_90_, v_acc_91_);
lean_dec(v_nbytes_87_);
lean_dec(v_i_86_);
lean_dec_ref(v_a_85_);
return v_res_92_;
}
}
static lean_object* _init_l_ByteArray_getBitVecLE___redArg___closed__0(void){
_start:
{
lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_93_ = lean_unsigned_to_nat(0u);
v___x_94_ = l_BitVec_ofNat(v___x_93_, v___x_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getBitVecLE___redArg(lean_object* v_a_95_, lean_object* v_i_96_, lean_object* v_nbytes_97_){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_98_ = lean_unsigned_to_nat(0u);
v___x_99_ = lean_obj_once(&l_ByteArray_getBitVecLE___redArg___closed__0, &l_ByteArray_getBitVecLE___redArg___closed__0_once, _init_l_ByteArray_getBitVecLE___redArg___closed__0);
v___x_100_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecLE_go___redArg(v_a_95_, v_i_96_, v_nbytes_97_, v___x_98_, v___x_99_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getBitVecLE___redArg___boxed(lean_object* v_a_101_, lean_object* v_i_102_, lean_object* v_nbytes_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = l_ByteArray_getBitVecLE___redArg(v_a_101_, v_i_102_, v_nbytes_103_);
lean_dec(v_nbytes_103_);
lean_dec(v_i_102_);
lean_dec_ref(v_a_101_);
return v_res_104_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getBitVecLE(lean_object* v_a_105_, lean_object* v_i_106_, lean_object* v_nbytes_107_, lean_object* v_h_108_){
_start:
{
lean_object* v___x_109_; 
v___x_109_ = l_ByteArray_getBitVecLE___redArg(v_a_105_, v_i_106_, v_nbytes_107_);
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getBitVecLE___boxed(lean_object* v_a_110_, lean_object* v_i_111_, lean_object* v_nbytes_112_, lean_object* v_h_113_){
_start:
{
lean_object* v_res_114_; 
v_res_114_ = l_ByteArray_getBitVecLE(v_a_110_, v_i_111_, v_nbytes_112_, v_h_113_);
lean_dec(v_nbytes_112_);
lean_dec(v_i_111_);
lean_dec_ref(v_a_110_);
return v_res_114_;
}
}
static lean_object* _init_l_ByteArray_getBitVecBE___auto__1(void){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go___redArg(lean_object* v_a_116_, lean_object* v_i_117_, lean_object* v_nbytes_118_, lean_object* v_k_119_, lean_object* v_acc_120_){
_start:
{
uint8_t v___x_121_; 
v___x_121_ = lean_nat_dec_lt(v_k_119_, v_nbytes_118_);
if (v___x_121_ == 0)
{
lean_dec(v_k_119_);
return v_acc_120_;
}
else
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; uint8_t v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_122_ = lean_unsigned_to_nat(1u);
v___x_123_ = lean_nat_add(v_k_119_, v___x_122_);
v___x_124_ = lean_unsigned_to_nat(8u);
v___x_125_ = lean_nat_add(v_i_117_, v_k_119_);
lean_dec(v_k_119_);
v___x_126_ = lean_byte_array_fget(v_a_116_, v___x_125_);
lean_dec(v___x_125_);
v___x_127_ = lean_uint8_to_nat(v___x_126_);
v___x_128_ = l_BitVec_append___redArg(v___x_124_, v_acc_120_, v___x_127_);
lean_dec(v___x_127_);
lean_dec(v_acc_120_);
v_k_119_ = v___x_123_;
v_acc_120_ = v___x_128_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go___redArg___boxed(lean_object* v_a_130_, lean_object* v_i_131_, lean_object* v_nbytes_132_, lean_object* v_k_133_, lean_object* v_acc_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go___redArg(v_a_130_, v_i_131_, v_nbytes_132_, v_k_133_, v_acc_134_);
lean_dec(v_nbytes_132_);
lean_dec(v_i_131_);
lean_dec_ref(v_a_130_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go(lean_object* v_a_136_, lean_object* v_i_137_, lean_object* v_nbytes_138_, lean_object* v_h_139_, lean_object* v_k_140_, lean_object* v_hk_141_, lean_object* v_acc_142_){
_start:
{
lean_object* v___x_143_; 
v___x_143_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go___redArg(v_a_136_, v_i_137_, v_nbytes_138_, v_k_140_, v_acc_142_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go___boxed(lean_object* v_a_144_, lean_object* v_i_145_, lean_object* v_nbytes_146_, lean_object* v_h_147_, lean_object* v_k_148_, lean_object* v_hk_149_, lean_object* v_acc_150_){
_start:
{
lean_object* v_res_151_; 
v_res_151_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go(v_a_144_, v_i_145_, v_nbytes_146_, v_h_147_, v_k_148_, v_hk_149_, v_acc_150_);
lean_dec(v_nbytes_146_);
lean_dec(v_i_145_);
lean_dec_ref(v_a_144_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getBitVecBE___redArg(lean_object* v_a_152_, lean_object* v_i_153_, lean_object* v_nbytes_154_){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_155_ = lean_unsigned_to_nat(0u);
v___x_156_ = lean_obj_once(&l_ByteArray_getBitVecLE___redArg___closed__0, &l_ByteArray_getBitVecLE___redArg___closed__0_once, _init_l_ByteArray_getBitVecLE___redArg___closed__0);
v___x_157_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_getBitVecBE_go___redArg(v_a_152_, v_i_153_, v_nbytes_154_, v___x_155_, v___x_156_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getBitVecBE___redArg___boxed(lean_object* v_a_158_, lean_object* v_i_159_, lean_object* v_nbytes_160_){
_start:
{
lean_object* v_res_161_; 
v_res_161_ = l_ByteArray_getBitVecBE___redArg(v_a_158_, v_i_159_, v_nbytes_160_);
lean_dec(v_nbytes_160_);
lean_dec(v_i_159_);
lean_dec_ref(v_a_158_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getBitVecBE(lean_object* v_a_162_, lean_object* v_i_163_, lean_object* v_nbytes_164_, lean_object* v_h_165_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = l_ByteArray_getBitVecBE___redArg(v_a_162_, v_i_163_, v_nbytes_164_);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getBitVecBE___boxed(lean_object* v_a_167_, lean_object* v_i_168_, lean_object* v_nbytes_169_, lean_object* v_h_170_){
_start:
{
lean_object* v_res_171_; 
v_res_171_ = l_ByteArray_getBitVecBE(v_a_167_, v_i_168_, v_nbytes_169_, v_h_170_);
lean_dec(v_nbytes_169_);
lean_dec(v_i_168_);
lean_dec_ref(v_a_167_);
return v_res_171_;
}
}
static lean_object* _init_l_ByteArray_setBitVecLE___auto__1(void){
_start:
{
lean_object* v___x_172_; 
v___x_172_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go___redArg(lean_object* v_i_173_, lean_object* v_nbytes_174_, lean_object* v_v_175_, lean_object* v_k_176_, lean_object* v_acc_177_){
_start:
{
uint8_t v___x_178_; 
v___x_178_ = lean_nat_dec_lt(v_k_176_, v_nbytes_174_);
if (v___x_178_ == 0)
{
lean_dec(v_k_176_);
return v_acc_177_;
}
else
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; lean_object* v___x_186_; 
v___x_179_ = lean_unsigned_to_nat(1u);
v___x_180_ = lean_nat_add(v_k_176_, v___x_179_);
v___x_181_ = lean_nat_add(v_i_173_, v_k_176_);
v___x_182_ = lean_unsigned_to_nat(8u);
v___x_183_ = lean_nat_mul(v___x_182_, v_k_176_);
lean_dec(v_k_176_);
v___x_184_ = l_BitVec_extractLsb_x27___redArg(v___x_183_, v___x_182_, v_v_175_);
lean_dec(v___x_183_);
v___x_185_ = lean_uint8_of_nat_mk(v___x_184_);
v___x_186_ = lean_byte_array_fset(v_acc_177_, v___x_181_, v___x_185_);
lean_dec(v___x_181_);
v_k_176_ = v___x_180_;
v_acc_177_ = v___x_186_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go___redArg___boxed(lean_object* v_i_188_, lean_object* v_nbytes_189_, lean_object* v_v_190_, lean_object* v_k_191_, lean_object* v_acc_192_){
_start:
{
lean_object* v_res_193_; 
v_res_193_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go___redArg(v_i_188_, v_nbytes_189_, v_v_190_, v_k_191_, v_acc_192_);
lean_dec(v_v_190_);
lean_dec(v_nbytes_189_);
lean_dec(v_i_188_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go(lean_object* v_a_194_, lean_object* v_i_195_, lean_object* v_nbytes_196_, lean_object* v_v_197_, lean_object* v_k_198_, lean_object* v_hk_199_, lean_object* v_acc_200_, lean_object* v_h_201_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go___redArg(v_i_195_, v_nbytes_196_, v_v_197_, v_k_198_, v_acc_200_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go___boxed(lean_object* v_a_203_, lean_object* v_i_204_, lean_object* v_nbytes_205_, lean_object* v_v_206_, lean_object* v_k_207_, lean_object* v_hk_208_, lean_object* v_acc_209_, lean_object* v_h_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go(v_a_203_, v_i_204_, v_nbytes_205_, v_v_206_, v_k_207_, v_hk_208_, v_acc_209_, v_h_210_);
lean_dec(v_v_206_);
lean_dec(v_nbytes_205_);
lean_dec(v_i_204_);
lean_dec_ref(v_a_203_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setBitVecLE___redArg(lean_object* v_a_212_, lean_object* v_i_213_, lean_object* v_nbytes_214_, lean_object* v_v_215_){
_start:
{
lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_216_ = lean_unsigned_to_nat(0u);
v___x_217_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecLE_go___redArg(v_i_213_, v_nbytes_214_, v_v_215_, v___x_216_, v_a_212_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setBitVecLE___redArg___boxed(lean_object* v_a_218_, lean_object* v_i_219_, lean_object* v_nbytes_220_, lean_object* v_v_221_){
_start:
{
lean_object* v_res_222_; 
v_res_222_ = l_ByteArray_setBitVecLE___redArg(v_a_218_, v_i_219_, v_nbytes_220_, v_v_221_);
lean_dec(v_v_221_);
lean_dec(v_nbytes_220_);
lean_dec(v_i_219_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setBitVecLE(lean_object* v_a_223_, lean_object* v_i_224_, lean_object* v_nbytes_225_, lean_object* v_v_226_, lean_object* v_h_227_){
_start:
{
lean_object* v___x_228_; 
v___x_228_ = l_ByteArray_setBitVecLE___redArg(v_a_223_, v_i_224_, v_nbytes_225_, v_v_226_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setBitVecLE___boxed(lean_object* v_a_229_, lean_object* v_i_230_, lean_object* v_nbytes_231_, lean_object* v_v_232_, lean_object* v_h_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l_ByteArray_setBitVecLE(v_a_229_, v_i_230_, v_nbytes_231_, v_v_232_, v_h_233_);
lean_dec(v_v_232_);
lean_dec(v_nbytes_231_);
lean_dec(v_i_230_);
return v_res_234_;
}
}
static lean_object* _init_l_ByteArray_setBitVecBE___auto__1(void){
_start:
{
lean_object* v___x_235_; 
v___x_235_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go___redArg(lean_object* v_i_236_, lean_object* v_nbytes_237_, lean_object* v_v_238_, lean_object* v_k_239_, lean_object* v_acc_240_){
_start:
{
uint8_t v___x_241_; 
v___x_241_ = lean_nat_dec_lt(v_k_239_, v_nbytes_237_);
if (v___x_241_ == 0)
{
lean_dec(v_k_239_);
return v_acc_240_;
}
else
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; uint8_t v___x_250_; lean_object* v___x_251_; 
v___x_242_ = lean_unsigned_to_nat(1u);
v___x_243_ = lean_nat_add(v_k_239_, v___x_242_);
v___x_244_ = lean_nat_add(v_i_236_, v_k_239_);
v___x_245_ = lean_unsigned_to_nat(8u);
v___x_246_ = lean_nat_sub(v_nbytes_237_, v_k_239_);
lean_dec(v_k_239_);
v___x_247_ = lean_nat_sub(v___x_246_, v___x_242_);
lean_dec(v___x_246_);
v___x_248_ = lean_nat_mul(v___x_245_, v___x_247_);
lean_dec(v___x_247_);
v___x_249_ = l_BitVec_extractLsb_x27___redArg(v___x_248_, v___x_245_, v_v_238_);
lean_dec(v___x_248_);
v___x_250_ = lean_uint8_of_nat_mk(v___x_249_);
v___x_251_ = lean_byte_array_fset(v_acc_240_, v___x_244_, v___x_250_);
lean_dec(v___x_244_);
v_k_239_ = v___x_243_;
v_acc_240_ = v___x_251_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go___redArg___boxed(lean_object* v_i_253_, lean_object* v_nbytes_254_, lean_object* v_v_255_, lean_object* v_k_256_, lean_object* v_acc_257_){
_start:
{
lean_object* v_res_258_; 
v_res_258_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go___redArg(v_i_253_, v_nbytes_254_, v_v_255_, v_k_256_, v_acc_257_);
lean_dec(v_v_255_);
lean_dec(v_nbytes_254_);
lean_dec(v_i_253_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go(lean_object* v_a_259_, lean_object* v_i_260_, lean_object* v_nbytes_261_, lean_object* v_v_262_, lean_object* v_k_263_, lean_object* v_hk_264_, lean_object* v_acc_265_, lean_object* v_h_266_){
_start:
{
lean_object* v___x_267_; 
v___x_267_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go___redArg(v_i_260_, v_nbytes_261_, v_v_262_, v_k_263_, v_acc_265_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go___boxed(lean_object* v_a_268_, lean_object* v_i_269_, lean_object* v_nbytes_270_, lean_object* v_v_271_, lean_object* v_k_272_, lean_object* v_hk_273_, lean_object* v_acc_274_, lean_object* v_h_275_){
_start:
{
lean_object* v_res_276_; 
v_res_276_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go(v_a_268_, v_i_269_, v_nbytes_270_, v_v_271_, v_k_272_, v_hk_273_, v_acc_274_, v_h_275_);
lean_dec(v_v_271_);
lean_dec(v_nbytes_270_);
lean_dec(v_i_269_);
lean_dec_ref(v_a_268_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setBitVecBE___redArg(lean_object* v_a_277_, lean_object* v_i_278_, lean_object* v_nbytes_279_, lean_object* v_v_280_){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_281_ = lean_unsigned_to_nat(0u);
v___x_282_ = l___private_Init_Data_ByteArray_Wide_0__ByteArray_setBitVecBE_go___redArg(v_i_278_, v_nbytes_279_, v_v_280_, v___x_281_, v_a_277_);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setBitVecBE___redArg___boxed(lean_object* v_a_283_, lean_object* v_i_284_, lean_object* v_nbytes_285_, lean_object* v_v_286_){
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l_ByteArray_setBitVecBE___redArg(v_a_283_, v_i_284_, v_nbytes_285_, v_v_286_);
lean_dec(v_v_286_);
lean_dec(v_nbytes_285_);
lean_dec(v_i_284_);
return v_res_287_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setBitVecBE(lean_object* v_a_288_, lean_object* v_i_289_, lean_object* v_nbytes_290_, lean_object* v_v_291_, lean_object* v_h_292_){
_start:
{
lean_object* v___x_293_; 
v___x_293_ = l_ByteArray_setBitVecBE___redArg(v_a_288_, v_i_289_, v_nbytes_290_, v_v_291_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setBitVecBE___boxed(lean_object* v_a_294_, lean_object* v_i_295_, lean_object* v_nbytes_296_, lean_object* v_v_297_, lean_object* v_h_298_){
_start:
{
lean_object* v_res_299_; 
v_res_299_ = l_ByteArray_setBitVecBE(v_a_294_, v_i_295_, v_nbytes_296_, v_v_297_, v_h_298_);
lean_dec(v_v_297_);
lean_dec(v_nbytes_296_);
lean_dec(v_i_295_);
return v_res_299_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32LE___auto__1(void){
_start:
{
lean_object* v___x_300_; 
v___x_300_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt32LE___boxed(lean_object* v_a_304_, lean_object* v_i_305_, lean_object* v_h_306_){
_start:
{
size_t v_i_boxed_307_; uint32_t v_res_308_; lean_object* v_r_309_; 
v_i_boxed_307_ = lean_unbox_usize(v_i_305_);
lean_dec(v_i_305_);
v_res_308_ = lean_byte_array_uget_uint32_le(v_a_304_, v_i_boxed_307_);
lean_dec_ref(v_a_304_);
v_r_309_ = lean_box_uint32(v_res_308_);
return v_r_309_;
}
}
static lean_object* _init_l_ByteArray_usetUInt32LE___auto__1(void){
_start:
{
lean_object* v___x_310_; 
v___x_310_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_310_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_usetUInt32LE___boxed(lean_object* v_a_315_, lean_object* v_i_316_, lean_object* v_v_317_, lean_object* v_h_318_){
_start:
{
size_t v_i_boxed_319_; uint32_t v_v_boxed_320_; lean_object* v_res_321_; 
v_i_boxed_319_ = lean_unbox_usize(v_i_316_);
lean_dec(v_i_316_);
v_v_boxed_320_ = lean_unbox_uint32(v_v_317_);
lean_dec(v_v_317_);
v_res_321_ = lean_byte_array_uset_uint32_le(v_a_315_, v_i_boxed_319_, v_v_boxed_320_);
return v_res_321_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt16LE___auto__1(void){
_start:
{
lean_object* v___x_322_; 
v___x_322_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_322_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt16LE___boxed(lean_object* v_a_326_, lean_object* v_i_327_, lean_object* v_h_328_){
_start:
{
size_t v_i_boxed_329_; uint16_t v_res_330_; lean_object* v_r_331_; 
v_i_boxed_329_ = lean_unbox_usize(v_i_327_);
lean_dec(v_i_327_);
v_res_330_ = lean_byte_array_uget_uint16_le(v_a_326_, v_i_boxed_329_);
lean_dec_ref(v_a_326_);
v_r_331_ = lean_box(v_res_330_);
return v_r_331_;
}
}
static lean_object* _init_l_ByteArray_usetUInt16LE___auto__1(void){
_start:
{
lean_object* v___x_332_; 
v___x_332_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_usetUInt16LE___boxed(lean_object* v_a_337_, lean_object* v_i_338_, lean_object* v_v_339_, lean_object* v_h_340_){
_start:
{
size_t v_i_boxed_341_; uint16_t v_v_boxed_342_; lean_object* v_res_343_; 
v_i_boxed_341_ = lean_unbox_usize(v_i_338_);
lean_dec(v_i_338_);
v_v_boxed_342_ = lean_unbox(v_v_339_);
v_res_343_ = lean_byte_array_uset_uint16_le(v_a_337_, v_i_boxed_341_, v_v_boxed_342_);
return v_res_343_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt64LE___auto__1(void){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt64LE___boxed(lean_object* v_a_348_, lean_object* v_i_349_, lean_object* v_h_350_){
_start:
{
size_t v_i_boxed_351_; uint64_t v_res_352_; lean_object* v_r_353_; 
v_i_boxed_351_ = lean_unbox_usize(v_i_349_);
lean_dec(v_i_349_);
v_res_352_ = lean_byte_array_uget_uint64_le(v_a_348_, v_i_boxed_351_);
lean_dec_ref(v_a_348_);
v_r_353_ = lean_box_uint64(v_res_352_);
return v_r_353_;
}
}
static lean_object* _init_l_ByteArray_usetUInt64LE___auto__1(void){
_start:
{
lean_object* v___x_354_; 
v___x_354_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_usetUInt64LE___boxed(lean_object* v_a_359_, lean_object* v_i_360_, lean_object* v_v_361_, lean_object* v_h_362_){
_start:
{
size_t v_i_boxed_363_; uint64_t v_v_boxed_364_; lean_object* v_res_365_; 
v_i_boxed_363_ = lean_unbox_usize(v_i_360_);
lean_dec(v_i_360_);
v_v_boxed_364_ = lean_unbox_uint64(v_v_361_);
lean_dec_ref(v_v_361_);
v_res_365_ = lean_byte_array_uset_uint64_le(v_a_359_, v_i_boxed_363_, v_v_boxed_364_);
return v_res_365_;
}
}
static lean_object* _init_l_ByteArray_getUInt16LE___auto__1(void){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt16LE___boxed(lean_object* v_a_370_, lean_object* v_i_371_, lean_object* v_h_372_){
_start:
{
uint16_t v_res_373_; lean_object* v_r_374_; 
v_res_373_ = lean_byte_array_fget_uint16_le(v_a_370_, v_i_371_);
lean_dec(v_i_371_);
lean_dec_ref(v_a_370_);
v_r_374_ = lean_box(v_res_373_);
return v_r_374_;
}
}
static lean_object* _init_l_ByteArray_setUInt16LE___auto__1(void){
_start:
{
lean_object* v___x_375_; 
v___x_375_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt16LE___boxed(lean_object* v_a_380_, lean_object* v_i_381_, lean_object* v_v_382_, lean_object* v_h_383_){
_start:
{
uint16_t v_v_boxed_384_; lean_object* v_res_385_; 
v_v_boxed_384_ = lean_unbox(v_v_382_);
v_res_385_ = lean_byte_array_fset_uint16_le(v_a_380_, v_i_381_, v_v_boxed_384_);
lean_dec(v_i_381_);
return v_res_385_;
}
}
LEAN_EXPORT uint16_t l_ByteArray_getUInt16LE_x21(lean_object* v_a_386_, lean_object* v_i_387_){
_start:
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; uint8_t v___x_391_; 
v___x_388_ = lean_unsigned_to_nat(2u);
v___x_389_ = lean_nat_add(v_i_387_, v___x_388_);
v___x_390_ = lean_byte_array_size(v_a_386_);
v___x_391_ = lean_nat_dec_le(v___x_389_, v___x_390_);
lean_dec(v___x_389_);
if (v___x_391_ == 0)
{
uint16_t v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; uint16_t v___x_395_; 
v___x_392_ = 0;
v___x_393_ = lean_box(v___x_392_);
v___x_394_ = l_outOfBounds___redArg(v___x_393_);
lean_dec(v___x_393_);
v___x_395_ = lean_unbox(v___x_394_);
lean_dec(v___x_394_);
return v___x_395_;
}
else
{
uint16_t v___x_396_; 
v___x_396_ = lean_byte_array_fget_uint16_le(v_a_386_, v_i_387_);
return v___x_396_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt16LE_x21___boxed(lean_object* v_a_397_, lean_object* v_i_398_){
_start:
{
uint16_t v_res_399_; lean_object* v_r_400_; 
v_res_399_ = l_ByteArray_getUInt16LE_x21(v_a_397_, v_i_398_);
lean_dec(v_i_398_);
lean_dec_ref(v_a_397_);
v_r_400_ = lean_box(v_res_399_);
return v_r_400_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt16LE_x21(lean_object* v_a_401_, lean_object* v_i_402_, uint16_t v_v_403_){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v___x_407_; 
v___x_404_ = lean_unsigned_to_nat(2u);
v___x_405_ = lean_nat_add(v_i_402_, v___x_404_);
v___x_406_ = lean_byte_array_size(v_a_401_);
v___x_407_ = lean_nat_dec_le(v___x_405_, v___x_406_);
lean_dec(v___x_405_);
if (v___x_407_ == 0)
{
lean_object* v___x_408_; 
v___x_408_ = l_outOfBounds___redArg(v_a_401_);
lean_dec_ref(v_a_401_);
return v___x_408_;
}
else
{
lean_object* v___x_409_; 
v___x_409_ = lean_byte_array_fset_uint16_le(v_a_401_, v_i_402_, v_v_403_);
return v___x_409_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt16LE_x21___boxed(lean_object* v_a_410_, lean_object* v_i_411_, lean_object* v_v_412_){
_start:
{
uint16_t v_v_boxed_413_; lean_object* v_res_414_; 
v_v_boxed_413_ = lean_unbox(v_v_412_);
v_res_414_ = l_ByteArray_setUInt16LE_x21(v_a_410_, v_i_411_, v_v_boxed_413_);
lean_dec(v_i_411_);
return v_res_414_;
}
}
static lean_object* _init_l_ByteArray_getUInt32LE___auto__1(void){
_start:
{
lean_object* v___x_415_; 
v___x_415_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt32LE___boxed(lean_object* v_a_419_, lean_object* v_i_420_, lean_object* v_h_421_){
_start:
{
uint32_t v_res_422_; lean_object* v_r_423_; 
v_res_422_ = lean_byte_array_fget_uint32_le(v_a_419_, v_i_420_);
lean_dec(v_i_420_);
lean_dec_ref(v_a_419_);
v_r_423_ = lean_box_uint32(v_res_422_);
return v_r_423_;
}
}
static lean_object* _init_l_ByteArray_setUInt32LE___auto__1(void){
_start:
{
lean_object* v___x_424_; 
v___x_424_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt32LE___boxed(lean_object* v_a_429_, lean_object* v_i_430_, lean_object* v_v_431_, lean_object* v_h_432_){
_start:
{
uint32_t v_v_boxed_433_; lean_object* v_res_434_; 
v_v_boxed_433_ = lean_unbox_uint32(v_v_431_);
lean_dec(v_v_431_);
v_res_434_ = lean_byte_array_fset_uint32_le(v_a_429_, v_i_430_, v_v_boxed_433_);
lean_dec(v_i_430_);
return v_res_434_;
}
}
static lean_object* _init_l_ByteArray_getUInt32LE_x21___boxed__const__1(void){
_start:
{
uint32_t v___x_435_; lean_object* v___x_436_; 
v___x_435_ = 0;
v___x_436_ = lean_box_uint32(v___x_435_);
return v___x_436_;
}
}
LEAN_EXPORT uint32_t l_ByteArray_getUInt32LE_x21(lean_object* v_a_437_, lean_object* v_i_438_){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
v___x_439_ = lean_unsigned_to_nat(4u);
v___x_440_ = lean_nat_add(v_i_438_, v___x_439_);
v___x_441_ = lean_byte_array_size(v_a_437_);
v___x_442_ = lean_nat_dec_le(v___x_440_, v___x_441_);
lean_dec(v___x_440_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; lean_object* v___x_444_; uint32_t v___x_445_; 
v___x_443_ = l_ByteArray_getUInt32LE_x21___boxed__const__1;
v___x_444_ = l_outOfBounds___redArg(v___x_443_);
v___x_445_ = lean_unbox_uint32(v___x_444_);
lean_dec(v___x_444_);
return v___x_445_;
}
else
{
uint32_t v___x_446_; 
v___x_446_ = lean_byte_array_fget_uint32_le(v_a_437_, v_i_438_);
return v___x_446_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt32LE_x21___boxed(lean_object* v_a_447_, lean_object* v_i_448_){
_start:
{
uint32_t v_res_449_; lean_object* v_r_450_; 
v_res_449_ = l_ByteArray_getUInt32LE_x21(v_a_447_, v_i_448_);
lean_dec(v_i_448_);
lean_dec_ref(v_a_447_);
v_r_450_ = lean_box_uint32(v_res_449_);
return v_r_450_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt32LE_x21(lean_object* v_a_451_, lean_object* v_i_452_, uint32_t v_v_453_){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; uint8_t v___x_457_; 
v___x_454_ = lean_unsigned_to_nat(4u);
v___x_455_ = lean_nat_add(v_i_452_, v___x_454_);
v___x_456_ = lean_byte_array_size(v_a_451_);
v___x_457_ = lean_nat_dec_le(v___x_455_, v___x_456_);
lean_dec(v___x_455_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; 
v___x_458_ = l_outOfBounds___redArg(v_a_451_);
lean_dec_ref(v_a_451_);
return v___x_458_;
}
else
{
lean_object* v___x_459_; 
v___x_459_ = lean_byte_array_fset_uint32_le(v_a_451_, v_i_452_, v_v_453_);
return v___x_459_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt32LE_x21___boxed(lean_object* v_a_460_, lean_object* v_i_461_, lean_object* v_v_462_){
_start:
{
uint32_t v_v_boxed_463_; lean_object* v_res_464_; 
v_v_boxed_463_ = lean_unbox_uint32(v_v_462_);
lean_dec(v_v_462_);
v_res_464_ = l_ByteArray_setUInt32LE_x21(v_a_460_, v_i_461_, v_v_boxed_463_);
lean_dec(v_i_461_);
return v_res_464_;
}
}
static lean_object* _init_l_ByteArray_getUInt64LE___auto__1(void){
_start:
{
lean_object* v___x_465_; 
v___x_465_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt64LE___boxed(lean_object* v_a_469_, lean_object* v_i_470_, lean_object* v_h_471_){
_start:
{
uint64_t v_res_472_; lean_object* v_r_473_; 
v_res_472_ = lean_byte_array_fget_uint64_le(v_a_469_, v_i_470_);
lean_dec(v_i_470_);
lean_dec_ref(v_a_469_);
v_r_473_ = lean_box_uint64(v_res_472_);
return v_r_473_;
}
}
static lean_object* _init_l_ByteArray_setUInt64LE___auto__1(void){
_start:
{
lean_object* v___x_474_; 
v___x_474_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt64LE___boxed(lean_object* v_a_479_, lean_object* v_i_480_, lean_object* v_v_481_, lean_object* v_h_482_){
_start:
{
uint64_t v_v_boxed_483_; lean_object* v_res_484_; 
v_v_boxed_483_ = lean_unbox_uint64(v_v_481_);
lean_dec_ref(v_v_481_);
v_res_484_ = lean_byte_array_fset_uint64_le(v_a_479_, v_i_480_, v_v_boxed_483_);
lean_dec(v_i_480_);
return v_res_484_;
}
}
LEAN_EXPORT uint64_t l_ByteArray_getUInt64LE_x21(lean_object* v_a_487_, lean_object* v_i_488_){
_start:
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_489_ = lean_unsigned_to_nat(8u);
v___x_490_ = lean_nat_add(v_i_488_, v___x_489_);
v___x_491_ = lean_byte_array_size(v_a_487_);
v___x_492_ = lean_nat_dec_le(v___x_490_, v___x_491_);
lean_dec(v___x_490_);
if (v___x_492_ == 0)
{
lean_object* v___x_493_; lean_object* v___x_494_; uint64_t v___x_495_; 
v___x_493_ = ((lean_object*)(l_ByteArray_getUInt64LE_x21___boxed__const__1));
v___x_494_ = l_outOfBounds___redArg(v___x_493_);
v___x_495_ = lean_unbox_uint64(v___x_494_);
lean_dec(v___x_494_);
return v___x_495_;
}
else
{
uint64_t v___x_496_; 
v___x_496_ = lean_byte_array_fget_uint64_le(v_a_487_, v_i_488_);
return v___x_496_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt64LE_x21___boxed(lean_object* v_a_497_, lean_object* v_i_498_){
_start:
{
uint64_t v_res_499_; lean_object* v_r_500_; 
v_res_499_ = l_ByteArray_getUInt64LE_x21(v_a_497_, v_i_498_);
lean_dec(v_i_498_);
lean_dec_ref(v_a_497_);
v_r_500_ = lean_box_uint64(v_res_499_);
return v_r_500_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt64LE_x21(lean_object* v_a_501_, lean_object* v_i_502_, uint64_t v_v_503_){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; uint8_t v___x_507_; 
v___x_504_ = lean_unsigned_to_nat(8u);
v___x_505_ = lean_nat_add(v_i_502_, v___x_504_);
v___x_506_ = lean_byte_array_size(v_a_501_);
v___x_507_ = lean_nat_dec_le(v___x_505_, v___x_506_);
lean_dec(v___x_505_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; 
v___x_508_ = l_outOfBounds___redArg(v_a_501_);
lean_dec_ref(v_a_501_);
return v___x_508_;
}
else
{
lean_object* v___x_509_; 
v___x_509_ = lean_byte_array_fset_uint64_le(v_a_501_, v_i_502_, v_v_503_);
return v___x_509_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt64LE_x21___boxed(lean_object* v_a_510_, lean_object* v_i_511_, lean_object* v_v_512_){
_start:
{
uint64_t v_v_boxed_513_; lean_object* v_res_514_; 
v_v_boxed_513_ = lean_unbox_uint64(v_v_512_);
lean_dec_ref(v_v_512_);
v_res_514_ = l_ByteArray_setUInt64LE_x21(v_a_510_, v_i_511_, v_v_boxed_513_);
lean_dec(v_i_511_);
return v_res_514_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt16BE___auto__1(void){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt16BE___boxed(lean_object* v_a_519_, lean_object* v_i_520_, lean_object* v_h_521_){
_start:
{
size_t v_i_boxed_522_; uint16_t v_res_523_; lean_object* v_r_524_; 
v_i_boxed_522_ = lean_unbox_usize(v_i_520_);
lean_dec(v_i_520_);
v_res_523_ = lean_byte_array_uget_uint16_be(v_a_519_, v_i_boxed_522_);
lean_dec_ref(v_a_519_);
v_r_524_ = lean_box(v_res_523_);
return v_r_524_;
}
}
static lean_object* _init_l_ByteArray_usetUInt16BE___auto__1(void){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_usetUInt16BE___boxed(lean_object* v_a_530_, lean_object* v_i_531_, lean_object* v_v_532_, lean_object* v_h_533_){
_start:
{
size_t v_i_boxed_534_; uint16_t v_v_boxed_535_; lean_object* v_res_536_; 
v_i_boxed_534_ = lean_unbox_usize(v_i_531_);
lean_dec(v_i_531_);
v_v_boxed_535_ = lean_unbox(v_v_532_);
v_res_536_ = lean_byte_array_uset_uint16_be(v_a_530_, v_i_boxed_534_, v_v_boxed_535_);
return v_res_536_;
}
}
static lean_object* _init_l_ByteArray_getUInt16BE___auto__1(void){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt16BE___boxed(lean_object* v_a_541_, lean_object* v_i_542_, lean_object* v_h_543_){
_start:
{
uint16_t v_res_544_; lean_object* v_r_545_; 
v_res_544_ = lean_byte_array_fget_uint16_be(v_a_541_, v_i_542_);
lean_dec(v_i_542_);
lean_dec_ref(v_a_541_);
v_r_545_ = lean_box(v_res_544_);
return v_r_545_;
}
}
static lean_object* _init_l_ByteArray_setUInt16BE___auto__1(void){
_start:
{
lean_object* v___x_546_; 
v___x_546_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt16BE___boxed(lean_object* v_a_551_, lean_object* v_i_552_, lean_object* v_v_553_, lean_object* v_h_554_){
_start:
{
uint16_t v_v_boxed_555_; lean_object* v_res_556_; 
v_v_boxed_555_ = lean_unbox(v_v_553_);
v_res_556_ = lean_byte_array_fset_uint16_be(v_a_551_, v_i_552_, v_v_boxed_555_);
lean_dec(v_i_552_);
return v_res_556_;
}
}
LEAN_EXPORT uint16_t l_ByteArray_getUInt16BE_x21(lean_object* v_a_557_, lean_object* v_i_558_){
_start:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; uint8_t v___x_562_; 
v___x_559_ = lean_unsigned_to_nat(2u);
v___x_560_ = lean_nat_add(v_i_558_, v___x_559_);
v___x_561_ = lean_byte_array_size(v_a_557_);
v___x_562_ = lean_nat_dec_le(v___x_560_, v___x_561_);
lean_dec(v___x_560_);
if (v___x_562_ == 0)
{
uint16_t v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; uint16_t v___x_566_; 
v___x_563_ = 0;
v___x_564_ = lean_box(v___x_563_);
v___x_565_ = l_outOfBounds___redArg(v___x_564_);
lean_dec(v___x_564_);
v___x_566_ = lean_unbox(v___x_565_);
lean_dec(v___x_565_);
return v___x_566_;
}
else
{
uint16_t v___x_567_; 
v___x_567_ = lean_byte_array_fget_uint16_be(v_a_557_, v_i_558_);
return v___x_567_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt16BE_x21___boxed(lean_object* v_a_568_, lean_object* v_i_569_){
_start:
{
uint16_t v_res_570_; lean_object* v_r_571_; 
v_res_570_ = l_ByteArray_getUInt16BE_x21(v_a_568_, v_i_569_);
lean_dec(v_i_569_);
lean_dec_ref(v_a_568_);
v_r_571_ = lean_box(v_res_570_);
return v_r_571_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt16BE_x21(lean_object* v_a_572_, lean_object* v_i_573_, uint16_t v_v_574_){
_start:
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_575_ = lean_unsigned_to_nat(2u);
v___x_576_ = lean_nat_add(v_i_573_, v___x_575_);
v___x_577_ = lean_byte_array_size(v_a_572_);
v___x_578_ = lean_nat_dec_le(v___x_576_, v___x_577_);
lean_dec(v___x_576_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; 
v___x_579_ = l_outOfBounds___redArg(v_a_572_);
lean_dec_ref(v_a_572_);
return v___x_579_;
}
else
{
lean_object* v___x_580_; 
v___x_580_ = lean_byte_array_fset_uint16_be(v_a_572_, v_i_573_, v_v_574_);
return v___x_580_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt16BE_x21___boxed(lean_object* v_a_581_, lean_object* v_i_582_, lean_object* v_v_583_){
_start:
{
uint16_t v_v_boxed_584_; lean_object* v_res_585_; 
v_v_boxed_584_ = lean_unbox(v_v_583_);
v_res_585_ = l_ByteArray_setUInt16BE_x21(v_a_581_, v_i_582_, v_v_boxed_584_);
lean_dec(v_i_582_);
return v_res_585_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32BE___auto__1(void){
_start:
{
lean_object* v___x_586_; 
v___x_586_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_586_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt32BE___boxed(lean_object* v_a_590_, lean_object* v_i_591_, lean_object* v_h_592_){
_start:
{
size_t v_i_boxed_593_; uint32_t v_res_594_; lean_object* v_r_595_; 
v_i_boxed_593_ = lean_unbox_usize(v_i_591_);
lean_dec(v_i_591_);
v_res_594_ = lean_byte_array_uget_uint32_be(v_a_590_, v_i_boxed_593_);
lean_dec_ref(v_a_590_);
v_r_595_ = lean_box_uint32(v_res_594_);
return v_r_595_;
}
}
static lean_object* _init_l_ByteArray_usetUInt32BE___auto__1(void){
_start:
{
lean_object* v___x_596_; 
v___x_596_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_usetUInt32BE___boxed(lean_object* v_a_601_, lean_object* v_i_602_, lean_object* v_v_603_, lean_object* v_h_604_){
_start:
{
size_t v_i_boxed_605_; uint32_t v_v_boxed_606_; lean_object* v_res_607_; 
v_i_boxed_605_ = lean_unbox_usize(v_i_602_);
lean_dec(v_i_602_);
v_v_boxed_606_ = lean_unbox_uint32(v_v_603_);
lean_dec(v_v_603_);
v_res_607_ = lean_byte_array_uset_uint32_be(v_a_601_, v_i_boxed_605_, v_v_boxed_606_);
return v_res_607_;
}
}
static lean_object* _init_l_ByteArray_getUInt32BE___auto__1(void){
_start:
{
lean_object* v___x_608_; 
v___x_608_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt32BE___boxed(lean_object* v_a_612_, lean_object* v_i_613_, lean_object* v_h_614_){
_start:
{
uint32_t v_res_615_; lean_object* v_r_616_; 
v_res_615_ = lean_byte_array_fget_uint32_be(v_a_612_, v_i_613_);
lean_dec(v_i_613_);
lean_dec_ref(v_a_612_);
v_r_616_ = lean_box_uint32(v_res_615_);
return v_r_616_;
}
}
static lean_object* _init_l_ByteArray_setUInt32BE___auto__1(void){
_start:
{
lean_object* v___x_617_; 
v___x_617_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt32BE___boxed(lean_object* v_a_622_, lean_object* v_i_623_, lean_object* v_v_624_, lean_object* v_h_625_){
_start:
{
uint32_t v_v_boxed_626_; lean_object* v_res_627_; 
v_v_boxed_626_ = lean_unbox_uint32(v_v_624_);
lean_dec(v_v_624_);
v_res_627_ = lean_byte_array_fset_uint32_be(v_a_622_, v_i_623_, v_v_boxed_626_);
lean_dec(v_i_623_);
return v_res_627_;
}
}
LEAN_EXPORT uint32_t l_ByteArray_getUInt32BE_x21(lean_object* v_a_628_, lean_object* v_i_629_){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; uint8_t v___x_633_; 
v___x_630_ = lean_unsigned_to_nat(4u);
v___x_631_ = lean_nat_add(v_i_629_, v___x_630_);
v___x_632_ = lean_byte_array_size(v_a_628_);
v___x_633_ = lean_nat_dec_le(v___x_631_, v___x_632_);
lean_dec(v___x_631_);
if (v___x_633_ == 0)
{
lean_object* v___x_634_; lean_object* v___x_635_; uint32_t v___x_636_; 
v___x_634_ = l_ByteArray_getUInt32LE_x21___boxed__const__1;
v___x_635_ = l_outOfBounds___redArg(v___x_634_);
v___x_636_ = lean_unbox_uint32(v___x_635_);
lean_dec(v___x_635_);
return v___x_636_;
}
else
{
uint32_t v___x_637_; 
v___x_637_ = lean_byte_array_fget_uint32_be(v_a_628_, v_i_629_);
return v___x_637_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt32BE_x21___boxed(lean_object* v_a_638_, lean_object* v_i_639_){
_start:
{
uint32_t v_res_640_; lean_object* v_r_641_; 
v_res_640_ = l_ByteArray_getUInt32BE_x21(v_a_638_, v_i_639_);
lean_dec(v_i_639_);
lean_dec_ref(v_a_638_);
v_r_641_ = lean_box_uint32(v_res_640_);
return v_r_641_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt32BE_x21(lean_object* v_a_642_, lean_object* v_i_643_, uint32_t v_v_644_){
_start:
{
lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_645_ = lean_unsigned_to_nat(4u);
v___x_646_ = lean_nat_add(v_i_643_, v___x_645_);
v___x_647_ = lean_byte_array_size(v_a_642_);
v___x_648_ = lean_nat_dec_le(v___x_646_, v___x_647_);
lean_dec(v___x_646_);
if (v___x_648_ == 0)
{
lean_object* v___x_649_; 
v___x_649_ = l_outOfBounds___redArg(v_a_642_);
lean_dec_ref(v_a_642_);
return v___x_649_;
}
else
{
lean_object* v___x_650_; 
v___x_650_ = lean_byte_array_fset_uint32_be(v_a_642_, v_i_643_, v_v_644_);
return v___x_650_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt32BE_x21___boxed(lean_object* v_a_651_, lean_object* v_i_652_, lean_object* v_v_653_){
_start:
{
uint32_t v_v_boxed_654_; lean_object* v_res_655_; 
v_v_boxed_654_ = lean_unbox_uint32(v_v_653_);
lean_dec(v_v_653_);
v_res_655_ = l_ByteArray_setUInt32BE_x21(v_a_651_, v_i_652_, v_v_boxed_654_);
lean_dec(v_i_652_);
return v_res_655_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt64BE___auto__1(void){
_start:
{
lean_object* v___x_656_; 
v___x_656_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt64BE___boxed(lean_object* v_a_660_, lean_object* v_i_661_, lean_object* v_h_662_){
_start:
{
size_t v_i_boxed_663_; uint64_t v_res_664_; lean_object* v_r_665_; 
v_i_boxed_663_ = lean_unbox_usize(v_i_661_);
lean_dec(v_i_661_);
v_res_664_ = lean_byte_array_uget_uint64_be(v_a_660_, v_i_boxed_663_);
lean_dec_ref(v_a_660_);
v_r_665_ = lean_box_uint64(v_res_664_);
return v_r_665_;
}
}
static lean_object* _init_l_ByteArray_usetUInt64BE___auto__1(void){
_start:
{
lean_object* v___x_666_; 
v___x_666_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_usetUInt64BE___boxed(lean_object* v_a_671_, lean_object* v_i_672_, lean_object* v_v_673_, lean_object* v_h_674_){
_start:
{
size_t v_i_boxed_675_; uint64_t v_v_boxed_676_; lean_object* v_res_677_; 
v_i_boxed_675_ = lean_unbox_usize(v_i_672_);
lean_dec(v_i_672_);
v_v_boxed_676_ = lean_unbox_uint64(v_v_673_);
lean_dec_ref(v_v_673_);
v_res_677_ = lean_byte_array_uset_uint64_be(v_a_671_, v_i_boxed_675_, v_v_boxed_676_);
return v_res_677_;
}
}
static lean_object* _init_l_ByteArray_getUInt64BE___auto__1(void){
_start:
{
lean_object* v___x_678_; 
v___x_678_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt64BE___boxed(lean_object* v_a_682_, lean_object* v_i_683_, lean_object* v_h_684_){
_start:
{
uint64_t v_res_685_; lean_object* v_r_686_; 
v_res_685_ = lean_byte_array_fget_uint64_be(v_a_682_, v_i_683_);
lean_dec(v_i_683_);
lean_dec_ref(v_a_682_);
v_r_686_ = lean_box_uint64(v_res_685_);
return v_r_686_;
}
}
static lean_object* _init_l_ByteArray_setUInt64BE___auto__1(void){
_start:
{
lean_object* v___x_687_; 
v___x_687_ = lean_obj_once(&l_ByteArray_getBitVecLE___auto__1___closed__21, &l_ByteArray_getBitVecLE___auto__1___closed__21_once, _init_l_ByteArray_getBitVecLE___auto__1___closed__21);
return v___x_687_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt64BE___boxed(lean_object* v_a_692_, lean_object* v_i_693_, lean_object* v_v_694_, lean_object* v_h_695_){
_start:
{
uint64_t v_v_boxed_696_; lean_object* v_res_697_; 
v_v_boxed_696_ = lean_unbox_uint64(v_v_694_);
lean_dec_ref(v_v_694_);
v_res_697_ = lean_byte_array_fset_uint64_be(v_a_692_, v_i_693_, v_v_boxed_696_);
lean_dec(v_i_693_);
return v_res_697_;
}
}
LEAN_EXPORT uint64_t l_ByteArray_getUInt64BE_x21(lean_object* v_a_698_, lean_object* v_i_699_){
_start:
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; uint8_t v___x_703_; 
v___x_700_ = lean_unsigned_to_nat(8u);
v___x_701_ = lean_nat_add(v_i_699_, v___x_700_);
v___x_702_ = lean_byte_array_size(v_a_698_);
v___x_703_ = lean_nat_dec_le(v___x_701_, v___x_702_);
lean_dec(v___x_701_);
if (v___x_703_ == 0)
{
lean_object* v___x_704_; lean_object* v___x_705_; uint64_t v___x_706_; 
v___x_704_ = ((lean_object*)(l_ByteArray_getUInt64LE_x21___boxed__const__1));
v___x_705_ = l_outOfBounds___redArg(v___x_704_);
v___x_706_ = lean_unbox_uint64(v___x_705_);
lean_dec(v___x_705_);
return v___x_706_;
}
else
{
uint64_t v___x_707_; 
v___x_707_ = lean_byte_array_fget_uint64_be(v_a_698_, v_i_699_);
return v___x_707_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_getUInt64BE_x21___boxed(lean_object* v_a_708_, lean_object* v_i_709_){
_start:
{
uint64_t v_res_710_; lean_object* v_r_711_; 
v_res_710_ = l_ByteArray_getUInt64BE_x21(v_a_708_, v_i_709_);
lean_dec(v_i_709_);
lean_dec_ref(v_a_708_);
v_r_711_ = lean_box_uint64(v_res_710_);
return v_r_711_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt64BE_x21(lean_object* v_a_712_, lean_object* v_i_713_, uint64_t v_v_714_){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v___x_715_ = lean_unsigned_to_nat(8u);
v___x_716_ = lean_nat_add(v_i_713_, v___x_715_);
v___x_717_ = lean_byte_array_size(v_a_712_);
v___x_718_ = lean_nat_dec_le(v___x_716_, v___x_717_);
lean_dec(v___x_716_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; 
v___x_719_ = l_outOfBounds___redArg(v_a_712_);
lean_dec_ref(v_a_712_);
return v___x_719_;
}
else
{
lean_object* v___x_720_; 
v___x_720_ = lean_byte_array_fset_uint64_be(v_a_712_, v_i_713_, v_v_714_);
return v___x_720_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_setUInt64BE_x21___boxed(lean_object* v_a_721_, lean_object* v_i_722_, lean_object* v_v_723_){
_start:
{
uint64_t v_v_boxed_724_; lean_object* v_res_725_; 
v_v_boxed_724_ = lean_unbox_uint64(v_v_723_);
lean_dec_ref(v_v_723_);
v_res_725_ = l_ByteArray_setUInt64BE_x21(v_a_721_, v_i_722_, v_v_boxed_724_);
lean_dec(v_i_722_);
return v_res_725_;
}
}
lean_object* runtime_initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_ByteArray_Wide(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_ByteArray_getUInt32LE_x21___boxed__const__1 = _init_l_ByteArray_getUInt32LE_x21___boxed__const__1();
lean_mark_persistent(l_ByteArray_getUInt32LE_x21___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_ByteArray_Wide(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_ByteArray_getBitVecLE___auto__1 = _init_l_ByteArray_getBitVecLE___auto__1();
lean_mark_persistent(l_ByteArray_getBitVecLE___auto__1);
l_ByteArray_getBitVecBE___auto__1 = _init_l_ByteArray_getBitVecBE___auto__1();
lean_mark_persistent(l_ByteArray_getBitVecBE___auto__1);
l_ByteArray_setBitVecLE___auto__1 = _init_l_ByteArray_setBitVecLE___auto__1();
lean_mark_persistent(l_ByteArray_setBitVecLE___auto__1);
l_ByteArray_setBitVecBE___auto__1 = _init_l_ByteArray_setBitVecBE___auto__1();
lean_mark_persistent(l_ByteArray_setBitVecBE___auto__1);
l_ByteArray_ugetUInt32LE___auto__1 = _init_l_ByteArray_ugetUInt32LE___auto__1();
lean_mark_persistent(l_ByteArray_ugetUInt32LE___auto__1);
l_ByteArray_usetUInt32LE___auto__1 = _init_l_ByteArray_usetUInt32LE___auto__1();
lean_mark_persistent(l_ByteArray_usetUInt32LE___auto__1);
l_ByteArray_ugetUInt16LE___auto__1 = _init_l_ByteArray_ugetUInt16LE___auto__1();
lean_mark_persistent(l_ByteArray_ugetUInt16LE___auto__1);
l_ByteArray_usetUInt16LE___auto__1 = _init_l_ByteArray_usetUInt16LE___auto__1();
lean_mark_persistent(l_ByteArray_usetUInt16LE___auto__1);
l_ByteArray_ugetUInt64LE___auto__1 = _init_l_ByteArray_ugetUInt64LE___auto__1();
lean_mark_persistent(l_ByteArray_ugetUInt64LE___auto__1);
l_ByteArray_usetUInt64LE___auto__1 = _init_l_ByteArray_usetUInt64LE___auto__1();
lean_mark_persistent(l_ByteArray_usetUInt64LE___auto__1);
l_ByteArray_getUInt16LE___auto__1 = _init_l_ByteArray_getUInt16LE___auto__1();
lean_mark_persistent(l_ByteArray_getUInt16LE___auto__1);
l_ByteArray_setUInt16LE___auto__1 = _init_l_ByteArray_setUInt16LE___auto__1();
lean_mark_persistent(l_ByteArray_setUInt16LE___auto__1);
l_ByteArray_getUInt32LE___auto__1 = _init_l_ByteArray_getUInt32LE___auto__1();
lean_mark_persistent(l_ByteArray_getUInt32LE___auto__1);
l_ByteArray_setUInt32LE___auto__1 = _init_l_ByteArray_setUInt32LE___auto__1();
lean_mark_persistent(l_ByteArray_setUInt32LE___auto__1);
l_ByteArray_getUInt64LE___auto__1 = _init_l_ByteArray_getUInt64LE___auto__1();
lean_mark_persistent(l_ByteArray_getUInt64LE___auto__1);
l_ByteArray_setUInt64LE___auto__1 = _init_l_ByteArray_setUInt64LE___auto__1();
lean_mark_persistent(l_ByteArray_setUInt64LE___auto__1);
l_ByteArray_ugetUInt16BE___auto__1 = _init_l_ByteArray_ugetUInt16BE___auto__1();
lean_mark_persistent(l_ByteArray_ugetUInt16BE___auto__1);
l_ByteArray_usetUInt16BE___auto__1 = _init_l_ByteArray_usetUInt16BE___auto__1();
lean_mark_persistent(l_ByteArray_usetUInt16BE___auto__1);
l_ByteArray_getUInt16BE___auto__1 = _init_l_ByteArray_getUInt16BE___auto__1();
lean_mark_persistent(l_ByteArray_getUInt16BE___auto__1);
l_ByteArray_setUInt16BE___auto__1 = _init_l_ByteArray_setUInt16BE___auto__1();
lean_mark_persistent(l_ByteArray_setUInt16BE___auto__1);
l_ByteArray_ugetUInt32BE___auto__1 = _init_l_ByteArray_ugetUInt32BE___auto__1();
lean_mark_persistent(l_ByteArray_ugetUInt32BE___auto__1);
l_ByteArray_usetUInt32BE___auto__1 = _init_l_ByteArray_usetUInt32BE___auto__1();
lean_mark_persistent(l_ByteArray_usetUInt32BE___auto__1);
l_ByteArray_getUInt32BE___auto__1 = _init_l_ByteArray_getUInt32BE___auto__1();
lean_mark_persistent(l_ByteArray_getUInt32BE___auto__1);
l_ByteArray_setUInt32BE___auto__1 = _init_l_ByteArray_setUInt32BE___auto__1();
lean_mark_persistent(l_ByteArray_setUInt32BE___auto__1);
l_ByteArray_ugetUInt64BE___auto__1 = _init_l_ByteArray_ugetUInt64BE___auto__1();
lean_mark_persistent(l_ByteArray_ugetUInt64BE___auto__1);
l_ByteArray_usetUInt64BE___auto__1 = _init_l_ByteArray_usetUInt64BE___auto__1();
lean_mark_persistent(l_ByteArray_usetUInt64BE___auto__1);
l_ByteArray_getUInt64BE___auto__1 = _init_l_ByteArray_getUInt64BE___auto__1();
lean_mark_persistent(l_ByteArray_getUInt64BE___auto__1);
l_ByteArray_setUInt64BE___auto__1 = _init_l_ByteArray_setUInt64BE___auto__1();
lean_mark_persistent(l_ByteArray_setUInt64BE___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_ByteArray_Wide(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Wide(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_ByteArray_Wide(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_ByteArray_Wide(builtin);
}
#ifdef __cplusplus
}
#endif
