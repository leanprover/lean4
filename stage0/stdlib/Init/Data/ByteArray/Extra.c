// Lean compiler output
// Module: Init.Data.ByteArray.Extra
// Imports: public import Init.Data.ByteArray.Basic import Init.Data.String.Defs import Init.Data.UInt.Basic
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
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_byte_array_get(lean_object*, lean_object*);
uint64_t lean_uint8_to_uint64(uint8_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
static const lean_ctor_object l_panic___at___00ByteArray_toUInt64LE_x21_spec__0___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
LEAN_EXPORT const lean_object* l_panic___at___00ByteArray_toUInt64LE_x21_spec__0___boxed__const__1 = (const lean_object*)&l_panic___at___00ByteArray_toUInt64LE_x21_spec__0___boxed__const__1_value;
LEAN_EXPORT uint64_t l_panic___at___00ByteArray_toUInt64LE_x21_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00ByteArray_toUInt64LE_x21_spec__0___boxed(lean_object*);
static const lean_string_object l_ByteArray_toUInt64LE_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.ByteArray.Extra"};
static const lean_object* l_ByteArray_toUInt64LE_x21___closed__0 = (const lean_object*)&l_ByteArray_toUInt64LE_x21___closed__0_value;
static const lean_string_object l_ByteArray_toUInt64LE_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "ByteArray.toUInt64LE!"};
static const lean_object* l_ByteArray_toUInt64LE_x21___closed__1 = (const lean_object*)&l_ByteArray_toUInt64LE_x21___closed__1_value;
static const lean_string_object l_ByteArray_toUInt64LE_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "assertion violation: bs.size == 8\n  "};
static const lean_object* l_ByteArray_toUInt64LE_x21___closed__2 = (const lean_object*)&l_ByteArray_toUInt64LE_x21___closed__2_value;
static lean_once_cell_t l_ByteArray_toUInt64LE_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_toUInt64LE_x21___closed__3;
LEAN_EXPORT uint64_t l_ByteArray_toUInt64LE_x21(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_toUInt64LE_x21___boxed(lean_object*);
static const lean_string_object l_ByteArray_toUInt64BE_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "ByteArray.toUInt64BE!"};
static const lean_object* l_ByteArray_toUInt64BE_x21___closed__0 = (const lean_object*)&l_ByteArray_toUInt64BE_x21___closed__0_value;
static lean_once_cell_t l_ByteArray_toUInt64BE_x21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_toUInt64BE_x21___closed__1;
LEAN_EXPORT uint64_t l_ByteArray_toUInt64BE_x21(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_toUInt64BE_x21___boxed(lean_object*);
static const lean_string_object l_ByteArray_ugetUInt32LE___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__0 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__0_value;
static const lean_string_object l_ByteArray_ugetUInt32LE___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__1 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__1_value;
static const lean_string_object l_ByteArray_ugetUInt32LE___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__2 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__2_value;
static const lean_string_object l_ByteArray_ugetUInt32LE___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__3 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__3_value;
static const lean_ctor_object l_ByteArray_ugetUInt32LE___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_ByteArray_ugetUInt32LE___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__4_value_aux_0),((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_ByteArray_ugetUInt32LE___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__4_value_aux_1),((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_ByteArray_ugetUInt32LE___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__4_value_aux_2),((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__4 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__4_value;
static const lean_array_object l_ByteArray_ugetUInt32LE___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__5 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__5_value;
static const lean_string_object l_ByteArray_ugetUInt32LE___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__6 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__6_value;
static const lean_ctor_object l_ByteArray_ugetUInt32LE___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_ByteArray_ugetUInt32LE___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__7_value_aux_0),((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_ByteArray_ugetUInt32LE___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__7_value_aux_1),((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_ByteArray_ugetUInt32LE___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__7_value_aux_2),((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__7 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__7_value;
static const lean_string_object l_ByteArray_ugetUInt32LE___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__8 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__8_value;
static const lean_ctor_object l_ByteArray_ugetUInt32LE___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__9 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__9_value;
static const lean_string_object l_ByteArray_ugetUInt32LE___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "tacticGet_elem_tactic"};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__10 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__10_value;
static const lean_ctor_object l_ByteArray_ugetUInt32LE___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(141, 31, 109, 153, 11, 229, 201, 51)}};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__11 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__11_value;
static const lean_string_object l_ByteArray_ugetUInt32LE___auto__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "get_elem_tactic"};
static const lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__12 = (const lean_object*)&l_ByteArray_ugetUInt32LE___auto__1___closed__12_value;
static lean_once_cell_t l_ByteArray_ugetUInt32LE___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__13;
static lean_once_cell_t l_ByteArray_ugetUInt32LE___auto__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__14;
static lean_once_cell_t l_ByteArray_ugetUInt32LE___auto__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__15;
static lean_once_cell_t l_ByteArray_ugetUInt32LE___auto__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__16;
static lean_once_cell_t l_ByteArray_ugetUInt32LE___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__17;
static lean_once_cell_t l_ByteArray_ugetUInt32LE___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__18;
static lean_once_cell_t l_ByteArray_ugetUInt32LE___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__19;
static lean_once_cell_t l_ByteArray_ugetUInt32LE___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__20;
static lean_once_cell_t l_ByteArray_ugetUInt32LE___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_ByteArray_ugetUInt32LE___auto__1___closed__21;
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt32LE___auto__1;
uint32_t lean_byte_array_uget_uint32_le(lean_object*, size_t);
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt32LE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt32LE___auto__1;
lean_object* lean_byte_array_uset_uint32_le(lean_object*, size_t, uint32_t);
LEAN_EXPORT lean_object* l_ByteArray_usetUInt32LE___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_byte_array_replicate(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_ByteArray_replicate___boxed(lean_object*, lean_object*);
lean_object* lean_byte_array_shrink(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_shrink___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT uint64_t l_panic___at___00ByteArray_toUInt64LE_x21_spec__0(lean_object* v_msg_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; uint64_t v___x_6_; 
v___x_4_ = ((lean_object*)(l_panic___at___00ByteArray_toUInt64LE_x21_spec__0___boxed__const__1));
v___x_5_ = lean_panic_fn_borrowed(v___x_4_, v_msg_3_);
v___x_6_ = lean_unbox_uint64(v___x_5_);
lean_dec(v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00ByteArray_toUInt64LE_x21_spec__0___boxed(lean_object* v_msg_7_){
_start:
{
uint64_t v_res_8_; lean_object* v_r_9_; 
v_res_8_ = l_panic___at___00ByteArray_toUInt64LE_x21_spec__0(v_msg_7_);
v_r_9_ = lean_box_uint64(v_res_8_);
return v_r_9_;
}
}
static lean_object* _init_l_ByteArray_toUInt64LE_x21___closed__3(void){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_13_ = ((lean_object*)(l_ByteArray_toUInt64LE_x21___closed__2));
v___x_14_ = lean_unsigned_to_nat(2u);
v___x_15_ = lean_unsigned_to_nat(21u);
v___x_16_ = ((lean_object*)(l_ByteArray_toUInt64LE_x21___closed__1));
v___x_17_ = ((lean_object*)(l_ByteArray_toUInt64LE_x21___closed__0));
v___x_18_ = l_mkPanicMessageWithDecl(v___x_17_, v___x_16_, v___x_15_, v___x_14_, v___x_13_);
return v___x_18_;
}
}
LEAN_EXPORT uint64_t l_ByteArray_toUInt64LE_x21(lean_object* v_bs_19_){
_start:
{
lean_object* v___x_20_; lean_object* v___x_21_; uint8_t v___x_22_; 
v___x_20_ = lean_byte_array_size(v_bs_19_);
v___x_21_ = lean_unsigned_to_nat(8u);
v___x_22_ = lean_nat_dec_eq(v___x_20_, v___x_21_);
if (v___x_22_ == 0)
{
lean_object* v___x_23_; uint64_t v___x_24_; 
v___x_23_ = lean_obj_once(&l_ByteArray_toUInt64LE_x21___closed__3, &l_ByteArray_toUInt64LE_x21___closed__3_once, _init_l_ByteArray_toUInt64LE_x21___closed__3);
v___x_24_ = l_panic___at___00ByteArray_toUInt64LE_x21_spec__0(v___x_23_);
return v___x_24_;
}
else
{
lean_object* v___x_25_; uint8_t v___x_26_; uint64_t v___x_27_; uint64_t v___x_28_; uint64_t v___x_29_; lean_object* v___x_30_; uint8_t v___x_31_; uint64_t v___x_32_; uint64_t v___x_33_; uint64_t v___x_34_; uint64_t v___x_35_; lean_object* v___x_36_; uint8_t v___x_37_; uint64_t v___x_38_; uint64_t v___x_39_; uint64_t v___x_40_; uint64_t v___x_41_; lean_object* v___x_42_; uint8_t v___x_43_; uint64_t v___x_44_; uint64_t v___x_45_; uint64_t v___x_46_; uint64_t v___x_47_; lean_object* v___x_48_; uint8_t v___x_49_; uint64_t v___x_50_; uint64_t v___x_51_; uint64_t v___x_52_; uint64_t v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; uint64_t v___x_56_; uint64_t v___x_57_; uint64_t v___x_58_; uint64_t v___x_59_; lean_object* v___x_60_; uint8_t v___x_61_; uint64_t v___x_62_; uint64_t v___x_63_; uint64_t v___x_64_; uint64_t v___x_65_; lean_object* v___x_66_; uint8_t v___x_67_; uint64_t v___x_68_; uint64_t v___x_69_; 
v___x_25_ = lean_unsigned_to_nat(7u);
v___x_26_ = lean_byte_array_get(v_bs_19_, v___x_25_);
v___x_27_ = lean_uint8_to_uint64(v___x_26_);
v___x_28_ = 56ULL;
v___x_29_ = lean_uint64_shift_left(v___x_27_, v___x_28_);
v___x_30_ = lean_unsigned_to_nat(6u);
v___x_31_ = lean_byte_array_get(v_bs_19_, v___x_30_);
v___x_32_ = lean_uint8_to_uint64(v___x_31_);
v___x_33_ = 48ULL;
v___x_34_ = lean_uint64_shift_left(v___x_32_, v___x_33_);
v___x_35_ = lean_uint64_lor(v___x_29_, v___x_34_);
v___x_36_ = lean_unsigned_to_nat(5u);
v___x_37_ = lean_byte_array_get(v_bs_19_, v___x_36_);
v___x_38_ = lean_uint8_to_uint64(v___x_37_);
v___x_39_ = 40ULL;
v___x_40_ = lean_uint64_shift_left(v___x_38_, v___x_39_);
v___x_41_ = lean_uint64_lor(v___x_35_, v___x_40_);
v___x_42_ = lean_unsigned_to_nat(4u);
v___x_43_ = lean_byte_array_get(v_bs_19_, v___x_42_);
v___x_44_ = lean_uint8_to_uint64(v___x_43_);
v___x_45_ = 32ULL;
v___x_46_ = lean_uint64_shift_left(v___x_44_, v___x_45_);
v___x_47_ = lean_uint64_lor(v___x_41_, v___x_46_);
v___x_48_ = lean_unsigned_to_nat(3u);
v___x_49_ = lean_byte_array_get(v_bs_19_, v___x_48_);
v___x_50_ = lean_uint8_to_uint64(v___x_49_);
v___x_51_ = 24ULL;
v___x_52_ = lean_uint64_shift_left(v___x_50_, v___x_51_);
v___x_53_ = lean_uint64_lor(v___x_47_, v___x_52_);
v___x_54_ = lean_unsigned_to_nat(2u);
v___x_55_ = lean_byte_array_get(v_bs_19_, v___x_54_);
v___x_56_ = lean_uint8_to_uint64(v___x_55_);
v___x_57_ = 16ULL;
v___x_58_ = lean_uint64_shift_left(v___x_56_, v___x_57_);
v___x_59_ = lean_uint64_lor(v___x_53_, v___x_58_);
v___x_60_ = lean_unsigned_to_nat(1u);
v___x_61_ = lean_byte_array_get(v_bs_19_, v___x_60_);
v___x_62_ = lean_uint8_to_uint64(v___x_61_);
v___x_63_ = 8ULL;
v___x_64_ = lean_uint64_shift_left(v___x_62_, v___x_63_);
v___x_65_ = lean_uint64_lor(v___x_59_, v___x_64_);
v___x_66_ = lean_unsigned_to_nat(0u);
v___x_67_ = lean_byte_array_get(v_bs_19_, v___x_66_);
v___x_68_ = lean_uint8_to_uint64(v___x_67_);
v___x_69_ = lean_uint64_lor(v___x_65_, v___x_68_);
return v___x_69_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_toUInt64LE_x21___boxed(lean_object* v_bs_70_){
_start:
{
uint64_t v_res_71_; lean_object* v_r_72_; 
v_res_71_ = l_ByteArray_toUInt64LE_x21(v_bs_70_);
lean_dec_ref(v_bs_70_);
v_r_72_ = lean_box_uint64(v_res_71_);
return v_r_72_;
}
}
static lean_object* _init_l_ByteArray_toUInt64BE_x21___closed__1(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_74_ = ((lean_object*)(l_ByteArray_toUInt64LE_x21___closed__2));
v___x_75_ = lean_unsigned_to_nat(2u);
v___x_76_ = lean_unsigned_to_nat(37u);
v___x_77_ = ((lean_object*)(l_ByteArray_toUInt64BE_x21___closed__0));
v___x_78_ = ((lean_object*)(l_ByteArray_toUInt64LE_x21___closed__0));
v___x_79_ = l_mkPanicMessageWithDecl(v___x_78_, v___x_77_, v___x_76_, v___x_75_, v___x_74_);
return v___x_79_;
}
}
LEAN_EXPORT uint64_t l_ByteArray_toUInt64BE_x21(lean_object* v_bs_80_){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; uint8_t v___x_83_; 
v___x_81_ = lean_byte_array_size(v_bs_80_);
v___x_82_ = lean_unsigned_to_nat(8u);
v___x_83_ = lean_nat_dec_eq(v___x_81_, v___x_82_);
if (v___x_83_ == 0)
{
lean_object* v___x_84_; uint64_t v___x_85_; 
v___x_84_ = lean_obj_once(&l_ByteArray_toUInt64BE_x21___closed__1, &l_ByteArray_toUInt64BE_x21___closed__1_once, _init_l_ByteArray_toUInt64BE_x21___closed__1);
v___x_85_ = l_panic___at___00ByteArray_toUInt64LE_x21_spec__0(v___x_84_);
return v___x_85_;
}
else
{
lean_object* v___x_86_; uint8_t v___x_87_; uint64_t v___x_88_; uint64_t v___x_89_; uint64_t v___x_90_; lean_object* v___x_91_; uint8_t v___x_92_; uint64_t v___x_93_; uint64_t v___x_94_; uint64_t v___x_95_; uint64_t v___x_96_; lean_object* v___x_97_; uint8_t v___x_98_; uint64_t v___x_99_; uint64_t v___x_100_; uint64_t v___x_101_; uint64_t v___x_102_; lean_object* v___x_103_; uint8_t v___x_104_; uint64_t v___x_105_; uint64_t v___x_106_; uint64_t v___x_107_; uint64_t v___x_108_; lean_object* v___x_109_; uint8_t v___x_110_; uint64_t v___x_111_; uint64_t v___x_112_; uint64_t v___x_113_; uint64_t v___x_114_; lean_object* v___x_115_; uint8_t v___x_116_; uint64_t v___x_117_; uint64_t v___x_118_; uint64_t v___x_119_; uint64_t v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; uint64_t v___x_123_; uint64_t v___x_124_; uint64_t v___x_125_; uint64_t v___x_126_; lean_object* v___x_127_; uint8_t v___x_128_; uint64_t v___x_129_; uint64_t v___x_130_; 
v___x_86_ = lean_unsigned_to_nat(0u);
v___x_87_ = lean_byte_array_get(v_bs_80_, v___x_86_);
v___x_88_ = lean_uint8_to_uint64(v___x_87_);
v___x_89_ = 56ULL;
v___x_90_ = lean_uint64_shift_left(v___x_88_, v___x_89_);
v___x_91_ = lean_unsigned_to_nat(1u);
v___x_92_ = lean_byte_array_get(v_bs_80_, v___x_91_);
v___x_93_ = lean_uint8_to_uint64(v___x_92_);
v___x_94_ = 48ULL;
v___x_95_ = lean_uint64_shift_left(v___x_93_, v___x_94_);
v___x_96_ = lean_uint64_lor(v___x_90_, v___x_95_);
v___x_97_ = lean_unsigned_to_nat(2u);
v___x_98_ = lean_byte_array_get(v_bs_80_, v___x_97_);
v___x_99_ = lean_uint8_to_uint64(v___x_98_);
v___x_100_ = 40ULL;
v___x_101_ = lean_uint64_shift_left(v___x_99_, v___x_100_);
v___x_102_ = lean_uint64_lor(v___x_96_, v___x_101_);
v___x_103_ = lean_unsigned_to_nat(3u);
v___x_104_ = lean_byte_array_get(v_bs_80_, v___x_103_);
v___x_105_ = lean_uint8_to_uint64(v___x_104_);
v___x_106_ = 32ULL;
v___x_107_ = lean_uint64_shift_left(v___x_105_, v___x_106_);
v___x_108_ = lean_uint64_lor(v___x_102_, v___x_107_);
v___x_109_ = lean_unsigned_to_nat(4u);
v___x_110_ = lean_byte_array_get(v_bs_80_, v___x_109_);
v___x_111_ = lean_uint8_to_uint64(v___x_110_);
v___x_112_ = 24ULL;
v___x_113_ = lean_uint64_shift_left(v___x_111_, v___x_112_);
v___x_114_ = lean_uint64_lor(v___x_108_, v___x_113_);
v___x_115_ = lean_unsigned_to_nat(5u);
v___x_116_ = lean_byte_array_get(v_bs_80_, v___x_115_);
v___x_117_ = lean_uint8_to_uint64(v___x_116_);
v___x_118_ = 16ULL;
v___x_119_ = lean_uint64_shift_left(v___x_117_, v___x_118_);
v___x_120_ = lean_uint64_lor(v___x_114_, v___x_119_);
v___x_121_ = lean_unsigned_to_nat(6u);
v___x_122_ = lean_byte_array_get(v_bs_80_, v___x_121_);
v___x_123_ = lean_uint8_to_uint64(v___x_122_);
v___x_124_ = 8ULL;
v___x_125_ = lean_uint64_shift_left(v___x_123_, v___x_124_);
v___x_126_ = lean_uint64_lor(v___x_120_, v___x_125_);
v___x_127_ = lean_unsigned_to_nat(7u);
v___x_128_ = lean_byte_array_get(v_bs_80_, v___x_127_);
v___x_129_ = lean_uint8_to_uint64(v___x_128_);
v___x_130_ = lean_uint64_lor(v___x_126_, v___x_129_);
return v___x_130_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_toUInt64BE_x21___boxed(lean_object* v_bs_131_){
_start:
{
uint64_t v_res_132_; lean_object* v_r_133_; 
v_res_132_ = l_ByteArray_toUInt64BE_x21(v_bs_131_);
lean_dec_ref(v_bs_131_);
v_r_133_ = lean_box_uint64(v_res_132_);
return v_r_133_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32LE___auto__1___closed__13(void){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_158_ = ((lean_object*)(l_ByteArray_ugetUInt32LE___auto__1___closed__12));
v___x_159_ = l_Lean_mkAtom(v___x_158_);
return v___x_159_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32LE___auto__1___closed__14(void){
_start:
{
lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_160_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__13, &l_ByteArray_ugetUInt32LE___auto__1___closed__13_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__13);
v___x_161_ = ((lean_object*)(l_ByteArray_ugetUInt32LE___auto__1___closed__5));
v___x_162_ = lean_array_push(v___x_161_, v___x_160_);
return v___x_162_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32LE___auto__1___closed__15(void){
_start:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_163_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__14, &l_ByteArray_ugetUInt32LE___auto__1___closed__14_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__14);
v___x_164_ = ((lean_object*)(l_ByteArray_ugetUInt32LE___auto__1___closed__11));
v___x_165_ = lean_box(2);
v___x_166_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_166_, 0, v___x_165_);
lean_ctor_set(v___x_166_, 1, v___x_164_);
lean_ctor_set(v___x_166_, 2, v___x_163_);
return v___x_166_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32LE___auto__1___closed__16(void){
_start:
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_167_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__15, &l_ByteArray_ugetUInt32LE___auto__1___closed__15_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__15);
v___x_168_ = ((lean_object*)(l_ByteArray_ugetUInt32LE___auto__1___closed__5));
v___x_169_ = lean_array_push(v___x_168_, v___x_167_);
return v___x_169_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32LE___auto__1___closed__17(void){
_start:
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_170_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__16, &l_ByteArray_ugetUInt32LE___auto__1___closed__16_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__16);
v___x_171_ = ((lean_object*)(l_ByteArray_ugetUInt32LE___auto__1___closed__9));
v___x_172_ = lean_box(2);
v___x_173_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
lean_ctor_set(v___x_173_, 1, v___x_171_);
lean_ctor_set(v___x_173_, 2, v___x_170_);
return v___x_173_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32LE___auto__1___closed__18(void){
_start:
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_174_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__17, &l_ByteArray_ugetUInt32LE___auto__1___closed__17_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__17);
v___x_175_ = ((lean_object*)(l_ByteArray_ugetUInt32LE___auto__1___closed__5));
v___x_176_ = lean_array_push(v___x_175_, v___x_174_);
return v___x_176_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32LE___auto__1___closed__19(void){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_177_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__18, &l_ByteArray_ugetUInt32LE___auto__1___closed__18_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__18);
v___x_178_ = ((lean_object*)(l_ByteArray_ugetUInt32LE___auto__1___closed__7));
v___x_179_ = lean_box(2);
v___x_180_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_180_, 0, v___x_179_);
lean_ctor_set(v___x_180_, 1, v___x_178_);
lean_ctor_set(v___x_180_, 2, v___x_177_);
return v___x_180_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32LE___auto__1___closed__20(void){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_181_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__19, &l_ByteArray_ugetUInt32LE___auto__1___closed__19_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__19);
v___x_182_ = ((lean_object*)(l_ByteArray_ugetUInt32LE___auto__1___closed__5));
v___x_183_ = lean_array_push(v___x_182_, v___x_181_);
return v___x_183_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32LE___auto__1___closed__21(void){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_184_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__20, &l_ByteArray_ugetUInt32LE___auto__1___closed__20_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__20);
v___x_185_ = ((lean_object*)(l_ByteArray_ugetUInt32LE___auto__1___closed__4));
v___x_186_ = lean_box(2);
v___x_187_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_187_, 0, v___x_186_);
lean_ctor_set(v___x_187_, 1, v___x_185_);
lean_ctor_set(v___x_187_, 2, v___x_184_);
return v___x_187_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt32LE___auto__1(void){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__21, &l_ByteArray_ugetUInt32LE___auto__1___closed__21_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__21);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt32LE___boxed(lean_object* v_a_192_, lean_object* v_i_193_, lean_object* v_h_194_){
_start:
{
size_t v_i_boxed_195_; uint32_t v_res_196_; lean_object* v_r_197_; 
v_i_boxed_195_ = lean_unbox_usize(v_i_193_);
lean_dec(v_i_193_);
v_res_196_ = lean_byte_array_uget_uint32_le(v_a_192_, v_i_boxed_195_);
lean_dec_ref(v_a_192_);
v_r_197_ = lean_box_uint32(v_res_196_);
return v_r_197_;
}
}
static lean_object* _init_l_ByteArray_usetUInt32LE___auto__1(void){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__21, &l_ByteArray_ugetUInt32LE___auto__1___closed__21_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__21);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_usetUInt32LE___boxed(lean_object* v_a_203_, lean_object* v_i_204_, lean_object* v_v_205_, lean_object* v___h_206_){
_start:
{
size_t v_i_boxed_207_; uint32_t v_v_boxed_208_; lean_object* v_res_209_; 
v_i_boxed_207_ = lean_unbox_usize(v_i_204_);
lean_dec(v_i_204_);
v_v_boxed_208_ = lean_unbox_uint32(v_v_205_);
lean_dec(v_v_205_);
v_res_209_ = lean_byte_array_uset_uint32_le(v_a_203_, v_i_boxed_207_, v_v_boxed_208_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_replicate___boxed(lean_object* v_n_212_, lean_object* v_v_213_){
_start:
{
uint8_t v_v_boxed_214_; lean_object* v_res_215_; 
v_v_boxed_214_ = lean_unbox(v_v_213_);
v_res_215_ = lean_byte_array_replicate(v_n_212_, v_v_boxed_214_);
lean_dec(v_n_212_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_shrink___boxed(lean_object* v_a_218_, lean_object* v_n_219_){
_start:
{
lean_object* v_res_220_; 
v_res_220_ = lean_byte_array_shrink(v_a_218_, v_n_219_);
lean_dec(v_n_219_);
return v_res_220_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt16LE___auto__1(void){
_start:
{
lean_object* v___x_221_; 
v___x_221_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__21, &l_ByteArray_ugetUInt32LE___auto__1___closed__21_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__21);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt16LE___boxed(lean_object* v_a_225_, lean_object* v_i_226_, lean_object* v_h_227_){
_start:
{
size_t v_i_boxed_228_; uint16_t v_res_229_; lean_object* v_r_230_; 
v_i_boxed_228_ = lean_unbox_usize(v_i_226_);
lean_dec(v_i_226_);
v_res_229_ = lean_byte_array_uget_uint16_le(v_a_225_, v_i_boxed_228_);
lean_dec_ref(v_a_225_);
v_r_230_ = lean_box(v_res_229_);
return v_r_230_;
}
}
static lean_object* _init_l_ByteArray_usetUInt16LE___auto__1(void){
_start:
{
lean_object* v___x_231_; 
v___x_231_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__21, &l_ByteArray_ugetUInt32LE___auto__1___closed__21_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__21);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_usetUInt16LE___boxed(lean_object* v_a_236_, lean_object* v_i_237_, lean_object* v_v_238_, lean_object* v___h_239_){
_start:
{
size_t v_i_boxed_240_; uint16_t v_v_boxed_241_; lean_object* v_res_242_; 
v_i_boxed_240_ = lean_unbox_usize(v_i_237_);
lean_dec(v_i_237_);
v_v_boxed_241_ = lean_unbox(v_v_238_);
v_res_242_ = lean_byte_array_uset_uint16_le(v_a_236_, v_i_boxed_240_, v_v_boxed_241_);
return v_res_242_;
}
}
static lean_object* _init_l_ByteArray_ugetUInt64LE___auto__1(void){
_start:
{
lean_object* v___x_243_; 
v___x_243_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__21, &l_ByteArray_ugetUInt32LE___auto__1___closed__21_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__21);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_ugetUInt64LE___boxed(lean_object* v_a_247_, lean_object* v_i_248_, lean_object* v_h_249_){
_start:
{
size_t v_i_boxed_250_; uint64_t v_res_251_; lean_object* v_r_252_; 
v_i_boxed_250_ = lean_unbox_usize(v_i_248_);
lean_dec(v_i_248_);
v_res_251_ = lean_byte_array_uget_uint64_le(v_a_247_, v_i_boxed_250_);
lean_dec_ref(v_a_247_);
v_r_252_ = lean_box_uint64(v_res_251_);
return v_r_252_;
}
}
static lean_object* _init_l_ByteArray_usetUInt64LE___auto__1(void){
_start:
{
lean_object* v___x_253_; 
v___x_253_ = lean_obj_once(&l_ByteArray_ugetUInt32LE___auto__1___closed__21, &l_ByteArray_ugetUInt32LE___auto__1___closed__21_once, _init_l_ByteArray_ugetUInt32LE___auto__1___closed__21);
return v___x_253_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_usetUInt64LE___boxed(lean_object* v_a_258_, lean_object* v_i_259_, lean_object* v_v_260_, lean_object* v___h_261_){
_start:
{
size_t v_i_boxed_262_; uint64_t v_v_boxed_263_; lean_object* v_res_264_; 
v_i_boxed_262_ = lean_unbox_usize(v_i_259_);
lean_dec(v_i_259_);
v_v_boxed_263_ = lean_unbox_uint64(v_v_260_);
lean_dec_ref(v_v_260_);
v_res_264_ = lean_byte_array_uset_uint64_le(v_a_258_, v_i_boxed_262_, v_v_boxed_263_);
return v_res_264_;
}
}
lean_object* runtime_initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_ByteArray_Extra(uint8_t builtin) {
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
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_ByteArray_Extra(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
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
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_ByteArray_Extra(uint8_t builtin) {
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
res = runtime_initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_ByteArray_Extra(builtin);
}
#ifdef __cplusplus
}
#endif
