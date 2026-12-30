// Lean compiler output
// Module: Lean.Meta.StringLitProof
// Imports: public import Lean.Meta.AppBuilder import Init.Data.String.Csimp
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkStrLit(lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lit___override(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof_firstDiff(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof_firstDiff___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__0 = (const lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__0_value;
static const lean_string_object l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__1 = (const lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__2 = (const lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__3;
static lean_once_cell_t l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__4;
static lean_once_cell_t l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__5;
static const lean_string_object l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__6 = (const lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__6_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__7 = (const lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__8;
static const lean_string_object l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__9 = (const lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__6_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__9_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__10 = (const lean_object*)&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__11;
static lean_once_cell_t l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__12;
LEAN_EXPORT lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkStringLitNeProof___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l_Lean_Meta_mkStringLitNeProof___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_mkStringLitNeProof___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Internal"};
static const lean_object* l_Lean_Meta_mkStringLitNeProof___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_mkStringLitNeProof___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "ne_of_toByteArray_size_beq_false"};
static const lean_object* l_Lean_Meta_mkStringLitNeProof___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkStringLitNeProof___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_ctor_object l_Lean_Meta_mkStringLitNeProof___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(7, 129, 74, 87, 236, 194, 167, 197)}};
static const lean_ctor_object l_Lean_Meta_mkStringLitNeProof___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(121, 23, 181, 123, 246, 0, 254, 200)}};
static const lean_object* l_Lean_Meta_mkStringLitNeProof___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_mkStringLitNeProof___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "ne_of_toByteArray_getAsNat!_beq_false"};
static const lean_object* l_Lean_Meta_mkStringLitNeProof___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_mkStringLitNeProof___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_ctor_object l_Lean_Meta_mkStringLitNeProof___redArg___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(7, 129, 74, 87, 236, 194, 167, 197)}};
static const lean_ctor_object l_Lean_Meta_mkStringLitNeProof___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(124, 104, 18, 182, 200, 74, 29, 227)}};
static const lean_object* l_Lean_Meta_mkStringLitNeProof___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__5_value;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkStringLitNeProof___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkStringLitNeProof___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkStringLitNeProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkStringLitNeProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkByteArrayLitNeProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ByteArray"};
static const lean_object* l_Lean_Meta_mkByteArrayLitNeProof___closed__0 = (const lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__0_value;
static const lean_string_object l_Lean_Meta_mkByteArrayLitNeProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "ne_of_size_beq_false"};
static const lean_object* l_Lean_Meta_mkByteArrayLitNeProof___closed__1 = (const lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkByteArrayLitNeProof___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_ctor_object l_Lean_Meta_mkByteArrayLitNeProof___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(129, 105, 68, 118, 236, 199, 46, 27)}};
static const lean_ctor_object l_Lean_Meta_mkByteArrayLitNeProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(222, 154, 9, 212, 132, 69, 223, 80)}};
static const lean_object* l_Lean_Meta_mkByteArrayLitNeProof___closed__2 = (const lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__2_value;
static const lean_string_object l_Lean_Meta_mkByteArrayLitNeProof___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "ne_of_getAsNat!_beq_false"};
static const lean_object* l_Lean_Meta_mkByteArrayLitNeProof___closed__3 = (const lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkByteArrayLitNeProof___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_ctor_object l_Lean_Meta_mkByteArrayLitNeProof___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_mkStringLitNeProof___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(129, 105, 68, 118, 236, 199, 46, 27)}};
static const lean_ctor_object l_Lean_Meta_mkByteArrayLitNeProof___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__3_value),LEAN_SCALAR_PTR_LITERAL(100, 15, 236, 186, 254, 44, 170, 70)}};
static const lean_object* l_Lean_Meta_mkByteArrayLitNeProof___closed__4 = (const lean_object*)&l_Lean_Meta_mkByteArrayLitNeProof___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkByteArrayLitNeProof(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof_firstDiff(lean_object* v_ba_1_, lean_object* v_bb_2_, lean_object* v_i_3_){
_start:
{
lean_object* v___x_4_; uint8_t v___x_5_; 
v___x_4_ = lean_byte_array_size(v_ba_1_);
v___x_5_ = lean_nat_dec_lt(v_i_3_, v___x_4_);
if (v___x_5_ == 0)
{
return v_i_3_;
}
else
{
uint8_t v___x_6_; uint8_t v___y_8_; lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_6_ = lean_byte_array_fget(v_ba_1_, v_i_3_);
v___x_13_ = lean_byte_array_size(v_bb_2_);
v___x_14_ = lean_nat_dec_lt(v_i_3_, v___x_13_);
if (v___x_14_ == 0)
{
uint8_t v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v___x_18_; 
v___x_15_ = 0;
v___x_16_ = lean_box(v___x_15_);
v___x_17_ = l_outOfBounds___redArg(v___x_16_);
lean_dec(v___x_16_);
v___x_18_ = lean_unbox(v___x_17_);
lean_dec(v___x_17_);
v___y_8_ = v___x_18_;
goto v___jp_7_;
}
else
{
uint8_t v___x_19_; 
v___x_19_ = lean_byte_array_fget(v_bb_2_, v_i_3_);
v___y_8_ = v___x_19_;
goto v___jp_7_;
}
v___jp_7_:
{
uint8_t v___x_9_; 
v___x_9_ = lean_uint8_dec_eq(v___x_6_, v___y_8_);
if (v___x_9_ == 0)
{
return v_i_3_;
}
else
{
lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_10_ = lean_unsigned_to_nat(1u);
v___x_11_ = lean_nat_add(v_i_3_, v___x_10_);
lean_dec(v_i_3_);
v_i_3_ = v___x_11_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof_firstDiff___boxed(lean_object* v_ba_20_, lean_object* v_bb_21_, lean_object* v_i_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof_firstDiff(v_ba_20_, v_bb_21_, v_i_22_);
lean_dec_ref(v_bb_21_);
lean_dec_ref(v_ba_20_);
return v_res_23_;
}
}
static lean_object* _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__3(void){
_start:
{
lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_29_ = lean_unsigned_to_nat(1u);
v___x_30_ = l_Lean_Level_ofNat(v___x_29_);
return v___x_30_;
}
}
static lean_object* _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__4(void){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_31_ = lean_box(0);
v___x_32_ = lean_obj_once(&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__3, &l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__3_once, _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__3);
v___x_33_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v___x_31_);
return v___x_33_;
}
}
static lean_object* _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__5(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_obj_once(&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__4, &l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__4_once, _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__4);
v___x_35_ = ((lean_object*)(l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__2));
v___x_36_ = l_Lean_mkConst(v___x_35_, v___x_34_);
return v___x_36_;
}
}
static lean_object* _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__8(void){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_40_ = lean_box(0);
v___x_41_ = ((lean_object*)(l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__7));
v___x_42_ = l_Lean_mkConst(v___x_41_, v___x_40_);
return v___x_42_;
}
}
static lean_object* _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__11(void){
_start:
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_47_ = lean_box(0);
v___x_48_ = ((lean_object*)(l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__10));
v___x_49_ = l_Lean_mkConst(v___x_48_, v___x_47_);
return v___x_49_;
}
}
static lean_object* _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__12(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v_h_53_; 
v___x_50_ = lean_obj_once(&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__11, &l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__11_once, _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__11);
v___x_51_ = lean_obj_once(&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__8, &l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__8_once, _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__8);
v___x_52_ = lean_obj_once(&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__5, &l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__5_once, _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__5);
v_h_53_ = l_Lean_mkAppB(v___x_52_, v___x_51_, v___x_50_);
return v_h_53_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof(lean_object* v_sizeThm_54_, lean_object* v_idxThm_55_, lean_object* v_a_56_, lean_object* v_b_57_, lean_object* v_ba_58_, lean_object* v_bb_59_){
_start:
{
lean_object* v___x_60_; lean_object* v_h_61_; lean_object* v___x_62_; lean_object* v___x_63_; uint8_t v___x_64_; 
v___x_60_ = lean_box(0);
v_h_61_ = lean_obj_once(&l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__12, &l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__12_once, _init_l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___closed__12);
v___x_62_ = lean_byte_array_size(v_ba_58_);
v___x_63_ = lean_byte_array_size(v_bb_59_);
v___x_64_ = lean_nat_dec_eq(v___x_62_, v___x_63_);
if (v___x_64_ == 0)
{
lean_object* v___x_65_; lean_object* v___x_66_; 
lean_dec(v_idxThm_55_);
v___x_65_ = l_Lean_mkConst(v_sizeThm_54_, v___x_60_);
v___x_66_ = l_Lean_mkApp3(v___x_65_, v_a_56_, v_b_57_, v_h_61_);
return v___x_66_;
}
else
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; 
lean_dec(v_sizeThm_54_);
v___x_67_ = l_Lean_mkConst(v_idxThm_55_, v___x_60_);
v___x_68_ = lean_unsigned_to_nat(0u);
v___x_69_ = l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof_firstDiff(v_ba_58_, v_bb_59_, v___x_68_);
v___x_70_ = l_Lean_mkRawNatLit(v___x_69_);
v___x_71_ = l_Lean_mkApp4(v___x_67_, v_a_56_, v_b_57_, v___x_70_, v_h_61_);
return v___x_71_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof___boxed(lean_object* v_sizeThm_72_, lean_object* v_idxThm_73_, lean_object* v_a_74_, lean_object* v_b_75_, lean_object* v_ba_76_, lean_object* v_bb_77_){
_start:
{
lean_object* v_res_78_; 
v_res_78_ = l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof(v_sizeThm_72_, v_idxThm_73_, v_a_74_, v_b_75_, v_ba_76_, v_bb_77_);
lean_dec_ref(v_bb_77_);
lean_dec_ref(v_ba_76_);
return v_res_78_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkStringLitNeProof___redArg(lean_object* v_s_u2081_91_, lean_object* v_s_u2082_92_){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; uint8_t v_tag_101_; 
v___x_94_ = ((lean_object*)(l_Lean_Meta_mkStringLitNeProof___redArg___closed__3));
v___x_95_ = ((lean_object*)(l_Lean_Meta_mkStringLitNeProof___redArg___closed__5));
lean_inc_ref(v_s_u2081_91_);
v___x_96_ = l_Lean_mkStrLit(v_s_u2081_91_);
lean_inc_ref(v_s_u2082_92_);
v___x_97_ = l_Lean_mkStrLit(v_s_u2082_92_);
v___x_98_ = lean_string_to_utf8(v_s_u2081_91_);
v___x_99_ = lean_string_to_utf8(v_s_u2082_92_);
v___x_100_ = l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof(v___x_94_, v___x_95_, v___x_96_, v___x_97_, v___x_98_, v___x_99_);
lean_dec_ref(v___x_99_);
lean_dec_ref(v___x_98_);
v_tag_101_ = 0;
struct lean_results_1 _res = {v___x_100_, v_tag_101_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkStringLitNeProof___redArg___boxed(lean_object* v_s_u2081_102_, lean_object* v_s_u2082_103_, lean_object* v_a_104_){
_start:
{
lean_object* v_res_105_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkStringLitNeProof___redArg(v_s_u2081_102_, v_s_u2082_103_);
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
return v_res_105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkStringLitNeProof(lean_object* v_s_u2081_106_, lean_object* v_s_u2082_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_){
_start:
{
return l_Lean_Meta_mkStringLitNeProof___redArg(v_s_u2081_106_, v_s_u2082_107_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkStringLitNeProof___boxed(lean_object* v_s_u2081_115_, lean_object* v_s_u2082_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkStringLitNeProof(v_s_u2081_115_, v_s_u2082_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_);
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
lean_dec(v_a_120_);
lean_dec_ref(v_a_119_);
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
return v_res_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkByteArrayLitNeProof(lean_object* v_a_134_, lean_object* v_b_135_){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_136_ = ((lean_object*)(l_Lean_Meta_mkByteArrayLitNeProof___closed__2));
v___x_137_ = ((lean_object*)(l_Lean_Meta_mkByteArrayLitNeProof___closed__4));
lean_inc_ref(v_a_134_);
v___x_138_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_138_, 0, v_a_134_);
v___x_139_ = l_Lean_Expr_lit___override(v___x_138_);
lean_inc_ref(v_b_135_);
v___x_140_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_140_, 0, v_b_135_);
v___x_141_ = l_Lean_Expr_lit___override(v___x_140_);
v___x_142_ = l___private_Lean_Meta_StringLitProof_0__Lean_Meta_mkLitNeProof(v___x_136_, v___x_137_, v___x_139_, v___x_141_, v_a_134_, v_b_135_);
lean_dec_ref(v_b_135_);
lean_dec_ref(v_a_134_);
return v___x_142_;
}
}
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Csimp(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_StringLitProof(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Csimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_StringLitProof(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Init_Data_String_Csimp(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_StringLitProof(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Csimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_StringLitProof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_StringLitProof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_StringLitProof(builtin);
}
#ifdef __cplusplus
}
#endif
