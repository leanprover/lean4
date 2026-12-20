// Lean compiler output
// Module: Std.Do.Triple.SpecLemmas
// Imports: public import Std.Do.Triple.Basic public import Init.Data.Range.Polymorphic.Iterators import Init.Data.Range.Polymorphic public import Init.Data.Slice.Array public import Init.While public import Init.Internal.Order.While public import Init.Data.Iterators.Lemmas.Combinators.FilterMap public import Init.Data.Range import Init.Data.Iterators.Lemmas import Init.Data.List.Nat.Range import Init.Data.List.Nat.TakeDrop import Init.Data.List.Range import Init.Data.List.TakeDrop import Init.Data.List.Impl import Init.Data.Nat.Mod import Init.Data.Slice.Lemmas import Init.Omega public import Init.Data.String.Defs public import Init.Data.String.Iterate import Init.Data.String.Lemmas.Splits import Init.Data.String.Termination import Init.Data.String.Lemmas.Iterate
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
lean_object* l_Std_Do_PostShape_args(lean_object*);
lean_object* l_Std_Do_SPred_pure___redArg(lean_object*);
lean_object* l_Std_Do_SPred_and(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Do_SPred_exists___redArg(lean_object*, lean_object*);
lean_object* l_Std_Do_SPred_or(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_List_range_x27TR_go(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Do_SVal_evalsTo___redArg(lean_object*);
lean_object* l_List_get___redArg(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Legacy_Range_toList(lean_object*);
LEAN_EXPORT lean_object* l_Std_Legacy_Range_toList___boxed(lean_object*);
static const lean_array_object l_List_Cursor_at___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_Cursor_at___redArg___closed__0 = (const lean_object*)&l_List_Cursor_at___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_Cursor_at___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_at(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_begin___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_begin(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_end___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_end(lean_object*, lean_object*);
static const lean_string_object l_List_Cursor_current___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_List_Cursor_current___auto__1___closed__0 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__0_value;
static const lean_string_object l_List_Cursor_current___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_List_Cursor_current___auto__1___closed__1 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__1_value;
static const lean_string_object l_List_Cursor_current___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_List_Cursor_current___auto__1___closed__2 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__2_value;
static const lean_string_object l_List_Cursor_current___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_List_Cursor_current___auto__1___closed__3 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__3_value;
static const lean_ctor_object l_List_Cursor_current___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_Cursor_current___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_Cursor_current___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_Cursor_current___auto__1___closed__4_value_aux_0),((lean_object*)&l_List_Cursor_current___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_Cursor_current___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_Cursor_current___auto__1___closed__4_value_aux_1),((lean_object*)&l_List_Cursor_current___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_Cursor_current___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_Cursor_current___auto__1___closed__4_value_aux_2),((lean_object*)&l_List_Cursor_current___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_List_Cursor_current___auto__1___closed__4 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__4_value;
static const lean_array_object l_List_Cursor_current___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_Cursor_current___auto__1___closed__5 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__5_value;
static const lean_string_object l_List_Cursor_current___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_List_Cursor_current___auto__1___closed__6 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__6_value;
static const lean_ctor_object l_List_Cursor_current___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_Cursor_current___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_Cursor_current___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_Cursor_current___auto__1___closed__7_value_aux_0),((lean_object*)&l_List_Cursor_current___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_Cursor_current___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_Cursor_current___auto__1___closed__7_value_aux_1),((lean_object*)&l_List_Cursor_current___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_Cursor_current___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_Cursor_current___auto__1___closed__7_value_aux_2),((lean_object*)&l_List_Cursor_current___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_List_Cursor_current___auto__1___closed__7 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__7_value;
static const lean_string_object l_List_Cursor_current___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_List_Cursor_current___auto__1___closed__8 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__8_value;
static const lean_ctor_object l_List_Cursor_current___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_Cursor_current___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_List_Cursor_current___auto__1___closed__9 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__9_value;
static const lean_string_object l_List_Cursor_current___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "tacticGet_elem_tactic"};
static const lean_object* l_List_Cursor_current___auto__1___closed__10 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__10_value;
static const lean_ctor_object l_List_Cursor_current___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_Cursor_current___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(141, 31, 109, 153, 11, 229, 201, 51)}};
static const lean_object* l_List_Cursor_current___auto__1___closed__11 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__11_value;
static const lean_string_object l_List_Cursor_current___auto__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "get_elem_tactic"};
static const lean_object* l_List_Cursor_current___auto__1___closed__12 = (const lean_object*)&l_List_Cursor_current___auto__1___closed__12_value;
static lean_once_cell_t l_List_Cursor_current___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_Cursor_current___auto__1___closed__13;
static lean_once_cell_t l_List_Cursor_current___auto__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_Cursor_current___auto__1___closed__14;
static lean_once_cell_t l_List_Cursor_current___auto__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_Cursor_current___auto__1___closed__15;
static lean_once_cell_t l_List_Cursor_current___auto__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_Cursor_current___auto__1___closed__16;
static lean_once_cell_t l_List_Cursor_current___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_Cursor_current___auto__1___closed__17;
static lean_once_cell_t l_List_Cursor_current___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_Cursor_current___auto__1___closed__18;
static lean_once_cell_t l_List_Cursor_current___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_Cursor_current___auto__1___closed__19;
static lean_once_cell_t l_List_Cursor_current___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_Cursor_current___auto__1___closed__20;
static lean_once_cell_t l_List_Cursor_current___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_Cursor_current___auto__1___closed__21;
LEAN_EXPORT lean_object* l_List_Cursor_current___auto__1;
LEAN_EXPORT lean_object* l_List_Cursor_current___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_current___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_current(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_current___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_tail___auto__1;
LEAN_EXPORT lean_object* l_List_Cursor_tail___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_tail(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_tail___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_pos___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_pos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_pos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_Cursor_pos___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturnNewDo___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturnNewDo___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturnNewDo___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturnNewDo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturnNewDo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturn___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturnNewDo___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturnNewDo___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturnNewDo___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturnNewDo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturnNewDo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturnNewDo___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturnNewDo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturnNewDo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_WhileVariant_eval___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_WhileVariant_eval___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_WhileVariant_eval(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_WhileVariant_eval___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Legacy_Range_toList(lean_object* v_r_1_){
_start:
{
lean_object* v_start_2_; lean_object* v_stop_3_; lean_object* v_step_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v_start_2_ = lean_ctor_get(v_r_1_, 0);
v_stop_3_ = lean_ctor_get(v_r_1_, 1);
v_step_4_ = lean_ctor_get(v_r_1_, 2);
v___x_5_ = lean_nat_sub(v_stop_3_, v_start_2_);
v___x_6_ = lean_nat_add(v___x_5_, v_step_4_);
lean_dec(v___x_5_);
v___x_7_ = lean_unsigned_to_nat(1u);
v___x_8_ = lean_nat_sub(v___x_6_, v___x_7_);
lean_dec(v___x_6_);
v___x_9_ = lean_nat_div(v___x_8_, v_step_4_);
lean_dec(v___x_8_);
v___x_10_ = lean_nat_mul(v_step_4_, v___x_9_);
v___x_11_ = lean_nat_add(v_start_2_, v___x_10_);
lean_dec(v___x_10_);
v___x_12_ = lean_box(0);
v___x_13_ = l_List_range_x27TR_go(v_step_4_, v___x_9_, v___x_11_, v___x_12_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_Std_Legacy_Range_toList___boxed(lean_object* v_r_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = l_Std_Legacy_Range_toList(v_r_14_);
lean_dec_ref(v_r_14_);
return v_res_15_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_at___redArg(lean_object* v_l_18_, lean_object* v_n_19_){
_start:
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_20_ = ((lean_object*)(l_List_Cursor_at___redArg___closed__0));
lean_inc(v_n_19_);
lean_inc(v_l_18_);
v___x_21_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_l_18_, v_l_18_, v_n_19_, v___x_20_);
v___x_22_ = l_List_drop___redArg(v_n_19_, v_l_18_);
lean_dec(v_l_18_);
v___x_23_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_23_, 0, v___x_21_);
lean_ctor_set(v___x_23_, 1, v___x_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_at(lean_object* v_00_u03b1_24_, lean_object* v_l_25_, lean_object* v_n_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_List_Cursor_at___redArg(v_l_25_, v_n_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_begin___redArg(lean_object* v_l_28_){
_start:
{
lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_29_ = lean_unsigned_to_nat(0u);
v___x_30_ = l_List_Cursor_at___redArg(v_l_28_, v___x_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_begin(lean_object* v_00_u03b1_31_, lean_object* v_l_32_){
_start:
{
lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_33_ = lean_unsigned_to_nat(0u);
v___x_34_ = l_List_Cursor_at___redArg(v_l_32_, v___x_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_end___redArg(lean_object* v_l_35_){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_36_ = l_List_lengthTR___redArg(v_l_35_);
v___x_37_ = l_List_Cursor_at___redArg(v_l_35_, v___x_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_end(lean_object* v_00_u03b1_38_, lean_object* v_l_39_){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_40_ = l_List_lengthTR___redArg(v_l_39_);
v___x_41_ = l_List_Cursor_at___redArg(v_l_39_, v___x_40_);
return v___x_41_;
}
}
static lean_object* _init_l_List_Cursor_current___auto__1___closed__13(void){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_66_ = ((lean_object*)(l_List_Cursor_current___auto__1___closed__12));
v___x_67_ = l_Lean_mkAtom(v___x_66_);
return v___x_67_;
}
}
static lean_object* _init_l_List_Cursor_current___auto__1___closed__14(void){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_68_ = lean_obj_once(&l_List_Cursor_current___auto__1___closed__13, &l_List_Cursor_current___auto__1___closed__13_once, _init_l_List_Cursor_current___auto__1___closed__13);
v___x_69_ = ((lean_object*)(l_List_Cursor_current___auto__1___closed__5));
v___x_70_ = lean_array_push(v___x_69_, v___x_68_);
return v___x_70_;
}
}
static lean_object* _init_l_List_Cursor_current___auto__1___closed__15(void){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_71_ = lean_obj_once(&l_List_Cursor_current___auto__1___closed__14, &l_List_Cursor_current___auto__1___closed__14_once, _init_l_List_Cursor_current___auto__1___closed__14);
v___x_72_ = ((lean_object*)(l_List_Cursor_current___auto__1___closed__11));
v___x_73_ = lean_box(2);
v___x_74_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_74_, 0, v___x_73_);
lean_ctor_set(v___x_74_, 1, v___x_72_);
lean_ctor_set(v___x_74_, 2, v___x_71_);
return v___x_74_;
}
}
static lean_object* _init_l_List_Cursor_current___auto__1___closed__16(void){
_start:
{
lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_75_ = lean_obj_once(&l_List_Cursor_current___auto__1___closed__15, &l_List_Cursor_current___auto__1___closed__15_once, _init_l_List_Cursor_current___auto__1___closed__15);
v___x_76_ = ((lean_object*)(l_List_Cursor_current___auto__1___closed__5));
v___x_77_ = lean_array_push(v___x_76_, v___x_75_);
return v___x_77_;
}
}
static lean_object* _init_l_List_Cursor_current___auto__1___closed__17(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_78_ = lean_obj_once(&l_List_Cursor_current___auto__1___closed__16, &l_List_Cursor_current___auto__1___closed__16_once, _init_l_List_Cursor_current___auto__1___closed__16);
v___x_79_ = ((lean_object*)(l_List_Cursor_current___auto__1___closed__9));
v___x_80_ = lean_box(2);
v___x_81_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_81_, 0, v___x_80_);
lean_ctor_set(v___x_81_, 1, v___x_79_);
lean_ctor_set(v___x_81_, 2, v___x_78_);
return v___x_81_;
}
}
static lean_object* _init_l_List_Cursor_current___auto__1___closed__18(void){
_start:
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_82_ = lean_obj_once(&l_List_Cursor_current___auto__1___closed__17, &l_List_Cursor_current___auto__1___closed__17_once, _init_l_List_Cursor_current___auto__1___closed__17);
v___x_83_ = ((lean_object*)(l_List_Cursor_current___auto__1___closed__5));
v___x_84_ = lean_array_push(v___x_83_, v___x_82_);
return v___x_84_;
}
}
static lean_object* _init_l_List_Cursor_current___auto__1___closed__19(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_85_ = lean_obj_once(&l_List_Cursor_current___auto__1___closed__18, &l_List_Cursor_current___auto__1___closed__18_once, _init_l_List_Cursor_current___auto__1___closed__18);
v___x_86_ = ((lean_object*)(l_List_Cursor_current___auto__1___closed__7));
v___x_87_ = lean_box(2);
v___x_88_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_88_, 0, v___x_87_);
lean_ctor_set(v___x_88_, 1, v___x_86_);
lean_ctor_set(v___x_88_, 2, v___x_85_);
return v___x_88_;
}
}
static lean_object* _init_l_List_Cursor_current___auto__1___closed__20(void){
_start:
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_89_ = lean_obj_once(&l_List_Cursor_current___auto__1___closed__19, &l_List_Cursor_current___auto__1___closed__19_once, _init_l_List_Cursor_current___auto__1___closed__19);
v___x_90_ = ((lean_object*)(l_List_Cursor_current___auto__1___closed__5));
v___x_91_ = lean_array_push(v___x_90_, v___x_89_);
return v___x_91_;
}
}
static lean_object* _init_l_List_Cursor_current___auto__1___closed__21(void){
_start:
{
lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_92_ = lean_obj_once(&l_List_Cursor_current___auto__1___closed__20, &l_List_Cursor_current___auto__1___closed__20_once, _init_l_List_Cursor_current___auto__1___closed__20);
v___x_93_ = ((lean_object*)(l_List_Cursor_current___auto__1___closed__4));
v___x_94_ = lean_box(2);
v___x_95_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_95_, 0, v___x_94_);
lean_ctor_set(v___x_95_, 1, v___x_93_);
lean_ctor_set(v___x_95_, 2, v___x_92_);
return v___x_95_;
}
}
static lean_object* _init_l_List_Cursor_current___auto__1(void){
_start:
{
lean_object* v___x_96_; 
v___x_96_ = lean_obj_once(&l_List_Cursor_current___auto__1___closed__21, &l_List_Cursor_current___auto__1___closed__21_once, _init_l_List_Cursor_current___auto__1___closed__21);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_current___redArg(lean_object* v_c_97_){
_start:
{
lean_object* v_suffix_98_; lean_object* v___x_99_; lean_object* v___x_100_; 
v_suffix_98_ = lean_ctor_get(v_c_97_, 1);
v___x_99_ = lean_unsigned_to_nat(0u);
v___x_100_ = l_List_get___redArg(v_suffix_98_, v___x_99_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_current___redArg___boxed(lean_object* v_c_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l_List_Cursor_current___redArg(v_c_101_);
lean_dec_ref(v_c_101_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_current(lean_object* v_00_u03b1_103_, lean_object* v_l_104_, lean_object* v_c_105_, lean_object* v_h_106_){
_start:
{
lean_object* v___x_107_; 
v___x_107_ = l_List_Cursor_current___redArg(v_c_105_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_current___boxed(lean_object* v_00_u03b1_108_, lean_object* v_l_109_, lean_object* v_c_110_, lean_object* v_h_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = l_List_Cursor_current(v_00_u03b1_108_, v_l_109_, v_c_110_, v_h_111_);
lean_dec_ref(v_c_110_);
lean_dec(v_l_109_);
return v_res_112_;
}
}
static lean_object* _init_l_List_Cursor_tail___auto__1(void){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = lean_obj_once(&l_List_Cursor_current___auto__1___closed__21, &l_List_Cursor_current___auto__1___closed__21_once, _init_l_List_Cursor_current___auto__1___closed__21);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_tail___redArg(lean_object* v_s_114_){
_start:
{
lean_object* v_prefix_115_; lean_object* v_suffix_116_; lean_object* v___x_117_; lean_object* v___x_119_; uint8_t v_isShared_120_; uint8_t v_isSharedCheck_131_; 
v_prefix_115_ = lean_ctor_get(v_s_114_, 0);
lean_inc(v_prefix_115_);
v_suffix_116_ = lean_ctor_get(v_s_114_, 1);
lean_inc(v_suffix_116_);
v___x_117_ = l_List_Cursor_current___redArg(v_s_114_);
v_isSharedCheck_131_ = !lean_is_exclusive(v_s_114_);
if (v_isSharedCheck_131_ == 0)
{
lean_object* v_unused_132_; lean_object* v_unused_133_; 
v_unused_132_ = lean_ctor_get(v_s_114_, 1);
lean_dec(v_unused_132_);
v_unused_133_ = lean_ctor_get(v_s_114_, 0);
lean_dec(v_unused_133_);
v___x_119_ = v_s_114_;
v_isShared_120_ = v_isSharedCheck_131_;
goto v_resetjp_118_;
}
else
{
lean_dec(v_s_114_);
v___x_119_ = lean_box(0);
v_isShared_120_ = v_isSharedCheck_131_;
goto v_resetjp_118_;
}
v_resetjp_118_:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_121_ = lean_box(0);
v___x_122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_122_, 0, v___x_117_);
lean_ctor_set(v___x_122_, 1, v___x_121_);
v___x_123_ = l_List_appendTR___redArg(v_prefix_115_, v___x_122_);
if (lean_obj_tag(v_suffix_116_) == 0)
{
lean_object* v___x_125_; 
if (v_isShared_120_ == 0)
{
lean_ctor_set(v___x_119_, 0, v___x_123_);
v___x_125_ = v___x_119_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v___x_123_);
lean_ctor_set(v_reuseFailAlloc_126_, 1, v_suffix_116_);
v___x_125_ = v_reuseFailAlloc_126_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
return v___x_125_;
}
}
else
{
lean_object* v_tail_127_; lean_object* v___x_129_; 
v_tail_127_ = lean_ctor_get(v_suffix_116_, 1);
lean_inc(v_tail_127_);
lean_dec_ref_known(v_suffix_116_, 2);
if (v_isShared_120_ == 0)
{
lean_ctor_set(v___x_119_, 1, v_tail_127_);
lean_ctor_set(v___x_119_, 0, v___x_123_);
v___x_129_ = v___x_119_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v___x_123_);
lean_ctor_set(v_reuseFailAlloc_130_, 1, v_tail_127_);
v___x_129_ = v_reuseFailAlloc_130_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
return v___x_129_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_Cursor_tail(lean_object* v_00_u03b1_134_, lean_object* v_l_135_, lean_object* v_s_136_, lean_object* v_h_137_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l_List_Cursor_tail___redArg(v_s_136_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_tail___boxed(lean_object* v_00_u03b1_139_, lean_object* v_l_140_, lean_object* v_s_141_, lean_object* v_h_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_List_Cursor_tail(v_00_u03b1_139_, v_l_140_, v_s_141_, v_h_142_);
lean_dec(v_l_140_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_pos___redArg(lean_object* v_c_144_){
_start:
{
lean_object* v_prefix_145_; lean_object* v___x_146_; 
v_prefix_145_ = lean_ctor_get(v_c_144_, 0);
v___x_146_ = l_List_lengthTR___redArg(v_prefix_145_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_pos___redArg___boxed(lean_object* v_c_147_){
_start:
{
lean_object* v_res_148_; 
v_res_148_ = l_List_Cursor_pos___redArg(v_c_147_);
lean_dec_ref(v_c_147_);
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_pos(lean_object* v_00_u03b1_149_, lean_object* v_l_150_, lean_object* v_c_151_){
_start:
{
lean_object* v_prefix_152_; lean_object* v___x_153_; 
v_prefix_152_ = lean_ctor_get(v_c_151_, 0);
v___x_153_ = l_List_lengthTR___redArg(v_prefix_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_List_Cursor_pos___boxed(lean_object* v_00_u03b1_154_, lean_object* v_l_155_, lean_object* v_c_156_){
_start:
{
lean_object* v_res_157_; 
v_res_157_ = l_List_Cursor_pos(v_00_u03b1_154_, v_l_155_, v_c_156_);
lean_dec_ref(v_c_156_);
lean_dec(v_l_155_);
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn___redArg___lam__0(lean_object* v_onReturn_158_, lean_object* v_snd_159_, lean_object* v___x_160_, lean_object* v___x_161_, lean_object* v_r_162_){
_start:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_163_ = lean_apply_2(v_onReturn_158_, v_r_162_, v_snd_159_);
lean_inc(v___x_161_);
lean_inc(v___x_160_);
v___x_164_ = l_Std_Do_SPred_and(v___x_160_, v___x_161_, v___x_163_);
v___x_165_ = l_Std_Do_SPred_and(v___x_160_, v___x_161_, v___x_164_);
return v___x_165_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn___redArg___lam__1(lean_object* v_ps_166_, lean_object* v_onReturn_167_, lean_object* v_onContinue_168_, lean_object* v_x_169_){
_start:
{
lean_object* v_snd_170_; lean_object* v_fst_171_; lean_object* v_snd_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___f_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v_snd_170_ = lean_ctor_get(v_x_169_, 1);
lean_inc(v_snd_170_);
v_fst_171_ = lean_ctor_get(v_x_169_, 0);
lean_inc(v_fst_171_);
lean_dec_ref(v_x_169_);
v_snd_172_ = lean_ctor_get(v_snd_170_, 1);
lean_inc_n(v_snd_172_, 2);
lean_dec(v_snd_170_);
v___x_173_ = l_Std_Do_PostShape_args(v_ps_166_);
lean_inc_n(v___x_173_, 4);
v___x_174_ = l_Std_Do_SPred_pure___redArg(v___x_173_);
lean_inc(v___x_174_);
v___f_175_ = lean_alloc_closure((void*)(l_Std_Do_Invariant_withEarlyReturn___redArg___lam__0), 5, 4);
lean_closure_set(v___f_175_, 0, v_onReturn_167_);
lean_closure_set(v___f_175_, 1, v_snd_172_);
lean_closure_set(v___f_175_, 2, v___x_173_);
lean_closure_set(v___f_175_, 3, v___x_174_);
v___x_176_ = lean_apply_2(v_onContinue_168_, v_fst_171_, v_snd_172_);
v___x_177_ = l_Std_Do_SPred_and(v___x_173_, v___x_174_, v___x_176_);
v___x_178_ = l_Std_Do_SPred_exists___redArg(v___x_173_, v___f_175_);
v___x_179_ = l_Std_Do_SPred_or(v___x_173_, v___x_177_, v___x_178_);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn___redArg___lam__1___boxed(lean_object* v_ps_180_, lean_object* v_onReturn_181_, lean_object* v_onContinue_182_, lean_object* v_x_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Std_Do_Invariant_withEarlyReturn___redArg___lam__1(v_ps_180_, v_onReturn_181_, v_onContinue_182_, v_x_183_);
lean_dec(v_ps_180_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn___redArg(lean_object* v_ps_185_, lean_object* v_onContinue_186_, lean_object* v_onReturn_187_, lean_object* v_onExcept_188_){
_start:
{
lean_object* v___f_189_; lean_object* v___x_190_; 
v___f_189_ = lean_alloc_closure((void*)(l_Std_Do_Invariant_withEarlyReturn___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_189_, 0, v_ps_185_);
lean_closure_set(v___f_189_, 1, v_onReturn_187_);
lean_closure_set(v___f_189_, 2, v_onContinue_186_);
v___x_190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_190_, 0, v___f_189_);
lean_ctor_set(v___x_190_, 1, v_onExcept_188_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn(lean_object* v_00_u03b2_191_, lean_object* v_ps_192_, lean_object* v_00_u03b1_193_, lean_object* v_xs_194_, lean_object* v_00_u03b3_195_, lean_object* v_onContinue_196_, lean_object* v_onReturn_197_, lean_object* v_onExcept_198_){
_start:
{
lean_object* v___f_199_; lean_object* v___x_200_; 
v___f_199_ = lean_alloc_closure((void*)(l_Std_Do_Invariant_withEarlyReturn___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_199_, 0, v_ps_192_);
lean_closure_set(v___f_199_, 1, v_onReturn_197_);
lean_closure_set(v___f_199_, 2, v_onContinue_196_);
v___x_200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_200_, 0, v___f_199_);
lean_ctor_set(v___x_200_, 1, v_onExcept_198_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturn___boxed(lean_object* v_00_u03b2_201_, lean_object* v_ps_202_, lean_object* v_00_u03b1_203_, lean_object* v_xs_204_, lean_object* v_00_u03b3_205_, lean_object* v_onContinue_206_, lean_object* v_onReturn_207_, lean_object* v_onExcept_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l_Std_Do_Invariant_withEarlyReturn(v_00_u03b2_201_, v_ps_202_, v_00_u03b1_203_, v_xs_204_, v_00_u03b3_205_, v_onContinue_206_, v_onReturn_207_, v_onExcept_208_);
lean_dec(v_xs_204_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturnNewDo___redArg___lam__1(lean_object* v_ps_210_, lean_object* v_onReturn_211_, lean_object* v_onContinue_212_, lean_object* v_x_213_){
_start:
{
lean_object* v_snd_214_; lean_object* v_fst_215_; lean_object* v_snd_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___f_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v_snd_214_ = lean_ctor_get(v_x_213_, 1);
lean_inc(v_snd_214_);
v_fst_215_ = lean_ctor_get(v_x_213_, 0);
lean_inc(v_fst_215_);
lean_dec_ref(v_x_213_);
v_snd_216_ = lean_ctor_get(v_snd_214_, 1);
lean_inc_n(v_snd_216_, 2);
lean_dec(v_snd_214_);
v___x_217_ = l_Std_Do_PostShape_args(v_ps_210_);
lean_inc_n(v___x_217_, 4);
v___x_218_ = l_Std_Do_SPred_pure___redArg(v___x_217_);
lean_inc(v___x_218_);
v___f_219_ = lean_alloc_closure((void*)(l_Std_Do_Invariant_withEarlyReturn___redArg___lam__0), 5, 4);
lean_closure_set(v___f_219_, 0, v_onReturn_211_);
lean_closure_set(v___f_219_, 1, v_snd_216_);
lean_closure_set(v___f_219_, 2, v___x_217_);
lean_closure_set(v___f_219_, 3, v___x_218_);
v___x_220_ = lean_apply_2(v_onContinue_212_, v_fst_215_, v_snd_216_);
v___x_221_ = l_Std_Do_SPred_and(v___x_217_, v___x_218_, v___x_220_);
v___x_222_ = l_Std_Do_SPred_exists___redArg(v___x_217_, v___f_219_);
v___x_223_ = l_Std_Do_SPred_or(v___x_217_, v___x_221_, v___x_222_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturnNewDo___redArg___lam__1___boxed(lean_object* v_ps_224_, lean_object* v_onReturn_225_, lean_object* v_onContinue_226_, lean_object* v_x_227_){
_start:
{
lean_object* v_res_228_; 
v_res_228_ = l_Std_Do_Invariant_withEarlyReturnNewDo___redArg___lam__1(v_ps_224_, v_onReturn_225_, v_onContinue_226_, v_x_227_);
lean_dec(v_ps_224_);
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturnNewDo___redArg(lean_object* v_ps_229_, lean_object* v_onContinue_230_, lean_object* v_onReturn_231_, lean_object* v_onExcept_232_){
_start:
{
lean_object* v___f_233_; lean_object* v___x_234_; 
v___f_233_ = lean_alloc_closure((void*)(l_Std_Do_Invariant_withEarlyReturnNewDo___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_233_, 0, v_ps_229_);
lean_closure_set(v___f_233_, 1, v_onReturn_231_);
lean_closure_set(v___f_233_, 2, v_onContinue_230_);
v___x_234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_234_, 0, v___f_233_);
lean_ctor_set(v___x_234_, 1, v_onExcept_232_);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturnNewDo(lean_object* v_00_u03b2_235_, lean_object* v_ps_236_, lean_object* v_00_u03b1_237_, lean_object* v_xs_238_, lean_object* v_00_u03b3_239_, lean_object* v_onContinue_240_, lean_object* v_onReturn_241_, lean_object* v_onExcept_242_){
_start:
{
lean_object* v___f_243_; lean_object* v___x_244_; 
v___f_243_ = lean_alloc_closure((void*)(l_Std_Do_Invariant_withEarlyReturnNewDo___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_243_, 0, v_ps_236_);
lean_closure_set(v___f_243_, 1, v_onReturn_241_);
lean_closure_set(v___f_243_, 2, v_onContinue_240_);
v___x_244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_244_, 0, v___f_243_);
lean_ctor_set(v___x_244_, 1, v_onExcept_242_);
return v___x_244_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Invariant_withEarlyReturnNewDo___boxed(lean_object* v_00_u03b2_245_, lean_object* v_ps_246_, lean_object* v_00_u03b1_247_, lean_object* v_xs_248_, lean_object* v_00_u03b3_249_, lean_object* v_onContinue_250_, lean_object* v_onReturn_251_, lean_object* v_onExcept_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_Std_Do_Invariant_withEarlyReturnNewDo(v_00_u03b2_245_, v_ps_246_, v_00_u03b1_247_, v_xs_248_, v_00_u03b3_249_, v_onContinue_250_, v_onReturn_251_, v_onExcept_252_);
lean_dec(v_xs_248_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturn___redArg___lam__1(lean_object* v_ps_254_, lean_object* v_onReturn_255_, lean_object* v_onContinue_256_, lean_object* v_x_257_){
_start:
{
lean_object* v_snd_258_; lean_object* v_fst_259_; lean_object* v_snd_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___f_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v_snd_258_ = lean_ctor_get(v_x_257_, 1);
lean_inc(v_snd_258_);
v_fst_259_ = lean_ctor_get(v_x_257_, 0);
lean_inc(v_fst_259_);
lean_dec_ref(v_x_257_);
v_snd_260_ = lean_ctor_get(v_snd_258_, 1);
lean_inc_n(v_snd_260_, 2);
lean_dec(v_snd_258_);
v___x_261_ = l_Std_Do_PostShape_args(v_ps_254_);
lean_inc_n(v___x_261_, 4);
v___x_262_ = l_Std_Do_SPred_pure___redArg(v___x_261_);
lean_inc(v___x_262_);
v___f_263_ = lean_alloc_closure((void*)(l_Std_Do_Invariant_withEarlyReturn___redArg___lam__0), 5, 4);
lean_closure_set(v___f_263_, 0, v_onReturn_255_);
lean_closure_set(v___f_263_, 1, v_snd_260_);
lean_closure_set(v___f_263_, 2, v___x_261_);
lean_closure_set(v___f_263_, 3, v___x_262_);
v___x_264_ = lean_apply_2(v_onContinue_256_, v_fst_259_, v_snd_260_);
v___x_265_ = l_Std_Do_SPred_and(v___x_261_, v___x_262_, v___x_264_);
v___x_266_ = l_Std_Do_SPred_exists___redArg(v___x_261_, v___f_263_);
v___x_267_ = l_Std_Do_SPred_or(v___x_261_, v___x_265_, v___x_266_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturn___redArg___lam__1___boxed(lean_object* v_ps_268_, lean_object* v_onReturn_269_, lean_object* v_onContinue_270_, lean_object* v_x_271_){
_start:
{
lean_object* v_res_272_; 
v_res_272_ = l_Std_Do_StringInvariant_withEarlyReturn___redArg___lam__1(v_ps_268_, v_onReturn_269_, v_onContinue_270_, v_x_271_);
lean_dec(v_ps_268_);
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturn___redArg(lean_object* v_ps_273_, lean_object* v_onContinue_274_, lean_object* v_onReturn_275_, lean_object* v_onExcept_276_){
_start:
{
lean_object* v___f_277_; lean_object* v___x_278_; 
v___f_277_ = lean_alloc_closure((void*)(l_Std_Do_StringInvariant_withEarlyReturn___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_277_, 0, v_ps_273_);
lean_closure_set(v___f_277_, 1, v_onReturn_275_);
lean_closure_set(v___f_277_, 2, v_onContinue_274_);
v___x_278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_278_, 0, v___f_277_);
lean_ctor_set(v___x_278_, 1, v_onExcept_276_);
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturn(lean_object* v_00_u03b2_279_, lean_object* v_ps_280_, lean_object* v_00_u03b3_281_, lean_object* v_s_282_, lean_object* v_onContinue_283_, lean_object* v_onReturn_284_, lean_object* v_onExcept_285_){
_start:
{
lean_object* v___f_286_; lean_object* v___x_287_; 
v___f_286_ = lean_alloc_closure((void*)(l_Std_Do_StringInvariant_withEarlyReturn___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_286_, 0, v_ps_280_);
lean_closure_set(v___f_286_, 1, v_onReturn_284_);
lean_closure_set(v___f_286_, 2, v_onContinue_283_);
v___x_287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_287_, 0, v___f_286_);
lean_ctor_set(v___x_287_, 1, v_onExcept_285_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturn___boxed(lean_object* v_00_u03b2_288_, lean_object* v_ps_289_, lean_object* v_00_u03b3_290_, lean_object* v_s_291_, lean_object* v_onContinue_292_, lean_object* v_onReturn_293_, lean_object* v_onExcept_294_){
_start:
{
lean_object* v_res_295_; 
v_res_295_ = l_Std_Do_StringInvariant_withEarlyReturn(v_00_u03b2_288_, v_ps_289_, v_00_u03b3_290_, v_s_291_, v_onContinue_292_, v_onReturn_293_, v_onExcept_294_);
lean_dec_ref(v_s_291_);
return v_res_295_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturnNewDo___redArg___lam__1(lean_object* v_ps_296_, lean_object* v_onReturn_297_, lean_object* v_onContinue_298_, lean_object* v_x_299_){
_start:
{
lean_object* v_snd_300_; lean_object* v_fst_301_; lean_object* v_snd_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___f_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; 
v_snd_300_ = lean_ctor_get(v_x_299_, 1);
lean_inc(v_snd_300_);
v_fst_301_ = lean_ctor_get(v_x_299_, 0);
lean_inc(v_fst_301_);
lean_dec_ref(v_x_299_);
v_snd_302_ = lean_ctor_get(v_snd_300_, 1);
lean_inc_n(v_snd_302_, 2);
lean_dec(v_snd_300_);
v___x_303_ = l_Std_Do_PostShape_args(v_ps_296_);
lean_inc_n(v___x_303_, 4);
v___x_304_ = l_Std_Do_SPred_pure___redArg(v___x_303_);
lean_inc(v___x_304_);
v___f_305_ = lean_alloc_closure((void*)(l_Std_Do_Invariant_withEarlyReturn___redArg___lam__0), 5, 4);
lean_closure_set(v___f_305_, 0, v_onReturn_297_);
lean_closure_set(v___f_305_, 1, v_snd_302_);
lean_closure_set(v___f_305_, 2, v___x_303_);
lean_closure_set(v___f_305_, 3, v___x_304_);
v___x_306_ = lean_apply_2(v_onContinue_298_, v_fst_301_, v_snd_302_);
v___x_307_ = l_Std_Do_SPred_and(v___x_303_, v___x_304_, v___x_306_);
v___x_308_ = l_Std_Do_SPred_exists___redArg(v___x_303_, v___f_305_);
v___x_309_ = l_Std_Do_SPred_or(v___x_303_, v___x_307_, v___x_308_);
return v___x_309_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturnNewDo___redArg___lam__1___boxed(lean_object* v_ps_310_, lean_object* v_onReturn_311_, lean_object* v_onContinue_312_, lean_object* v_x_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = l_Std_Do_StringInvariant_withEarlyReturnNewDo___redArg___lam__1(v_ps_310_, v_onReturn_311_, v_onContinue_312_, v_x_313_);
lean_dec(v_ps_310_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturnNewDo___redArg(lean_object* v_ps_315_, lean_object* v_onContinue_316_, lean_object* v_onReturn_317_, lean_object* v_onExcept_318_){
_start:
{
lean_object* v___f_319_; lean_object* v___x_320_; 
v___f_319_ = lean_alloc_closure((void*)(l_Std_Do_StringInvariant_withEarlyReturnNewDo___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_319_, 0, v_ps_315_);
lean_closure_set(v___f_319_, 1, v_onReturn_317_);
lean_closure_set(v___f_319_, 2, v_onContinue_316_);
v___x_320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_320_, 0, v___f_319_);
lean_ctor_set(v___x_320_, 1, v_onExcept_318_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturnNewDo(lean_object* v_00_u03b2_321_, lean_object* v_ps_322_, lean_object* v_00_u03b3_323_, lean_object* v_s_324_, lean_object* v_onContinue_325_, lean_object* v_onReturn_326_, lean_object* v_onExcept_327_){
_start:
{
lean_object* v___f_328_; lean_object* v___x_329_; 
v___f_328_ = lean_alloc_closure((void*)(l_Std_Do_StringInvariant_withEarlyReturnNewDo___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_328_, 0, v_ps_322_);
lean_closure_set(v___f_328_, 1, v_onReturn_326_);
lean_closure_set(v___f_328_, 2, v_onContinue_325_);
v___x_329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_329_, 0, v___f_328_);
lean_ctor_set(v___x_329_, 1, v_onExcept_327_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringInvariant_withEarlyReturnNewDo___boxed(lean_object* v_00_u03b2_330_, lean_object* v_ps_331_, lean_object* v_00_u03b3_332_, lean_object* v_s_333_, lean_object* v_onContinue_334_, lean_object* v_onReturn_335_, lean_object* v_onExcept_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l_Std_Do_StringInvariant_withEarlyReturnNewDo(v_00_u03b2_330_, v_ps_331_, v_00_u03b3_332_, v_s_333_, v_onContinue_334_, v_onReturn_335_, v_onExcept_336_);
lean_dec_ref(v_s_333_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturn___redArg(lean_object* v_ps_338_, lean_object* v_onContinue_339_, lean_object* v_onReturn_340_, lean_object* v_onExcept_341_){
_start:
{
lean_object* v___f_342_; lean_object* v___x_343_; 
v___f_342_ = lean_alloc_closure((void*)(l_Std_Do_StringInvariant_withEarlyReturn___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_342_, 0, v_ps_338_);
lean_closure_set(v___f_342_, 1, v_onReturn_340_);
lean_closure_set(v___f_342_, 2, v_onContinue_339_);
v___x_343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_343_, 0, v___f_342_);
lean_ctor_set(v___x_343_, 1, v_onExcept_341_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturn(lean_object* v_00_u03b2_344_, lean_object* v_ps_345_, lean_object* v_00_u03b3_346_, lean_object* v_s_347_, lean_object* v_onContinue_348_, lean_object* v_onReturn_349_, lean_object* v_onExcept_350_){
_start:
{
lean_object* v___f_351_; lean_object* v___x_352_; 
v___f_351_ = lean_alloc_closure((void*)(l_Std_Do_StringInvariant_withEarlyReturn___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_351_, 0, v_ps_345_);
lean_closure_set(v___f_351_, 1, v_onReturn_349_);
lean_closure_set(v___f_351_, 2, v_onContinue_348_);
v___x_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_352_, 0, v___f_351_);
lean_ctor_set(v___x_352_, 1, v_onExcept_350_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturn___boxed(lean_object* v_00_u03b2_353_, lean_object* v_ps_354_, lean_object* v_00_u03b3_355_, lean_object* v_s_356_, lean_object* v_onContinue_357_, lean_object* v_onReturn_358_, lean_object* v_onExcept_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l_Std_Do_StringSliceInvariant_withEarlyReturn(v_00_u03b2_353_, v_ps_354_, v_00_u03b3_355_, v_s_356_, v_onContinue_357_, v_onReturn_358_, v_onExcept_359_);
lean_dec_ref(v_s_356_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturnNewDo___redArg(lean_object* v_ps_361_, lean_object* v_onContinue_362_, lean_object* v_onReturn_363_, lean_object* v_onExcept_364_){
_start:
{
lean_object* v___f_365_; lean_object* v___x_366_; 
v___f_365_ = lean_alloc_closure((void*)(l_Std_Do_StringInvariant_withEarlyReturnNewDo___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_365_, 0, v_ps_361_);
lean_closure_set(v___f_365_, 1, v_onReturn_363_);
lean_closure_set(v___f_365_, 2, v_onContinue_362_);
v___x_366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_366_, 0, v___f_365_);
lean_ctor_set(v___x_366_, 1, v_onExcept_364_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturnNewDo(lean_object* v_00_u03b2_367_, lean_object* v_ps_368_, lean_object* v_00_u03b3_369_, lean_object* v_s_370_, lean_object* v_onContinue_371_, lean_object* v_onReturn_372_, lean_object* v_onExcept_373_){
_start:
{
lean_object* v___f_374_; lean_object* v___x_375_; 
v___f_374_ = lean_alloc_closure((void*)(l_Std_Do_StringInvariant_withEarlyReturnNewDo___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_374_, 0, v_ps_368_);
lean_closure_set(v___f_374_, 1, v_onReturn_372_);
lean_closure_set(v___f_374_, 2, v_onContinue_371_);
v___x_375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_375_, 0, v___f_374_);
lean_ctor_set(v___x_375_, 1, v_onExcept_373_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StringSliceInvariant_withEarlyReturnNewDo___boxed(lean_object* v_00_u03b2_376_, lean_object* v_ps_377_, lean_object* v_00_u03b3_378_, lean_object* v_s_379_, lean_object* v_onContinue_380_, lean_object* v_onReturn_381_, lean_object* v_onExcept_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_Std_Do_StringSliceInvariant_withEarlyReturnNewDo(v_00_u03b2_376_, v_ps_377_, v_00_u03b3_378_, v_s_379_, v_onContinue_380_, v_onReturn_381_, v_onExcept_382_);
lean_dec_ref(v_s_379_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_WhileVariant_eval___redArg(lean_object* v_ps_384_){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; 
v___x_385_ = l_Std_Do_PostShape_args(v_ps_384_);
v___x_386_ = l_Std_Do_SVal_evalsTo___redArg(v___x_385_);
return v___x_386_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_WhileVariant_eval___redArg___boxed(lean_object* v_ps_387_){
_start:
{
lean_object* v_res_388_; 
v_res_388_ = l_Std_Do_WhileVariant_eval___redArg(v_ps_387_);
lean_dec(v_ps_387_);
return v_res_388_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_WhileVariant_eval(lean_object* v_00_u03b1_389_, lean_object* v_ps_390_, lean_object* v_variant_391_, lean_object* v_a_392_, lean_object* v_n_393_){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_394_ = l_Std_Do_PostShape_args(v_ps_390_);
v___x_395_ = l_Std_Do_SVal_evalsTo___redArg(v___x_394_);
return v___x_395_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_WhileVariant_eval___boxed(lean_object* v_00_u03b1_396_, lean_object* v_ps_397_, lean_object* v_variant_398_, lean_object* v_a_399_, lean_object* v_n_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l_Std_Do_WhileVariant_eval(v_00_u03b1_396_, v_ps_397_, v_variant_398_, v_a_399_, v_n_400_);
lean_dec(v_n_400_);
lean_dec(v_a_399_);
lean_dec(v_variant_398_);
lean_dec(v_ps_397_);
return v_res_401_;
}
}
lean_object* runtime_initialize_Std_Do_Triple_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Slice_Array(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Internal_Order_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Nat_Range(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Nat_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Range(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Impl(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Mod(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Slice_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Splits(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Termination(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Iterate(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Do_Triple_SpecLemmas(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Do_Triple_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Slice_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Internal_Order_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Nat_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Nat_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Mod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Slice_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Splits(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Termination(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Do_Triple_SpecLemmas(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_List_Cursor_current___auto__1 = _init_l_List_Cursor_current___auto__1();
lean_mark_persistent(l_List_Cursor_current___auto__1);
l_List_Cursor_tail___auto__1 = _init_l_List_Cursor_tail___auto__1();
lean_mark_persistent(l_List_Cursor_tail___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Do_Triple_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic(uint8_t builtin);
lean_object* initialize_Init_Data_Slice_Array(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Internal_Order_While(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(uint8_t builtin);
lean_object* initialize_Init_Data_Range(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_Nat_Range(uint8_t builtin);
lean_object* initialize_Init_Data_List_Nat_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_List_Range(uint8_t builtin);
lean_object* initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_List_Impl(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Mod(uint8_t builtin);
lean_object* initialize_Init_Data_Slice_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Splits(uint8_t builtin);
lean_object* initialize_Init_Data_String_Termination(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Iterate(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Do_Triple_SpecLemmas(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Do_Triple_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Slice_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Internal_Order_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Nat_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Nat_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Mod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Slice_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Splits(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Termination(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Do_Triple_SpecLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Do_Triple_SpecLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Do_Triple_SpecLemmas(builtin);
}
#ifdef __cplusplus
}
#endif
