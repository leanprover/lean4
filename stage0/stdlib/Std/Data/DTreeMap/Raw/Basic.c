// Lean compiler output
// Module: Std.Data.DTreeMap.Raw.Basic
// Imports: public import Std.Data.DTreeMap.Basic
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
lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdxD___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_containsThenInsert_x21_size___redArg(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_link2_x21___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_link_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f___redArg(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_repr___redArg(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f___redArg(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_erase_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntryD___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdxD___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxEntryD___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_Const_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_alter_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getEntry___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_get___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x3f___redArg(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f___redArg(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_forIn_x27_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x3f___redArg(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_getKey___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minEntryD___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntryD___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_modify___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Sigma_repr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_instCoeTypeForall__1___redArg();
LEAN_EXPORT lean_object* l_Std_DTreeMap_instCoeTypeForall__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_instCoeTypeForall__1(lean_object*);
static const lean_string_object l_Std_DTreeMap_Raw___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Raw___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Raw___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__2_value;
static const lean_string_object l_Std_DTreeMap_Raw___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__3 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__3_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__4_value_aux_0),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__4_value_aux_1),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__4_value_aux_2),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__4 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__4_value;
static const lean_array_object l_Std_DTreeMap_Raw___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__5 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Raw___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__6 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__6_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__7_value_aux_0),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__7_value_aux_1),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__7_value_aux_2),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__7 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__7_value;
static const lean_string_object l_Std_DTreeMap_Raw___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__8 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__8_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__9 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__9_value;
static const lean_string_object l_Std_DTreeMap_Raw___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__10 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__10_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__11_value_aux_0),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__11_value_aux_1),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__11_value_aux_2),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__11 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__11_value;
static lean_once_cell_t l_Std_DTreeMap_Raw___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw___auto__1___closed__12;
static lean_once_cell_t l_Std_DTreeMap_Raw___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw___auto__1___closed__13;
static const lean_string_object l_Std_DTreeMap_Raw___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "compare"};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__14 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__14_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__14_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(7) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__15 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__15_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(109, 41, 149, 169, 79, 76, 232, 231)}};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__16 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__16_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___auto__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 3}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__15_value),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__16_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Raw___auto__1___closed__17 = (const lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__17_value;
static lean_once_cell_t l_Std_DTreeMap_Raw___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw___auto__1___closed__18;
static lean_once_cell_t l_Std_DTreeMap_Raw___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw___auto__1___closed__19;
static lean_once_cell_t l_Std_DTreeMap_Raw___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw___auto__1___closed__20;
static lean_once_cell_t l_Std_DTreeMap_Raw___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw___auto__1___closed__21;
static lean_once_cell_t l_Std_DTreeMap_Raw___auto__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw___auto__1___closed__22;
static lean_once_cell_t l_Std_DTreeMap_Raw___auto__1___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw___auto__1___closed__23;
static lean_once_cell_t l_Std_DTreeMap_Raw___auto__1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw___auto__1___closed__24;
static lean_once_cell_t l_Std_DTreeMap_Raw___auto__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw___auto__1___closed__25;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw___auto__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instCoeWFWFInner___redArg();
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instCoeWFWFInner___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instCoeWFWFInner(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instCoeWFWFInner___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_empty___redArg();
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_empty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_empty(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_empty___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instEmptyCollection___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instEmptyCollection(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instEmptyCollection___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInhabited___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInhabited(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInhabited___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Raw_term___x7em___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__0_value;
static const lean_string_object l_Std_DTreeMap_Raw_term___x7em___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "DTreeMap"};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__1 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__1_value;
static const lean_string_object l_Std_DTreeMap_Raw_term___x7em___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Raw"};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__2 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__2_value;
static const lean_string_object l_Std_DTreeMap_Raw_term___x7em___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_~m_"};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__3 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__3_value;
static const lean_ctor_object l_Std_DTreeMap_Raw_term___x7em___00__closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_DTreeMap_Raw_term___x7em___00__closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__4_value_aux_0),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 1, 106, 2, 110, 100, 218, 30)}};
static const lean_ctor_object l_Std_DTreeMap_Raw_term___x7em___00__closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__4_value_aux_1),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(81, 94, 91, 238, 10, 104, 84, 255)}};
static const lean_ctor_object l_Std_DTreeMap_Raw_term___x7em___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__4_value_aux_2),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__3_value),LEAN_SCALAR_PTR_LITERAL(27, 150, 141, 27, 40, 233, 61, 36)}};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__4 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__4_value;
static const lean_string_object l_Std_DTreeMap_Raw_term___x7em___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__5 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__5_value;
static const lean_ctor_object l_Std_DTreeMap_Raw_term___x7em___00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__5_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__6 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__6_value;
static const lean_string_object l_Std_DTreeMap_Raw_term___x7em___00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " ~m "};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__7 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__7_value;
static const lean_ctor_object l_Std_DTreeMap_Raw_term___x7em___00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__7_value)}};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__8 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__8_value;
static const lean_string_object l_Std_DTreeMap_Raw_term___x7em___00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__9 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__9_value;
static const lean_ctor_object l_Std_DTreeMap_Raw_term___x7em___00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__9_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__10 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__10_value;
static const lean_ctor_object l_Std_DTreeMap_Raw_term___x7em___00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__10_value),((lean_object*)(((size_t)(51) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__11 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__11_value;
static const lean_ctor_object l_Std_DTreeMap_Raw_term___x7em___00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__6_value),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__8_value),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__11_value)}};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__12 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__12_value;
static const lean_ctor_object l_Std_DTreeMap_Raw_term___x7em___00__closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 4}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__4_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(51) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__12_value)}};
static const lean_object* l_Std_DTreeMap_Raw_term___x7em___00__closed__13 = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__13_value;
LEAN_EXPORT const lean_object* l_Std_DTreeMap_Raw_term___x7em__ = (const lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__13_value;
static const lean_string_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__1_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__2_value_aux_0),((lean_object*)&l_Std_DTreeMap_Raw___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__2_value_aux_1),((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__2_value_aux_2),((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__2_value;
static const lean_string_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Equiv"};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__3 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__3_value;
static lean_once_cell_t l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__4;
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(0, 253, 123, 237, 128, 91, 245, 83)}};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__5 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__5_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__6_value_aux_0),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 1, 106, 2, 110, 100, 218, 30)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__6_value_aux_1),((lean_object*)&l_Std_DTreeMap_Raw_term___x7em___00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(81, 94, 91, 238, 10, 104, 84, 255)}};
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__6_value_aux_2),((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(50, 231, 245, 191, 156, 210, 197, 84)}};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__6 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__6_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__7 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__7_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__6_value)}};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__8 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__8_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__9 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__9_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__7_value),((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__9_value)}};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__10 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__10_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instSingletonSigma___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instSingletonSigma___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instSingletonSigma(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInsertSigma___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInsertSigma___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInsertSigma(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insertIfNew(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_containsThenInsert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_containsThenInsert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_containsThenInsertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_containsThenInsertIfNew(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getThenInsertIfNew_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getThenInsertIfNew_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_contains___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instMembership___redArg();
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instMembership___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instMembership(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instMembership___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_instDecidableMem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instDecidableMem___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_instDecidableMem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instDecidableMem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_size___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_size(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_size___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_isEmpty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_isEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_erase___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_erase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntryD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntryD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntryD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntryD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntryD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntryD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKeyD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKeyD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKeyD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKeyD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKeyD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKeyD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKeyD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKeyD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdxD___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdxD___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdxD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdxD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdxD___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdxD___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdxD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdxD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getThenInsertIfNew_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getThenInsertIfNew_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntryD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntryD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntryD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntryD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntryD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntryD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdxD___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdxD___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdxD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdxD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_filter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_filter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_filter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldlM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldrM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldrM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldr___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Raw_foldr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_foldr___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__0_value;
static const lean_closure_object l_Std_DTreeMap_Raw_foldr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_foldr___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__1_value;
static const lean_closure_object l_Std_DTreeMap_Raw_foldr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_foldr___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__2_value;
static const lean_closure_object l_Std_DTreeMap_Raw_foldr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_foldr___redArg___closed__3 = (const lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__3_value;
static const lean_closure_object l_Std_DTreeMap_Raw_foldr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_foldr___redArg___closed__4 = (const lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__4_value;
static const lean_closure_object l_Std_DTreeMap_Raw_foldr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_foldr___redArg___closed__5 = (const lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__5_value;
static const lean_closure_object l_Std_DTreeMap_Raw_foldr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_foldr___redArg___closed__6 = (const lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__6_value;
static const lean_ctor_object l_Std_DTreeMap_Raw_foldr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__0_value),((lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__1_value)}};
static const lean_object* l_Std_DTreeMap_Raw_foldr___redArg___closed__7 = (const lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__7_value;
static const lean_ctor_object l_Std_DTreeMap_Raw_foldr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__7_value),((lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__2_value),((lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__3_value),((lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__4_value),((lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__5_value)}};
static const lean_object* l_Std_DTreeMap_Raw_foldr___redArg___closed__8 = (const lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__8_value;
static const lean_ctor_object l_Std_DTreeMap_Raw_foldr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__8_value),((lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__6_value)}};
static const lean_object* l_Std_DTreeMap_Raw_foldr___redArg___closed__9 = (const lean_object*)&l_Std_DTreeMap_Raw_foldr___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_partition___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Raw_partition___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Raw_partition___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_partition___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_partition___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_partition(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forIn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForMSigmaOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForMSigmaOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForMSigmaOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForMSigmaOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForMSigmaOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForInSigmaOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForInSigmaOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForInSigmaOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForInSigmaOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForInSigmaOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forMUncurried___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forMUncurried___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forMUncurried(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forMUncurried___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forInUncurried___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forInUncurried___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forInUncurried(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forInUncurried___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_any___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_any___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Raw_any___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Raw_any___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_any___redArg___closed__0_value;
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_any___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_any___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_all___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_all___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_all(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keys___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keys___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Raw_keys___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Raw_keys___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_keys___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_keys___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keys___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keys(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keys___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keysArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keysArray___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Raw_keysArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Raw_keysArray___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_keysArray___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_keysArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keysArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keysArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keysArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_values___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_values___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Raw_values___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Raw_values___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_values___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_values___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_values___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_values(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_values___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_valuesArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_valuesArray___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Raw_valuesArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Raw_valuesArray___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_valuesArray___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_valuesArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_valuesArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_valuesArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_valuesArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toList___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Raw_toList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Raw_toList___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_toList___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_toList___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toList___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofList___auto__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofList___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofList___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofList___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Raw_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Raw_toArray___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_toArray___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_toArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofArray___auto__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofArray___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_modify___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_modify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_alter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_alter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_mergeWith___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_mergeWith___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_mergeWith___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_mergeWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toList___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Raw_Const_toList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Raw_Const_toList___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_Const_toList___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_Const_toList___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toList___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofList___auto__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofList___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofList___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofList___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfList___auto__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfList___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfList___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfList___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Raw_Const_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Raw_Const_toArray___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Raw_Const_toArray___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_Const_toArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofArray___auto__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofArray___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfArray___auto__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfArray___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_modify___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_modify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_alter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_alter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_mergeWith___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_mergeWith___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_mergeWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insertMany___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insertMany___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insertMany(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Data.DTreeMap.Internal.Balancing"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceL!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceL! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceR!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceR! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_union___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_union(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instUnion___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instUnion(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_inter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_inter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInter___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_beq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_beq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instBEqOfLawfulEqCmp___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instBEqOfLawfulEqCmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_Const_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_beq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_Const_beq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_diff___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_diff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instSDiff___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instSDiff(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_eraseMany___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_eraseMany___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_eraseMany(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertMany___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertMany___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertMany(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertManyIfNewUnit___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertManyIfNewUnit___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertManyIfNewUnit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Raw_instRepr___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Std.DTreeMap.Raw.ofList "};
static const lean_object* l_Std_DTreeMap_Raw_instRepr___redArg___lam__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Raw_instRepr___redArg___lam__1___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Raw_instRepr___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Raw_instRepr___redArg___lam__1___closed__0_value)}};
static const lean_object* l_Std_DTreeMap_Raw_instRepr___redArg___lam__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Raw_instRepr___redArg___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instRepr___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instRepr___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instRepr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instRepr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instRepr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_instCoeTypeForall__1___redArg(){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_box(0);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_instCoeTypeForall__1___redArg___boxed(lean_object* v___dummy_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Std_DTreeMap_instCoeTypeForall__1___redArg();
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_instCoeTypeForall__1(lean_object* v_00_u03b1_5_){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_box(0);
return v___x_6_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___auto__1___closed__12(void){
_start:
{
lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_33_ = ((lean_object*)(l_Std_DTreeMap_Raw___auto__1___closed__10));
v___x_34_ = l_Lean_mkAtom(v___x_33_);
return v___x_34_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___auto__1___closed__13(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_35_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__12, &l_Std_DTreeMap_Raw___auto__1___closed__12_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__12);
v___x_36_ = ((lean_object*)(l_Std_DTreeMap_Raw___auto__1___closed__5));
v___x_37_ = lean_array_push(v___x_36_, v___x_35_);
return v___x_37_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___auto__1___closed__18(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_50_ = ((lean_object*)(l_Std_DTreeMap_Raw___auto__1___closed__17));
v___x_51_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__13, &l_Std_DTreeMap_Raw___auto__1___closed__13_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__13);
v___x_52_ = lean_array_push(v___x_51_, v___x_50_);
return v___x_52_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___auto__1___closed__19(void){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_53_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__18, &l_Std_DTreeMap_Raw___auto__1___closed__18_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__18);
v___x_54_ = ((lean_object*)(l_Std_DTreeMap_Raw___auto__1___closed__11));
v___x_55_ = lean_box(2);
v___x_56_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v___x_54_);
lean_ctor_set(v___x_56_, 2, v___x_53_);
return v___x_56_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___auto__1___closed__20(void){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_57_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__19, &l_Std_DTreeMap_Raw___auto__1___closed__19_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__19);
v___x_58_ = ((lean_object*)(l_Std_DTreeMap_Raw___auto__1___closed__5));
v___x_59_ = lean_array_push(v___x_58_, v___x_57_);
return v___x_59_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___auto__1___closed__21(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_60_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__20, &l_Std_DTreeMap_Raw___auto__1___closed__20_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__20);
v___x_61_ = ((lean_object*)(l_Std_DTreeMap_Raw___auto__1___closed__9));
v___x_62_ = lean_box(2);
v___x_63_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_63_, 0, v___x_62_);
lean_ctor_set(v___x_63_, 1, v___x_61_);
lean_ctor_set(v___x_63_, 2, v___x_60_);
return v___x_63_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___auto__1___closed__22(void){
_start:
{
lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_64_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__21, &l_Std_DTreeMap_Raw___auto__1___closed__21_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__21);
v___x_65_ = ((lean_object*)(l_Std_DTreeMap_Raw___auto__1___closed__5));
v___x_66_ = lean_array_push(v___x_65_, v___x_64_);
return v___x_66_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___auto__1___closed__23(void){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_67_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__22, &l_Std_DTreeMap_Raw___auto__1___closed__22_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__22);
v___x_68_ = ((lean_object*)(l_Std_DTreeMap_Raw___auto__1___closed__7));
v___x_69_ = lean_box(2);
v___x_70_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_70_, 0, v___x_69_);
lean_ctor_set(v___x_70_, 1, v___x_68_);
lean_ctor_set(v___x_70_, 2, v___x_67_);
return v___x_70_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___auto__1___closed__24(void){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_71_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__23, &l_Std_DTreeMap_Raw___auto__1___closed__23_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__23);
v___x_72_ = ((lean_object*)(l_Std_DTreeMap_Raw___auto__1___closed__5));
v___x_73_ = lean_array_push(v___x_72_, v___x_71_);
return v___x_73_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___auto__1___closed__25(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_74_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__24, &l_Std_DTreeMap_Raw___auto__1___closed__24_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__24);
v___x_75_ = ((lean_object*)(l_Std_DTreeMap_Raw___auto__1___closed__4));
v___x_76_ = lean_box(2);
v___x_77_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
lean_ctor_set(v___x_77_, 1, v___x_75_);
lean_ctor_set(v___x_77_, 2, v___x_74_);
return v___x_77_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___auto__1(void){
_start:
{
lean_object* v___x_78_; 
v___x_78_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__25, &l_Std_DTreeMap_Raw___auto__1___closed__25_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__25);
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instCoeWFWFInner___redArg(){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = lean_box(0);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instCoeWFWFInner___redArg___boxed(lean_object* v___dummy_81_){
_start:
{
lean_object* v_res_82_; 
v_res_82_ = l_Std_DTreeMap_Raw_instCoeWFWFInner___redArg();
return v_res_82_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instCoeWFWFInner(lean_object* v_00_u03b1_83_, lean_object* v_00_u03b2_84_, lean_object* v_cmp_85_, lean_object* v_t_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = lean_box(0);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instCoeWFWFInner___boxed(lean_object* v_00_u03b1_88_, lean_object* v_00_u03b2_89_, lean_object* v_cmp_90_, lean_object* v_t_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l_Std_DTreeMap_Raw_instCoeWFWFInner(v_00_u03b1_88_, v_00_u03b2_89_, v_cmp_90_, v_t_91_);
lean_dec(v_t_91_);
lean_dec_ref(v_cmp_90_);
return v_res_92_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_empty___redArg(){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = lean_box(1);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_empty___redArg___boxed(lean_object* v___dummy_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l_Std_DTreeMap_Raw_empty___redArg();
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_empty(lean_object* v_00_u03b1_97_, lean_object* v_00_u03b2_98_, lean_object* v_cmp_99_){
_start:
{
lean_object* v___x_100_; 
v___x_100_ = lean_box(1);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_empty___boxed(lean_object* v_00_u03b1_101_, lean_object* v_00_u03b2_102_, lean_object* v_cmp_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = l_Std_DTreeMap_Raw_empty(v_00_u03b1_101_, v_00_u03b2_102_, v_cmp_103_);
lean_dec_ref(v_cmp_103_);
return v_res_104_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_106_; 
v___x_106_ = lean_box(1);
return v___x_106_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instEmptyCollection___redArg___boxed(lean_object* v___dummy_107_){
_start:
{
lean_object* v_res_108_; 
v_res_108_ = l_Std_DTreeMap_Raw_instEmptyCollection___redArg();
return v_res_108_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instEmptyCollection(lean_object* v_00_u03b1_109_, lean_object* v_00_u03b2_110_, lean_object* v_cmp_111_){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = lean_box(1);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instEmptyCollection___boxed(lean_object* v_00_u03b1_113_, lean_object* v_00_u03b2_114_, lean_object* v_cmp_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l_Std_DTreeMap_Raw_instEmptyCollection(v_00_u03b1_113_, v_00_u03b2_114_, v_cmp_115_);
lean_dec_ref(v_cmp_115_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInhabited___redArg(){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = lean_box(1);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInhabited___redArg___boxed(lean_object* v___dummy_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = l_Std_DTreeMap_Raw_instInhabited___redArg();
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInhabited(lean_object* v_00_u03b1_121_, lean_object* v_00_u03b2_122_, lean_object* v_cmp_123_){
_start:
{
lean_object* v___x_124_; 
v___x_124_ = lean_box(1);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInhabited___boxed(lean_object* v_00_u03b1_125_, lean_object* v_00_u03b2_126_, lean_object* v_cmp_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_Std_DTreeMap_Raw_instInhabited(v_00_u03b1_125_, v_00_u03b2_126_, v_cmp_127_);
lean_dec_ref(v_cmp_127_);
return v_res_128_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__4(void){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_168_ = ((lean_object*)(l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__3));
v___x_169_ = l_String_toRawSubstring_x27(v___x_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1(lean_object* v_x_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
lean_object* v___x_191_; uint8_t v___x_192_; 
v___x_191_ = ((lean_object*)(l_Std_DTreeMap_Raw_term___x7em___00__closed__4));
lean_inc(v_x_188_);
v___x_192_ = l_Lean_Syntax_isOfKind(v_x_188_, v___x_191_);
if (v___x_192_ == 0)
{
lean_object* v___x_193_; lean_object* v___x_194_; 
lean_dec(v_x_188_);
v___x_193_ = lean_box(1);
v___x_194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_193_);
lean_ctor_set(v___x_194_, 1, v_a_190_);
return v___x_194_;
}
else
{
lean_object* v_quotContext_195_; lean_object* v_currMacroScope_196_; lean_object* v_ref_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; uint8_t v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v_quotContext_195_ = lean_ctor_get(v_a_189_, 1);
v_currMacroScope_196_ = lean_ctor_get(v_a_189_, 2);
v_ref_197_ = lean_ctor_get(v_a_189_, 5);
v___x_198_ = lean_unsigned_to_nat(0u);
v___x_199_ = l_Lean_Syntax_getArg(v_x_188_, v___x_198_);
v___x_200_ = lean_unsigned_to_nat(2u);
v___x_201_ = l_Lean_Syntax_getArg(v_x_188_, v___x_200_);
lean_dec(v_x_188_);
v___x_202_ = 0;
v___x_203_ = l_Lean_SourceInfo_fromRef(v_ref_197_, v___x_202_);
v___x_204_ = ((lean_object*)(l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__2));
v___x_205_ = lean_obj_once(&l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__4, &l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__4_once, _init_l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__4);
v___x_206_ = ((lean_object*)(l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__5));
lean_inc(v_currMacroScope_196_);
lean_inc(v_quotContext_195_);
v___x_207_ = l_Lean_addMacroScope(v_quotContext_195_, v___x_206_, v_currMacroScope_196_);
v___x_208_ = ((lean_object*)(l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__10));
lean_inc_n(v___x_203_, 2);
v___x_209_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_209_, 0, v___x_203_);
lean_ctor_set(v___x_209_, 1, v___x_205_);
lean_ctor_set(v___x_209_, 2, v___x_207_);
lean_ctor_set(v___x_209_, 3, v___x_208_);
v___x_210_ = ((lean_object*)(l_Std_DTreeMap_Raw___auto__1___closed__9));
v___x_211_ = l_Lean_Syntax_node2(v___x_203_, v___x_210_, v___x_199_, v___x_201_);
v___x_212_ = l_Lean_Syntax_node2(v___x_203_, v___x_204_, v___x_209_, v___x_211_);
v___x_213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
lean_ctor_set(v___x_213_, 1, v_a_190_);
return v___x_213_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___boxed(lean_object* v_x_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1(v_x_214_, v_a_215_, v_a_216_);
lean_dec_ref(v_a_215_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1(lean_object* v_x_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v___x_224_; uint8_t v___x_225_; 
v___x_224_ = ((lean_object*)(l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______macroRules__Std__DTreeMap__Raw__term___x7em____1___closed__2));
lean_inc(v_x_221_);
v___x_225_ = l_Lean_Syntax_isOfKind(v_x_221_, v___x_224_);
if (v___x_225_ == 0)
{
lean_object* v___x_226_; lean_object* v___x_227_; 
lean_dec(v_x_221_);
v___x_226_ = lean_box(0);
v___x_227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_227_, 0, v___x_226_);
lean_ctor_set(v___x_227_, 1, v_a_223_);
return v___x_227_;
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_228_ = lean_unsigned_to_nat(0u);
v___x_229_ = l_Lean_Syntax_getArg(v_x_221_, v___x_228_);
v___x_230_ = ((lean_object*)(l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1___closed__1));
lean_inc(v___x_229_);
v___x_231_ = l_Lean_Syntax_isOfKind(v___x_229_, v___x_230_);
if (v___x_231_ == 0)
{
lean_object* v___x_232_; lean_object* v___x_233_; 
lean_dec(v___x_229_);
lean_dec(v_x_221_);
v___x_232_ = lean_box(0);
v___x_233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
lean_ctor_set(v___x_233_, 1, v_a_223_);
return v___x_233_;
}
else
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; uint8_t v___x_237_; 
v___x_234_ = lean_unsigned_to_nat(1u);
v___x_235_ = l_Lean_Syntax_getArg(v_x_221_, v___x_234_);
lean_dec(v_x_221_);
v___x_236_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_235_);
v___x_237_ = l_Lean_Syntax_matchesNull(v___x_235_, v___x_236_);
if (v___x_237_ == 0)
{
lean_object* v___x_238_; lean_object* v___x_239_; 
lean_dec(v___x_235_);
lean_dec(v___x_229_);
v___x_238_ = lean_box(0);
v___x_239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
lean_ctor_set(v___x_239_, 1, v_a_223_);
return v___x_239_;
}
else
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v_ref_242_; uint8_t v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_240_ = l_Lean_Syntax_getArg(v___x_235_, v___x_228_);
v___x_241_ = l_Lean_Syntax_getArg(v___x_235_, v___x_234_);
lean_dec(v___x_235_);
v_ref_242_ = l_Lean_replaceRef(v___x_229_, v_a_222_);
lean_dec(v___x_229_);
v___x_243_ = 0;
v___x_244_ = l_Lean_SourceInfo_fromRef(v_ref_242_, v___x_243_);
lean_dec(v_ref_242_);
v___x_245_ = ((lean_object*)(l_Std_DTreeMap_Raw_term___x7em___00__closed__4));
v___x_246_ = ((lean_object*)(l_Std_DTreeMap_Raw_term___x7em___00__closed__7));
lean_inc(v___x_244_);
v___x_247_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_247_, 0, v___x_244_);
lean_ctor_set(v___x_247_, 1, v___x_246_);
v___x_248_ = l_Lean_Syntax_node3(v___x_244_, v___x_245_, v___x_240_, v___x_247_, v___x_241_);
v___x_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_249_, 0, v___x_248_);
lean_ctor_set(v___x_249_, 1, v_a_223_);
return v___x_249_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1___boxed(lean_object* v_x_250_, lean_object* v_a_251_, lean_object* v_a_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_Std_DTreeMap_Raw___aux__Std__Data__DTreeMap__Raw__Basic______unexpand__Std__DTreeMap__Raw__Equiv__1(v_x_250_, v_a_251_, v_a_252_);
lean_dec(v_a_251_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insert___redArg(lean_object* v_cmp_254_, lean_object* v_t_255_, lean_object* v_a_256_, lean_object* v_b_257_){
_start:
{
lean_object* v___x_258_; 
v___x_258_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_254_, v_a_256_, v_b_257_, v_t_255_);
return v___x_258_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insert(lean_object* v_00_u03b1_259_, lean_object* v_00_u03b2_260_, lean_object* v_cmp_261_, lean_object* v_t_262_, lean_object* v_a_263_, lean_object* v_b_264_){
_start:
{
lean_object* v___x_265_; 
v___x_265_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_261_, v_a_263_, v_b_264_, v_t_262_);
return v___x_265_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instSingletonSigma___redArg___lam__0(lean_object* v_cmp_266_, lean_object* v_e_267_){
_start:
{
lean_object* v_fst_268_; lean_object* v_snd_269_; lean_object* v___x_270_; lean_object* v___x_271_; 
v_fst_268_ = lean_ctor_get(v_e_267_, 0);
lean_inc(v_fst_268_);
v_snd_269_ = lean_ctor_get(v_e_267_, 1);
lean_inc(v_snd_269_);
lean_dec_ref(v_e_267_);
v___x_270_ = lean_box(1);
v___x_271_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_266_, v_fst_268_, v_snd_269_, v___x_270_);
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instSingletonSigma___redArg(lean_object* v_cmp_272_){
_start:
{
lean_object* v___f_273_; 
v___f_273_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_instSingletonSigma___redArg___lam__0), 2, 1);
lean_closure_set(v___f_273_, 0, v_cmp_272_);
return v___f_273_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instSingletonSigma(lean_object* v_00_u03b1_274_, lean_object* v_00_u03b2_275_, lean_object* v_cmp_276_){
_start:
{
lean_object* v___f_277_; 
v___f_277_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_instSingletonSigma___redArg___lam__0), 2, 1);
lean_closure_set(v___f_277_, 0, v_cmp_276_);
return v___f_277_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInsertSigma___redArg___lam__0(lean_object* v_cmp_278_, lean_object* v_e_279_, lean_object* v_s_280_){
_start:
{
lean_object* v_fst_281_; lean_object* v_snd_282_; lean_object* v___x_283_; 
v_fst_281_ = lean_ctor_get(v_e_279_, 0);
lean_inc(v_fst_281_);
v_snd_282_ = lean_ctor_get(v_e_279_, 1);
lean_inc(v_snd_282_);
lean_dec_ref(v_e_279_);
v___x_283_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_278_, v_fst_281_, v_snd_282_, v_s_280_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInsertSigma___redArg(lean_object* v_cmp_284_){
_start:
{
lean_object* v___f_285_; 
v___f_285_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_instInsertSigma___redArg___lam__0), 3, 1);
lean_closure_set(v___f_285_, 0, v_cmp_284_);
return v___f_285_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInsertSigma(lean_object* v_00_u03b1_286_, lean_object* v_00_u03b2_287_, lean_object* v_cmp_288_){
_start:
{
lean_object* v___f_289_; 
v___f_289_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_instInsertSigma___redArg___lam__0), 3, 1);
lean_closure_set(v___f_289_, 0, v_cmp_288_);
return v___f_289_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insertIfNew___redArg(lean_object* v_cmp_290_, lean_object* v_t_291_, lean_object* v_a_292_, lean_object* v_b_293_){
_start:
{
uint8_t v___x_294_; 
lean_inc(v_t_291_);
lean_inc(v_a_292_);
lean_inc_ref(v_cmp_290_);
v___x_294_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_290_, v_a_292_, v_t_291_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; 
v___x_295_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_290_, v_a_292_, v_b_293_, v_t_291_);
return v___x_295_;
}
else
{
lean_dec(v_b_293_);
lean_dec(v_a_292_);
lean_dec_ref(v_cmp_290_);
return v_t_291_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insertIfNew(lean_object* v_00_u03b1_296_, lean_object* v_00_u03b2_297_, lean_object* v_cmp_298_, lean_object* v_t_299_, lean_object* v_a_300_, lean_object* v_b_301_){
_start:
{
uint8_t v___x_302_; 
lean_inc(v_t_299_);
lean_inc(v_a_300_);
lean_inc_ref(v_cmp_298_);
v___x_302_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_298_, v_a_300_, v_t_299_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; 
v___x_303_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_298_, v_a_300_, v_b_301_, v_t_299_);
return v___x_303_;
}
else
{
lean_dec(v_b_301_);
lean_dec(v_a_300_);
lean_dec_ref(v_cmp_298_);
return v_t_299_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_containsThenInsert___redArg(lean_object* v_cmp_304_, lean_object* v_t_305_, lean_object* v_a_306_, lean_object* v_b_307_){
_start:
{
lean_object* v_sz_308_; lean_object* v_m_309_; lean_object* v___y_311_; 
v_sz_308_ = l_Std_DTreeMap_Internal_Impl_containsThenInsert_x21_size___redArg(v_t_305_);
v_m_309_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_304_, v_a_306_, v_b_307_, v_t_305_);
if (!lean_is_scalar(v_m_309_))
{
lean_object* v_size_315_; 
v_size_315_ = lean_ctor_get(v_m_309_, 0);
lean_inc(v_size_315_);
v___y_311_ = v_size_315_;
goto v___jp_310_;
}
else
{
lean_object* v___x_316_; 
v___x_316_ = lean_unsigned_to_nat(0u);
v___y_311_ = v___x_316_;
goto v___jp_310_;
}
v___jp_310_:
{
uint8_t v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_312_ = lean_nat_dec_eq(v_sz_308_, v___y_311_);
lean_dec(v___y_311_);
lean_dec(v_sz_308_);
v___x_313_ = lean_box(v___x_312_);
v___x_314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_314_, 0, v___x_313_);
lean_ctor_set(v___x_314_, 1, v_m_309_);
return v___x_314_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_containsThenInsert(lean_object* v_00_u03b1_317_, lean_object* v_00_u03b2_318_, lean_object* v_cmp_319_, lean_object* v_t_320_, lean_object* v_a_321_, lean_object* v_b_322_){
_start:
{
lean_object* v_sz_323_; lean_object* v_m_324_; lean_object* v___y_326_; 
v_sz_323_ = l_Std_DTreeMap_Internal_Impl_containsThenInsert_x21_size___redArg(v_t_320_);
v_m_324_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_319_, v_a_321_, v_b_322_, v_t_320_);
if (!lean_is_scalar(v_m_324_))
{
lean_object* v_size_330_; 
v_size_330_ = lean_ctor_get(v_m_324_, 0);
lean_inc(v_size_330_);
v___y_326_ = v_size_330_;
goto v___jp_325_;
}
else
{
lean_object* v___x_331_; 
v___x_331_ = lean_unsigned_to_nat(0u);
v___y_326_ = v___x_331_;
goto v___jp_325_;
}
v___jp_325_:
{
uint8_t v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_327_ = lean_nat_dec_eq(v_sz_323_, v___y_326_);
lean_dec(v___y_326_);
lean_dec(v_sz_323_);
v___x_328_ = lean_box(v___x_327_);
v___x_329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_329_, 0, v___x_328_);
lean_ctor_set(v___x_329_, 1, v_m_324_);
return v___x_329_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_containsThenInsertIfNew___redArg(lean_object* v_cmp_332_, lean_object* v_t_333_, lean_object* v_a_334_, lean_object* v_b_335_){
_start:
{
uint8_t v___x_336_; 
lean_inc(v_t_333_);
lean_inc(v_a_334_);
lean_inc_ref(v_cmp_332_);
v___x_336_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_332_, v_a_334_, v_t_333_);
if (v___x_336_ == 0)
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_337_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_332_, v_a_334_, v_b_335_, v_t_333_);
v___x_338_ = lean_box(v___x_336_);
v___x_339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_339_, 0, v___x_338_);
lean_ctor_set(v___x_339_, 1, v___x_337_);
return v___x_339_;
}
else
{
lean_object* v___x_340_; lean_object* v___x_341_; 
lean_dec(v_b_335_);
lean_dec(v_a_334_);
lean_dec_ref(v_cmp_332_);
v___x_340_ = lean_box(v___x_336_);
v___x_341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
lean_ctor_set(v___x_341_, 1, v_t_333_);
return v___x_341_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_containsThenInsertIfNew(lean_object* v_00_u03b1_342_, lean_object* v_00_u03b2_343_, lean_object* v_cmp_344_, lean_object* v_t_345_, lean_object* v_a_346_, lean_object* v_b_347_){
_start:
{
uint8_t v___x_348_; 
lean_inc(v_t_345_);
lean_inc(v_a_346_);
lean_inc_ref(v_cmp_344_);
v___x_348_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_344_, v_a_346_, v_t_345_);
if (v___x_348_ == 0)
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_349_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_344_, v_a_346_, v_b_347_, v_t_345_);
v___x_350_ = lean_box(v___x_348_);
v___x_351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
lean_ctor_set(v___x_351_, 1, v___x_349_);
return v___x_351_;
}
else
{
lean_object* v___x_352_; lean_object* v___x_353_; 
lean_dec(v_b_347_);
lean_dec(v_a_346_);
lean_dec_ref(v_cmp_344_);
v___x_352_ = lean_box(v___x_348_);
v___x_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
lean_ctor_set(v___x_353_, 1, v_t_345_);
return v___x_353_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getThenInsertIfNew_x3f___redArg(lean_object* v_cmp_354_, lean_object* v_t_355_, lean_object* v_a_356_, lean_object* v_b_357_){
_start:
{
lean_object* v___x_358_; 
lean_inc(v_a_356_);
lean_inc(v_t_355_);
lean_inc_ref(v_cmp_354_);
v___x_358_ = l_Std_DTreeMap_Internal_Impl_get_x3f___redArg(v_cmp_354_, v_t_355_, v_a_356_);
if (!lean_is_scalar(v___x_358_))
{
lean_object* v___x_363_; 
lean_dec(v_b_357_);
lean_dec(v_a_356_);
lean_dec_ref(v_cmp_354_);
v___x_363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_363_, 0, v___x_358_);
lean_ctor_set(v___x_363_, 1, v_t_355_);
return v___x_363_;
}
else
{
uint8_t v___x_359_; 
lean_inc(v_t_355_);
lean_inc(v_a_356_);
lean_inc_ref(v_cmp_354_);
v___x_359_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_354_, v_a_356_, v_t_355_);
if (v___x_359_ == 0)
{
lean_object* v___x_360_; lean_object* v___x_361_; 
v___x_360_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_354_, v_a_356_, v_b_357_, v_t_355_);
v___x_361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_358_);
lean_ctor_set(v___x_361_, 1, v___x_360_);
return v___x_361_;
}
else
{
lean_object* v___x_362_; 
lean_dec(v_b_357_);
lean_dec(v_a_356_);
lean_dec_ref(v_cmp_354_);
v___x_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_362_, 0, v___x_358_);
lean_ctor_set(v___x_362_, 1, v_t_355_);
return v___x_362_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getThenInsertIfNew_x3f(lean_object* v_00_u03b1_364_, lean_object* v_00_u03b2_365_, lean_object* v_cmp_366_, lean_object* v_inst_367_, lean_object* v_t_368_, lean_object* v_a_369_, lean_object* v_b_370_){
_start:
{
lean_object* v___x_371_; 
lean_inc(v_a_369_);
lean_inc(v_t_368_);
lean_inc_ref(v_cmp_366_);
v___x_371_ = l_Std_DTreeMap_Internal_Impl_get_x3f___redArg(v_cmp_366_, v_t_368_, v_a_369_);
if (!lean_is_scalar(v___x_371_))
{
lean_object* v___x_376_; 
lean_dec(v_b_370_);
lean_dec(v_a_369_);
lean_dec_ref(v_cmp_366_);
v___x_376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_376_, 0, v___x_371_);
lean_ctor_set(v___x_376_, 1, v_t_368_);
return v___x_376_;
}
else
{
uint8_t v___x_372_; 
lean_inc(v_t_368_);
lean_inc(v_a_369_);
lean_inc_ref(v_cmp_366_);
v___x_372_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_366_, v_a_369_, v_t_368_);
if (v___x_372_ == 0)
{
lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_373_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_366_, v_a_369_, v_b_370_, v_t_368_);
v___x_374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_374_, 0, v___x_371_);
lean_ctor_set(v___x_374_, 1, v___x_373_);
return v___x_374_;
}
else
{
lean_object* v___x_375_; 
lean_dec(v_b_370_);
lean_dec(v_a_369_);
lean_dec_ref(v_cmp_366_);
v___x_375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_375_, 0, v___x_371_);
lean_ctor_set(v___x_375_, 1, v_t_368_);
return v___x_375_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_contains___redArg(lean_object* v_cmp_377_, lean_object* v_t_378_, lean_object* v_a_379_){
_start:
{
uint8_t v___x_380_; 
v___x_380_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_377_, v_a_379_, v_t_378_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_contains___redArg___boxed(lean_object* v_cmp_381_, lean_object* v_t_382_, lean_object* v_a_383_){
_start:
{
uint8_t v_res_384_; lean_object* v_r_385_; 
v_res_384_ = l_Std_DTreeMap_Raw_contains___redArg(v_cmp_381_, v_t_382_, v_a_383_);
v_r_385_ = lean_box(v_res_384_);
return v_r_385_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_contains(lean_object* v_00_u03b1_386_, lean_object* v_00_u03b2_387_, lean_object* v_cmp_388_, lean_object* v_t_389_, lean_object* v_a_390_){
_start:
{
uint8_t v___x_391_; 
v___x_391_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_388_, v_a_390_, v_t_389_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_contains___boxed(lean_object* v_00_u03b1_392_, lean_object* v_00_u03b2_393_, lean_object* v_cmp_394_, lean_object* v_t_395_, lean_object* v_a_396_){
_start:
{
uint8_t v_res_397_; lean_object* v_r_398_; 
v_res_397_ = l_Std_DTreeMap_Raw_contains(v_00_u03b1_392_, v_00_u03b2_393_, v_cmp_394_, v_t_395_, v_a_396_);
v_r_398_ = lean_box(v_res_397_);
return v_r_398_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instMembership___redArg(){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = lean_box(0);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instMembership___redArg___boxed(lean_object* v___dummy_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l_Std_DTreeMap_Raw_instMembership___redArg();
return v_res_402_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instMembership(lean_object* v_00_u03b1_403_, lean_object* v_00_u03b2_404_, lean_object* v_cmp_405_){
_start:
{
lean_object* v___x_406_; 
v___x_406_ = lean_box(0);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instMembership___boxed(lean_object* v_00_u03b1_407_, lean_object* v_00_u03b2_408_, lean_object* v_cmp_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l_Std_DTreeMap_Raw_instMembership(v_00_u03b1_407_, v_00_u03b2_408_, v_cmp_409_);
lean_dec_ref(v_cmp_409_);
return v_res_410_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_instDecidableMem___redArg(lean_object* v_cmp_411_, lean_object* v_t_412_, lean_object* v_a_413_){
_start:
{
uint8_t v___x_414_; 
v___x_414_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_411_, v_a_413_, v_t_412_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instDecidableMem___redArg___boxed(lean_object* v_cmp_415_, lean_object* v_t_416_, lean_object* v_a_417_){
_start:
{
uint8_t v_res_418_; lean_object* v_r_419_; 
v_res_418_ = l_Std_DTreeMap_Raw_instDecidableMem___redArg(v_cmp_415_, v_t_416_, v_a_417_);
v_r_419_ = lean_box(v_res_418_);
return v_r_419_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_instDecidableMem(lean_object* v_00_u03b1_420_, lean_object* v_00_u03b2_421_, lean_object* v_cmp_422_, lean_object* v_t_423_, lean_object* v_a_424_){
_start:
{
uint8_t v___x_425_; 
v___x_425_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_422_, v_a_424_, v_t_423_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instDecidableMem___boxed(lean_object* v_00_u03b1_426_, lean_object* v_00_u03b2_427_, lean_object* v_cmp_428_, lean_object* v_t_429_, lean_object* v_a_430_){
_start:
{
uint8_t v_res_431_; lean_object* v_r_432_; 
v_res_431_ = l_Std_DTreeMap_Raw_instDecidableMem(v_00_u03b1_426_, v_00_u03b2_427_, v_cmp_428_, v_t_429_, v_a_430_);
v_r_432_ = lean_box(v_res_431_);
return v_r_432_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_size___redArg(lean_object* v_t_433_){
_start:
{
if (!lean_is_scalar(v_t_433_))
{
lean_object* v_size_434_; 
v_size_434_ = lean_ctor_get(v_t_433_, 0);
lean_inc(v_size_434_);
return v_size_434_;
}
else
{
lean_object* v___x_435_; 
v___x_435_ = lean_unsigned_to_nat(0u);
return v___x_435_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_size___redArg___boxed(lean_object* v_t_436_){
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Std_DTreeMap_Raw_size___redArg(v_t_436_);
lean_dec(v_t_436_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_size(lean_object* v_00_u03b1_438_, lean_object* v_00_u03b2_439_, lean_object* v_cmp_440_, lean_object* v_t_441_){
_start:
{
if (!lean_is_scalar(v_t_441_))
{
lean_object* v_size_442_; 
v_size_442_ = lean_ctor_get(v_t_441_, 0);
lean_inc(v_size_442_);
return v_size_442_;
}
else
{
lean_object* v___x_443_; 
v___x_443_ = lean_unsigned_to_nat(0u);
return v___x_443_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_size___boxed(lean_object* v_00_u03b1_444_, lean_object* v_00_u03b2_445_, lean_object* v_cmp_446_, lean_object* v_t_447_){
_start:
{
lean_object* v_res_448_; 
v_res_448_ = l_Std_DTreeMap_Raw_size(v_00_u03b1_444_, v_00_u03b2_445_, v_cmp_446_, v_t_447_);
lean_dec(v_t_447_);
lean_dec_ref(v_cmp_446_);
return v_res_448_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_isEmpty___redArg(lean_object* v_t_449_){
_start:
{
if (!lean_is_scalar(v_t_449_))
{
uint8_t v___x_450_; 
v___x_450_ = 0;
return v___x_450_;
}
else
{
uint8_t v___x_451_; 
v___x_451_ = 1;
return v___x_451_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_isEmpty___redArg___boxed(lean_object* v_t_452_){
_start:
{
uint8_t v_res_453_; lean_object* v_r_454_; 
v_res_453_ = l_Std_DTreeMap_Raw_isEmpty___redArg(v_t_452_);
lean_dec(v_t_452_);
v_r_454_ = lean_box(v_res_453_);
return v_r_454_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_isEmpty(lean_object* v_00_u03b1_455_, lean_object* v_00_u03b2_456_, lean_object* v_cmp_457_, lean_object* v_t_458_){
_start:
{
if (!lean_is_scalar(v_t_458_))
{
uint8_t v___x_459_; 
v___x_459_ = 0;
return v___x_459_;
}
else
{
uint8_t v___x_460_; 
v___x_460_ = 1;
return v___x_460_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_isEmpty___boxed(lean_object* v_00_u03b1_461_, lean_object* v_00_u03b2_462_, lean_object* v_cmp_463_, lean_object* v_t_464_){
_start:
{
uint8_t v_res_465_; lean_object* v_r_466_; 
v_res_465_ = l_Std_DTreeMap_Raw_isEmpty(v_00_u03b1_461_, v_00_u03b2_462_, v_cmp_463_, v_t_464_);
lean_dec(v_t_464_);
lean_dec_ref(v_cmp_463_);
v_r_466_ = lean_box(v_res_465_);
return v_r_466_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_erase___redArg(lean_object* v_cmp_467_, lean_object* v_t_468_, lean_object* v_a_469_){
_start:
{
lean_object* v___x_470_; 
v___x_470_ = l_Std_DTreeMap_Internal_Impl_erase_x21___redArg(v_cmp_467_, v_a_469_, v_t_468_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_erase(lean_object* v_00_u03b1_471_, lean_object* v_00_u03b2_472_, lean_object* v_cmp_473_, lean_object* v_t_474_, lean_object* v_a_475_){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = l_Std_DTreeMap_Internal_Impl_erase_x21___redArg(v_cmp_473_, v_a_475_, v_t_474_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x3f___redArg(lean_object* v_cmp_477_, lean_object* v_t_478_, lean_object* v_a_479_){
_start:
{
lean_object* v___x_480_; 
v___x_480_ = l_Std_DTreeMap_Internal_Impl_get_x3f___redArg(v_cmp_477_, v_t_478_, v_a_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x3f(lean_object* v_00_u03b1_481_, lean_object* v_00_u03b2_482_, lean_object* v_cmp_483_, lean_object* v_inst_484_, lean_object* v_t_485_, lean_object* v_a_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = l_Std_DTreeMap_Internal_Impl_get_x3f___redArg(v_cmp_483_, v_t_485_, v_a_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get___redArg(lean_object* v_cmp_488_, lean_object* v_t_489_, lean_object* v_a_490_){
_start:
{
lean_object* v___x_491_; 
v___x_491_ = l_Std_DTreeMap_Internal_Impl_get___redArg(v_cmp_488_, v_t_489_, v_a_490_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get(lean_object* v_00_u03b1_492_, lean_object* v_00_u03b2_493_, lean_object* v_cmp_494_, lean_object* v_inst_495_, lean_object* v_t_496_, lean_object* v_a_497_, lean_object* v_h_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = l_Std_DTreeMap_Internal_Impl_get___redArg(v_cmp_494_, v_t_496_, v_a_497_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x21___redArg(lean_object* v_cmp_500_, lean_object* v_t_501_, lean_object* v_a_502_, lean_object* v_inst_503_){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = l_Std_DTreeMap_Internal_Impl_get_x21___redArg(v_cmp_500_, v_t_501_, v_a_502_, v_inst_503_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x21___redArg___boxed(lean_object* v_cmp_505_, lean_object* v_t_506_, lean_object* v_a_507_, lean_object* v_inst_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_Std_DTreeMap_Raw_get_x21___redArg(v_cmp_505_, v_t_506_, v_a_507_, v_inst_508_);
lean_dec(v_inst_508_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x21(lean_object* v_00_u03b1_510_, lean_object* v_00_u03b2_511_, lean_object* v_cmp_512_, lean_object* v_inst_513_, lean_object* v_t_514_, lean_object* v_a_515_, lean_object* v_inst_516_){
_start:
{
lean_object* v___x_517_; 
v___x_517_ = l_Std_DTreeMap_Internal_Impl_get_x21___redArg(v_cmp_512_, v_t_514_, v_a_515_, v_inst_516_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_get_x21___boxed(lean_object* v_00_u03b1_518_, lean_object* v_00_u03b2_519_, lean_object* v_cmp_520_, lean_object* v_inst_521_, lean_object* v_t_522_, lean_object* v_a_523_, lean_object* v_inst_524_){
_start:
{
lean_object* v_res_525_; 
v_res_525_ = l_Std_DTreeMap_Raw_get_x21(v_00_u03b1_518_, v_00_u03b2_519_, v_cmp_520_, v_inst_521_, v_t_522_, v_a_523_, v_inst_524_);
lean_dec(v_inst_524_);
return v_res_525_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getD___redArg(lean_object* v_cmp_526_, lean_object* v_t_527_, lean_object* v_a_528_, lean_object* v_fallback_529_){
_start:
{
lean_object* v___x_530_; 
v___x_530_ = l_Std_DTreeMap_Internal_Impl_getD___redArg(v_cmp_526_, v_t_527_, v_a_528_, v_fallback_529_);
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getD___redArg___boxed(lean_object* v_cmp_531_, lean_object* v_t_532_, lean_object* v_a_533_, lean_object* v_fallback_534_){
_start:
{
lean_object* v_res_535_; 
v_res_535_ = l_Std_DTreeMap_Raw_getD___redArg(v_cmp_531_, v_t_532_, v_a_533_, v_fallback_534_);
lean_dec(v_fallback_534_);
return v_res_535_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getD(lean_object* v_00_u03b1_536_, lean_object* v_00_u03b2_537_, lean_object* v_cmp_538_, lean_object* v_inst_539_, lean_object* v_t_540_, lean_object* v_a_541_, lean_object* v_fallback_542_){
_start:
{
lean_object* v___x_543_; 
v___x_543_ = l_Std_DTreeMap_Internal_Impl_getD___redArg(v_cmp_538_, v_t_540_, v_a_541_, v_fallback_542_);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getD___boxed(lean_object* v_00_u03b1_544_, lean_object* v_00_u03b2_545_, lean_object* v_cmp_546_, lean_object* v_inst_547_, lean_object* v_t_548_, lean_object* v_a_549_, lean_object* v_fallback_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_Std_DTreeMap_Raw_getD(v_00_u03b1_544_, v_00_u03b2_545_, v_cmp_546_, v_inst_547_, v_t_548_, v_a_549_, v_fallback_550_);
lean_dec(v_fallback_550_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x3f___redArg(lean_object* v_cmp_552_, lean_object* v_t_553_, lean_object* v_a_554_){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f___redArg(v_cmp_552_, v_t_553_, v_a_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x3f(lean_object* v_00_u03b1_556_, lean_object* v_00_u03b2_557_, lean_object* v_cmp_558_, lean_object* v_t_559_, lean_object* v_a_560_){
_start:
{
lean_object* v___x_561_; 
v___x_561_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f___redArg(v_cmp_558_, v_t_559_, v_a_560_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry___redArg(lean_object* v_cmp_562_, lean_object* v_t_563_, lean_object* v_a_564_){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l_Std_DTreeMap_Internal_Impl_getEntry___redArg(v_cmp_562_, v_t_563_, v_a_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry(lean_object* v_00_u03b1_566_, lean_object* v_00_u03b2_567_, lean_object* v_cmp_568_, lean_object* v_inst_569_, lean_object* v_t_570_, lean_object* v_a_571_, lean_object* v_h_572_){
_start:
{
lean_object* v___x_573_; 
v___x_573_ = l_Std_DTreeMap_Internal_Impl_getEntry___redArg(v_cmp_568_, v_t_570_, v_a_571_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x21___redArg(lean_object* v_cmp_574_, lean_object* v_inst_575_, lean_object* v_t_576_, lean_object* v_a_577_){
_start:
{
lean_object* v___x_578_; 
v___x_578_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg(v_cmp_574_, v_inst_575_, v_t_576_, v_a_577_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x21___redArg___boxed(lean_object* v_cmp_579_, lean_object* v_inst_580_, lean_object* v_t_581_, lean_object* v_a_582_){
_start:
{
lean_object* v_res_583_; 
v_res_583_ = l_Std_DTreeMap_Raw_getEntry_x21___redArg(v_cmp_579_, v_inst_580_, v_t_581_, v_a_582_);
lean_dec_ref(v_inst_580_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x21(lean_object* v_00_u03b1_584_, lean_object* v_00_u03b2_585_, lean_object* v_cmp_586_, lean_object* v_inst_587_, lean_object* v_t_588_, lean_object* v_a_589_){
_start:
{
lean_object* v___x_590_; 
v___x_590_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg(v_cmp_586_, v_inst_587_, v_t_588_, v_a_589_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntry_x21___boxed(lean_object* v_00_u03b1_591_, lean_object* v_00_u03b2_592_, lean_object* v_cmp_593_, lean_object* v_inst_594_, lean_object* v_t_595_, lean_object* v_a_596_){
_start:
{
lean_object* v_res_597_; 
v_res_597_ = l_Std_DTreeMap_Raw_getEntry_x21(v_00_u03b1_591_, v_00_u03b2_592_, v_cmp_593_, v_inst_594_, v_t_595_, v_a_596_);
lean_dec_ref(v_inst_594_);
return v_res_597_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryD___redArg(lean_object* v_cmp_598_, lean_object* v_t_599_, lean_object* v_a_600_, lean_object* v_fallback_601_){
_start:
{
lean_object* v___x_602_; 
v___x_602_ = l_Std_DTreeMap_Internal_Impl_getEntryD___redArg(v_cmp_598_, v_t_599_, v_a_600_, v_fallback_601_);
return v___x_602_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryD___redArg___boxed(lean_object* v_cmp_603_, lean_object* v_t_604_, lean_object* v_a_605_, lean_object* v_fallback_606_){
_start:
{
lean_object* v_res_607_; 
v_res_607_ = l_Std_DTreeMap_Raw_getEntryD___redArg(v_cmp_603_, v_t_604_, v_a_605_, v_fallback_606_);
lean_dec_ref(v_fallback_606_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryD(lean_object* v_00_u03b1_608_, lean_object* v_00_u03b2_609_, lean_object* v_cmp_610_, lean_object* v_t_611_, lean_object* v_a_612_, lean_object* v_fallback_613_){
_start:
{
lean_object* v___x_614_; 
v___x_614_ = l_Std_DTreeMap_Internal_Impl_getEntryD___redArg(v_cmp_610_, v_t_611_, v_a_612_, v_fallback_613_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryD___boxed(lean_object* v_00_u03b1_615_, lean_object* v_00_u03b2_616_, lean_object* v_cmp_617_, lean_object* v_t_618_, lean_object* v_a_619_, lean_object* v_fallback_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l_Std_DTreeMap_Raw_getEntryD(v_00_u03b1_615_, v_00_u03b2_616_, v_cmp_617_, v_t_618_, v_a_619_, v_fallback_620_);
lean_dec_ref(v_fallback_620_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x3f___redArg(lean_object* v_cmp_622_, lean_object* v_t_623_, lean_object* v_a_624_){
_start:
{
lean_object* v___x_625_; 
v___x_625_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f___redArg(v_cmp_622_, v_t_623_, v_a_624_);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x3f(lean_object* v_00_u03b1_626_, lean_object* v_00_u03b2_627_, lean_object* v_cmp_628_, lean_object* v_t_629_, lean_object* v_a_630_){
_start:
{
lean_object* v___x_631_; 
v___x_631_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f___redArg(v_cmp_628_, v_t_629_, v_a_630_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey___redArg(lean_object* v_cmp_632_, lean_object* v_t_633_, lean_object* v_a_634_){
_start:
{
lean_object* v___x_635_; 
v___x_635_ = l_Std_DTreeMap_Internal_Impl_getKey___redArg(v_cmp_632_, v_t_633_, v_a_634_);
return v___x_635_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey(lean_object* v_00_u03b1_636_, lean_object* v_00_u03b2_637_, lean_object* v_cmp_638_, lean_object* v_t_639_, lean_object* v_a_640_, lean_object* v_h_641_){
_start:
{
lean_object* v___x_642_; 
v___x_642_ = l_Std_DTreeMap_Internal_Impl_getKey___redArg(v_cmp_638_, v_t_639_, v_a_640_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x21___redArg(lean_object* v_cmp_643_, lean_object* v_inst_644_, lean_object* v_t_645_, lean_object* v_a_646_){
_start:
{
lean_object* v___x_647_; 
v___x_647_ = l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg(v_cmp_643_, v_t_645_, v_a_646_, v_inst_644_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x21___redArg___boxed(lean_object* v_cmp_648_, lean_object* v_inst_649_, lean_object* v_t_650_, lean_object* v_a_651_){
_start:
{
lean_object* v_res_652_; 
v_res_652_ = l_Std_DTreeMap_Raw_getKey_x21___redArg(v_cmp_648_, v_inst_649_, v_t_650_, v_a_651_);
lean_dec(v_inst_649_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x21(lean_object* v_00_u03b1_653_, lean_object* v_00_u03b2_654_, lean_object* v_cmp_655_, lean_object* v_inst_656_, lean_object* v_t_657_, lean_object* v_a_658_){
_start:
{
lean_object* v___x_659_; 
v___x_659_ = l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg(v_cmp_655_, v_t_657_, v_a_658_, v_inst_656_);
return v___x_659_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKey_x21___boxed(lean_object* v_00_u03b1_660_, lean_object* v_00_u03b2_661_, lean_object* v_cmp_662_, lean_object* v_inst_663_, lean_object* v_t_664_, lean_object* v_a_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l_Std_DTreeMap_Raw_getKey_x21(v_00_u03b1_660_, v_00_u03b2_661_, v_cmp_662_, v_inst_663_, v_t_664_, v_a_665_);
lean_dec(v_inst_663_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyD___redArg(lean_object* v_cmp_667_, lean_object* v_t_668_, lean_object* v_a_669_, lean_object* v_fallback_670_){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = l_Std_DTreeMap_Internal_Impl_getKeyD___redArg(v_cmp_667_, v_t_668_, v_a_669_, v_fallback_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyD___redArg___boxed(lean_object* v_cmp_672_, lean_object* v_t_673_, lean_object* v_a_674_, lean_object* v_fallback_675_){
_start:
{
lean_object* v_res_676_; 
v_res_676_ = l_Std_DTreeMap_Raw_getKeyD___redArg(v_cmp_672_, v_t_673_, v_a_674_, v_fallback_675_);
lean_dec(v_fallback_675_);
return v_res_676_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyD(lean_object* v_00_u03b1_677_, lean_object* v_00_u03b2_678_, lean_object* v_cmp_679_, lean_object* v_t_680_, lean_object* v_a_681_, lean_object* v_fallback_682_){
_start:
{
lean_object* v___x_683_; 
v___x_683_ = l_Std_DTreeMap_Internal_Impl_getKeyD___redArg(v_cmp_679_, v_t_680_, v_a_681_, v_fallback_682_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyD___boxed(lean_object* v_00_u03b1_684_, lean_object* v_00_u03b2_685_, lean_object* v_cmp_686_, lean_object* v_t_687_, lean_object* v_a_688_, lean_object* v_fallback_689_){
_start:
{
lean_object* v_res_690_; 
v_res_690_ = l_Std_DTreeMap_Raw_getKeyD(v_00_u03b1_684_, v_00_u03b2_685_, v_cmp_686_, v_t_687_, v_a_688_, v_fallback_689_);
lean_dec(v_fallback_689_);
return v_res_690_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x3f___redArg(lean_object* v_t_691_){
_start:
{
lean_object* v___x_692_; 
v___x_692_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f___redArg(v_t_691_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x3f___redArg___boxed(lean_object* v_t_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_Std_DTreeMap_Raw_minEntry_x3f___redArg(v_t_693_);
lean_dec(v_t_693_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x3f(lean_object* v_00_u03b1_695_, lean_object* v_00_u03b2_696_, lean_object* v_cmp_697_, lean_object* v_t_698_){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f___redArg(v_t_698_);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x3f___boxed(lean_object* v_00_u03b1_700_, lean_object* v_00_u03b2_701_, lean_object* v_cmp_702_, lean_object* v_t_703_){
_start:
{
lean_object* v_res_704_; 
v_res_704_ = l_Std_DTreeMap_Raw_minEntry_x3f(v_00_u03b1_700_, v_00_u03b2_701_, v_cmp_702_, v_t_703_);
lean_dec(v_t_703_);
lean_dec_ref(v_cmp_702_);
return v_res_704_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x21___redArg(lean_object* v_inst_705_, lean_object* v_t_706_){
_start:
{
lean_object* v___x_707_; 
v___x_707_ = l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg(v_inst_705_, v_t_706_);
return v___x_707_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x21___redArg___boxed(lean_object* v_inst_708_, lean_object* v_t_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_Std_DTreeMap_Raw_minEntry_x21___redArg(v_inst_708_, v_t_709_);
lean_dec(v_t_709_);
lean_dec_ref(v_inst_708_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x21(lean_object* v_00_u03b1_711_, lean_object* v_00_u03b2_712_, lean_object* v_cmp_713_, lean_object* v_inst_714_, lean_object* v_t_715_){
_start:
{
lean_object* v___x_716_; 
v___x_716_ = l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg(v_inst_714_, v_t_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntry_x21___boxed(lean_object* v_00_u03b1_717_, lean_object* v_00_u03b2_718_, lean_object* v_cmp_719_, lean_object* v_inst_720_, lean_object* v_t_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l_Std_DTreeMap_Raw_minEntry_x21(v_00_u03b1_717_, v_00_u03b2_718_, v_cmp_719_, v_inst_720_, v_t_721_);
lean_dec(v_t_721_);
lean_dec_ref(v_inst_720_);
lean_dec_ref(v_cmp_719_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntryD___redArg(lean_object* v_t_723_, lean_object* v_fallback_724_){
_start:
{
lean_object* v___x_725_; 
v___x_725_ = l_Std_DTreeMap_Internal_Impl_minEntryD___redArg(v_t_723_, v_fallback_724_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntryD___redArg___boxed(lean_object* v_t_726_, lean_object* v_fallback_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = l_Std_DTreeMap_Raw_minEntryD___redArg(v_t_726_, v_fallback_727_);
lean_dec_ref(v_fallback_727_);
lean_dec(v_t_726_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntryD(lean_object* v_00_u03b1_729_, lean_object* v_00_u03b2_730_, lean_object* v_cmp_731_, lean_object* v_t_732_, lean_object* v_fallback_733_){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l_Std_DTreeMap_Internal_Impl_minEntryD___redArg(v_t_732_, v_fallback_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minEntryD___boxed(lean_object* v_00_u03b1_735_, lean_object* v_00_u03b2_736_, lean_object* v_cmp_737_, lean_object* v_t_738_, lean_object* v_fallback_739_){
_start:
{
lean_object* v_res_740_; 
v_res_740_ = l_Std_DTreeMap_Raw_minEntryD(v_00_u03b1_735_, v_00_u03b2_736_, v_cmp_737_, v_t_738_, v_fallback_739_);
lean_dec_ref(v_fallback_739_);
lean_dec(v_t_738_);
lean_dec_ref(v_cmp_737_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x3f___redArg(lean_object* v_t_741_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l_Std_DTreeMap_Internal_Impl_maxEntry_x3f___redArg(v_t_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x3f___redArg___boxed(lean_object* v_t_743_){
_start:
{
lean_object* v_res_744_; 
v_res_744_ = l_Std_DTreeMap_Raw_maxEntry_x3f___redArg(v_t_743_);
lean_dec(v_t_743_);
return v_res_744_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x3f(lean_object* v_00_u03b1_745_, lean_object* v_00_u03b2_746_, lean_object* v_cmp_747_, lean_object* v_t_748_){
_start:
{
lean_object* v___x_749_; 
v___x_749_ = l_Std_DTreeMap_Internal_Impl_maxEntry_x3f___redArg(v_t_748_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x3f___boxed(lean_object* v_00_u03b1_750_, lean_object* v_00_u03b2_751_, lean_object* v_cmp_752_, lean_object* v_t_753_){
_start:
{
lean_object* v_res_754_; 
v_res_754_ = l_Std_DTreeMap_Raw_maxEntry_x3f(v_00_u03b1_750_, v_00_u03b2_751_, v_cmp_752_, v_t_753_);
lean_dec(v_t_753_);
lean_dec_ref(v_cmp_752_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x21___redArg(lean_object* v_inst_755_, lean_object* v_t_756_){
_start:
{
lean_object* v___x_757_; 
v___x_757_ = l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg(v_inst_755_, v_t_756_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x21___redArg___boxed(lean_object* v_inst_758_, lean_object* v_t_759_){
_start:
{
lean_object* v_res_760_; 
v_res_760_ = l_Std_DTreeMap_Raw_maxEntry_x21___redArg(v_inst_758_, v_t_759_);
lean_dec(v_t_759_);
lean_dec_ref(v_inst_758_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x21(lean_object* v_00_u03b1_761_, lean_object* v_00_u03b2_762_, lean_object* v_cmp_763_, lean_object* v_inst_764_, lean_object* v_t_765_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg(v_inst_764_, v_t_765_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntry_x21___boxed(lean_object* v_00_u03b1_767_, lean_object* v_00_u03b2_768_, lean_object* v_cmp_769_, lean_object* v_inst_770_, lean_object* v_t_771_){
_start:
{
lean_object* v_res_772_; 
v_res_772_ = l_Std_DTreeMap_Raw_maxEntry_x21(v_00_u03b1_767_, v_00_u03b2_768_, v_cmp_769_, v_inst_770_, v_t_771_);
lean_dec(v_t_771_);
lean_dec_ref(v_inst_770_);
lean_dec_ref(v_cmp_769_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntryD___redArg(lean_object* v_t_773_, lean_object* v_fallback_774_){
_start:
{
lean_object* v___x_775_; 
v___x_775_ = l_Std_DTreeMap_Internal_Impl_maxEntryD___redArg(v_t_773_, v_fallback_774_);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntryD___redArg___boxed(lean_object* v_t_776_, lean_object* v_fallback_777_){
_start:
{
lean_object* v_res_778_; 
v_res_778_ = l_Std_DTreeMap_Raw_maxEntryD___redArg(v_t_776_, v_fallback_777_);
lean_dec_ref(v_fallback_777_);
lean_dec(v_t_776_);
return v_res_778_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntryD(lean_object* v_00_u03b1_779_, lean_object* v_00_u03b2_780_, lean_object* v_cmp_781_, lean_object* v_t_782_, lean_object* v_fallback_783_){
_start:
{
lean_object* v___x_784_; 
v___x_784_ = l_Std_DTreeMap_Internal_Impl_maxEntryD___redArg(v_t_782_, v_fallback_783_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxEntryD___boxed(lean_object* v_00_u03b1_785_, lean_object* v_00_u03b2_786_, lean_object* v_cmp_787_, lean_object* v_t_788_, lean_object* v_fallback_789_){
_start:
{
lean_object* v_res_790_; 
v_res_790_ = l_Std_DTreeMap_Raw_maxEntryD(v_00_u03b1_785_, v_00_u03b2_786_, v_cmp_787_, v_t_788_, v_fallback_789_);
lean_dec_ref(v_fallback_789_);
lean_dec(v_t_788_);
lean_dec_ref(v_cmp_787_);
return v_res_790_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x3f___redArg(lean_object* v_t_791_){
_start:
{
lean_object* v___x_792_; 
v___x_792_ = l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(v_t_791_);
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x3f___redArg___boxed(lean_object* v_t_793_){
_start:
{
lean_object* v_res_794_; 
v_res_794_ = l_Std_DTreeMap_Raw_minKey_x3f___redArg(v_t_793_);
lean_dec(v_t_793_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x3f(lean_object* v_00_u03b1_795_, lean_object* v_00_u03b2_796_, lean_object* v_cmp_797_, lean_object* v_t_798_){
_start:
{
lean_object* v___x_799_; 
v___x_799_ = l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(v_t_798_);
return v___x_799_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x3f___boxed(lean_object* v_00_u03b1_800_, lean_object* v_00_u03b2_801_, lean_object* v_cmp_802_, lean_object* v_t_803_){
_start:
{
lean_object* v_res_804_; 
v_res_804_ = l_Std_DTreeMap_Raw_minKey_x3f(v_00_u03b1_800_, v_00_u03b2_801_, v_cmp_802_, v_t_803_);
lean_dec(v_t_803_);
lean_dec_ref(v_cmp_802_);
return v_res_804_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKeyD___redArg(lean_object* v_t_805_, lean_object* v_fallback_806_){
_start:
{
lean_object* v___x_807_; 
v___x_807_ = l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(v_t_805_, v_fallback_806_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKeyD___redArg___boxed(lean_object* v_t_808_, lean_object* v_fallback_809_){
_start:
{
lean_object* v_res_810_; 
v_res_810_ = l_Std_DTreeMap_Raw_minKeyD___redArg(v_t_808_, v_fallback_809_);
lean_dec(v_fallback_809_);
lean_dec(v_t_808_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKeyD(lean_object* v_00_u03b1_811_, lean_object* v_00_u03b2_812_, lean_object* v_cmp_813_, lean_object* v_t_814_, lean_object* v_fallback_815_){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(v_t_814_, v_fallback_815_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKeyD___boxed(lean_object* v_00_u03b1_817_, lean_object* v_00_u03b2_818_, lean_object* v_cmp_819_, lean_object* v_t_820_, lean_object* v_fallback_821_){
_start:
{
lean_object* v_res_822_; 
v_res_822_ = l_Std_DTreeMap_Raw_minKeyD(v_00_u03b1_817_, v_00_u03b2_818_, v_cmp_819_, v_t_820_, v_fallback_821_);
lean_dec(v_fallback_821_);
lean_dec(v_t_820_);
lean_dec_ref(v_cmp_819_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x21___redArg(lean_object* v_inst_823_, lean_object* v_t_824_){
_start:
{
lean_object* v___x_825_; 
v___x_825_ = l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg(v_inst_823_, v_t_824_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x21___redArg___boxed(lean_object* v_inst_826_, lean_object* v_t_827_){
_start:
{
lean_object* v_res_828_; 
v_res_828_ = l_Std_DTreeMap_Raw_minKey_x21___redArg(v_inst_826_, v_t_827_);
lean_dec(v_t_827_);
lean_dec(v_inst_826_);
return v_res_828_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x21(lean_object* v_00_u03b1_829_, lean_object* v_00_u03b2_830_, lean_object* v_cmp_831_, lean_object* v_inst_832_, lean_object* v_t_833_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg(v_inst_832_, v_t_833_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_minKey_x21___boxed(lean_object* v_00_u03b1_835_, lean_object* v_00_u03b2_836_, lean_object* v_cmp_837_, lean_object* v_inst_838_, lean_object* v_t_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l_Std_DTreeMap_Raw_minKey_x21(v_00_u03b1_835_, v_00_u03b2_836_, v_cmp_837_, v_inst_838_, v_t_839_);
lean_dec(v_t_839_);
lean_dec(v_inst_838_);
lean_dec_ref(v_cmp_837_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x3f___redArg(lean_object* v_t_841_){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = l_Std_DTreeMap_Internal_Impl_maxKey_x3f___redArg(v_t_841_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x3f___redArg___boxed(lean_object* v_t_843_){
_start:
{
lean_object* v_res_844_; 
v_res_844_ = l_Std_DTreeMap_Raw_maxKey_x3f___redArg(v_t_843_);
lean_dec(v_t_843_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x3f(lean_object* v_00_u03b1_845_, lean_object* v_00_u03b2_846_, lean_object* v_cmp_847_, lean_object* v_t_848_){
_start:
{
lean_object* v___x_849_; 
v___x_849_ = l_Std_DTreeMap_Internal_Impl_maxKey_x3f___redArg(v_t_848_);
return v___x_849_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x3f___boxed(lean_object* v_00_u03b1_850_, lean_object* v_00_u03b2_851_, lean_object* v_cmp_852_, lean_object* v_t_853_){
_start:
{
lean_object* v_res_854_; 
v_res_854_ = l_Std_DTreeMap_Raw_maxKey_x3f(v_00_u03b1_850_, v_00_u03b2_851_, v_cmp_852_, v_t_853_);
lean_dec(v_t_853_);
lean_dec_ref(v_cmp_852_);
return v_res_854_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x21___redArg(lean_object* v_inst_855_, lean_object* v_t_856_){
_start:
{
lean_object* v___x_857_; 
v___x_857_ = l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg(v_inst_855_, v_t_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x21___redArg___boxed(lean_object* v_inst_858_, lean_object* v_t_859_){
_start:
{
lean_object* v_res_860_; 
v_res_860_ = l_Std_DTreeMap_Raw_maxKey_x21___redArg(v_inst_858_, v_t_859_);
lean_dec(v_t_859_);
lean_dec(v_inst_858_);
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x21(lean_object* v_00_u03b1_861_, lean_object* v_00_u03b2_862_, lean_object* v_cmp_863_, lean_object* v_inst_864_, lean_object* v_t_865_){
_start:
{
lean_object* v___x_866_; 
v___x_866_ = l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg(v_inst_864_, v_t_865_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKey_x21___boxed(lean_object* v_00_u03b1_867_, lean_object* v_00_u03b2_868_, lean_object* v_cmp_869_, lean_object* v_inst_870_, lean_object* v_t_871_){
_start:
{
lean_object* v_res_872_; 
v_res_872_ = l_Std_DTreeMap_Raw_maxKey_x21(v_00_u03b1_867_, v_00_u03b2_868_, v_cmp_869_, v_inst_870_, v_t_871_);
lean_dec(v_t_871_);
lean_dec(v_inst_870_);
lean_dec_ref(v_cmp_869_);
return v_res_872_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKeyD___redArg(lean_object* v_t_873_, lean_object* v_fallback_874_){
_start:
{
lean_object* v___x_875_; 
v___x_875_ = l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(v_t_873_, v_fallback_874_);
return v___x_875_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKeyD___redArg___boxed(lean_object* v_t_876_, lean_object* v_fallback_877_){
_start:
{
lean_object* v_res_878_; 
v_res_878_ = l_Std_DTreeMap_Raw_maxKeyD___redArg(v_t_876_, v_fallback_877_);
lean_dec(v_fallback_877_);
lean_dec(v_t_876_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKeyD(lean_object* v_00_u03b1_879_, lean_object* v_00_u03b2_880_, lean_object* v_cmp_881_, lean_object* v_t_882_, lean_object* v_fallback_883_){
_start:
{
lean_object* v___x_884_; 
v___x_884_ = l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(v_t_882_, v_fallback_883_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_maxKeyD___boxed(lean_object* v_00_u03b1_885_, lean_object* v_00_u03b2_886_, lean_object* v_cmp_887_, lean_object* v_t_888_, lean_object* v_fallback_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l_Std_DTreeMap_Raw_maxKeyD(v_00_u03b1_885_, v_00_u03b2_886_, v_cmp_887_, v_t_888_, v_fallback_889_);
lean_dec(v_fallback_889_);
lean_dec(v_t_888_);
lean_dec_ref(v_cmp_887_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x3f___redArg(lean_object* v_t_891_, lean_object* v_n_892_){
_start:
{
lean_object* v___x_893_; 
v___x_893_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f___redArg(v_t_891_, v_n_892_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x3f___redArg___boxed(lean_object* v_t_894_, lean_object* v_n_895_){
_start:
{
lean_object* v_res_896_; 
v_res_896_ = l_Std_DTreeMap_Raw_entryAtIdx_x3f___redArg(v_t_894_, v_n_895_);
lean_dec(v_t_894_);
return v_res_896_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x3f(lean_object* v_00_u03b1_897_, lean_object* v_00_u03b2_898_, lean_object* v_cmp_899_, lean_object* v_t_900_, lean_object* v_n_901_){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f___redArg(v_t_900_, v_n_901_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x3f___boxed(lean_object* v_00_u03b1_903_, lean_object* v_00_u03b2_904_, lean_object* v_cmp_905_, lean_object* v_t_906_, lean_object* v_n_907_){
_start:
{
lean_object* v_res_908_; 
v_res_908_ = l_Std_DTreeMap_Raw_entryAtIdx_x3f(v_00_u03b1_903_, v_00_u03b2_904_, v_cmp_905_, v_t_906_, v_n_907_);
lean_dec(v_t_906_);
lean_dec_ref(v_cmp_905_);
return v_res_908_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x21___redArg(lean_object* v_inst_909_, lean_object* v_t_910_, lean_object* v_n_911_){
_start:
{
lean_object* v___x_912_; 
v___x_912_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg(v_inst_909_, v_t_910_, v_n_911_);
return v___x_912_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x21___redArg___boxed(lean_object* v_inst_913_, lean_object* v_t_914_, lean_object* v_n_915_){
_start:
{
lean_object* v_res_916_; 
v_res_916_ = l_Std_DTreeMap_Raw_entryAtIdx_x21___redArg(v_inst_913_, v_t_914_, v_n_915_);
lean_dec(v_t_914_);
lean_dec_ref(v_inst_913_);
return v_res_916_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x21(lean_object* v_00_u03b1_917_, lean_object* v_00_u03b2_918_, lean_object* v_cmp_919_, lean_object* v_inst_920_, lean_object* v_t_921_, lean_object* v_n_922_){
_start:
{
lean_object* v___x_923_; 
v___x_923_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg(v_inst_920_, v_t_921_, v_n_922_);
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdx_x21___boxed(lean_object* v_00_u03b1_924_, lean_object* v_00_u03b2_925_, lean_object* v_cmp_926_, lean_object* v_inst_927_, lean_object* v_t_928_, lean_object* v_n_929_){
_start:
{
lean_object* v_res_930_; 
v_res_930_ = l_Std_DTreeMap_Raw_entryAtIdx_x21(v_00_u03b1_924_, v_00_u03b2_925_, v_cmp_926_, v_inst_927_, v_t_928_, v_n_929_);
lean_dec(v_t_928_);
lean_dec_ref(v_inst_927_);
lean_dec_ref(v_cmp_926_);
return v_res_930_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdxD___redArg(lean_object* v_t_931_, lean_object* v_n_932_, lean_object* v_fallback_933_){
_start:
{
lean_object* v___x_934_; 
v___x_934_ = l_Std_DTreeMap_Internal_Impl_entryAtIdxD___redArg(v_t_931_, v_n_932_, v_fallback_933_);
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdxD___redArg___boxed(lean_object* v_t_935_, lean_object* v_n_936_, lean_object* v_fallback_937_){
_start:
{
lean_object* v_res_938_; 
v_res_938_ = l_Std_DTreeMap_Raw_entryAtIdxD___redArg(v_t_935_, v_n_936_, v_fallback_937_);
lean_dec_ref(v_fallback_937_);
lean_dec(v_t_935_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdxD(lean_object* v_00_u03b1_939_, lean_object* v_00_u03b2_940_, lean_object* v_cmp_941_, lean_object* v_t_942_, lean_object* v_n_943_, lean_object* v_fallback_944_){
_start:
{
lean_object* v___x_945_; 
v___x_945_ = l_Std_DTreeMap_Internal_Impl_entryAtIdxD___redArg(v_t_942_, v_n_943_, v_fallback_944_);
return v___x_945_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_entryAtIdxD___boxed(lean_object* v_00_u03b1_946_, lean_object* v_00_u03b2_947_, lean_object* v_cmp_948_, lean_object* v_t_949_, lean_object* v_n_950_, lean_object* v_fallback_951_){
_start:
{
lean_object* v_res_952_; 
v_res_952_ = l_Std_DTreeMap_Raw_entryAtIdxD(v_00_u03b1_946_, v_00_u03b2_947_, v_cmp_948_, v_t_949_, v_n_950_, v_fallback_951_);
lean_dec_ref(v_fallback_951_);
lean_dec(v_t_949_);
lean_dec_ref(v_cmp_948_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x3f___redArg(lean_object* v_t_953_, lean_object* v_n_954_){
_start:
{
lean_object* v___x_955_; 
v___x_955_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f___redArg(v_t_953_, v_n_954_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x3f___redArg___boxed(lean_object* v_t_956_, lean_object* v_n_957_){
_start:
{
lean_object* v_res_958_; 
v_res_958_ = l_Std_DTreeMap_Raw_keyAtIdx_x3f___redArg(v_t_956_, v_n_957_);
lean_dec(v_t_956_);
return v_res_958_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x3f(lean_object* v_00_u03b1_959_, lean_object* v_00_u03b2_960_, lean_object* v_cmp_961_, lean_object* v_t_962_, lean_object* v_n_963_){
_start:
{
lean_object* v___x_964_; 
v___x_964_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f___redArg(v_t_962_, v_n_963_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x3f___boxed(lean_object* v_00_u03b1_965_, lean_object* v_00_u03b2_966_, lean_object* v_cmp_967_, lean_object* v_t_968_, lean_object* v_n_969_){
_start:
{
lean_object* v_res_970_; 
v_res_970_ = l_Std_DTreeMap_Raw_keyAtIdx_x3f(v_00_u03b1_965_, v_00_u03b2_966_, v_cmp_967_, v_t_968_, v_n_969_);
lean_dec(v_t_968_);
lean_dec_ref(v_cmp_967_);
return v_res_970_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x21___redArg(lean_object* v_inst_971_, lean_object* v_t_972_, lean_object* v_n_973_){
_start:
{
lean_object* v___x_974_; 
v___x_974_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg(v_inst_971_, v_t_972_, v_n_973_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x21___redArg___boxed(lean_object* v_inst_975_, lean_object* v_t_976_, lean_object* v_n_977_){
_start:
{
lean_object* v_res_978_; 
v_res_978_ = l_Std_DTreeMap_Raw_keyAtIdx_x21___redArg(v_inst_975_, v_t_976_, v_n_977_);
lean_dec(v_t_976_);
lean_dec(v_inst_975_);
return v_res_978_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x21(lean_object* v_00_u03b1_979_, lean_object* v_00_u03b2_980_, lean_object* v_cmp_981_, lean_object* v_inst_982_, lean_object* v_t_983_, lean_object* v_n_984_){
_start:
{
lean_object* v___x_985_; 
v___x_985_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg(v_inst_982_, v_t_983_, v_n_984_);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdx_x21___boxed(lean_object* v_00_u03b1_986_, lean_object* v_00_u03b2_987_, lean_object* v_cmp_988_, lean_object* v_inst_989_, lean_object* v_t_990_, lean_object* v_n_991_){
_start:
{
lean_object* v_res_992_; 
v_res_992_ = l_Std_DTreeMap_Raw_keyAtIdx_x21(v_00_u03b1_986_, v_00_u03b2_987_, v_cmp_988_, v_inst_989_, v_t_990_, v_n_991_);
lean_dec(v_t_990_);
lean_dec(v_inst_989_);
lean_dec_ref(v_cmp_988_);
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdxD___redArg(lean_object* v_t_993_, lean_object* v_n_994_, lean_object* v_fallback_995_){
_start:
{
lean_object* v___x_996_; 
v___x_996_ = l_Std_DTreeMap_Internal_Impl_keyAtIdxD___redArg(v_t_993_, v_n_994_, v_fallback_995_);
return v___x_996_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdxD___redArg___boxed(lean_object* v_t_997_, lean_object* v_n_998_, lean_object* v_fallback_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l_Std_DTreeMap_Raw_keyAtIdxD___redArg(v_t_997_, v_n_998_, v_fallback_999_);
lean_dec(v_fallback_999_);
lean_dec(v_t_997_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdxD(lean_object* v_00_u03b1_1001_, lean_object* v_00_u03b2_1002_, lean_object* v_cmp_1003_, lean_object* v_t_1004_, lean_object* v_n_1005_, lean_object* v_fallback_1006_){
_start:
{
lean_object* v___x_1007_; 
v___x_1007_ = l_Std_DTreeMap_Internal_Impl_keyAtIdxD___redArg(v_t_1004_, v_n_1005_, v_fallback_1006_);
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keyAtIdxD___boxed(lean_object* v_00_u03b1_1008_, lean_object* v_00_u03b2_1009_, lean_object* v_cmp_1010_, lean_object* v_t_1011_, lean_object* v_n_1012_, lean_object* v_fallback_1013_){
_start:
{
lean_object* v_res_1014_; 
v_res_1014_ = l_Std_DTreeMap_Raw_keyAtIdxD(v_00_u03b1_1008_, v_00_u03b2_1009_, v_cmp_1010_, v_t_1011_, v_n_1012_, v_fallback_1013_);
lean_dec(v_fallback_1013_);
lean_dec(v_t_1011_);
lean_dec_ref(v_cmp_1010_);
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x3f___redArg(lean_object* v_cmp_1015_, lean_object* v_t_1016_, lean_object* v_k_1017_){
_start:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1018_ = lean_box(0);
v___x_1019_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_cmp_1015_, v_k_1017_, v___x_1018_, v_t_1016_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x3f(lean_object* v_00_u03b1_1020_, lean_object* v_00_u03b2_1021_, lean_object* v_cmp_1022_, lean_object* v_t_1023_, lean_object* v_k_1024_){
_start:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1025_ = lean_box(0);
v___x_1026_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_cmp_1022_, v_k_1024_, v___x_1025_, v_t_1023_);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x3f___redArg(lean_object* v_cmp_1027_, lean_object* v_t_1028_, lean_object* v_k_1029_){
_start:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; 
v___x_1030_ = lean_box(0);
v___x_1031_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_cmp_1027_, v_k_1029_, v___x_1030_, v_t_1028_);
return v___x_1031_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x3f(lean_object* v_00_u03b1_1032_, lean_object* v_00_u03b2_1033_, lean_object* v_cmp_1034_, lean_object* v_t_1035_, lean_object* v_k_1036_){
_start:
{
lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1037_ = lean_box(0);
v___x_1038_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_cmp_1034_, v_k_1036_, v___x_1037_, v_t_1035_);
return v___x_1038_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x3f___redArg(lean_object* v_cmp_1039_, lean_object* v_t_1040_, lean_object* v_k_1041_){
_start:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1042_ = lean_box(0);
v___x_1043_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_cmp_1039_, v_k_1041_, v___x_1042_, v_t_1040_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x3f(lean_object* v_00_u03b1_1044_, lean_object* v_00_u03b2_1045_, lean_object* v_cmp_1046_, lean_object* v_t_1047_, lean_object* v_k_1048_){
_start:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1049_ = lean_box(0);
v___x_1050_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_cmp_1046_, v_k_1048_, v___x_1049_, v_t_1047_);
return v___x_1050_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x3f___redArg(lean_object* v_cmp_1051_, lean_object* v_t_1052_, lean_object* v_k_1053_){
_start:
{
lean_object* v___x_1054_; lean_object* v___x_1055_; 
v___x_1054_ = lean_box(0);
v___x_1055_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_cmp_1051_, v_k_1053_, v___x_1054_, v_t_1052_);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x3f(lean_object* v_00_u03b1_1056_, lean_object* v_00_u03b2_1057_, lean_object* v_cmp_1058_, lean_object* v_t_1059_, lean_object* v_k_1060_){
_start:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1061_ = lean_box(0);
v___x_1062_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_cmp_1058_, v_k_1060_, v___x_1061_, v_t_1059_);
return v___x_1062_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1066_ = ((lean_object*)(l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__2));
v___x_1067_ = lean_unsigned_to_nat(14u);
v___x_1068_ = lean_unsigned_to_nat(22u);
v___x_1069_ = ((lean_object*)(l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__1));
v___x_1070_ = ((lean_object*)(l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__0));
v___x_1071_ = l_mkPanicMessageWithDecl(v___x_1070_, v___x_1069_, v___x_1068_, v___x_1067_, v___x_1066_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21___redArg(lean_object* v_cmp_1072_, lean_object* v_inst_1073_, lean_object* v_t_1074_, lean_object* v_k_1075_){
_start:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1076_ = lean_box(0);
v___x_1077_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_cmp_1072_, v_k_1075_, v___x_1076_, v_t_1074_);
if (!lean_is_scalar(v___x_1077_))
{
lean_object* v_val_1080_; 
v_val_1080_ = lean_ctor_get(v___x_1077_, 0);
lean_inc(v_val_1080_);
lean_dec_ref_known(v___x_1077_, 1);
return v_val_1080_;
}
else
{
lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___x_1078_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1079_ = l_panic___redArg(v_inst_1073_, v___x_1078_);
return v___x_1079_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___boxed(lean_object* v_cmp_1081_, lean_object* v_inst_1082_, lean_object* v_t_1083_, lean_object* v_k_1084_){
_start:
{
lean_object* v_res_1085_; 
v_res_1085_ = l_Std_DTreeMap_Raw_getEntryGE_x21___redArg(v_cmp_1081_, v_inst_1082_, v_t_1083_, v_k_1084_);
lean_dec_ref(v_inst_1082_);
return v_res_1085_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21(lean_object* v_00_u03b1_1086_, lean_object* v_00_u03b2_1087_, lean_object* v_cmp_1088_, lean_object* v_inst_1089_, lean_object* v_t_1090_, lean_object* v_k_1091_){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; 
v___x_1092_ = lean_box(0);
v___x_1093_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_cmp_1088_, v_k_1091_, v___x_1092_, v_t_1090_);
if (!lean_is_scalar(v___x_1093_))
{
lean_object* v_val_1096_; 
v_val_1096_ = lean_ctor_get(v___x_1093_, 0);
lean_inc(v_val_1096_);
lean_dec_ref_known(v___x_1093_, 1);
return v_val_1096_;
}
else
{
lean_object* v___x_1094_; lean_object* v___x_1095_; 
v___x_1094_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1095_ = l_panic___redArg(v_inst_1089_, v___x_1094_);
return v___x_1095_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGE_x21___boxed(lean_object* v_00_u03b1_1097_, lean_object* v_00_u03b2_1098_, lean_object* v_cmp_1099_, lean_object* v_inst_1100_, lean_object* v_t_1101_, lean_object* v_k_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l_Std_DTreeMap_Raw_getEntryGE_x21(v_00_u03b1_1097_, v_00_u03b2_1098_, v_cmp_1099_, v_inst_1100_, v_t_1101_, v_k_1102_);
lean_dec_ref(v_inst_1100_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x21___redArg(lean_object* v_cmp_1104_, lean_object* v_inst_1105_, lean_object* v_t_1106_, lean_object* v_k_1107_){
_start:
{
lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1108_ = lean_box(0);
v___x_1109_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_cmp_1104_, v_k_1107_, v___x_1108_, v_t_1106_);
if (!lean_is_scalar(v___x_1109_))
{
lean_object* v_val_1112_; 
v_val_1112_ = lean_ctor_get(v___x_1109_, 0);
lean_inc(v_val_1112_);
lean_dec_ref_known(v___x_1109_, 1);
return v_val_1112_;
}
else
{
lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1110_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1111_ = l_panic___redArg(v_inst_1105_, v___x_1110_);
return v___x_1111_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x21___redArg___boxed(lean_object* v_cmp_1113_, lean_object* v_inst_1114_, lean_object* v_t_1115_, lean_object* v_k_1116_){
_start:
{
lean_object* v_res_1117_; 
v_res_1117_ = l_Std_DTreeMap_Raw_getEntryGT_x21___redArg(v_cmp_1113_, v_inst_1114_, v_t_1115_, v_k_1116_);
lean_dec_ref(v_inst_1114_);
return v_res_1117_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x21(lean_object* v_00_u03b1_1118_, lean_object* v_00_u03b2_1119_, lean_object* v_cmp_1120_, lean_object* v_inst_1121_, lean_object* v_t_1122_, lean_object* v_k_1123_){
_start:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1124_ = lean_box(0);
v___x_1125_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_cmp_1120_, v_k_1123_, v___x_1124_, v_t_1122_);
if (!lean_is_scalar(v___x_1125_))
{
lean_object* v_val_1128_; 
v_val_1128_ = lean_ctor_get(v___x_1125_, 0);
lean_inc(v_val_1128_);
lean_dec_ref_known(v___x_1125_, 1);
return v_val_1128_;
}
else
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1126_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1127_ = l_panic___redArg(v_inst_1121_, v___x_1126_);
return v___x_1127_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGT_x21___boxed(lean_object* v_00_u03b1_1129_, lean_object* v_00_u03b2_1130_, lean_object* v_cmp_1131_, lean_object* v_inst_1132_, lean_object* v_t_1133_, lean_object* v_k_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_Std_DTreeMap_Raw_getEntryGT_x21(v_00_u03b1_1129_, v_00_u03b2_1130_, v_cmp_1131_, v_inst_1132_, v_t_1133_, v_k_1134_);
lean_dec_ref(v_inst_1132_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x21___redArg(lean_object* v_cmp_1136_, lean_object* v_inst_1137_, lean_object* v_t_1138_, lean_object* v_k_1139_){
_start:
{
lean_object* v___x_1140_; lean_object* v___x_1141_; 
v___x_1140_ = lean_box(0);
v___x_1141_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_cmp_1136_, v_k_1139_, v___x_1140_, v_t_1138_);
if (!lean_is_scalar(v___x_1141_))
{
lean_object* v_val_1144_; 
v_val_1144_ = lean_ctor_get(v___x_1141_, 0);
lean_inc(v_val_1144_);
lean_dec_ref_known(v___x_1141_, 1);
return v_val_1144_;
}
else
{
lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___x_1142_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1143_ = l_panic___redArg(v_inst_1137_, v___x_1142_);
return v___x_1143_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x21___redArg___boxed(lean_object* v_cmp_1145_, lean_object* v_inst_1146_, lean_object* v_t_1147_, lean_object* v_k_1148_){
_start:
{
lean_object* v_res_1149_; 
v_res_1149_ = l_Std_DTreeMap_Raw_getEntryLE_x21___redArg(v_cmp_1145_, v_inst_1146_, v_t_1147_, v_k_1148_);
lean_dec_ref(v_inst_1146_);
return v_res_1149_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x21(lean_object* v_00_u03b1_1150_, lean_object* v_00_u03b2_1151_, lean_object* v_cmp_1152_, lean_object* v_inst_1153_, lean_object* v_t_1154_, lean_object* v_k_1155_){
_start:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1156_ = lean_box(0);
v___x_1157_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_cmp_1152_, v_k_1155_, v___x_1156_, v_t_1154_);
if (!lean_is_scalar(v___x_1157_))
{
lean_object* v_val_1160_; 
v_val_1160_ = lean_ctor_get(v___x_1157_, 0);
lean_inc(v_val_1160_);
lean_dec_ref_known(v___x_1157_, 1);
return v_val_1160_;
}
else
{
lean_object* v___x_1158_; lean_object* v___x_1159_; 
v___x_1158_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1159_ = l_panic___redArg(v_inst_1153_, v___x_1158_);
return v___x_1159_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLE_x21___boxed(lean_object* v_00_u03b1_1161_, lean_object* v_00_u03b2_1162_, lean_object* v_cmp_1163_, lean_object* v_inst_1164_, lean_object* v_t_1165_, lean_object* v_k_1166_){
_start:
{
lean_object* v_res_1167_; 
v_res_1167_ = l_Std_DTreeMap_Raw_getEntryLE_x21(v_00_u03b1_1161_, v_00_u03b2_1162_, v_cmp_1163_, v_inst_1164_, v_t_1165_, v_k_1166_);
lean_dec_ref(v_inst_1164_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x21___redArg(lean_object* v_cmp_1168_, lean_object* v_inst_1169_, lean_object* v_t_1170_, lean_object* v_k_1171_){
_start:
{
lean_object* v___x_1172_; lean_object* v___x_1173_; 
v___x_1172_ = lean_box(0);
v___x_1173_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_cmp_1168_, v_k_1171_, v___x_1172_, v_t_1170_);
if (!lean_is_scalar(v___x_1173_))
{
lean_object* v_val_1176_; 
v_val_1176_ = lean_ctor_get(v___x_1173_, 0);
lean_inc(v_val_1176_);
lean_dec_ref_known(v___x_1173_, 1);
return v_val_1176_;
}
else
{
lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1174_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1175_ = l_panic___redArg(v_inst_1169_, v___x_1174_);
return v___x_1175_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x21___redArg___boxed(lean_object* v_cmp_1177_, lean_object* v_inst_1178_, lean_object* v_t_1179_, lean_object* v_k_1180_){
_start:
{
lean_object* v_res_1181_; 
v_res_1181_ = l_Std_DTreeMap_Raw_getEntryLT_x21___redArg(v_cmp_1177_, v_inst_1178_, v_t_1179_, v_k_1180_);
lean_dec_ref(v_inst_1178_);
return v_res_1181_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x21(lean_object* v_00_u03b1_1182_, lean_object* v_00_u03b2_1183_, lean_object* v_cmp_1184_, lean_object* v_inst_1185_, lean_object* v_t_1186_, lean_object* v_k_1187_){
_start:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1188_ = lean_box(0);
v___x_1189_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_cmp_1184_, v_k_1187_, v___x_1188_, v_t_1186_);
if (!lean_is_scalar(v___x_1189_))
{
lean_object* v_val_1192_; 
v_val_1192_ = lean_ctor_get(v___x_1189_, 0);
lean_inc(v_val_1192_);
lean_dec_ref_known(v___x_1189_, 1);
return v_val_1192_;
}
else
{
lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1190_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1191_ = l_panic___redArg(v_inst_1185_, v___x_1190_);
return v___x_1191_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLT_x21___boxed(lean_object* v_00_u03b1_1193_, lean_object* v_00_u03b2_1194_, lean_object* v_cmp_1195_, lean_object* v_inst_1196_, lean_object* v_t_1197_, lean_object* v_k_1198_){
_start:
{
lean_object* v_res_1199_; 
v_res_1199_ = l_Std_DTreeMap_Raw_getEntryLT_x21(v_00_u03b1_1193_, v_00_u03b2_1194_, v_cmp_1195_, v_inst_1196_, v_t_1197_, v_k_1198_);
lean_dec_ref(v_inst_1196_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGED___redArg(lean_object* v_cmp_1200_, lean_object* v_t_1201_, lean_object* v_k_1202_, lean_object* v_fallback_1203_){
_start:
{
lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___x_1204_ = lean_box(0);
v___x_1205_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_cmp_1200_, v_k_1202_, v___x_1204_, v_t_1201_);
if (!lean_is_scalar(v___x_1205_))
{
lean_object* v_val_1206_; 
v_val_1206_ = lean_ctor_get(v___x_1205_, 0);
lean_inc(v_val_1206_);
lean_dec_ref_known(v___x_1205_, 1);
return v_val_1206_;
}
else
{
lean_inc_ref(v_fallback_1203_);
return v_fallback_1203_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGED___redArg___boxed(lean_object* v_cmp_1207_, lean_object* v_t_1208_, lean_object* v_k_1209_, lean_object* v_fallback_1210_){
_start:
{
lean_object* v_res_1211_; 
v_res_1211_ = l_Std_DTreeMap_Raw_getEntryGED___redArg(v_cmp_1207_, v_t_1208_, v_k_1209_, v_fallback_1210_);
lean_dec_ref(v_fallback_1210_);
return v_res_1211_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGED(lean_object* v_00_u03b1_1212_, lean_object* v_00_u03b2_1213_, lean_object* v_cmp_1214_, lean_object* v_t_1215_, lean_object* v_k_1216_, lean_object* v_fallback_1217_){
_start:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1218_ = lean_box(0);
v___x_1219_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_cmp_1214_, v_k_1216_, v___x_1218_, v_t_1215_);
if (!lean_is_scalar(v___x_1219_))
{
lean_object* v_val_1220_; 
v_val_1220_ = lean_ctor_get(v___x_1219_, 0);
lean_inc(v_val_1220_);
lean_dec_ref_known(v___x_1219_, 1);
return v_val_1220_;
}
else
{
lean_inc_ref(v_fallback_1217_);
return v_fallback_1217_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGED___boxed(lean_object* v_00_u03b1_1221_, lean_object* v_00_u03b2_1222_, lean_object* v_cmp_1223_, lean_object* v_t_1224_, lean_object* v_k_1225_, lean_object* v_fallback_1226_){
_start:
{
lean_object* v_res_1227_; 
v_res_1227_ = l_Std_DTreeMap_Raw_getEntryGED(v_00_u03b1_1221_, v_00_u03b2_1222_, v_cmp_1223_, v_t_1224_, v_k_1225_, v_fallback_1226_);
lean_dec_ref(v_fallback_1226_);
return v_res_1227_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGTD___redArg(lean_object* v_cmp_1228_, lean_object* v_t_1229_, lean_object* v_k_1230_, lean_object* v_fallback_1231_){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1232_ = lean_box(0);
v___x_1233_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_cmp_1228_, v_k_1230_, v___x_1232_, v_t_1229_);
if (!lean_is_scalar(v___x_1233_))
{
lean_object* v_val_1234_; 
v_val_1234_ = lean_ctor_get(v___x_1233_, 0);
lean_inc(v_val_1234_);
lean_dec_ref_known(v___x_1233_, 1);
return v_val_1234_;
}
else
{
lean_inc_ref(v_fallback_1231_);
return v_fallback_1231_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGTD___redArg___boxed(lean_object* v_cmp_1235_, lean_object* v_t_1236_, lean_object* v_k_1237_, lean_object* v_fallback_1238_){
_start:
{
lean_object* v_res_1239_; 
v_res_1239_ = l_Std_DTreeMap_Raw_getEntryGTD___redArg(v_cmp_1235_, v_t_1236_, v_k_1237_, v_fallback_1238_);
lean_dec_ref(v_fallback_1238_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGTD(lean_object* v_00_u03b1_1240_, lean_object* v_00_u03b2_1241_, lean_object* v_cmp_1242_, lean_object* v_t_1243_, lean_object* v_k_1244_, lean_object* v_fallback_1245_){
_start:
{
lean_object* v___x_1246_; lean_object* v___x_1247_; 
v___x_1246_ = lean_box(0);
v___x_1247_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_cmp_1242_, v_k_1244_, v___x_1246_, v_t_1243_);
if (!lean_is_scalar(v___x_1247_))
{
lean_object* v_val_1248_; 
v_val_1248_ = lean_ctor_get(v___x_1247_, 0);
lean_inc(v_val_1248_);
lean_dec_ref_known(v___x_1247_, 1);
return v_val_1248_;
}
else
{
lean_inc_ref(v_fallback_1245_);
return v_fallback_1245_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryGTD___boxed(lean_object* v_00_u03b1_1249_, lean_object* v_00_u03b2_1250_, lean_object* v_cmp_1251_, lean_object* v_t_1252_, lean_object* v_k_1253_, lean_object* v_fallback_1254_){
_start:
{
lean_object* v_res_1255_; 
v_res_1255_ = l_Std_DTreeMap_Raw_getEntryGTD(v_00_u03b1_1249_, v_00_u03b2_1250_, v_cmp_1251_, v_t_1252_, v_k_1253_, v_fallback_1254_);
lean_dec_ref(v_fallback_1254_);
return v_res_1255_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLED___redArg(lean_object* v_cmp_1256_, lean_object* v_t_1257_, lean_object* v_k_1258_, lean_object* v_fallback_1259_){
_start:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; 
v___x_1260_ = lean_box(0);
v___x_1261_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_cmp_1256_, v_k_1258_, v___x_1260_, v_t_1257_);
if (!lean_is_scalar(v___x_1261_))
{
lean_object* v_val_1262_; 
v_val_1262_ = lean_ctor_get(v___x_1261_, 0);
lean_inc(v_val_1262_);
lean_dec_ref_known(v___x_1261_, 1);
return v_val_1262_;
}
else
{
lean_inc_ref(v_fallback_1259_);
return v_fallback_1259_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLED___redArg___boxed(lean_object* v_cmp_1263_, lean_object* v_t_1264_, lean_object* v_k_1265_, lean_object* v_fallback_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_Std_DTreeMap_Raw_getEntryLED___redArg(v_cmp_1263_, v_t_1264_, v_k_1265_, v_fallback_1266_);
lean_dec_ref(v_fallback_1266_);
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLED(lean_object* v_00_u03b1_1268_, lean_object* v_00_u03b2_1269_, lean_object* v_cmp_1270_, lean_object* v_t_1271_, lean_object* v_k_1272_, lean_object* v_fallback_1273_){
_start:
{
lean_object* v___x_1274_; lean_object* v___x_1275_; 
v___x_1274_ = lean_box(0);
v___x_1275_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_cmp_1270_, v_k_1272_, v___x_1274_, v_t_1271_);
if (!lean_is_scalar(v___x_1275_))
{
lean_object* v_val_1276_; 
v_val_1276_ = lean_ctor_get(v___x_1275_, 0);
lean_inc(v_val_1276_);
lean_dec_ref_known(v___x_1275_, 1);
return v_val_1276_;
}
else
{
lean_inc_ref(v_fallback_1273_);
return v_fallback_1273_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLED___boxed(lean_object* v_00_u03b1_1277_, lean_object* v_00_u03b2_1278_, lean_object* v_cmp_1279_, lean_object* v_t_1280_, lean_object* v_k_1281_, lean_object* v_fallback_1282_){
_start:
{
lean_object* v_res_1283_; 
v_res_1283_ = l_Std_DTreeMap_Raw_getEntryLED(v_00_u03b1_1277_, v_00_u03b2_1278_, v_cmp_1279_, v_t_1280_, v_k_1281_, v_fallback_1282_);
lean_dec_ref(v_fallback_1282_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLTD___redArg(lean_object* v_cmp_1284_, lean_object* v_t_1285_, lean_object* v_k_1286_, lean_object* v_fallback_1287_){
_start:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; 
v___x_1288_ = lean_box(0);
v___x_1289_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_cmp_1284_, v_k_1286_, v___x_1288_, v_t_1285_);
if (!lean_is_scalar(v___x_1289_))
{
lean_object* v_val_1290_; 
v_val_1290_ = lean_ctor_get(v___x_1289_, 0);
lean_inc(v_val_1290_);
lean_dec_ref_known(v___x_1289_, 1);
return v_val_1290_;
}
else
{
lean_inc_ref(v_fallback_1287_);
return v_fallback_1287_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLTD___redArg___boxed(lean_object* v_cmp_1291_, lean_object* v_t_1292_, lean_object* v_k_1293_, lean_object* v_fallback_1294_){
_start:
{
lean_object* v_res_1295_; 
v_res_1295_ = l_Std_DTreeMap_Raw_getEntryLTD___redArg(v_cmp_1291_, v_t_1292_, v_k_1293_, v_fallback_1294_);
lean_dec_ref(v_fallback_1294_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLTD(lean_object* v_00_u03b1_1296_, lean_object* v_00_u03b2_1297_, lean_object* v_cmp_1298_, lean_object* v_t_1299_, lean_object* v_k_1300_, lean_object* v_fallback_1301_){
_start:
{
lean_object* v___x_1302_; lean_object* v___x_1303_; 
v___x_1302_ = lean_box(0);
v___x_1303_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_cmp_1298_, v_k_1300_, v___x_1302_, v_t_1299_);
if (!lean_is_scalar(v___x_1303_))
{
lean_object* v_val_1304_; 
v_val_1304_ = lean_ctor_get(v___x_1303_, 0);
lean_inc(v_val_1304_);
lean_dec_ref_known(v___x_1303_, 1);
return v_val_1304_;
}
else
{
lean_inc_ref(v_fallback_1301_);
return v_fallback_1301_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getEntryLTD___boxed(lean_object* v_00_u03b1_1305_, lean_object* v_00_u03b2_1306_, lean_object* v_cmp_1307_, lean_object* v_t_1308_, lean_object* v_k_1309_, lean_object* v_fallback_1310_){
_start:
{
lean_object* v_res_1311_; 
v_res_1311_ = l_Std_DTreeMap_Raw_getEntryLTD(v_00_u03b1_1305_, v_00_u03b2_1306_, v_cmp_1307_, v_t_1308_, v_k_1309_, v_fallback_1310_);
lean_dec_ref(v_fallback_1310_);
return v_res_1311_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x3f___redArg(lean_object* v_cmp_1312_, lean_object* v_t_1313_, lean_object* v_k_1314_){
_start:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1315_ = lean_box(0);
v___x_1316_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_cmp_1312_, v_k_1314_, v___x_1315_, v_t_1313_);
return v___x_1316_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x3f(lean_object* v_00_u03b1_1317_, lean_object* v_00_u03b2_1318_, lean_object* v_cmp_1319_, lean_object* v_t_1320_, lean_object* v_k_1321_){
_start:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; 
v___x_1322_ = lean_box(0);
v___x_1323_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_cmp_1319_, v_k_1321_, v___x_1322_, v_t_1320_);
return v___x_1323_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x3f___redArg(lean_object* v_cmp_1324_, lean_object* v_t_1325_, lean_object* v_k_1326_){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1327_ = lean_box(0);
v___x_1328_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_cmp_1324_, v_k_1326_, v___x_1327_, v_t_1325_);
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x3f(lean_object* v_00_u03b1_1329_, lean_object* v_00_u03b2_1330_, lean_object* v_cmp_1331_, lean_object* v_t_1332_, lean_object* v_k_1333_){
_start:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; 
v___x_1334_ = lean_box(0);
v___x_1335_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_cmp_1331_, v_k_1333_, v___x_1334_, v_t_1332_);
return v___x_1335_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x3f___redArg(lean_object* v_cmp_1336_, lean_object* v_t_1337_, lean_object* v_k_1338_){
_start:
{
lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1339_ = lean_box(0);
v___x_1340_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_cmp_1336_, v_k_1338_, v___x_1339_, v_t_1337_);
return v___x_1340_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x3f(lean_object* v_00_u03b1_1341_, lean_object* v_00_u03b2_1342_, lean_object* v_cmp_1343_, lean_object* v_t_1344_, lean_object* v_k_1345_){
_start:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; 
v___x_1346_ = lean_box(0);
v___x_1347_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_cmp_1343_, v_k_1345_, v___x_1346_, v_t_1344_);
return v___x_1347_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x3f___redArg(lean_object* v_cmp_1348_, lean_object* v_t_1349_, lean_object* v_k_1350_){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; 
v___x_1351_ = lean_box(0);
v___x_1352_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_cmp_1348_, v_k_1350_, v___x_1351_, v_t_1349_);
return v___x_1352_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x3f(lean_object* v_00_u03b1_1353_, lean_object* v_00_u03b2_1354_, lean_object* v_cmp_1355_, lean_object* v_t_1356_, lean_object* v_k_1357_){
_start:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1358_ = lean_box(0);
v___x_1359_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_cmp_1355_, v_k_1357_, v___x_1358_, v_t_1356_);
return v___x_1359_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x21___redArg(lean_object* v_cmp_1360_, lean_object* v_inst_1361_, lean_object* v_t_1362_, lean_object* v_k_1363_){
_start:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1364_ = lean_box(0);
v___x_1365_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_cmp_1360_, v_k_1363_, v___x_1364_, v_t_1362_);
if (!lean_is_scalar(v___x_1365_))
{
lean_object* v_val_1368_; 
v_val_1368_ = lean_ctor_get(v___x_1365_, 0);
lean_inc(v_val_1368_);
lean_dec_ref_known(v___x_1365_, 1);
return v_val_1368_;
}
else
{
lean_object* v___x_1366_; lean_object* v___x_1367_; 
v___x_1366_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1367_ = l_panic___redArg(v_inst_1361_, v___x_1366_);
return v___x_1367_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x21___redArg___boxed(lean_object* v_cmp_1369_, lean_object* v_inst_1370_, lean_object* v_t_1371_, lean_object* v_k_1372_){
_start:
{
lean_object* v_res_1373_; 
v_res_1373_ = l_Std_DTreeMap_Raw_getKeyGE_x21___redArg(v_cmp_1369_, v_inst_1370_, v_t_1371_, v_k_1372_);
lean_dec(v_inst_1370_);
return v_res_1373_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x21(lean_object* v_00_u03b1_1374_, lean_object* v_00_u03b2_1375_, lean_object* v_cmp_1376_, lean_object* v_inst_1377_, lean_object* v_t_1378_, lean_object* v_k_1379_){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; 
v___x_1380_ = lean_box(0);
v___x_1381_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_cmp_1376_, v_k_1379_, v___x_1380_, v_t_1378_);
if (!lean_is_scalar(v___x_1381_))
{
lean_object* v_val_1384_; 
v_val_1384_ = lean_ctor_get(v___x_1381_, 0);
lean_inc(v_val_1384_);
lean_dec_ref_known(v___x_1381_, 1);
return v_val_1384_;
}
else
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1382_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1383_ = l_panic___redArg(v_inst_1377_, v___x_1382_);
return v___x_1383_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGE_x21___boxed(lean_object* v_00_u03b1_1385_, lean_object* v_00_u03b2_1386_, lean_object* v_cmp_1387_, lean_object* v_inst_1388_, lean_object* v_t_1389_, lean_object* v_k_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_Std_DTreeMap_Raw_getKeyGE_x21(v_00_u03b1_1385_, v_00_u03b2_1386_, v_cmp_1387_, v_inst_1388_, v_t_1389_, v_k_1390_);
lean_dec(v_inst_1388_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x21___redArg(lean_object* v_cmp_1392_, lean_object* v_inst_1393_, lean_object* v_t_1394_, lean_object* v_k_1395_){
_start:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; 
v___x_1396_ = lean_box(0);
v___x_1397_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_cmp_1392_, v_k_1395_, v___x_1396_, v_t_1394_);
if (!lean_is_scalar(v___x_1397_))
{
lean_object* v_val_1400_; 
v_val_1400_ = lean_ctor_get(v___x_1397_, 0);
lean_inc(v_val_1400_);
lean_dec_ref_known(v___x_1397_, 1);
return v_val_1400_;
}
else
{
lean_object* v___x_1398_; lean_object* v___x_1399_; 
v___x_1398_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1399_ = l_panic___redArg(v_inst_1393_, v___x_1398_);
return v___x_1399_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x21___redArg___boxed(lean_object* v_cmp_1401_, lean_object* v_inst_1402_, lean_object* v_t_1403_, lean_object* v_k_1404_){
_start:
{
lean_object* v_res_1405_; 
v_res_1405_ = l_Std_DTreeMap_Raw_getKeyGT_x21___redArg(v_cmp_1401_, v_inst_1402_, v_t_1403_, v_k_1404_);
lean_dec(v_inst_1402_);
return v_res_1405_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x21(lean_object* v_00_u03b1_1406_, lean_object* v_00_u03b2_1407_, lean_object* v_cmp_1408_, lean_object* v_inst_1409_, lean_object* v_t_1410_, lean_object* v_k_1411_){
_start:
{
lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1412_ = lean_box(0);
v___x_1413_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_cmp_1408_, v_k_1411_, v___x_1412_, v_t_1410_);
if (!lean_is_scalar(v___x_1413_))
{
lean_object* v_val_1416_; 
v_val_1416_ = lean_ctor_get(v___x_1413_, 0);
lean_inc(v_val_1416_);
lean_dec_ref_known(v___x_1413_, 1);
return v_val_1416_;
}
else
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1414_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1415_ = l_panic___redArg(v_inst_1409_, v___x_1414_);
return v___x_1415_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGT_x21___boxed(lean_object* v_00_u03b1_1417_, lean_object* v_00_u03b2_1418_, lean_object* v_cmp_1419_, lean_object* v_inst_1420_, lean_object* v_t_1421_, lean_object* v_k_1422_){
_start:
{
lean_object* v_res_1423_; 
v_res_1423_ = l_Std_DTreeMap_Raw_getKeyGT_x21(v_00_u03b1_1417_, v_00_u03b2_1418_, v_cmp_1419_, v_inst_1420_, v_t_1421_, v_k_1422_);
lean_dec(v_inst_1420_);
return v_res_1423_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x21___redArg(lean_object* v_cmp_1424_, lean_object* v_inst_1425_, lean_object* v_t_1426_, lean_object* v_k_1427_){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1428_ = lean_box(0);
v___x_1429_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_cmp_1424_, v_k_1427_, v___x_1428_, v_t_1426_);
if (!lean_is_scalar(v___x_1429_))
{
lean_object* v_val_1432_; 
v_val_1432_ = lean_ctor_get(v___x_1429_, 0);
lean_inc(v_val_1432_);
lean_dec_ref_known(v___x_1429_, 1);
return v_val_1432_;
}
else
{
lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1430_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1431_ = l_panic___redArg(v_inst_1425_, v___x_1430_);
return v___x_1431_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x21___redArg___boxed(lean_object* v_cmp_1433_, lean_object* v_inst_1434_, lean_object* v_t_1435_, lean_object* v_k_1436_){
_start:
{
lean_object* v_res_1437_; 
v_res_1437_ = l_Std_DTreeMap_Raw_getKeyLE_x21___redArg(v_cmp_1433_, v_inst_1434_, v_t_1435_, v_k_1436_);
lean_dec(v_inst_1434_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x21(lean_object* v_00_u03b1_1438_, lean_object* v_00_u03b2_1439_, lean_object* v_cmp_1440_, lean_object* v_inst_1441_, lean_object* v_t_1442_, lean_object* v_k_1443_){
_start:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; 
v___x_1444_ = lean_box(0);
v___x_1445_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_cmp_1440_, v_k_1443_, v___x_1444_, v_t_1442_);
if (!lean_is_scalar(v___x_1445_))
{
lean_object* v_val_1448_; 
v_val_1448_ = lean_ctor_get(v___x_1445_, 0);
lean_inc(v_val_1448_);
lean_dec_ref_known(v___x_1445_, 1);
return v_val_1448_;
}
else
{
lean_object* v___x_1446_; lean_object* v___x_1447_; 
v___x_1446_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1447_ = l_panic___redArg(v_inst_1441_, v___x_1446_);
return v___x_1447_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLE_x21___boxed(lean_object* v_00_u03b1_1449_, lean_object* v_00_u03b2_1450_, lean_object* v_cmp_1451_, lean_object* v_inst_1452_, lean_object* v_t_1453_, lean_object* v_k_1454_){
_start:
{
lean_object* v_res_1455_; 
v_res_1455_ = l_Std_DTreeMap_Raw_getKeyLE_x21(v_00_u03b1_1449_, v_00_u03b2_1450_, v_cmp_1451_, v_inst_1452_, v_t_1453_, v_k_1454_);
lean_dec(v_inst_1452_);
return v_res_1455_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x21___redArg(lean_object* v_cmp_1456_, lean_object* v_inst_1457_, lean_object* v_t_1458_, lean_object* v_k_1459_){
_start:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; 
v___x_1460_ = lean_box(0);
v___x_1461_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_cmp_1456_, v_k_1459_, v___x_1460_, v_t_1458_);
if (!lean_is_scalar(v___x_1461_))
{
lean_object* v_val_1464_; 
v_val_1464_ = lean_ctor_get(v___x_1461_, 0);
lean_inc(v_val_1464_);
lean_dec_ref_known(v___x_1461_, 1);
return v_val_1464_;
}
else
{
lean_object* v___x_1462_; lean_object* v___x_1463_; 
v___x_1462_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1463_ = l_panic___redArg(v_inst_1457_, v___x_1462_);
return v___x_1463_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x21___redArg___boxed(lean_object* v_cmp_1465_, lean_object* v_inst_1466_, lean_object* v_t_1467_, lean_object* v_k_1468_){
_start:
{
lean_object* v_res_1469_; 
v_res_1469_ = l_Std_DTreeMap_Raw_getKeyLT_x21___redArg(v_cmp_1465_, v_inst_1466_, v_t_1467_, v_k_1468_);
lean_dec(v_inst_1466_);
return v_res_1469_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x21(lean_object* v_00_u03b1_1470_, lean_object* v_00_u03b2_1471_, lean_object* v_cmp_1472_, lean_object* v_inst_1473_, lean_object* v_t_1474_, lean_object* v_k_1475_){
_start:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1476_ = lean_box(0);
v___x_1477_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_cmp_1472_, v_k_1475_, v___x_1476_, v_t_1474_);
if (!lean_is_scalar(v___x_1477_))
{
lean_object* v_val_1480_; 
v_val_1480_ = lean_ctor_get(v___x_1477_, 0);
lean_inc(v_val_1480_);
lean_dec_ref_known(v___x_1477_, 1);
return v_val_1480_;
}
else
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1478_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1479_ = l_panic___redArg(v_inst_1473_, v___x_1478_);
return v___x_1479_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLT_x21___boxed(lean_object* v_00_u03b1_1481_, lean_object* v_00_u03b2_1482_, lean_object* v_cmp_1483_, lean_object* v_inst_1484_, lean_object* v_t_1485_, lean_object* v_k_1486_){
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l_Std_DTreeMap_Raw_getKeyLT_x21(v_00_u03b1_1481_, v_00_u03b2_1482_, v_cmp_1483_, v_inst_1484_, v_t_1485_, v_k_1486_);
lean_dec(v_inst_1484_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGED___redArg(lean_object* v_cmp_1488_, lean_object* v_t_1489_, lean_object* v_k_1490_, lean_object* v_fallback_1491_){
_start:
{
lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1492_ = lean_box(0);
v___x_1493_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_cmp_1488_, v_k_1490_, v___x_1492_, v_t_1489_);
if (!lean_is_scalar(v___x_1493_))
{
lean_object* v_val_1494_; 
v_val_1494_ = lean_ctor_get(v___x_1493_, 0);
lean_inc(v_val_1494_);
lean_dec_ref_known(v___x_1493_, 1);
return v_val_1494_;
}
else
{
lean_inc(v_fallback_1491_);
return v_fallback_1491_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGED___redArg___boxed(lean_object* v_cmp_1495_, lean_object* v_t_1496_, lean_object* v_k_1497_, lean_object* v_fallback_1498_){
_start:
{
lean_object* v_res_1499_; 
v_res_1499_ = l_Std_DTreeMap_Raw_getKeyGED___redArg(v_cmp_1495_, v_t_1496_, v_k_1497_, v_fallback_1498_);
lean_dec(v_fallback_1498_);
return v_res_1499_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGED(lean_object* v_00_u03b1_1500_, lean_object* v_00_u03b2_1501_, lean_object* v_cmp_1502_, lean_object* v_t_1503_, lean_object* v_k_1504_, lean_object* v_fallback_1505_){
_start:
{
lean_object* v___x_1506_; lean_object* v___x_1507_; 
v___x_1506_ = lean_box(0);
v___x_1507_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_cmp_1502_, v_k_1504_, v___x_1506_, v_t_1503_);
if (!lean_is_scalar(v___x_1507_))
{
lean_object* v_val_1508_; 
v_val_1508_ = lean_ctor_get(v___x_1507_, 0);
lean_inc(v_val_1508_);
lean_dec_ref_known(v___x_1507_, 1);
return v_val_1508_;
}
else
{
lean_inc(v_fallback_1505_);
return v_fallback_1505_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGED___boxed(lean_object* v_00_u03b1_1509_, lean_object* v_00_u03b2_1510_, lean_object* v_cmp_1511_, lean_object* v_t_1512_, lean_object* v_k_1513_, lean_object* v_fallback_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l_Std_DTreeMap_Raw_getKeyGED(v_00_u03b1_1509_, v_00_u03b2_1510_, v_cmp_1511_, v_t_1512_, v_k_1513_, v_fallback_1514_);
lean_dec(v_fallback_1514_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGTD___redArg(lean_object* v_cmp_1516_, lean_object* v_t_1517_, lean_object* v_k_1518_, lean_object* v_fallback_1519_){
_start:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; 
v___x_1520_ = lean_box(0);
v___x_1521_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_cmp_1516_, v_k_1518_, v___x_1520_, v_t_1517_);
if (!lean_is_scalar(v___x_1521_))
{
lean_object* v_val_1522_; 
v_val_1522_ = lean_ctor_get(v___x_1521_, 0);
lean_inc(v_val_1522_);
lean_dec_ref_known(v___x_1521_, 1);
return v_val_1522_;
}
else
{
lean_inc(v_fallback_1519_);
return v_fallback_1519_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGTD___redArg___boxed(lean_object* v_cmp_1523_, lean_object* v_t_1524_, lean_object* v_k_1525_, lean_object* v_fallback_1526_){
_start:
{
lean_object* v_res_1527_; 
v_res_1527_ = l_Std_DTreeMap_Raw_getKeyGTD___redArg(v_cmp_1523_, v_t_1524_, v_k_1525_, v_fallback_1526_);
lean_dec(v_fallback_1526_);
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGTD(lean_object* v_00_u03b1_1528_, lean_object* v_00_u03b2_1529_, lean_object* v_cmp_1530_, lean_object* v_t_1531_, lean_object* v_k_1532_, lean_object* v_fallback_1533_){
_start:
{
lean_object* v___x_1534_; lean_object* v___x_1535_; 
v___x_1534_ = lean_box(0);
v___x_1535_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_cmp_1530_, v_k_1532_, v___x_1534_, v_t_1531_);
if (!lean_is_scalar(v___x_1535_))
{
lean_object* v_val_1536_; 
v_val_1536_ = lean_ctor_get(v___x_1535_, 0);
lean_inc(v_val_1536_);
lean_dec_ref_known(v___x_1535_, 1);
return v_val_1536_;
}
else
{
lean_inc(v_fallback_1533_);
return v_fallback_1533_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyGTD___boxed(lean_object* v_00_u03b1_1537_, lean_object* v_00_u03b2_1538_, lean_object* v_cmp_1539_, lean_object* v_t_1540_, lean_object* v_k_1541_, lean_object* v_fallback_1542_){
_start:
{
lean_object* v_res_1543_; 
v_res_1543_ = l_Std_DTreeMap_Raw_getKeyGTD(v_00_u03b1_1537_, v_00_u03b2_1538_, v_cmp_1539_, v_t_1540_, v_k_1541_, v_fallback_1542_);
lean_dec(v_fallback_1542_);
return v_res_1543_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLED___redArg(lean_object* v_cmp_1544_, lean_object* v_t_1545_, lean_object* v_k_1546_, lean_object* v_fallback_1547_){
_start:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1548_ = lean_box(0);
v___x_1549_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_cmp_1544_, v_k_1546_, v___x_1548_, v_t_1545_);
if (!lean_is_scalar(v___x_1549_))
{
lean_object* v_val_1550_; 
v_val_1550_ = lean_ctor_get(v___x_1549_, 0);
lean_inc(v_val_1550_);
lean_dec_ref_known(v___x_1549_, 1);
return v_val_1550_;
}
else
{
lean_inc(v_fallback_1547_);
return v_fallback_1547_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLED___redArg___boxed(lean_object* v_cmp_1551_, lean_object* v_t_1552_, lean_object* v_k_1553_, lean_object* v_fallback_1554_){
_start:
{
lean_object* v_res_1555_; 
v_res_1555_ = l_Std_DTreeMap_Raw_getKeyLED___redArg(v_cmp_1551_, v_t_1552_, v_k_1553_, v_fallback_1554_);
lean_dec(v_fallback_1554_);
return v_res_1555_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLED(lean_object* v_00_u03b1_1556_, lean_object* v_00_u03b2_1557_, lean_object* v_cmp_1558_, lean_object* v_t_1559_, lean_object* v_k_1560_, lean_object* v_fallback_1561_){
_start:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; 
v___x_1562_ = lean_box(0);
v___x_1563_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_cmp_1558_, v_k_1560_, v___x_1562_, v_t_1559_);
if (!lean_is_scalar(v___x_1563_))
{
lean_object* v_val_1564_; 
v_val_1564_ = lean_ctor_get(v___x_1563_, 0);
lean_inc(v_val_1564_);
lean_dec_ref_known(v___x_1563_, 1);
return v_val_1564_;
}
else
{
lean_inc(v_fallback_1561_);
return v_fallback_1561_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLED___boxed(lean_object* v_00_u03b1_1565_, lean_object* v_00_u03b2_1566_, lean_object* v_cmp_1567_, lean_object* v_t_1568_, lean_object* v_k_1569_, lean_object* v_fallback_1570_){
_start:
{
lean_object* v_res_1571_; 
v_res_1571_ = l_Std_DTreeMap_Raw_getKeyLED(v_00_u03b1_1565_, v_00_u03b2_1566_, v_cmp_1567_, v_t_1568_, v_k_1569_, v_fallback_1570_);
lean_dec(v_fallback_1570_);
return v_res_1571_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLTD___redArg(lean_object* v_cmp_1572_, lean_object* v_t_1573_, lean_object* v_k_1574_, lean_object* v_fallback_1575_){
_start:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; 
v___x_1576_ = lean_box(0);
v___x_1577_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_cmp_1572_, v_k_1574_, v___x_1576_, v_t_1573_);
if (!lean_is_scalar(v___x_1577_))
{
lean_object* v_val_1578_; 
v_val_1578_ = lean_ctor_get(v___x_1577_, 0);
lean_inc(v_val_1578_);
lean_dec_ref_known(v___x_1577_, 1);
return v_val_1578_;
}
else
{
lean_inc(v_fallback_1575_);
return v_fallback_1575_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLTD___redArg___boxed(lean_object* v_cmp_1579_, lean_object* v_t_1580_, lean_object* v_k_1581_, lean_object* v_fallback_1582_){
_start:
{
lean_object* v_res_1583_; 
v_res_1583_ = l_Std_DTreeMap_Raw_getKeyLTD___redArg(v_cmp_1579_, v_t_1580_, v_k_1581_, v_fallback_1582_);
lean_dec(v_fallback_1582_);
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLTD(lean_object* v_00_u03b1_1584_, lean_object* v_00_u03b2_1585_, lean_object* v_cmp_1586_, lean_object* v_t_1587_, lean_object* v_k_1588_, lean_object* v_fallback_1589_){
_start:
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1590_ = lean_box(0);
v___x_1591_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_cmp_1586_, v_k_1588_, v___x_1590_, v_t_1587_);
if (!lean_is_scalar(v___x_1591_))
{
lean_object* v_val_1592_; 
v_val_1592_ = lean_ctor_get(v___x_1591_, 0);
lean_inc(v_val_1592_);
lean_dec_ref_known(v___x_1591_, 1);
return v_val_1592_;
}
else
{
lean_inc(v_fallback_1589_);
return v_fallback_1589_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_getKeyLTD___boxed(lean_object* v_00_u03b1_1593_, lean_object* v_00_u03b2_1594_, lean_object* v_cmp_1595_, lean_object* v_t_1596_, lean_object* v_k_1597_, lean_object* v_fallback_1598_){
_start:
{
lean_object* v_res_1599_; 
v_res_1599_ = l_Std_DTreeMap_Raw_getKeyLTD(v_00_u03b1_1593_, v_00_u03b2_1594_, v_cmp_1595_, v_t_1596_, v_k_1597_, v_fallback_1598_);
lean_dec(v_fallback_1598_);
return v_res_1599_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getThenInsertIfNew_x3f___redArg(lean_object* v_cmp_1600_, lean_object* v_t_1601_, lean_object* v_a_1602_, lean_object* v_b_1603_){
_start:
{
lean_object* v___x_1604_; 
lean_inc(v_a_1602_);
lean_inc(v_t_1601_);
lean_inc_ref(v_cmp_1600_);
v___x_1604_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v_cmp_1600_, v_t_1601_, v_a_1602_);
if (!lean_is_scalar(v___x_1604_))
{
lean_object* v___x_1609_; 
lean_dec(v_b_1603_);
lean_dec(v_a_1602_);
lean_dec_ref(v_cmp_1600_);
v___x_1609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1609_, 0, v___x_1604_);
lean_ctor_set(v___x_1609_, 1, v_t_1601_);
return v___x_1609_;
}
else
{
uint8_t v___x_1605_; 
lean_inc(v_t_1601_);
lean_inc(v_a_1602_);
lean_inc_ref(v_cmp_1600_);
v___x_1605_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_1600_, v_a_1602_, v_t_1601_);
if (v___x_1605_ == 0)
{
lean_object* v___x_1606_; lean_object* v___x_1607_; 
v___x_1606_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_1600_, v_a_1602_, v_b_1603_, v_t_1601_);
v___x_1607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1607_, 0, v___x_1604_);
lean_ctor_set(v___x_1607_, 1, v___x_1606_);
return v___x_1607_;
}
else
{
lean_object* v___x_1608_; 
lean_dec(v_b_1603_);
lean_dec(v_a_1602_);
lean_dec_ref(v_cmp_1600_);
v___x_1608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1608_, 0, v___x_1604_);
lean_ctor_set(v___x_1608_, 1, v_t_1601_);
return v___x_1608_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getThenInsertIfNew_x3f(lean_object* v_00_u03b1_1610_, lean_object* v_cmp_1611_, lean_object* v_00_u03b2_1612_, lean_object* v_t_1613_, lean_object* v_a_1614_, lean_object* v_b_1615_){
_start:
{
lean_object* v___x_1616_; 
lean_inc(v_a_1614_);
lean_inc(v_t_1613_);
lean_inc_ref(v_cmp_1611_);
v___x_1616_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v_cmp_1611_, v_t_1613_, v_a_1614_);
if (!lean_is_scalar(v___x_1616_))
{
lean_object* v___x_1621_; 
lean_dec(v_b_1615_);
lean_dec(v_a_1614_);
lean_dec_ref(v_cmp_1611_);
v___x_1621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1621_, 0, v___x_1616_);
lean_ctor_set(v___x_1621_, 1, v_t_1613_);
return v___x_1621_;
}
else
{
uint8_t v___x_1617_; 
lean_inc(v_t_1613_);
lean_inc(v_a_1614_);
lean_inc_ref(v_cmp_1611_);
v___x_1617_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_1611_, v_a_1614_, v_t_1613_);
if (v___x_1617_ == 0)
{
lean_object* v___x_1618_; lean_object* v___x_1619_; 
v___x_1618_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_1611_, v_a_1614_, v_b_1615_, v_t_1613_);
v___x_1619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1619_, 0, v___x_1616_);
lean_ctor_set(v___x_1619_, 1, v___x_1618_);
return v___x_1619_;
}
else
{
lean_object* v___x_1620_; 
lean_dec(v_b_1615_);
lean_dec(v_a_1614_);
lean_dec_ref(v_cmp_1611_);
v___x_1620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1620_, 0, v___x_1616_);
lean_ctor_set(v___x_1620_, 1, v_t_1613_);
return v___x_1620_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x3f___redArg(lean_object* v_cmp_1622_, lean_object* v_t_1623_, lean_object* v_a_1624_){
_start:
{
lean_object* v___x_1625_; 
v___x_1625_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v_cmp_1622_, v_t_1623_, v_a_1624_);
return v___x_1625_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x3f(lean_object* v_00_u03b1_1626_, lean_object* v_cmp_1627_, lean_object* v_00_u03b2_1628_, lean_object* v_t_1629_, lean_object* v_a_1630_){
_start:
{
lean_object* v___x_1631_; 
v___x_1631_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v_cmp_1627_, v_t_1629_, v_a_1630_);
return v___x_1631_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get___redArg(lean_object* v_cmp_1632_, lean_object* v_t_1633_, lean_object* v_a_1634_){
_start:
{
lean_object* v___x_1635_; 
v___x_1635_ = l_Std_DTreeMap_Internal_Impl_Const_get___redArg(v_cmp_1632_, v_t_1633_, v_a_1634_);
return v___x_1635_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get(lean_object* v_00_u03b1_1636_, lean_object* v_cmp_1637_, lean_object* v_00_u03b2_1638_, lean_object* v_t_1639_, lean_object* v_a_1640_, lean_object* v_h_1641_){
_start:
{
lean_object* v___x_1642_; 
v___x_1642_ = l_Std_DTreeMap_Internal_Impl_Const_get___redArg(v_cmp_1637_, v_t_1639_, v_a_1640_);
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x21___redArg(lean_object* v_cmp_1643_, lean_object* v_inst_1644_, lean_object* v_t_1645_, lean_object* v_a_1646_){
_start:
{
lean_object* v___x_1647_; 
v___x_1647_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v_cmp_1643_, v_inst_1644_, v_t_1645_, v_a_1646_);
return v___x_1647_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x21___redArg___boxed(lean_object* v_cmp_1648_, lean_object* v_inst_1649_, lean_object* v_t_1650_, lean_object* v_a_1651_){
_start:
{
lean_object* v_res_1652_; 
v_res_1652_ = l_Std_DTreeMap_Raw_Const_get_x21___redArg(v_cmp_1648_, v_inst_1649_, v_t_1650_, v_a_1651_);
lean_dec(v_inst_1649_);
return v_res_1652_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x21(lean_object* v_00_u03b1_1653_, lean_object* v_cmp_1654_, lean_object* v_00_u03b2_1655_, lean_object* v_inst_1656_, lean_object* v_t_1657_, lean_object* v_a_1658_){
_start:
{
lean_object* v___x_1659_; 
v___x_1659_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v_cmp_1654_, v_inst_1656_, v_t_1657_, v_a_1658_);
return v___x_1659_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_get_x21___boxed(lean_object* v_00_u03b1_1660_, lean_object* v_cmp_1661_, lean_object* v_00_u03b2_1662_, lean_object* v_inst_1663_, lean_object* v_t_1664_, lean_object* v_a_1665_){
_start:
{
lean_object* v_res_1666_; 
v_res_1666_ = l_Std_DTreeMap_Raw_Const_get_x21(v_00_u03b1_1660_, v_cmp_1661_, v_00_u03b2_1662_, v_inst_1663_, v_t_1664_, v_a_1665_);
lean_dec(v_inst_1663_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getD___redArg(lean_object* v_cmp_1667_, lean_object* v_t_1668_, lean_object* v_a_1669_, lean_object* v_fallback_1670_){
_start:
{
lean_object* v___x_1671_; 
v___x_1671_ = l_Std_DTreeMap_Internal_Impl_Const_getD___redArg(v_cmp_1667_, v_t_1668_, v_a_1669_, v_fallback_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getD___redArg___boxed(lean_object* v_cmp_1672_, lean_object* v_t_1673_, lean_object* v_a_1674_, lean_object* v_fallback_1675_){
_start:
{
lean_object* v_res_1676_; 
v_res_1676_ = l_Std_DTreeMap_Raw_Const_getD___redArg(v_cmp_1672_, v_t_1673_, v_a_1674_, v_fallback_1675_);
lean_dec(v_fallback_1675_);
return v_res_1676_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getD(lean_object* v_00_u03b1_1677_, lean_object* v_cmp_1678_, lean_object* v_00_u03b2_1679_, lean_object* v_t_1680_, lean_object* v_a_1681_, lean_object* v_fallback_1682_){
_start:
{
lean_object* v___x_1683_; 
v___x_1683_ = l_Std_DTreeMap_Internal_Impl_Const_getD___redArg(v_cmp_1678_, v_t_1680_, v_a_1681_, v_fallback_1682_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getD___boxed(lean_object* v_00_u03b1_1684_, lean_object* v_cmp_1685_, lean_object* v_00_u03b2_1686_, lean_object* v_t_1687_, lean_object* v_a_1688_, lean_object* v_fallback_1689_){
_start:
{
lean_object* v_res_1690_; 
v_res_1690_ = l_Std_DTreeMap_Raw_Const_getD(v_00_u03b1_1684_, v_cmp_1685_, v_00_u03b2_1686_, v_t_1687_, v_a_1688_, v_fallback_1689_);
lean_dec(v_fallback_1689_);
return v_res_1690_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x3f___redArg(lean_object* v_t_1691_){
_start:
{
lean_object* v___x_1692_; 
v___x_1692_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f___redArg(v_t_1691_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x3f___redArg___boxed(lean_object* v_t_1693_){
_start:
{
lean_object* v_res_1694_; 
v_res_1694_ = l_Std_DTreeMap_Raw_Const_minEntry_x3f___redArg(v_t_1693_);
lean_dec(v_t_1693_);
return v_res_1694_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x3f(lean_object* v_00_u03b1_1695_, lean_object* v_cmp_1696_, lean_object* v_00_u03b2_1697_, lean_object* v_t_1698_){
_start:
{
lean_object* v___x_1699_; 
v___x_1699_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f___redArg(v_t_1698_);
return v___x_1699_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x3f___boxed(lean_object* v_00_u03b1_1700_, lean_object* v_cmp_1701_, lean_object* v_00_u03b2_1702_, lean_object* v_t_1703_){
_start:
{
lean_object* v_res_1704_; 
v_res_1704_ = l_Std_DTreeMap_Raw_Const_minEntry_x3f(v_00_u03b1_1700_, v_cmp_1701_, v_00_u03b2_1702_, v_t_1703_);
lean_dec(v_t_1703_);
lean_dec_ref(v_cmp_1701_);
return v_res_1704_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x21___redArg(lean_object* v_inst_1705_, lean_object* v_t_1706_){
_start:
{
lean_object* v___x_1707_; 
v___x_1707_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg(v_inst_1705_, v_t_1706_);
return v___x_1707_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x21___redArg___boxed(lean_object* v_inst_1708_, lean_object* v_t_1709_){
_start:
{
lean_object* v_res_1710_; 
v_res_1710_ = l_Std_DTreeMap_Raw_Const_minEntry_x21___redArg(v_inst_1708_, v_t_1709_);
lean_dec(v_t_1709_);
lean_dec_ref(v_inst_1708_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x21(lean_object* v_00_u03b1_1711_, lean_object* v_cmp_1712_, lean_object* v_00_u03b2_1713_, lean_object* v_inst_1714_, lean_object* v_t_1715_){
_start:
{
lean_object* v___x_1716_; 
v___x_1716_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg(v_inst_1714_, v_t_1715_);
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntry_x21___boxed(lean_object* v_00_u03b1_1717_, lean_object* v_cmp_1718_, lean_object* v_00_u03b2_1719_, lean_object* v_inst_1720_, lean_object* v_t_1721_){
_start:
{
lean_object* v_res_1722_; 
v_res_1722_ = l_Std_DTreeMap_Raw_Const_minEntry_x21(v_00_u03b1_1717_, v_cmp_1718_, v_00_u03b2_1719_, v_inst_1720_, v_t_1721_);
lean_dec(v_t_1721_);
lean_dec_ref(v_inst_1720_);
lean_dec_ref(v_cmp_1718_);
return v_res_1722_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntryD___redArg(lean_object* v_t_1723_, lean_object* v_fallback_1724_){
_start:
{
lean_object* v___x_1725_; 
v___x_1725_ = l_Std_DTreeMap_Internal_Impl_Const_minEntryD___redArg(v_t_1723_, v_fallback_1724_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntryD___redArg___boxed(lean_object* v_t_1726_, lean_object* v_fallback_1727_){
_start:
{
lean_object* v_res_1728_; 
v_res_1728_ = l_Std_DTreeMap_Raw_Const_minEntryD___redArg(v_t_1726_, v_fallback_1727_);
lean_dec_ref(v_fallback_1727_);
lean_dec(v_t_1726_);
return v_res_1728_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntryD(lean_object* v_00_u03b1_1729_, lean_object* v_cmp_1730_, lean_object* v_00_u03b2_1731_, lean_object* v_t_1732_, lean_object* v_fallback_1733_){
_start:
{
lean_object* v___x_1734_; 
v___x_1734_ = l_Std_DTreeMap_Internal_Impl_Const_minEntryD___redArg(v_t_1732_, v_fallback_1733_);
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_minEntryD___boxed(lean_object* v_00_u03b1_1735_, lean_object* v_cmp_1736_, lean_object* v_00_u03b2_1737_, lean_object* v_t_1738_, lean_object* v_fallback_1739_){
_start:
{
lean_object* v_res_1740_; 
v_res_1740_ = l_Std_DTreeMap_Raw_Const_minEntryD(v_00_u03b1_1735_, v_cmp_1736_, v_00_u03b2_1737_, v_t_1738_, v_fallback_1739_);
lean_dec_ref(v_fallback_1739_);
lean_dec(v_t_1738_);
lean_dec_ref(v_cmp_1736_);
return v_res_1740_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x3f___redArg(lean_object* v_t_1741_){
_start:
{
lean_object* v___x_1742_; 
v___x_1742_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f___redArg(v_t_1741_);
return v___x_1742_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x3f___redArg___boxed(lean_object* v_t_1743_){
_start:
{
lean_object* v_res_1744_; 
v_res_1744_ = l_Std_DTreeMap_Raw_Const_maxEntry_x3f___redArg(v_t_1743_);
lean_dec(v_t_1743_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x3f(lean_object* v_00_u03b1_1745_, lean_object* v_cmp_1746_, lean_object* v_00_u03b2_1747_, lean_object* v_t_1748_){
_start:
{
lean_object* v___x_1749_; 
v___x_1749_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f___redArg(v_t_1748_);
return v___x_1749_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x3f___boxed(lean_object* v_00_u03b1_1750_, lean_object* v_cmp_1751_, lean_object* v_00_u03b2_1752_, lean_object* v_t_1753_){
_start:
{
lean_object* v_res_1754_; 
v_res_1754_ = l_Std_DTreeMap_Raw_Const_maxEntry_x3f(v_00_u03b1_1750_, v_cmp_1751_, v_00_u03b2_1752_, v_t_1753_);
lean_dec(v_t_1753_);
lean_dec_ref(v_cmp_1751_);
return v_res_1754_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x21___redArg(lean_object* v_inst_1755_, lean_object* v_t_1756_){
_start:
{
lean_object* v___x_1757_; 
v___x_1757_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg(v_inst_1755_, v_t_1756_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x21___redArg___boxed(lean_object* v_inst_1758_, lean_object* v_t_1759_){
_start:
{
lean_object* v_res_1760_; 
v_res_1760_ = l_Std_DTreeMap_Raw_Const_maxEntry_x21___redArg(v_inst_1758_, v_t_1759_);
lean_dec(v_t_1759_);
lean_dec_ref(v_inst_1758_);
return v_res_1760_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x21(lean_object* v_00_u03b1_1761_, lean_object* v_cmp_1762_, lean_object* v_00_u03b2_1763_, lean_object* v_inst_1764_, lean_object* v_t_1765_){
_start:
{
lean_object* v___x_1766_; 
v___x_1766_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg(v_inst_1764_, v_t_1765_);
return v___x_1766_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntry_x21___boxed(lean_object* v_00_u03b1_1767_, lean_object* v_cmp_1768_, lean_object* v_00_u03b2_1769_, lean_object* v_inst_1770_, lean_object* v_t_1771_){
_start:
{
lean_object* v_res_1772_; 
v_res_1772_ = l_Std_DTreeMap_Raw_Const_maxEntry_x21(v_00_u03b1_1767_, v_cmp_1768_, v_00_u03b2_1769_, v_inst_1770_, v_t_1771_);
lean_dec(v_t_1771_);
lean_dec_ref(v_inst_1770_);
lean_dec_ref(v_cmp_1768_);
return v_res_1772_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntryD___redArg(lean_object* v_t_1773_, lean_object* v_fallback_1774_){
_start:
{
lean_object* v___x_1775_; 
v___x_1775_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntryD___redArg(v_t_1773_, v_fallback_1774_);
return v___x_1775_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntryD___redArg___boxed(lean_object* v_t_1776_, lean_object* v_fallback_1777_){
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = l_Std_DTreeMap_Raw_Const_maxEntryD___redArg(v_t_1776_, v_fallback_1777_);
lean_dec_ref(v_fallback_1777_);
lean_dec(v_t_1776_);
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntryD(lean_object* v_00_u03b1_1779_, lean_object* v_cmp_1780_, lean_object* v_00_u03b2_1781_, lean_object* v_t_1782_, lean_object* v_fallback_1783_){
_start:
{
lean_object* v___x_1784_; 
v___x_1784_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntryD___redArg(v_t_1782_, v_fallback_1783_);
return v___x_1784_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_maxEntryD___boxed(lean_object* v_00_u03b1_1785_, lean_object* v_cmp_1786_, lean_object* v_00_u03b2_1787_, lean_object* v_t_1788_, lean_object* v_fallback_1789_){
_start:
{
lean_object* v_res_1790_; 
v_res_1790_ = l_Std_DTreeMap_Raw_Const_maxEntryD(v_00_u03b1_1785_, v_cmp_1786_, v_00_u03b2_1787_, v_t_1788_, v_fallback_1789_);
lean_dec_ref(v_fallback_1789_);
lean_dec(v_t_1788_);
lean_dec_ref(v_cmp_1786_);
return v_res_1790_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x3f___redArg(lean_object* v_t_1791_, lean_object* v_n_1792_){
_start:
{
lean_object* v___x_1793_; 
v___x_1793_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f___redArg(v_t_1791_, v_n_1792_);
return v___x_1793_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x3f___redArg___boxed(lean_object* v_t_1794_, lean_object* v_n_1795_){
_start:
{
lean_object* v_res_1796_; 
v_res_1796_ = l_Std_DTreeMap_Raw_Const_entryAtIdx_x3f___redArg(v_t_1794_, v_n_1795_);
lean_dec(v_t_1794_);
return v_res_1796_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x3f(lean_object* v_00_u03b1_1797_, lean_object* v_cmp_1798_, lean_object* v_00_u03b2_1799_, lean_object* v_t_1800_, lean_object* v_n_1801_){
_start:
{
lean_object* v___x_1802_; 
v___x_1802_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f___redArg(v_t_1800_, v_n_1801_);
return v___x_1802_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x3f___boxed(lean_object* v_00_u03b1_1803_, lean_object* v_cmp_1804_, lean_object* v_00_u03b2_1805_, lean_object* v_t_1806_, lean_object* v_n_1807_){
_start:
{
lean_object* v_res_1808_; 
v_res_1808_ = l_Std_DTreeMap_Raw_Const_entryAtIdx_x3f(v_00_u03b1_1803_, v_cmp_1804_, v_00_u03b2_1805_, v_t_1806_, v_n_1807_);
lean_dec(v_t_1806_);
lean_dec_ref(v_cmp_1804_);
return v_res_1808_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x21___redArg(lean_object* v_inst_1809_, lean_object* v_t_1810_, lean_object* v_n_1811_){
_start:
{
lean_object* v___x_1812_; 
v___x_1812_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg(v_inst_1809_, v_t_1810_, v_n_1811_);
return v___x_1812_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x21___redArg___boxed(lean_object* v_inst_1813_, lean_object* v_t_1814_, lean_object* v_n_1815_){
_start:
{
lean_object* v_res_1816_; 
v_res_1816_ = l_Std_DTreeMap_Raw_Const_entryAtIdx_x21___redArg(v_inst_1813_, v_t_1814_, v_n_1815_);
lean_dec(v_t_1814_);
lean_dec_ref(v_inst_1813_);
return v_res_1816_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x21(lean_object* v_00_u03b1_1817_, lean_object* v_cmp_1818_, lean_object* v_00_u03b2_1819_, lean_object* v_inst_1820_, lean_object* v_t_1821_, lean_object* v_n_1822_){
_start:
{
lean_object* v___x_1823_; 
v___x_1823_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg(v_inst_1820_, v_t_1821_, v_n_1822_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdx_x21___boxed(lean_object* v_00_u03b1_1824_, lean_object* v_cmp_1825_, lean_object* v_00_u03b2_1826_, lean_object* v_inst_1827_, lean_object* v_t_1828_, lean_object* v_n_1829_){
_start:
{
lean_object* v_res_1830_; 
v_res_1830_ = l_Std_DTreeMap_Raw_Const_entryAtIdx_x21(v_00_u03b1_1824_, v_cmp_1825_, v_00_u03b2_1826_, v_inst_1827_, v_t_1828_, v_n_1829_);
lean_dec(v_t_1828_);
lean_dec_ref(v_inst_1827_);
lean_dec_ref(v_cmp_1825_);
return v_res_1830_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdxD___redArg(lean_object* v_t_1831_, lean_object* v_n_1832_, lean_object* v_fallback_1833_){
_start:
{
lean_object* v___x_1834_; 
v___x_1834_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD___redArg(v_t_1831_, v_n_1832_, v_fallback_1833_);
return v___x_1834_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdxD___redArg___boxed(lean_object* v_t_1835_, lean_object* v_n_1836_, lean_object* v_fallback_1837_){
_start:
{
lean_object* v_res_1838_; 
v_res_1838_ = l_Std_DTreeMap_Raw_Const_entryAtIdxD___redArg(v_t_1835_, v_n_1836_, v_fallback_1837_);
lean_dec_ref(v_fallback_1837_);
lean_dec(v_t_1835_);
return v_res_1838_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdxD(lean_object* v_00_u03b1_1839_, lean_object* v_cmp_1840_, lean_object* v_00_u03b2_1841_, lean_object* v_t_1842_, lean_object* v_n_1843_, lean_object* v_fallback_1844_){
_start:
{
lean_object* v___x_1845_; 
v___x_1845_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD___redArg(v_t_1842_, v_n_1843_, v_fallback_1844_);
return v___x_1845_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_entryAtIdxD___boxed(lean_object* v_00_u03b1_1846_, lean_object* v_cmp_1847_, lean_object* v_00_u03b2_1848_, lean_object* v_t_1849_, lean_object* v_n_1850_, lean_object* v_fallback_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l_Std_DTreeMap_Raw_Const_entryAtIdxD(v_00_u03b1_1846_, v_cmp_1847_, v_00_u03b2_1848_, v_t_1849_, v_n_1850_, v_fallback_1851_);
lean_dec_ref(v_fallback_1851_);
lean_dec(v_t_1849_);
lean_dec_ref(v_cmp_1847_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x3f___redArg(lean_object* v_cmp_1853_, lean_object* v_t_1854_, lean_object* v_k_1855_){
_start:
{
lean_object* v___x_1856_; lean_object* v___x_1857_; 
v___x_1856_ = lean_box(0);
v___x_1857_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_cmp_1853_, v_k_1855_, v___x_1856_, v_t_1854_);
return v___x_1857_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x3f(lean_object* v_00_u03b1_1858_, lean_object* v_cmp_1859_, lean_object* v_00_u03b2_1860_, lean_object* v_t_1861_, lean_object* v_k_1862_){
_start:
{
lean_object* v___x_1863_; lean_object* v___x_1864_; 
v___x_1863_ = lean_box(0);
v___x_1864_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_cmp_1859_, v_k_1862_, v___x_1863_, v_t_1861_);
return v___x_1864_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x3f___redArg(lean_object* v_cmp_1865_, lean_object* v_t_1866_, lean_object* v_k_1867_){
_start:
{
lean_object* v___x_1868_; lean_object* v___x_1869_; 
v___x_1868_ = lean_box(0);
v___x_1869_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_cmp_1865_, v_k_1867_, v___x_1868_, v_t_1866_);
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x3f(lean_object* v_00_u03b1_1870_, lean_object* v_cmp_1871_, lean_object* v_00_u03b2_1872_, lean_object* v_t_1873_, lean_object* v_k_1874_){
_start:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1875_ = lean_box(0);
v___x_1876_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_cmp_1871_, v_k_1874_, v___x_1875_, v_t_1873_);
return v___x_1876_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x3f___redArg(lean_object* v_cmp_1877_, lean_object* v_t_1878_, lean_object* v_k_1879_){
_start:
{
lean_object* v___x_1880_; lean_object* v___x_1881_; 
v___x_1880_ = lean_box(0);
v___x_1881_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_cmp_1877_, v_k_1879_, v___x_1880_, v_t_1878_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x3f(lean_object* v_00_u03b1_1882_, lean_object* v_cmp_1883_, lean_object* v_00_u03b2_1884_, lean_object* v_t_1885_, lean_object* v_k_1886_){
_start:
{
lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1887_ = lean_box(0);
v___x_1888_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_cmp_1883_, v_k_1886_, v___x_1887_, v_t_1885_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x3f___redArg(lean_object* v_cmp_1889_, lean_object* v_t_1890_, lean_object* v_k_1891_){
_start:
{
lean_object* v___x_1892_; lean_object* v___x_1893_; 
v___x_1892_ = lean_box(0);
v___x_1893_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_cmp_1889_, v_k_1891_, v___x_1892_, v_t_1890_);
return v___x_1893_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x3f(lean_object* v_00_u03b1_1894_, lean_object* v_cmp_1895_, lean_object* v_00_u03b2_1896_, lean_object* v_t_1897_, lean_object* v_k_1898_){
_start:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; 
v___x_1899_ = lean_box(0);
v___x_1900_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_cmp_1895_, v_k_1898_, v___x_1899_, v_t_1897_);
return v___x_1900_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x21___redArg(lean_object* v_cmp_1901_, lean_object* v_inst_1902_, lean_object* v_t_1903_, lean_object* v_k_1904_){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; 
v___x_1905_ = lean_box(0);
v___x_1906_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_cmp_1901_, v_k_1904_, v___x_1905_, v_t_1903_);
if (!lean_is_scalar(v___x_1906_))
{
lean_object* v_val_1909_; 
v_val_1909_ = lean_ctor_get(v___x_1906_, 0);
lean_inc(v_val_1909_);
lean_dec_ref_known(v___x_1906_, 1);
return v_val_1909_;
}
else
{
lean_object* v___x_1907_; lean_object* v___x_1908_; 
v___x_1907_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1908_ = l_panic___redArg(v_inst_1902_, v___x_1907_);
return v___x_1908_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x21___redArg___boxed(lean_object* v_cmp_1910_, lean_object* v_inst_1911_, lean_object* v_t_1912_, lean_object* v_k_1913_){
_start:
{
lean_object* v_res_1914_; 
v_res_1914_ = l_Std_DTreeMap_Raw_Const_getEntryGE_x21___redArg(v_cmp_1910_, v_inst_1911_, v_t_1912_, v_k_1913_);
lean_dec_ref(v_inst_1911_);
return v_res_1914_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x21(lean_object* v_00_u03b1_1915_, lean_object* v_cmp_1916_, lean_object* v_00_u03b2_1917_, lean_object* v_inst_1918_, lean_object* v_t_1919_, lean_object* v_k_1920_){
_start:
{
lean_object* v___x_1921_; lean_object* v___x_1922_; 
v___x_1921_ = lean_box(0);
v___x_1922_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_cmp_1916_, v_k_1920_, v___x_1921_, v_t_1919_);
if (!lean_is_scalar(v___x_1922_))
{
lean_object* v_val_1925_; 
v_val_1925_ = lean_ctor_get(v___x_1922_, 0);
lean_inc(v_val_1925_);
lean_dec_ref_known(v___x_1922_, 1);
return v_val_1925_;
}
else
{
lean_object* v___x_1923_; lean_object* v___x_1924_; 
v___x_1923_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1924_ = l_panic___redArg(v_inst_1918_, v___x_1923_);
return v___x_1924_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGE_x21___boxed(lean_object* v_00_u03b1_1926_, lean_object* v_cmp_1927_, lean_object* v_00_u03b2_1928_, lean_object* v_inst_1929_, lean_object* v_t_1930_, lean_object* v_k_1931_){
_start:
{
lean_object* v_res_1932_; 
v_res_1932_ = l_Std_DTreeMap_Raw_Const_getEntryGE_x21(v_00_u03b1_1926_, v_cmp_1927_, v_00_u03b2_1928_, v_inst_1929_, v_t_1930_, v_k_1931_);
lean_dec_ref(v_inst_1929_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x21___redArg(lean_object* v_cmp_1933_, lean_object* v_inst_1934_, lean_object* v_t_1935_, lean_object* v_k_1936_){
_start:
{
lean_object* v___x_1937_; lean_object* v___x_1938_; 
v___x_1937_ = lean_box(0);
v___x_1938_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_cmp_1933_, v_k_1936_, v___x_1937_, v_t_1935_);
if (!lean_is_scalar(v___x_1938_))
{
lean_object* v_val_1941_; 
v_val_1941_ = lean_ctor_get(v___x_1938_, 0);
lean_inc(v_val_1941_);
lean_dec_ref_known(v___x_1938_, 1);
return v_val_1941_;
}
else
{
lean_object* v___x_1939_; lean_object* v___x_1940_; 
v___x_1939_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1940_ = l_panic___redArg(v_inst_1934_, v___x_1939_);
return v___x_1940_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x21___redArg___boxed(lean_object* v_cmp_1942_, lean_object* v_inst_1943_, lean_object* v_t_1944_, lean_object* v_k_1945_){
_start:
{
lean_object* v_res_1946_; 
v_res_1946_ = l_Std_DTreeMap_Raw_Const_getEntryGT_x21___redArg(v_cmp_1942_, v_inst_1943_, v_t_1944_, v_k_1945_);
lean_dec_ref(v_inst_1943_);
return v_res_1946_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x21(lean_object* v_00_u03b1_1947_, lean_object* v_cmp_1948_, lean_object* v_00_u03b2_1949_, lean_object* v_inst_1950_, lean_object* v_t_1951_, lean_object* v_k_1952_){
_start:
{
lean_object* v___x_1953_; lean_object* v___x_1954_; 
v___x_1953_ = lean_box(0);
v___x_1954_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_cmp_1948_, v_k_1952_, v___x_1953_, v_t_1951_);
if (!lean_is_scalar(v___x_1954_))
{
lean_object* v_val_1957_; 
v_val_1957_ = lean_ctor_get(v___x_1954_, 0);
lean_inc(v_val_1957_);
lean_dec_ref_known(v___x_1954_, 1);
return v_val_1957_;
}
else
{
lean_object* v___x_1955_; lean_object* v___x_1956_; 
v___x_1955_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1956_ = l_panic___redArg(v_inst_1950_, v___x_1955_);
return v___x_1956_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGT_x21___boxed(lean_object* v_00_u03b1_1958_, lean_object* v_cmp_1959_, lean_object* v_00_u03b2_1960_, lean_object* v_inst_1961_, lean_object* v_t_1962_, lean_object* v_k_1963_){
_start:
{
lean_object* v_res_1964_; 
v_res_1964_ = l_Std_DTreeMap_Raw_Const_getEntryGT_x21(v_00_u03b1_1958_, v_cmp_1959_, v_00_u03b2_1960_, v_inst_1961_, v_t_1962_, v_k_1963_);
lean_dec_ref(v_inst_1961_);
return v_res_1964_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x21___redArg(lean_object* v_cmp_1965_, lean_object* v_inst_1966_, lean_object* v_t_1967_, lean_object* v_k_1968_){
_start:
{
lean_object* v___x_1969_; lean_object* v___x_1970_; 
v___x_1969_ = lean_box(0);
v___x_1970_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_cmp_1965_, v_k_1968_, v___x_1969_, v_t_1967_);
if (!lean_is_scalar(v___x_1970_))
{
lean_object* v_val_1973_; 
v_val_1973_ = lean_ctor_get(v___x_1970_, 0);
lean_inc(v_val_1973_);
lean_dec_ref_known(v___x_1970_, 1);
return v_val_1973_;
}
else
{
lean_object* v___x_1971_; lean_object* v___x_1972_; 
v___x_1971_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1972_ = l_panic___redArg(v_inst_1966_, v___x_1971_);
return v___x_1972_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x21___redArg___boxed(lean_object* v_cmp_1974_, lean_object* v_inst_1975_, lean_object* v_t_1976_, lean_object* v_k_1977_){
_start:
{
lean_object* v_res_1978_; 
v_res_1978_ = l_Std_DTreeMap_Raw_Const_getEntryLE_x21___redArg(v_cmp_1974_, v_inst_1975_, v_t_1976_, v_k_1977_);
lean_dec_ref(v_inst_1975_);
return v_res_1978_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x21(lean_object* v_00_u03b1_1979_, lean_object* v_cmp_1980_, lean_object* v_00_u03b2_1981_, lean_object* v_inst_1982_, lean_object* v_t_1983_, lean_object* v_k_1984_){
_start:
{
lean_object* v___x_1985_; lean_object* v___x_1986_; 
v___x_1985_ = lean_box(0);
v___x_1986_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_cmp_1980_, v_k_1984_, v___x_1985_, v_t_1983_);
if (!lean_is_scalar(v___x_1986_))
{
lean_object* v_val_1989_; 
v_val_1989_ = lean_ctor_get(v___x_1986_, 0);
lean_inc(v_val_1989_);
lean_dec_ref_known(v___x_1986_, 1);
return v_val_1989_;
}
else
{
lean_object* v___x_1987_; lean_object* v___x_1988_; 
v___x_1987_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_1988_ = l_panic___redArg(v_inst_1982_, v___x_1987_);
return v___x_1988_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLE_x21___boxed(lean_object* v_00_u03b1_1990_, lean_object* v_cmp_1991_, lean_object* v_00_u03b2_1992_, lean_object* v_inst_1993_, lean_object* v_t_1994_, lean_object* v_k_1995_){
_start:
{
lean_object* v_res_1996_; 
v_res_1996_ = l_Std_DTreeMap_Raw_Const_getEntryLE_x21(v_00_u03b1_1990_, v_cmp_1991_, v_00_u03b2_1992_, v_inst_1993_, v_t_1994_, v_k_1995_);
lean_dec_ref(v_inst_1993_);
return v_res_1996_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x21___redArg(lean_object* v_cmp_1997_, lean_object* v_inst_1998_, lean_object* v_t_1999_, lean_object* v_k_2000_){
_start:
{
lean_object* v___x_2001_; lean_object* v___x_2002_; 
v___x_2001_ = lean_box(0);
v___x_2002_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_cmp_1997_, v_k_2000_, v___x_2001_, v_t_1999_);
if (!lean_is_scalar(v___x_2002_))
{
lean_object* v_val_2005_; 
v_val_2005_ = lean_ctor_get(v___x_2002_, 0);
lean_inc(v_val_2005_);
lean_dec_ref_known(v___x_2002_, 1);
return v_val_2005_;
}
else
{
lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2003_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_2004_ = l_panic___redArg(v_inst_1998_, v___x_2003_);
return v___x_2004_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x21___redArg___boxed(lean_object* v_cmp_2006_, lean_object* v_inst_2007_, lean_object* v_t_2008_, lean_object* v_k_2009_){
_start:
{
lean_object* v_res_2010_; 
v_res_2010_ = l_Std_DTreeMap_Raw_Const_getEntryLT_x21___redArg(v_cmp_2006_, v_inst_2007_, v_t_2008_, v_k_2009_);
lean_dec_ref(v_inst_2007_);
return v_res_2010_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x21(lean_object* v_00_u03b1_2011_, lean_object* v_cmp_2012_, lean_object* v_00_u03b2_2013_, lean_object* v_inst_2014_, lean_object* v_t_2015_, lean_object* v_k_2016_){
_start:
{
lean_object* v___x_2017_; lean_object* v___x_2018_; 
v___x_2017_ = lean_box(0);
v___x_2018_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_cmp_2012_, v_k_2016_, v___x_2017_, v_t_2015_);
if (!lean_is_scalar(v___x_2018_))
{
lean_object* v_val_2021_; 
v_val_2021_ = lean_ctor_get(v___x_2018_, 0);
lean_inc(v_val_2021_);
lean_dec_ref_known(v___x_2018_, 1);
return v_val_2021_;
}
else
{
lean_object* v___x_2019_; lean_object* v___x_2020_; 
v___x_2019_ = lean_obj_once(&l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Raw_getEntryGE_x21___redArg___closed__3);
v___x_2020_ = l_panic___redArg(v_inst_2014_, v___x_2019_);
return v___x_2020_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLT_x21___boxed(lean_object* v_00_u03b1_2022_, lean_object* v_cmp_2023_, lean_object* v_00_u03b2_2024_, lean_object* v_inst_2025_, lean_object* v_t_2026_, lean_object* v_k_2027_){
_start:
{
lean_object* v_res_2028_; 
v_res_2028_ = l_Std_DTreeMap_Raw_Const_getEntryLT_x21(v_00_u03b1_2022_, v_cmp_2023_, v_00_u03b2_2024_, v_inst_2025_, v_t_2026_, v_k_2027_);
lean_dec_ref(v_inst_2025_);
return v_res_2028_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGED___redArg(lean_object* v_cmp_2029_, lean_object* v_t_2030_, lean_object* v_k_2031_, lean_object* v_fallback_2032_){
_start:
{
lean_object* v___x_2033_; lean_object* v___x_2034_; 
v___x_2033_ = lean_box(0);
v___x_2034_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_cmp_2029_, v_k_2031_, v___x_2033_, v_t_2030_);
if (!lean_is_scalar(v___x_2034_))
{
lean_object* v_val_2035_; 
v_val_2035_ = lean_ctor_get(v___x_2034_, 0);
lean_inc(v_val_2035_);
lean_dec_ref_known(v___x_2034_, 1);
return v_val_2035_;
}
else
{
lean_inc_ref(v_fallback_2032_);
return v_fallback_2032_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGED___redArg___boxed(lean_object* v_cmp_2036_, lean_object* v_t_2037_, lean_object* v_k_2038_, lean_object* v_fallback_2039_){
_start:
{
lean_object* v_res_2040_; 
v_res_2040_ = l_Std_DTreeMap_Raw_Const_getEntryGED___redArg(v_cmp_2036_, v_t_2037_, v_k_2038_, v_fallback_2039_);
lean_dec_ref(v_fallback_2039_);
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGED(lean_object* v_00_u03b1_2041_, lean_object* v_cmp_2042_, lean_object* v_00_u03b2_2043_, lean_object* v_t_2044_, lean_object* v_k_2045_, lean_object* v_fallback_2046_){
_start:
{
lean_object* v___x_2047_; lean_object* v___x_2048_; 
v___x_2047_ = lean_box(0);
v___x_2048_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_cmp_2042_, v_k_2045_, v___x_2047_, v_t_2044_);
if (!lean_is_scalar(v___x_2048_))
{
lean_object* v_val_2049_; 
v_val_2049_ = lean_ctor_get(v___x_2048_, 0);
lean_inc(v_val_2049_);
lean_dec_ref_known(v___x_2048_, 1);
return v_val_2049_;
}
else
{
lean_inc_ref(v_fallback_2046_);
return v_fallback_2046_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGED___boxed(lean_object* v_00_u03b1_2050_, lean_object* v_cmp_2051_, lean_object* v_00_u03b2_2052_, lean_object* v_t_2053_, lean_object* v_k_2054_, lean_object* v_fallback_2055_){
_start:
{
lean_object* v_res_2056_; 
v_res_2056_ = l_Std_DTreeMap_Raw_Const_getEntryGED(v_00_u03b1_2050_, v_cmp_2051_, v_00_u03b2_2052_, v_t_2053_, v_k_2054_, v_fallback_2055_);
lean_dec_ref(v_fallback_2055_);
return v_res_2056_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGTD___redArg(lean_object* v_cmp_2057_, lean_object* v_t_2058_, lean_object* v_k_2059_, lean_object* v_fallback_2060_){
_start:
{
lean_object* v___x_2061_; lean_object* v___x_2062_; 
v___x_2061_ = lean_box(0);
v___x_2062_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_cmp_2057_, v_k_2059_, v___x_2061_, v_t_2058_);
if (!lean_is_scalar(v___x_2062_))
{
lean_object* v_val_2063_; 
v_val_2063_ = lean_ctor_get(v___x_2062_, 0);
lean_inc(v_val_2063_);
lean_dec_ref_known(v___x_2062_, 1);
return v_val_2063_;
}
else
{
lean_inc_ref(v_fallback_2060_);
return v_fallback_2060_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGTD___redArg___boxed(lean_object* v_cmp_2064_, lean_object* v_t_2065_, lean_object* v_k_2066_, lean_object* v_fallback_2067_){
_start:
{
lean_object* v_res_2068_; 
v_res_2068_ = l_Std_DTreeMap_Raw_Const_getEntryGTD___redArg(v_cmp_2064_, v_t_2065_, v_k_2066_, v_fallback_2067_);
lean_dec_ref(v_fallback_2067_);
return v_res_2068_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGTD(lean_object* v_00_u03b1_2069_, lean_object* v_cmp_2070_, lean_object* v_00_u03b2_2071_, lean_object* v_t_2072_, lean_object* v_k_2073_, lean_object* v_fallback_2074_){
_start:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; 
v___x_2075_ = lean_box(0);
v___x_2076_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_cmp_2070_, v_k_2073_, v___x_2075_, v_t_2072_);
if (!lean_is_scalar(v___x_2076_))
{
lean_object* v_val_2077_; 
v_val_2077_ = lean_ctor_get(v___x_2076_, 0);
lean_inc(v_val_2077_);
lean_dec_ref_known(v___x_2076_, 1);
return v_val_2077_;
}
else
{
lean_inc_ref(v_fallback_2074_);
return v_fallback_2074_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryGTD___boxed(lean_object* v_00_u03b1_2078_, lean_object* v_cmp_2079_, lean_object* v_00_u03b2_2080_, lean_object* v_t_2081_, lean_object* v_k_2082_, lean_object* v_fallback_2083_){
_start:
{
lean_object* v_res_2084_; 
v_res_2084_ = l_Std_DTreeMap_Raw_Const_getEntryGTD(v_00_u03b1_2078_, v_cmp_2079_, v_00_u03b2_2080_, v_t_2081_, v_k_2082_, v_fallback_2083_);
lean_dec_ref(v_fallback_2083_);
return v_res_2084_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLED___redArg(lean_object* v_cmp_2085_, lean_object* v_t_2086_, lean_object* v_k_2087_, lean_object* v_fallback_2088_){
_start:
{
lean_object* v___x_2089_; lean_object* v___x_2090_; 
v___x_2089_ = lean_box(0);
v___x_2090_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_cmp_2085_, v_k_2087_, v___x_2089_, v_t_2086_);
if (!lean_is_scalar(v___x_2090_))
{
lean_object* v_val_2091_; 
v_val_2091_ = lean_ctor_get(v___x_2090_, 0);
lean_inc(v_val_2091_);
lean_dec_ref_known(v___x_2090_, 1);
return v_val_2091_;
}
else
{
lean_inc_ref(v_fallback_2088_);
return v_fallback_2088_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLED___redArg___boxed(lean_object* v_cmp_2092_, lean_object* v_t_2093_, lean_object* v_k_2094_, lean_object* v_fallback_2095_){
_start:
{
lean_object* v_res_2096_; 
v_res_2096_ = l_Std_DTreeMap_Raw_Const_getEntryLED___redArg(v_cmp_2092_, v_t_2093_, v_k_2094_, v_fallback_2095_);
lean_dec_ref(v_fallback_2095_);
return v_res_2096_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLED(lean_object* v_00_u03b1_2097_, lean_object* v_cmp_2098_, lean_object* v_00_u03b2_2099_, lean_object* v_t_2100_, lean_object* v_k_2101_, lean_object* v_fallback_2102_){
_start:
{
lean_object* v___x_2103_; lean_object* v___x_2104_; 
v___x_2103_ = lean_box(0);
v___x_2104_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_cmp_2098_, v_k_2101_, v___x_2103_, v_t_2100_);
if (!lean_is_scalar(v___x_2104_))
{
lean_object* v_val_2105_; 
v_val_2105_ = lean_ctor_get(v___x_2104_, 0);
lean_inc(v_val_2105_);
lean_dec_ref_known(v___x_2104_, 1);
return v_val_2105_;
}
else
{
lean_inc_ref(v_fallback_2102_);
return v_fallback_2102_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLED___boxed(lean_object* v_00_u03b1_2106_, lean_object* v_cmp_2107_, lean_object* v_00_u03b2_2108_, lean_object* v_t_2109_, lean_object* v_k_2110_, lean_object* v_fallback_2111_){
_start:
{
lean_object* v_res_2112_; 
v_res_2112_ = l_Std_DTreeMap_Raw_Const_getEntryLED(v_00_u03b1_2106_, v_cmp_2107_, v_00_u03b2_2108_, v_t_2109_, v_k_2110_, v_fallback_2111_);
lean_dec_ref(v_fallback_2111_);
return v_res_2112_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLTD___redArg(lean_object* v_cmp_2113_, lean_object* v_t_2114_, lean_object* v_k_2115_, lean_object* v_fallback_2116_){
_start:
{
lean_object* v___x_2117_; lean_object* v___x_2118_; 
v___x_2117_ = lean_box(0);
v___x_2118_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_cmp_2113_, v_k_2115_, v___x_2117_, v_t_2114_);
if (!lean_is_scalar(v___x_2118_))
{
lean_object* v_val_2119_; 
v_val_2119_ = lean_ctor_get(v___x_2118_, 0);
lean_inc(v_val_2119_);
lean_dec_ref_known(v___x_2118_, 1);
return v_val_2119_;
}
else
{
lean_inc_ref(v_fallback_2116_);
return v_fallback_2116_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLTD___redArg___boxed(lean_object* v_cmp_2120_, lean_object* v_t_2121_, lean_object* v_k_2122_, lean_object* v_fallback_2123_){
_start:
{
lean_object* v_res_2124_; 
v_res_2124_ = l_Std_DTreeMap_Raw_Const_getEntryLTD___redArg(v_cmp_2120_, v_t_2121_, v_k_2122_, v_fallback_2123_);
lean_dec_ref(v_fallback_2123_);
return v_res_2124_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLTD(lean_object* v_00_u03b1_2125_, lean_object* v_cmp_2126_, lean_object* v_00_u03b2_2127_, lean_object* v_t_2128_, lean_object* v_k_2129_, lean_object* v_fallback_2130_){
_start:
{
lean_object* v___x_2131_; lean_object* v___x_2132_; 
v___x_2131_ = lean_box(0);
v___x_2132_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_cmp_2126_, v_k_2129_, v___x_2131_, v_t_2128_);
if (!lean_is_scalar(v___x_2132_))
{
lean_object* v_val_2133_; 
v_val_2133_ = lean_ctor_get(v___x_2132_, 0);
lean_inc(v_val_2133_);
lean_dec_ref_known(v___x_2132_, 1);
return v_val_2133_;
}
else
{
lean_inc_ref(v_fallback_2130_);
return v_fallback_2130_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_getEntryLTD___boxed(lean_object* v_00_u03b1_2134_, lean_object* v_cmp_2135_, lean_object* v_00_u03b2_2136_, lean_object* v_t_2137_, lean_object* v_k_2138_, lean_object* v_fallback_2139_){
_start:
{
lean_object* v_res_2140_; 
v_res_2140_ = l_Std_DTreeMap_Raw_Const_getEntryLTD(v_00_u03b1_2134_, v_cmp_2135_, v_00_u03b2_2136_, v_t_2137_, v_k_2138_, v_fallback_2139_);
lean_dec_ref(v_fallback_2139_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_filter___redArg(lean_object* v_f_2141_, lean_object* v_t_2142_){
_start:
{
lean_object* v___x_2143_; 
v___x_2143_ = l_Std_DTreeMap_Internal_Impl_filter_x21___redArg(v_f_2141_, v_t_2142_);
return v___x_2143_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_filter(lean_object* v_00_u03b1_2144_, lean_object* v_00_u03b2_2145_, lean_object* v_cmp_2146_, lean_object* v_f_2147_, lean_object* v_t_2148_){
_start:
{
lean_object* v___x_2149_; 
v___x_2149_ = l_Std_DTreeMap_Internal_Impl_filter_x21___redArg(v_f_2147_, v_t_2148_);
return v___x_2149_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_filter___boxed(lean_object* v_00_u03b1_2150_, lean_object* v_00_u03b2_2151_, lean_object* v_cmp_2152_, lean_object* v_f_2153_, lean_object* v_t_2154_){
_start:
{
lean_object* v_res_2155_; 
v_res_2155_ = l_Std_DTreeMap_Raw_filter(v_00_u03b1_2150_, v_00_u03b2_2151_, v_cmp_2152_, v_f_2153_, v_t_2154_);
lean_dec_ref(v_cmp_2152_);
return v_res_2155_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldlM___redArg(lean_object* v_inst_2156_, lean_object* v_f_2157_, lean_object* v_init_2158_, lean_object* v_t_2159_){
_start:
{
lean_object* v___x_2160_; 
v___x_2160_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_2156_, v_f_2157_, v_init_2158_, v_t_2159_);
return v___x_2160_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldlM(lean_object* v_00_u03b1_2161_, lean_object* v_00_u03b2_2162_, lean_object* v_cmp_2163_, lean_object* v_00_u03b4_2164_, lean_object* v_m_2165_, lean_object* v_inst_2166_, lean_object* v_f_2167_, lean_object* v_init_2168_, lean_object* v_t_2169_){
_start:
{
lean_object* v___x_2170_; 
v___x_2170_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_2166_, v_f_2167_, v_init_2168_, v_t_2169_);
return v___x_2170_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldlM___boxed(lean_object* v_00_u03b1_2171_, lean_object* v_00_u03b2_2172_, lean_object* v_cmp_2173_, lean_object* v_00_u03b4_2174_, lean_object* v_m_2175_, lean_object* v_inst_2176_, lean_object* v_f_2177_, lean_object* v_init_2178_, lean_object* v_t_2179_){
_start:
{
lean_object* v_res_2180_; 
v_res_2180_ = l_Std_DTreeMap_Raw_foldlM(v_00_u03b1_2171_, v_00_u03b2_2172_, v_cmp_2173_, v_00_u03b4_2174_, v_m_2175_, v_inst_2176_, v_f_2177_, v_init_2178_, v_t_2179_);
lean_dec_ref(v_cmp_2173_);
return v_res_2180_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldl___redArg(lean_object* v_f_2181_, lean_object* v_init_2182_, lean_object* v_t_2183_){
_start:
{
lean_object* v___x_2184_; 
v___x_2184_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v_f_2181_, v_init_2182_, v_t_2183_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldl(lean_object* v_00_u03b1_2185_, lean_object* v_00_u03b2_2186_, lean_object* v_cmp_2187_, lean_object* v_00_u03b4_2188_, lean_object* v_f_2189_, lean_object* v_init_2190_, lean_object* v_t_2191_){
_start:
{
lean_object* v___x_2192_; 
v___x_2192_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v_f_2189_, v_init_2190_, v_t_2191_);
return v___x_2192_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldl___boxed(lean_object* v_00_u03b1_2193_, lean_object* v_00_u03b2_2194_, lean_object* v_cmp_2195_, lean_object* v_00_u03b4_2196_, lean_object* v_f_2197_, lean_object* v_init_2198_, lean_object* v_t_2199_){
_start:
{
lean_object* v_res_2200_; 
v_res_2200_ = l_Std_DTreeMap_Raw_foldl(v_00_u03b1_2193_, v_00_u03b2_2194_, v_cmp_2195_, v_00_u03b4_2196_, v_f_2197_, v_init_2198_, v_t_2199_);
lean_dec_ref(v_cmp_2195_);
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldrM___redArg(lean_object* v_inst_2201_, lean_object* v_f_2202_, lean_object* v_init_2203_, lean_object* v_t_2204_){
_start:
{
lean_object* v___x_2205_; 
v___x_2205_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v_inst_2201_, v_f_2202_, v_init_2203_, v_t_2204_);
return v___x_2205_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldrM(lean_object* v_00_u03b1_2206_, lean_object* v_00_u03b2_2207_, lean_object* v_cmp_2208_, lean_object* v_00_u03b4_2209_, lean_object* v_m_2210_, lean_object* v_inst_2211_, lean_object* v_f_2212_, lean_object* v_init_2213_, lean_object* v_t_2214_){
_start:
{
lean_object* v___x_2215_; 
v___x_2215_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v_inst_2211_, v_f_2212_, v_init_2213_, v_t_2214_);
return v___x_2215_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldrM___boxed(lean_object* v_00_u03b1_2216_, lean_object* v_00_u03b2_2217_, lean_object* v_cmp_2218_, lean_object* v_00_u03b4_2219_, lean_object* v_m_2220_, lean_object* v_inst_2221_, lean_object* v_f_2222_, lean_object* v_init_2223_, lean_object* v_t_2224_){
_start:
{
lean_object* v_res_2225_; 
v_res_2225_ = l_Std_DTreeMap_Raw_foldrM(v_00_u03b1_2216_, v_00_u03b2_2217_, v_cmp_2218_, v_00_u03b4_2219_, v_m_2220_, v_inst_2221_, v_f_2222_, v_init_2223_, v_t_2224_);
lean_dec_ref(v_cmp_2218_);
return v_res_2225_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldr___redArg___lam__0(lean_object* v_f_2226_, lean_object* v_x1_2227_, lean_object* v_x2_2228_, lean_object* v_x3_2229_){
_start:
{
lean_object* v___x_2230_; 
v___x_2230_ = lean_apply_3(v_f_2226_, v_x1_2227_, v_x2_2228_, v_x3_2229_);
return v___x_2230_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldr___redArg(lean_object* v_f_2250_, lean_object* v_init_2251_, lean_object* v_t_2252_){
_start:
{
lean_object* v___f_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
v___f_2253_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_foldr___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2253_, 0, v_f_2250_);
v___x_2254_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2255_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_2254_, v___f_2253_, v_init_2251_, v_t_2252_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldr(lean_object* v_00_u03b1_2256_, lean_object* v_00_u03b2_2257_, lean_object* v_cmp_2258_, lean_object* v_00_u03b4_2259_, lean_object* v_f_2260_, lean_object* v_init_2261_, lean_object* v_t_2262_){
_start:
{
lean_object* v___f_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; 
v___f_2263_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_foldr___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2263_, 0, v_f_2260_);
v___x_2264_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2265_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_2264_, v___f_2263_, v_init_2261_, v_t_2262_);
return v___x_2265_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_foldr___boxed(lean_object* v_00_u03b1_2266_, lean_object* v_00_u03b2_2267_, lean_object* v_cmp_2268_, lean_object* v_00_u03b4_2269_, lean_object* v_f_2270_, lean_object* v_init_2271_, lean_object* v_t_2272_){
_start:
{
lean_object* v_res_2273_; 
v_res_2273_ = l_Std_DTreeMap_Raw_foldr(v_00_u03b1_2266_, v_00_u03b2_2267_, v_cmp_2268_, v_00_u03b4_2269_, v_f_2270_, v_init_2271_, v_t_2272_);
lean_dec_ref(v_cmp_2268_);
return v_res_2273_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_partition___redArg___lam__0(lean_object* v_f_2274_, lean_object* v_cmp_2275_, lean_object* v_x_2276_, lean_object* v_a_2277_, lean_object* v_b_2278_){
_start:
{
lean_object* v_fst_2279_; lean_object* v_snd_2280_; lean_object* v___x_2282_; uint8_t v_isShared_2283_; uint8_t v_isSharedCheck_2294_; 
v_fst_2279_ = lean_ctor_get(v_x_2276_, 0);
v_snd_2280_ = lean_ctor_get(v_x_2276_, 1);
v_isSharedCheck_2294_ = !lean_is_exclusive(v_x_2276_);
if (v_isSharedCheck_2294_ == 0)
{
v___x_2282_ = v_x_2276_;
v_isShared_2283_ = v_isSharedCheck_2294_;
goto v_resetjp_2281_;
}
else
{
lean_inc(v_snd_2280_);
lean_inc(v_fst_2279_);
lean_dec(v_x_2276_);
v___x_2282_ = lean_box(0);
v_isShared_2283_ = v_isSharedCheck_2294_;
goto v_resetjp_2281_;
}
v_resetjp_2281_:
{
lean_object* v___x_2284_; uint8_t v___x_2285_; 
lean_inc(v_b_2278_);
lean_inc(v_a_2277_);
v___x_2284_ = lean_apply_2(v_f_2274_, v_a_2277_, v_b_2278_);
v___x_2285_ = lean_unbox(v___x_2284_);
if (v___x_2285_ == 0)
{
lean_object* v___x_2286_; lean_object* v___x_2288_; 
v___x_2286_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_2275_, v_a_2277_, v_b_2278_, v_snd_2280_);
if (v_isShared_2283_ == 0)
{
lean_ctor_set(v___x_2282_, 1, v___x_2286_);
v___x_2288_ = v___x_2282_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v_fst_2279_);
lean_ctor_set(v_reuseFailAlloc_2289_, 1, v___x_2286_);
v___x_2288_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
return v___x_2288_;
}
}
else
{
lean_object* v___x_2290_; lean_object* v___x_2292_; 
v___x_2290_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_2275_, v_a_2277_, v_b_2278_, v_fst_2279_);
if (v_isShared_2283_ == 0)
{
lean_ctor_set(v___x_2282_, 0, v___x_2290_);
v___x_2292_ = v___x_2282_;
goto v_reusejp_2291_;
}
else
{
lean_object* v_reuseFailAlloc_2293_; 
v_reuseFailAlloc_2293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2293_, 0, v___x_2290_);
lean_ctor_set(v_reuseFailAlloc_2293_, 1, v_snd_2280_);
v___x_2292_ = v_reuseFailAlloc_2293_;
goto v_reusejp_2291_;
}
v_reusejp_2291_:
{
return v___x_2292_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_partition___redArg(lean_object* v_cmp_2297_, lean_object* v_f_2298_, lean_object* v_t_2299_){
_start:
{
lean_object* v___f_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; 
v___f_2300_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_partition___redArg___lam__0), 5, 2);
lean_closure_set(v___f_2300_, 0, v_f_2298_);
lean_closure_set(v___f_2300_, 1, v_cmp_2297_);
v___x_2301_ = ((lean_object*)(l_Std_DTreeMap_Raw_partition___redArg___closed__0));
v___x_2302_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2300_, v___x_2301_, v_t_2299_);
return v___x_2302_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_partition(lean_object* v_00_u03b1_2303_, lean_object* v_00_u03b2_2304_, lean_object* v_cmp_2305_, lean_object* v_f_2306_, lean_object* v_t_2307_){
_start:
{
lean_object* v___f_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; 
v___f_2308_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_partition___redArg___lam__0), 5, 2);
lean_closure_set(v___f_2308_, 0, v_f_2306_);
lean_closure_set(v___f_2308_, 1, v_cmp_2305_);
v___x_2309_ = ((lean_object*)(l_Std_DTreeMap_Raw_partition___redArg___closed__0));
v___x_2310_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2308_, v___x_2309_, v_t_2307_);
return v___x_2310_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forM___redArg___lam__0(lean_object* v_f_2311_, lean_object* v_x_2312_, lean_object* v_k_2313_, lean_object* v_v_2314_){
_start:
{
lean_object* v___x_2315_; 
v___x_2315_ = lean_apply_2(v_f_2311_, v_k_2313_, v_v_2314_);
return v___x_2315_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forM___redArg(lean_object* v_inst_2316_, lean_object* v_f_2317_, lean_object* v_t_2318_){
_start:
{
lean_object* v___f_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; 
v___f_2319_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2319_, 0, v_f_2317_);
v___x_2320_ = lean_box(0);
v___x_2321_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_2316_, v___f_2319_, v___x_2320_, v_t_2318_);
return v___x_2321_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forM(lean_object* v_00_u03b1_2322_, lean_object* v_00_u03b2_2323_, lean_object* v_cmp_2324_, lean_object* v_m_2325_, lean_object* v_inst_2326_, lean_object* v_f_2327_, lean_object* v_t_2328_){
_start:
{
lean_object* v___f_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; 
v___f_2329_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2329_, 0, v_f_2327_);
v___x_2330_ = lean_box(0);
v___x_2331_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_2326_, v___f_2329_, v___x_2330_, v_t_2328_);
return v___x_2331_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forM___boxed(lean_object* v_00_u03b1_2332_, lean_object* v_00_u03b2_2333_, lean_object* v_cmp_2334_, lean_object* v_m_2335_, lean_object* v_inst_2336_, lean_object* v_f_2337_, lean_object* v_t_2338_){
_start:
{
lean_object* v_res_2339_; 
v_res_2339_ = l_Std_DTreeMap_Raw_forM(v_00_u03b1_2332_, v_00_u03b2_2333_, v_cmp_2334_, v_m_2335_, v_inst_2336_, v_f_2337_, v_t_2338_);
lean_dec_ref(v_cmp_2334_);
return v_res_2339_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forIn___redArg___lam__0(lean_object* v_toPure_2340_, lean_object* v_____do__lift_2341_){
_start:
{
lean_object* v_a_2342_; lean_object* v___x_2343_; 
v_a_2342_ = lean_ctor_get(v_____do__lift_2341_, 0);
lean_inc(v_a_2342_);
lean_dec_ref(v_____do__lift_2341_);
v___x_2343_ = lean_apply_2(v_toPure_2340_, lean_box(0), v_a_2342_);
return v___x_2343_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forIn___redArg(lean_object* v_inst_2344_, lean_object* v_f_2345_, lean_object* v_init_2346_, lean_object* v_t_2347_){
_start:
{
lean_object* v_toApplicative_2348_; lean_object* v_toBind_2349_; lean_object* v_toPure_2350_; lean_object* v___x_2351_; lean_object* v___f_2352_; lean_object* v___x_2353_; 
v_toApplicative_2348_ = lean_ctor_get(v_inst_2344_, 0);
v_toBind_2349_ = lean_ctor_get(v_inst_2344_, 1);
lean_inc(v_toBind_2349_);
v_toPure_2350_ = lean_ctor_get(v_toApplicative_2348_, 1);
lean_inc(v_toPure_2350_);
v___x_2351_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_2344_, v_f_2345_, v_init_2346_, v_t_2347_);
v___f_2352_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2352_, 0, v_toPure_2350_);
v___x_2353_ = lean_apply_4(v_toBind_2349_, lean_box(0), lean_box(0), v___x_2351_, v___f_2352_);
return v___x_2353_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forIn(lean_object* v_00_u03b1_2354_, lean_object* v_00_u03b2_2355_, lean_object* v_cmp_2356_, lean_object* v_00_u03b4_2357_, lean_object* v_m_2358_, lean_object* v_inst_2359_, lean_object* v_f_2360_, lean_object* v_init_2361_, lean_object* v_t_2362_){
_start:
{
lean_object* v_toApplicative_2363_; lean_object* v_toBind_2364_; lean_object* v_toPure_2365_; lean_object* v___x_2366_; lean_object* v___f_2367_; lean_object* v___x_2368_; 
v_toApplicative_2363_ = lean_ctor_get(v_inst_2359_, 0);
v_toBind_2364_ = lean_ctor_get(v_inst_2359_, 1);
lean_inc(v_toBind_2364_);
v_toPure_2365_ = lean_ctor_get(v_toApplicative_2363_, 1);
lean_inc(v_toPure_2365_);
v___x_2366_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_2359_, v_f_2360_, v_init_2361_, v_t_2362_);
v___f_2367_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2367_, 0, v_toPure_2365_);
v___x_2368_ = lean_apply_4(v_toBind_2364_, lean_box(0), lean_box(0), v___x_2366_, v___f_2367_);
return v___x_2368_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_forIn___boxed(lean_object* v_00_u03b1_2369_, lean_object* v_00_u03b2_2370_, lean_object* v_cmp_2371_, lean_object* v_00_u03b4_2372_, lean_object* v_m_2373_, lean_object* v_inst_2374_, lean_object* v_f_2375_, lean_object* v_init_2376_, lean_object* v_t_2377_){
_start:
{
lean_object* v_res_2378_; 
v_res_2378_ = l_Std_DTreeMap_Raw_forIn(v_00_u03b1_2369_, v_00_u03b2_2370_, v_cmp_2371_, v_00_u03b4_2372_, v_m_2373_, v_inst_2374_, v_f_2375_, v_init_2376_, v_t_2377_);
lean_dec_ref(v_cmp_2371_);
return v_res_2378_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForMSigmaOfMonad___redArg___lam__0(lean_object* v_f_2379_, lean_object* v_x_2380_, lean_object* v_k_2381_, lean_object* v_v_2382_){
_start:
{
lean_object* v___x_2383_; lean_object* v___x_2384_; 
v___x_2383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2383_, 0, v_k_2381_);
lean_ctor_set(v___x_2383_, 1, v_v_2382_);
v___x_2384_ = lean_apply_1(v_f_2379_, v___x_2383_);
return v___x_2384_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForMSigmaOfMonad___redArg___lam__1(lean_object* v_inst_2385_, lean_object* v_t_2386_, lean_object* v_f_2387_){
_start:
{
lean_object* v___f_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; 
v___f_2388_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_instForMSigmaOfMonad___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2388_, 0, v_f_2387_);
v___x_2389_ = lean_box(0);
v___x_2390_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_2385_, v___f_2388_, v___x_2389_, v_t_2386_);
return v___x_2390_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForMSigmaOfMonad___redArg(lean_object* v_inst_2391_){
_start:
{
lean_object* v___f_2392_; 
v___f_2392_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_instForMSigmaOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2392_, 0, v_inst_2391_);
return v___f_2392_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForMSigmaOfMonad(lean_object* v_00_u03b1_2393_, lean_object* v_00_u03b2_2394_, lean_object* v_cmp_2395_, lean_object* v_m_2396_, lean_object* v_inst_2397_){
_start:
{
lean_object* v___f_2398_; 
v___f_2398_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_instForMSigmaOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2398_, 0, v_inst_2397_);
return v___f_2398_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForMSigmaOfMonad___boxed(lean_object* v_00_u03b1_2399_, lean_object* v_00_u03b2_2400_, lean_object* v_cmp_2401_, lean_object* v_m_2402_, lean_object* v_inst_2403_){
_start:
{
lean_object* v_res_2404_; 
v_res_2404_ = l_Std_DTreeMap_Raw_instForMSigmaOfMonad(v_00_u03b1_2399_, v_00_u03b2_2400_, v_cmp_2401_, v_m_2402_, v_inst_2403_);
lean_dec_ref(v_cmp_2401_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForInSigmaOfMonad___redArg___lam__0(lean_object* v_f_2405_, lean_object* v_a_2406_, lean_object* v_b_2407_, lean_object* v_acc_2408_){
_start:
{
lean_object* v___x_2409_; lean_object* v___x_2410_; 
v___x_2409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2409_, 0, v_a_2406_);
lean_ctor_set(v___x_2409_, 1, v_b_2407_);
v___x_2410_ = lean_apply_2(v_f_2405_, v___x_2409_, v_acc_2408_);
return v___x_2410_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForInSigmaOfMonad___redArg___lam__2(lean_object* v_inst_2411_, lean_object* v_00_u03b2_2412_, lean_object* v_t_2413_, lean_object* v_init_2414_, lean_object* v_f_2415_){
_start:
{
lean_object* v_toApplicative_2416_; lean_object* v_toBind_2417_; lean_object* v_toPure_2418_; lean_object* v___f_2419_; lean_object* v___x_2420_; lean_object* v___f_2421_; lean_object* v___x_2422_; 
v_toApplicative_2416_ = lean_ctor_get(v_inst_2411_, 0);
v_toBind_2417_ = lean_ctor_get(v_inst_2411_, 1);
lean_inc(v_toBind_2417_);
v_toPure_2418_ = lean_ctor_get(v_toApplicative_2416_, 1);
lean_inc(v_toPure_2418_);
v___f_2419_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_instForInSigmaOfMonad___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2419_, 0, v_f_2415_);
v___x_2420_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_2411_, v___f_2419_, v_init_2414_, v_t_2413_);
v___f_2421_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2421_, 0, v_toPure_2418_);
v___x_2422_ = lean_apply_4(v_toBind_2417_, lean_box(0), lean_box(0), v___x_2420_, v___f_2421_);
return v___x_2422_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForInSigmaOfMonad___redArg(lean_object* v_inst_2423_){
_start:
{
lean_object* v___f_2424_; 
v___f_2424_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_instForInSigmaOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2424_, 0, v_inst_2423_);
return v___f_2424_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForInSigmaOfMonad(lean_object* v_00_u03b1_2425_, lean_object* v_00_u03b2_2426_, lean_object* v_cmp_2427_, lean_object* v_m_2428_, lean_object* v_inst_2429_){
_start:
{
lean_object* v___f_2430_; 
v___f_2430_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_instForInSigmaOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2430_, 0, v_inst_2429_);
return v___f_2430_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instForInSigmaOfMonad___boxed(lean_object* v_00_u03b1_2431_, lean_object* v_00_u03b2_2432_, lean_object* v_cmp_2433_, lean_object* v_m_2434_, lean_object* v_inst_2435_){
_start:
{
lean_object* v_res_2436_; 
v_res_2436_ = l_Std_DTreeMap_Raw_instForInSigmaOfMonad(v_00_u03b1_2431_, v_00_u03b2_2432_, v_cmp_2433_, v_m_2434_, v_inst_2435_);
lean_dec_ref(v_cmp_2433_);
return v_res_2436_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forMUncurried___redArg___lam__0(lean_object* v_f_2437_, lean_object* v_x_2438_, lean_object* v_k_2439_, lean_object* v_v_2440_){
_start:
{
lean_object* v___x_2441_; lean_object* v___x_2442_; 
v___x_2441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2441_, 0, v_k_2439_);
lean_ctor_set(v___x_2441_, 1, v_v_2440_);
v___x_2442_ = lean_apply_1(v_f_2437_, v___x_2441_);
return v___x_2442_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forMUncurried___redArg(lean_object* v_inst_2443_, lean_object* v_f_2444_, lean_object* v_t_2445_){
_start:
{
lean_object* v___f_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; 
v___f_2446_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_forMUncurried___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2446_, 0, v_f_2444_);
v___x_2447_ = lean_box(0);
v___x_2448_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_2443_, v___f_2446_, v___x_2447_, v_t_2445_);
return v___x_2448_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forMUncurried(lean_object* v_00_u03b1_2449_, lean_object* v_cmp_2450_, lean_object* v_m_2451_, lean_object* v_inst_2452_, lean_object* v_00_u03b2_2453_, lean_object* v_f_2454_, lean_object* v_t_2455_){
_start:
{
lean_object* v___f_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___f_2456_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_forMUncurried___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2456_, 0, v_f_2454_);
v___x_2457_ = lean_box(0);
v___x_2458_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_2452_, v___f_2456_, v___x_2457_, v_t_2455_);
return v___x_2458_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forMUncurried___boxed(lean_object* v_00_u03b1_2459_, lean_object* v_cmp_2460_, lean_object* v_m_2461_, lean_object* v_inst_2462_, lean_object* v_00_u03b2_2463_, lean_object* v_f_2464_, lean_object* v_t_2465_){
_start:
{
lean_object* v_res_2466_; 
v_res_2466_ = l_Std_DTreeMap_Raw_Const_forMUncurried(v_00_u03b1_2459_, v_cmp_2460_, v_m_2461_, v_inst_2462_, v_00_u03b2_2463_, v_f_2464_, v_t_2465_);
lean_dec_ref(v_cmp_2460_);
return v_res_2466_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forInUncurried___redArg___lam__0(lean_object* v_f_2467_, lean_object* v_a_2468_, lean_object* v_b_2469_, lean_object* v_d_2470_){
_start:
{
lean_object* v___x_2471_; lean_object* v___x_2472_; 
v___x_2471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2471_, 0, v_a_2468_);
lean_ctor_set(v___x_2471_, 1, v_b_2469_);
v___x_2472_ = lean_apply_2(v_f_2467_, v___x_2471_, v_d_2470_);
return v___x_2472_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forInUncurried___redArg(lean_object* v_inst_2473_, lean_object* v_f_2474_, lean_object* v_init_2475_, lean_object* v_t_2476_){
_start:
{
lean_object* v_toApplicative_2477_; lean_object* v_toBind_2478_; lean_object* v_toPure_2479_; lean_object* v___f_2480_; lean_object* v___x_2481_; lean_object* v___f_2482_; lean_object* v___x_2483_; 
v_toApplicative_2477_ = lean_ctor_get(v_inst_2473_, 0);
v_toBind_2478_ = lean_ctor_get(v_inst_2473_, 1);
lean_inc(v_toBind_2478_);
v_toPure_2479_ = lean_ctor_get(v_toApplicative_2477_, 1);
lean_inc(v_toPure_2479_);
v___f_2480_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_forInUncurried___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2480_, 0, v_f_2474_);
v___x_2481_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_2473_, v___f_2480_, v_init_2475_, v_t_2476_);
v___f_2482_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2482_, 0, v_toPure_2479_);
v___x_2483_ = lean_apply_4(v_toBind_2478_, lean_box(0), lean_box(0), v___x_2481_, v___f_2482_);
return v___x_2483_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forInUncurried(lean_object* v_00_u03b1_2484_, lean_object* v_cmp_2485_, lean_object* v_00_u03b4_2486_, lean_object* v_m_2487_, lean_object* v_inst_2488_, lean_object* v_00_u03b2_2489_, lean_object* v_f_2490_, lean_object* v_init_2491_, lean_object* v_t_2492_){
_start:
{
lean_object* v_toApplicative_2493_; lean_object* v_toBind_2494_; lean_object* v_toPure_2495_; lean_object* v___f_2496_; lean_object* v___x_2497_; lean_object* v___f_2498_; lean_object* v___x_2499_; 
v_toApplicative_2493_ = lean_ctor_get(v_inst_2488_, 0);
v_toBind_2494_ = lean_ctor_get(v_inst_2488_, 1);
lean_inc(v_toBind_2494_);
v_toPure_2495_ = lean_ctor_get(v_toApplicative_2493_, 1);
lean_inc(v_toPure_2495_);
v___f_2496_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_forInUncurried___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2496_, 0, v_f_2490_);
v___x_2497_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_2488_, v___f_2496_, v_init_2491_, v_t_2492_);
v___f_2498_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2498_, 0, v_toPure_2495_);
v___x_2499_ = lean_apply_4(v_toBind_2494_, lean_box(0), lean_box(0), v___x_2497_, v___f_2498_);
return v___x_2499_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_forInUncurried___boxed(lean_object* v_00_u03b1_2500_, lean_object* v_cmp_2501_, lean_object* v_00_u03b4_2502_, lean_object* v_m_2503_, lean_object* v_inst_2504_, lean_object* v_00_u03b2_2505_, lean_object* v_f_2506_, lean_object* v_init_2507_, lean_object* v_t_2508_){
_start:
{
lean_object* v_res_2509_; 
v_res_2509_ = l_Std_DTreeMap_Raw_Const_forInUncurried(v_00_u03b1_2500_, v_cmp_2501_, v_00_u03b4_2502_, v_m_2503_, v_inst_2504_, v_00_u03b2_2505_, v_f_2506_, v_init_2507_, v_t_2508_);
lean_dec_ref(v_cmp_2501_);
return v_res_2509_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_any___redArg___lam__0(lean_object* v_p_2510_, lean_object* v___x_2511_, lean_object* v___x_2512_, lean_object* v_a_2513_, lean_object* v_b_2514_, lean_object* v_acc_2515_){
_start:
{
lean_object* v___x_2516_; uint8_t v___x_2517_; 
v___x_2516_ = lean_apply_2(v_p_2510_, v_a_2513_, v_b_2514_);
v___x_2517_ = lean_unbox(v___x_2516_);
if (v___x_2517_ == 0)
{
lean_object* v___x_2518_; 
v___x_2518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2511_);
return v___x_2518_;
}
else
{
lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; 
lean_dec_ref(v___x_2511_);
v___x_2519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2519_, 0, v___x_2516_);
v___x_2520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2520_, 0, v___x_2519_);
lean_ctor_set(v___x_2520_, 1, v___x_2512_);
v___x_2521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2521_, 0, v___x_2520_);
return v___x_2521_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_any___redArg___lam__0___boxed(lean_object* v_p_2522_, lean_object* v___x_2523_, lean_object* v___x_2524_, lean_object* v_a_2525_, lean_object* v_b_2526_, lean_object* v_acc_2527_){
_start:
{
lean_object* v_res_2528_; 
v_res_2528_ = l_Std_DTreeMap_Raw_any___redArg___lam__0(v_p_2522_, v___x_2523_, v___x_2524_, v_a_2525_, v_b_2526_, v_acc_2527_);
lean_dec_ref(v_acc_2527_);
return v_res_2528_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_any___redArg(lean_object* v_t_2532_, lean_object* v_p_2533_){
_start:
{
lean_object* v___y_2535_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___f_2543_; lean_object* v___x_2544_; lean_object* v_a_2545_; 
v___x_2540_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2541_ = lean_box(0);
v___x_2542_ = ((lean_object*)(l_Std_DTreeMap_Raw_any___redArg___closed__0));
v___f_2543_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_any___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2543_, 0, v_p_2533_);
lean_closure_set(v___f_2543_, 1, v___x_2542_);
lean_closure_set(v___f_2543_, 2, v___x_2541_);
v___x_2544_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_2540_, v___f_2543_, v___x_2542_, v_t_2532_);
v_a_2545_ = lean_ctor_get(v___x_2544_, 0);
lean_inc(v_a_2545_);
lean_dec(v___x_2544_);
v___y_2535_ = v_a_2545_;
goto v___jp_2534_;
v___jp_2534_:
{
lean_object* v_fst_2536_; 
v_fst_2536_ = lean_ctor_get(v___y_2535_, 0);
lean_inc(v_fst_2536_);
lean_dec_ref(v___y_2535_);
if (!lean_is_scalar(v_fst_2536_))
{
lean_object* v_val_2538_; uint8_t v___x_2539_; 
v_val_2538_ = lean_ctor_get(v_fst_2536_, 0);
lean_inc(v_val_2538_);
lean_dec_ref_known(v_fst_2536_, 1);
v___x_2539_ = lean_unbox(v_val_2538_);
lean_dec(v_val_2538_);
return v___x_2539_;
}
else
{
uint8_t v___x_2537_; 
v___x_2537_ = 0;
return v___x_2537_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_any___redArg___boxed(lean_object* v_t_2546_, lean_object* v_p_2547_){
_start:
{
uint8_t v_res_2548_; lean_object* v_r_2549_; 
v_res_2548_ = l_Std_DTreeMap_Raw_any___redArg(v_t_2546_, v_p_2547_);
v_r_2549_ = lean_box(v_res_2548_);
return v_r_2549_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_any(lean_object* v_00_u03b1_2550_, lean_object* v_00_u03b2_2551_, lean_object* v_cmp_2552_, lean_object* v_t_2553_, lean_object* v_p_2554_){
_start:
{
lean_object* v___y_2556_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___f_2564_; lean_object* v___x_2565_; lean_object* v_a_2566_; 
v___x_2561_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2562_ = lean_box(0);
v___x_2563_ = ((lean_object*)(l_Std_DTreeMap_Raw_any___redArg___closed__0));
v___f_2564_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_any___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2564_, 0, v_p_2554_);
lean_closure_set(v___f_2564_, 1, v___x_2563_);
lean_closure_set(v___f_2564_, 2, v___x_2562_);
v___x_2565_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_2561_, v___f_2564_, v___x_2563_, v_t_2553_);
v_a_2566_ = lean_ctor_get(v___x_2565_, 0);
lean_inc(v_a_2566_);
lean_dec(v___x_2565_);
v___y_2556_ = v_a_2566_;
goto v___jp_2555_;
v___jp_2555_:
{
lean_object* v_fst_2557_; 
v_fst_2557_ = lean_ctor_get(v___y_2556_, 0);
lean_inc(v_fst_2557_);
lean_dec_ref(v___y_2556_);
if (!lean_is_scalar(v_fst_2557_))
{
lean_object* v_val_2559_; uint8_t v___x_2560_; 
v_val_2559_ = lean_ctor_get(v_fst_2557_, 0);
lean_inc(v_val_2559_);
lean_dec_ref_known(v_fst_2557_, 1);
v___x_2560_ = lean_unbox(v_val_2559_);
lean_dec(v_val_2559_);
return v___x_2560_;
}
else
{
uint8_t v___x_2558_; 
v___x_2558_ = 0;
return v___x_2558_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_any___boxed(lean_object* v_00_u03b1_2567_, lean_object* v_00_u03b2_2568_, lean_object* v_cmp_2569_, lean_object* v_t_2570_, lean_object* v_p_2571_){
_start:
{
uint8_t v_res_2572_; lean_object* v_r_2573_; 
v_res_2572_ = l_Std_DTreeMap_Raw_any(v_00_u03b1_2567_, v_00_u03b2_2568_, v_cmp_2569_, v_t_2570_, v_p_2571_);
lean_dec_ref(v_cmp_2569_);
v_r_2573_ = lean_box(v_res_2572_);
return v_r_2573_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_all___redArg___lam__0(lean_object* v_p_2574_, lean_object* v___x_2575_, lean_object* v___x_2576_, lean_object* v_a_2577_, lean_object* v_b_2578_, lean_object* v_acc_2579_){
_start:
{
lean_object* v___x_2580_; uint8_t v___x_2581_; 
v___x_2580_ = lean_apply_2(v_p_2574_, v_a_2577_, v_b_2578_);
v___x_2581_ = lean_unbox(v___x_2580_);
if (v___x_2581_ == 0)
{
lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; 
lean_dec_ref(v___x_2576_);
v___x_2582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2582_, 0, v___x_2580_);
v___x_2583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2583_, 0, v___x_2582_);
lean_ctor_set(v___x_2583_, 1, v___x_2575_);
v___x_2584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2584_, 0, v___x_2583_);
return v___x_2584_;
}
else
{
lean_object* v___x_2585_; 
v___x_2585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2585_, 0, v___x_2576_);
return v___x_2585_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_all___redArg___lam__0___boxed(lean_object* v_p_2586_, lean_object* v___x_2587_, lean_object* v___x_2588_, lean_object* v_a_2589_, lean_object* v_b_2590_, lean_object* v_acc_2591_){
_start:
{
lean_object* v_res_2592_; 
v_res_2592_ = l_Std_DTreeMap_Raw_all___redArg___lam__0(v_p_2586_, v___x_2587_, v___x_2588_, v_a_2589_, v_b_2590_, v_acc_2591_);
lean_dec_ref(v_acc_2591_);
return v_res_2592_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_all___redArg(lean_object* v_t_2593_, lean_object* v_p_2594_){
_start:
{
lean_object* v___y_2596_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___f_2604_; lean_object* v___x_2605_; lean_object* v_a_2606_; 
v___x_2601_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2602_ = lean_box(0);
v___x_2603_ = ((lean_object*)(l_Std_DTreeMap_Raw_any___redArg___closed__0));
v___f_2604_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_all___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2604_, 0, v_p_2594_);
lean_closure_set(v___f_2604_, 1, v___x_2602_);
lean_closure_set(v___f_2604_, 2, v___x_2603_);
v___x_2605_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_2601_, v___f_2604_, v___x_2603_, v_t_2593_);
v_a_2606_ = lean_ctor_get(v___x_2605_, 0);
lean_inc(v_a_2606_);
lean_dec(v___x_2605_);
v___y_2596_ = v_a_2606_;
goto v___jp_2595_;
v___jp_2595_:
{
lean_object* v_fst_2597_; 
v_fst_2597_ = lean_ctor_get(v___y_2596_, 0);
lean_inc(v_fst_2597_);
lean_dec_ref(v___y_2596_);
if (!lean_is_scalar(v_fst_2597_))
{
lean_object* v_val_2599_; uint8_t v___x_2600_; 
v_val_2599_ = lean_ctor_get(v_fst_2597_, 0);
lean_inc(v_val_2599_);
lean_dec_ref_known(v_fst_2597_, 1);
v___x_2600_ = lean_unbox(v_val_2599_);
lean_dec(v_val_2599_);
return v___x_2600_;
}
else
{
uint8_t v___x_2598_; 
v___x_2598_ = 1;
return v___x_2598_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_all___redArg___boxed(lean_object* v_t_2607_, lean_object* v_p_2608_){
_start:
{
uint8_t v_res_2609_; lean_object* v_r_2610_; 
v_res_2609_ = l_Std_DTreeMap_Raw_all___redArg(v_t_2607_, v_p_2608_);
v_r_2610_ = lean_box(v_res_2609_);
return v_r_2610_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_all(lean_object* v_00_u03b1_2611_, lean_object* v_00_u03b2_2612_, lean_object* v_cmp_2613_, lean_object* v_t_2614_, lean_object* v_p_2615_){
_start:
{
lean_object* v___y_2617_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___f_2625_; lean_object* v___x_2626_; lean_object* v_a_2627_; 
v___x_2622_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2623_ = lean_box(0);
v___x_2624_ = ((lean_object*)(l_Std_DTreeMap_Raw_any___redArg___closed__0));
v___f_2625_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_all___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2625_, 0, v_p_2615_);
lean_closure_set(v___f_2625_, 1, v___x_2623_);
lean_closure_set(v___f_2625_, 2, v___x_2624_);
v___x_2626_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_2622_, v___f_2625_, v___x_2624_, v_t_2614_);
v_a_2627_ = lean_ctor_get(v___x_2626_, 0);
lean_inc(v_a_2627_);
lean_dec(v___x_2626_);
v___y_2617_ = v_a_2627_;
goto v___jp_2616_;
v___jp_2616_:
{
lean_object* v_fst_2618_; 
v_fst_2618_ = lean_ctor_get(v___y_2617_, 0);
lean_inc(v_fst_2618_);
lean_dec_ref(v___y_2617_);
if (!lean_is_scalar(v_fst_2618_))
{
lean_object* v_val_2620_; uint8_t v___x_2621_; 
v_val_2620_ = lean_ctor_get(v_fst_2618_, 0);
lean_inc(v_val_2620_);
lean_dec_ref_known(v_fst_2618_, 1);
v___x_2621_ = lean_unbox(v_val_2620_);
lean_dec(v_val_2620_);
return v___x_2621_;
}
else
{
uint8_t v___x_2619_; 
v___x_2619_ = 1;
return v___x_2619_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_all___boxed(lean_object* v_00_u03b1_2628_, lean_object* v_00_u03b2_2629_, lean_object* v_cmp_2630_, lean_object* v_t_2631_, lean_object* v_p_2632_){
_start:
{
uint8_t v_res_2633_; lean_object* v_r_2634_; 
v_res_2633_ = l_Std_DTreeMap_Raw_all(v_00_u03b1_2628_, v_00_u03b2_2629_, v_cmp_2630_, v_t_2631_, v_p_2632_);
lean_dec_ref(v_cmp_2630_);
v_r_2634_ = lean_box(v_res_2633_);
return v_r_2634_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keys___redArg___lam__0(lean_object* v_x1_2635_, lean_object* v_x2_2636_, lean_object* v_x3_2637_){
_start:
{
lean_object* v___x_2638_; 
v___x_2638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2638_, 0, v_x1_2635_);
lean_ctor_set(v___x_2638_, 1, v_x3_2637_);
return v___x_2638_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keys___redArg___lam__0___boxed(lean_object* v_x1_2639_, lean_object* v_x2_2640_, lean_object* v_x3_2641_){
_start:
{
lean_object* v_res_2642_; 
v_res_2642_ = l_Std_DTreeMap_Raw_keys___redArg___lam__0(v_x1_2639_, v_x2_2640_, v_x3_2641_);
lean_dec(v_x2_2640_);
return v_res_2642_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keys___redArg(lean_object* v_t_2644_){
_start:
{
lean_object* v___f_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; 
v___f_2645_ = ((lean_object*)(l_Std_DTreeMap_Raw_keys___redArg___closed__0));
v___x_2646_ = lean_box(0);
v___x_2647_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2648_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_2647_, v___f_2645_, v___x_2646_, v_t_2644_);
return v___x_2648_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keys(lean_object* v_00_u03b1_2649_, lean_object* v_00_u03b2_2650_, lean_object* v_cmp_2651_, lean_object* v_t_2652_){
_start:
{
lean_object* v___f_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; 
v___f_2653_ = ((lean_object*)(l_Std_DTreeMap_Raw_keys___redArg___closed__0));
v___x_2654_ = lean_box(0);
v___x_2655_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2656_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_2655_, v___f_2653_, v___x_2654_, v_t_2652_);
return v___x_2656_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keys___boxed(lean_object* v_00_u03b1_2657_, lean_object* v_00_u03b2_2658_, lean_object* v_cmp_2659_, lean_object* v_t_2660_){
_start:
{
lean_object* v_res_2661_; 
v_res_2661_ = l_Std_DTreeMap_Raw_keys(v_00_u03b1_2657_, v_00_u03b2_2658_, v_cmp_2659_, v_t_2660_);
lean_dec_ref(v_cmp_2659_);
return v_res_2661_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keysArray___redArg___lam__0(lean_object* v_l_2662_, lean_object* v_k_2663_, lean_object* v_x_2664_){
_start:
{
lean_object* v___x_2665_; 
v___x_2665_ = lean_array_push(v_l_2662_, v_k_2663_);
return v___x_2665_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keysArray___redArg___lam__0___boxed(lean_object* v_l_2666_, lean_object* v_k_2667_, lean_object* v_x_2668_){
_start:
{
lean_object* v_res_2669_; 
v_res_2669_ = l_Std_DTreeMap_Raw_keysArray___redArg___lam__0(v_l_2666_, v_k_2667_, v_x_2668_);
lean_dec(v_x_2668_);
return v_res_2669_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keysArray___redArg(lean_object* v_t_2671_){
_start:
{
lean_object* v___f_2672_; lean_object* v___y_2674_; 
v___f_2672_ = ((lean_object*)(l_Std_DTreeMap_Raw_keysArray___redArg___closed__0));
if (!lean_is_scalar(v_t_2671_))
{
lean_object* v_size_2677_; 
v_size_2677_ = lean_ctor_get(v_t_2671_, 0);
lean_inc(v_size_2677_);
v___y_2674_ = v_size_2677_;
goto v___jp_2673_;
}
else
{
lean_object* v___x_2678_; 
v___x_2678_ = lean_unsigned_to_nat(0u);
v___y_2674_ = v___x_2678_;
goto v___jp_2673_;
}
v___jp_2673_:
{
lean_object* v___x_2675_; lean_object* v___x_2676_; 
v___x_2675_ = lean_mk_empty_array_with_capacity(v___y_2674_);
lean_dec(v___y_2674_);
v___x_2676_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2672_, v___x_2675_, v_t_2671_);
return v___x_2676_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keysArray(lean_object* v_00_u03b1_2679_, lean_object* v_00_u03b2_2680_, lean_object* v_cmp_2681_, lean_object* v_t_2682_){
_start:
{
lean_object* v___f_2683_; lean_object* v___y_2685_; 
v___f_2683_ = ((lean_object*)(l_Std_DTreeMap_Raw_keysArray___redArg___closed__0));
if (!lean_is_scalar(v_t_2682_))
{
lean_object* v_size_2688_; 
v_size_2688_ = lean_ctor_get(v_t_2682_, 0);
lean_inc(v_size_2688_);
v___y_2685_ = v_size_2688_;
goto v___jp_2684_;
}
else
{
lean_object* v___x_2689_; 
v___x_2689_ = lean_unsigned_to_nat(0u);
v___y_2685_ = v___x_2689_;
goto v___jp_2684_;
}
v___jp_2684_:
{
lean_object* v___x_2686_; lean_object* v___x_2687_; 
v___x_2686_ = lean_mk_empty_array_with_capacity(v___y_2685_);
lean_dec(v___y_2685_);
v___x_2687_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2683_, v___x_2686_, v_t_2682_);
return v___x_2687_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_keysArray___boxed(lean_object* v_00_u03b1_2690_, lean_object* v_00_u03b2_2691_, lean_object* v_cmp_2692_, lean_object* v_t_2693_){
_start:
{
lean_object* v_res_2694_; 
v_res_2694_ = l_Std_DTreeMap_Raw_keysArray(v_00_u03b1_2690_, v_00_u03b2_2691_, v_cmp_2692_, v_t_2693_);
lean_dec_ref(v_cmp_2692_);
return v_res_2694_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_values___redArg___lam__0(lean_object* v_x1_2695_, lean_object* v_x2_2696_, lean_object* v_x3_2697_){
_start:
{
lean_object* v___x_2698_; 
v___x_2698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2698_, 0, v_x2_2696_);
lean_ctor_set(v___x_2698_, 1, v_x3_2697_);
return v___x_2698_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_values___redArg___lam__0___boxed(lean_object* v_x1_2699_, lean_object* v_x2_2700_, lean_object* v_x3_2701_){
_start:
{
lean_object* v_res_2702_; 
v_res_2702_ = l_Std_DTreeMap_Raw_values___redArg___lam__0(v_x1_2699_, v_x2_2700_, v_x3_2701_);
lean_dec(v_x1_2699_);
return v_res_2702_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_values___redArg(lean_object* v_t_2704_){
_start:
{
lean_object* v___f_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; 
v___f_2705_ = ((lean_object*)(l_Std_DTreeMap_Raw_values___redArg___closed__0));
v___x_2706_ = lean_box(0);
v___x_2707_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2708_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_2707_, v___f_2705_, v___x_2706_, v_t_2704_);
return v___x_2708_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_values(lean_object* v_00_u03b1_2709_, lean_object* v_cmp_2710_, lean_object* v_00_u03b2_2711_, lean_object* v_t_2712_){
_start:
{
lean_object* v___f_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___f_2713_ = ((lean_object*)(l_Std_DTreeMap_Raw_values___redArg___closed__0));
v___x_2714_ = lean_box(0);
v___x_2715_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2716_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_2715_, v___f_2713_, v___x_2714_, v_t_2712_);
return v___x_2716_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_values___boxed(lean_object* v_00_u03b1_2717_, lean_object* v_cmp_2718_, lean_object* v_00_u03b2_2719_, lean_object* v_t_2720_){
_start:
{
lean_object* v_res_2721_; 
v_res_2721_ = l_Std_DTreeMap_Raw_values(v_00_u03b1_2717_, v_cmp_2718_, v_00_u03b2_2719_, v_t_2720_);
lean_dec_ref(v_cmp_2718_);
return v_res_2721_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_valuesArray___redArg___lam__0(lean_object* v_l_2722_, lean_object* v_x_2723_, lean_object* v_v_2724_){
_start:
{
lean_object* v___x_2725_; 
v___x_2725_ = lean_array_push(v_l_2722_, v_v_2724_);
return v___x_2725_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_valuesArray___redArg___lam__0___boxed(lean_object* v_l_2726_, lean_object* v_x_2727_, lean_object* v_v_2728_){
_start:
{
lean_object* v_res_2729_; 
v_res_2729_ = l_Std_DTreeMap_Raw_valuesArray___redArg___lam__0(v_l_2726_, v_x_2727_, v_v_2728_);
lean_dec(v_x_2727_);
return v_res_2729_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_valuesArray___redArg(lean_object* v_t_2731_){
_start:
{
lean_object* v___f_2732_; lean_object* v___y_2734_; 
v___f_2732_ = ((lean_object*)(l_Std_DTreeMap_Raw_valuesArray___redArg___closed__0));
if (!lean_is_scalar(v_t_2731_))
{
lean_object* v_size_2737_; 
v_size_2737_ = lean_ctor_get(v_t_2731_, 0);
lean_inc(v_size_2737_);
v___y_2734_ = v_size_2737_;
goto v___jp_2733_;
}
else
{
lean_object* v___x_2738_; 
v___x_2738_ = lean_unsigned_to_nat(0u);
v___y_2734_ = v___x_2738_;
goto v___jp_2733_;
}
v___jp_2733_:
{
lean_object* v___x_2735_; lean_object* v___x_2736_; 
v___x_2735_ = lean_mk_empty_array_with_capacity(v___y_2734_);
lean_dec(v___y_2734_);
v___x_2736_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2732_, v___x_2735_, v_t_2731_);
return v___x_2736_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_valuesArray(lean_object* v_00_u03b1_2739_, lean_object* v_cmp_2740_, lean_object* v_00_u03b2_2741_, lean_object* v_t_2742_){
_start:
{
lean_object* v___f_2743_; lean_object* v___y_2745_; 
v___f_2743_ = ((lean_object*)(l_Std_DTreeMap_Raw_valuesArray___redArg___closed__0));
if (!lean_is_scalar(v_t_2742_))
{
lean_object* v_size_2748_; 
v_size_2748_ = lean_ctor_get(v_t_2742_, 0);
lean_inc(v_size_2748_);
v___y_2745_ = v_size_2748_;
goto v___jp_2744_;
}
else
{
lean_object* v___x_2749_; 
v___x_2749_ = lean_unsigned_to_nat(0u);
v___y_2745_ = v___x_2749_;
goto v___jp_2744_;
}
v___jp_2744_:
{
lean_object* v___x_2746_; lean_object* v___x_2747_; 
v___x_2746_ = lean_mk_empty_array_with_capacity(v___y_2745_);
lean_dec(v___y_2745_);
v___x_2747_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2743_, v___x_2746_, v_t_2742_);
return v___x_2747_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_valuesArray___boxed(lean_object* v_00_u03b1_2750_, lean_object* v_cmp_2751_, lean_object* v_00_u03b2_2752_, lean_object* v_t_2753_){
_start:
{
lean_object* v_res_2754_; 
v_res_2754_ = l_Std_DTreeMap_Raw_valuesArray(v_00_u03b1_2750_, v_cmp_2751_, v_00_u03b2_2752_, v_t_2753_);
lean_dec_ref(v_cmp_2751_);
return v_res_2754_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toList___redArg___lam__0(lean_object* v_x1_2755_, lean_object* v_x2_2756_, lean_object* v_x3_2757_){
_start:
{
lean_object* v___x_2758_; lean_object* v___x_2759_; 
v___x_2758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2758_, 0, v_x1_2755_);
lean_ctor_set(v___x_2758_, 1, v_x2_2756_);
v___x_2759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2759_, 0, v___x_2758_);
lean_ctor_set(v___x_2759_, 1, v_x3_2757_);
return v___x_2759_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toList___redArg(lean_object* v_t_2761_){
_start:
{
lean_object* v___f_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; 
v___f_2762_ = ((lean_object*)(l_Std_DTreeMap_Raw_toList___redArg___closed__0));
v___x_2763_ = lean_box(0);
v___x_2764_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2765_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_2764_, v___f_2762_, v___x_2763_, v_t_2761_);
return v___x_2765_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toList(lean_object* v_00_u03b1_2766_, lean_object* v_00_u03b2_2767_, lean_object* v_cmp_2768_, lean_object* v_t_2769_){
_start:
{
lean_object* v___f_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; 
v___f_2770_ = ((lean_object*)(l_Std_DTreeMap_Raw_toList___redArg___closed__0));
v___x_2771_ = lean_box(0);
v___x_2772_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2773_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_2772_, v___f_2770_, v___x_2771_, v_t_2769_);
return v___x_2773_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toList___boxed(lean_object* v_00_u03b1_2774_, lean_object* v_00_u03b2_2775_, lean_object* v_cmp_2776_, lean_object* v_t_2777_){
_start:
{
lean_object* v_res_2778_; 
v_res_2778_ = l_Std_DTreeMap_Raw_toList(v_00_u03b1_2774_, v_00_u03b2_2775_, v_cmp_2776_, v_t_2777_);
lean_dec_ref(v_cmp_2776_);
return v_res_2778_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw_ofList___auto__1(void){
_start:
{
lean_object* v___x_2779_; 
v___x_2779_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__25, &l_Std_DTreeMap_Raw___auto__1___closed__25_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__25);
return v___x_2779_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofList___redArg___lam__0(lean_object* v_cmp_2780_, lean_object* v_a_2781_, lean_object* v_x_2782_, lean_object* v___y_2783_){
_start:
{
lean_object* v_fst_2784_; lean_object* v_snd_2785_; lean_object* v_r_2786_; lean_object* v___x_2787_; 
v_fst_2784_ = lean_ctor_get(v_a_2781_, 0);
lean_inc(v_fst_2784_);
v_snd_2785_ = lean_ctor_get(v_a_2781_, 1);
lean_inc(v_snd_2785_);
lean_dec_ref(v_a_2781_);
v_r_2786_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v_cmp_2780_, v_fst_2784_, v_snd_2785_, v___y_2783_);
v___x_2787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2787_, 0, v_r_2786_);
return v___x_2787_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofList___redArg(lean_object* v_l_2788_, lean_object* v_cmp_2789_){
_start:
{
lean_object* v___f_2790_; lean_object* v___x_2791_; lean_object* v_r_2792_; lean_object* v___x_2793_; 
v___f_2790_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_ofList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2790_, 0, v_cmp_2789_);
v___x_2791_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_2792_ = lean_box(1);
v___x_2793_ = l_List_forIn_x27_loop___redArg(v___x_2791_, v___f_2790_, v_l_2788_, v_r_2792_);
return v___x_2793_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofList___redArg___boxed(lean_object* v_l_2794_, lean_object* v_cmp_2795_){
_start:
{
lean_object* v_res_2796_; 
v_res_2796_ = l_Std_DTreeMap_Raw_ofList___redArg(v_l_2794_, v_cmp_2795_);
lean_dec(v_l_2794_);
return v_res_2796_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofList(lean_object* v_00_u03b1_2797_, lean_object* v_00_u03b2_2798_, lean_object* v_l_2799_, lean_object* v_cmp_2800_){
_start:
{
lean_object* v___f_2801_; lean_object* v___x_2802_; lean_object* v_r_2803_; lean_object* v___x_2804_; 
v___f_2801_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_ofList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2801_, 0, v_cmp_2800_);
v___x_2802_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_2803_ = lean_box(1);
v___x_2804_ = l_List_forIn_x27_loop___redArg(v___x_2802_, v___f_2801_, v_l_2799_, v_r_2803_);
return v___x_2804_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofList___boxed(lean_object* v_00_u03b1_2805_, lean_object* v_00_u03b2_2806_, lean_object* v_l_2807_, lean_object* v_cmp_2808_){
_start:
{
lean_object* v_res_2809_; 
v_res_2809_ = l_Std_DTreeMap_Raw_ofList(v_00_u03b1_2805_, v_00_u03b2_2806_, v_l_2807_, v_cmp_2808_);
lean_dec(v_l_2807_);
return v_res_2809_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toArray___redArg___lam__0(lean_object* v_l_2810_, lean_object* v_k_2811_, lean_object* v_v_2812_){
_start:
{
lean_object* v___x_2813_; lean_object* v___x_2814_; 
v___x_2813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2813_, 0, v_k_2811_);
lean_ctor_set(v___x_2813_, 1, v_v_2812_);
v___x_2814_ = lean_array_push(v_l_2810_, v___x_2813_);
return v___x_2814_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toArray___redArg(lean_object* v_t_2816_){
_start:
{
lean_object* v___f_2817_; lean_object* v___y_2819_; 
v___f_2817_ = ((lean_object*)(l_Std_DTreeMap_Raw_toArray___redArg___closed__0));
if (!lean_is_scalar(v_t_2816_))
{
lean_object* v_size_2822_; 
v_size_2822_ = lean_ctor_get(v_t_2816_, 0);
lean_inc(v_size_2822_);
v___y_2819_ = v_size_2822_;
goto v___jp_2818_;
}
else
{
lean_object* v___x_2823_; 
v___x_2823_ = lean_unsigned_to_nat(0u);
v___y_2819_ = v___x_2823_;
goto v___jp_2818_;
}
v___jp_2818_:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; 
v___x_2820_ = lean_mk_empty_array_with_capacity(v___y_2819_);
lean_dec(v___y_2819_);
v___x_2821_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2817_, v___x_2820_, v_t_2816_);
return v___x_2821_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toArray(lean_object* v_00_u03b1_2824_, lean_object* v_00_u03b2_2825_, lean_object* v_cmp_2826_, lean_object* v_t_2827_){
_start:
{
lean_object* v___f_2828_; lean_object* v___y_2830_; 
v___f_2828_ = ((lean_object*)(l_Std_DTreeMap_Raw_toArray___redArg___closed__0));
if (!lean_is_scalar(v_t_2827_))
{
lean_object* v_size_2833_; 
v_size_2833_ = lean_ctor_get(v_t_2827_, 0);
lean_inc(v_size_2833_);
v___y_2830_ = v_size_2833_;
goto v___jp_2829_;
}
else
{
lean_object* v___x_2834_; 
v___x_2834_ = lean_unsigned_to_nat(0u);
v___y_2830_ = v___x_2834_;
goto v___jp_2829_;
}
v___jp_2829_:
{
lean_object* v___x_2831_; lean_object* v___x_2832_; 
v___x_2831_ = lean_mk_empty_array_with_capacity(v___y_2830_);
lean_dec(v___y_2830_);
v___x_2832_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2828_, v___x_2831_, v_t_2827_);
return v___x_2832_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_toArray___boxed(lean_object* v_00_u03b1_2835_, lean_object* v_00_u03b2_2836_, lean_object* v_cmp_2837_, lean_object* v_t_2838_){
_start:
{
lean_object* v_res_2839_; 
v_res_2839_ = l_Std_DTreeMap_Raw_toArray(v_00_u03b1_2835_, v_00_u03b2_2836_, v_cmp_2837_, v_t_2838_);
lean_dec_ref(v_cmp_2837_);
return v_res_2839_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw_ofArray___auto__1(void){
_start:
{
lean_object* v___x_2840_; 
v___x_2840_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__25, &l_Std_DTreeMap_Raw___auto__1___closed__25_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__25);
return v___x_2840_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofArray___redArg(lean_object* v_a_2841_, lean_object* v_cmp_2842_){
_start:
{
lean_object* v___f_2843_; lean_object* v___x_2844_; lean_object* v_r_2845_; size_t v_sz_2846_; size_t v___x_2847_; lean_object* v___x_2848_; 
v___f_2843_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_ofList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2843_, 0, v_cmp_2842_);
v___x_2844_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_2845_ = lean_box(1);
v_sz_2846_ = lean_array_size(v_a_2841_);
v___x_2847_ = ((size_t)0ULL);
v___x_2848_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2844_, v_a_2841_, v___f_2843_, v_sz_2846_, v___x_2847_, v_r_2845_);
return v___x_2848_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_ofArray(lean_object* v_00_u03b1_2849_, lean_object* v_00_u03b2_2850_, lean_object* v_a_2851_, lean_object* v_cmp_2852_){
_start:
{
lean_object* v___f_2853_; lean_object* v___x_2854_; lean_object* v_r_2855_; size_t v_sz_2856_; size_t v___x_2857_; lean_object* v___x_2858_; 
v___f_2853_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_ofList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2853_, 0, v_cmp_2852_);
v___x_2854_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_2855_ = lean_box(1);
v_sz_2856_ = lean_array_size(v_a_2851_);
v___x_2857_ = ((size_t)0ULL);
v___x_2858_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2854_, v_a_2851_, v___f_2853_, v_sz_2856_, v___x_2857_, v_r_2855_);
return v___x_2858_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_modify___redArg(lean_object* v_cmp_2859_, lean_object* v_t_2860_, lean_object* v_a_2861_, lean_object* v_f_2862_){
_start:
{
lean_object* v___x_2863_; 
v___x_2863_ = l_Std_DTreeMap_Internal_Impl_modify___redArg(v_cmp_2859_, v_a_2861_, v_f_2862_, v_t_2860_);
return v___x_2863_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_modify(lean_object* v_00_u03b1_2864_, lean_object* v_00_u03b2_2865_, lean_object* v_cmp_2866_, lean_object* v_inst_2867_, lean_object* v_t_2868_, lean_object* v_a_2869_, lean_object* v_f_2870_){
_start:
{
lean_object* v___x_2871_; 
v___x_2871_ = l_Std_DTreeMap_Internal_Impl_modify___redArg(v_cmp_2866_, v_a_2869_, v_f_2870_, v_t_2868_);
return v___x_2871_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_alter___redArg(lean_object* v_cmp_2872_, lean_object* v_t_2873_, lean_object* v_a_2874_, lean_object* v_f_2875_){
_start:
{
lean_object* v___x_2876_; 
v___x_2876_ = l_Std_DTreeMap_Internal_Impl_alter_x21___redArg(v_cmp_2872_, v_a_2874_, v_f_2875_, v_t_2873_);
return v___x_2876_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_alter(lean_object* v_00_u03b1_2877_, lean_object* v_00_u03b2_2878_, lean_object* v_cmp_2879_, lean_object* v_inst_2880_, lean_object* v_t_2881_, lean_object* v_a_2882_, lean_object* v_f_2883_){
_start:
{
lean_object* v___x_2884_; 
v___x_2884_ = l_Std_DTreeMap_Internal_Impl_alter_x21___redArg(v_cmp_2879_, v_a_2882_, v_f_2883_, v_t_2881_);
return v___x_2884_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_mergeWith___redArg___lam__0(lean_object* v_b_u2082_2885_, lean_object* v_mergeFn_2886_, lean_object* v_a_2887_, lean_object* v_x_2888_){
_start:
{
if (!lean_is_scalar(v_x_2888_))
{
lean_object* v_val_2890_; lean_object* v___x_2892_; uint8_t v_isShared_2893_; uint8_t v_isSharedCheck_2898_; 
v_val_2890_ = lean_ctor_get(v_x_2888_, 0);
v_isSharedCheck_2898_ = !lean_is_exclusive(v_x_2888_);
if (v_isSharedCheck_2898_ == 0)
{
v___x_2892_ = v_x_2888_;
v_isShared_2893_ = v_isSharedCheck_2898_;
goto v_resetjp_2891_;
}
else
{
lean_inc(v_val_2890_);
lean_dec(v_x_2888_);
v___x_2892_ = lean_box(0);
v_isShared_2893_ = v_isSharedCheck_2898_;
goto v_resetjp_2891_;
}
v_resetjp_2891_:
{
lean_object* v___x_2894_; lean_object* v___x_2896_; 
v___x_2894_ = lean_apply_3(v_mergeFn_2886_, v_a_2887_, v_val_2890_, v_b_u2082_2885_);
if (v_isShared_2893_ == 0)
{
lean_ctor_set(v___x_2892_, 0, v___x_2894_);
v___x_2896_ = v___x_2892_;
goto v_reusejp_2895_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v___x_2894_);
v___x_2896_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2895_;
}
v_reusejp_2895_:
{
return v___x_2896_;
}
}
}
else
{
lean_object* v___x_2889_; 
lean_dec(v_a_2887_);
lean_dec(v_mergeFn_2886_);
v___x_2889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2889_, 0, v_b_u2082_2885_);
return v___x_2889_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_mergeWith___redArg___lam__1(lean_object* v_mergeFn_2899_, lean_object* v_cmp_2900_, lean_object* v_t_2901_, lean_object* v_a_2902_, lean_object* v_b_u2082_2903_){
_start:
{
lean_object* v___f_2904_; lean_object* v___x_2905_; 
lean_inc(v_a_2902_);
v___f_2904_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_mergeWith___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2904_, 0, v_b_u2082_2903_);
lean_closure_set(v___f_2904_, 1, v_mergeFn_2899_);
lean_closure_set(v___f_2904_, 2, v_a_2902_);
v___x_2905_ = l_Std_DTreeMap_Internal_Impl_alter_x21___redArg(v_cmp_2900_, v_a_2902_, v___f_2904_, v_t_2901_);
return v___x_2905_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_mergeWith___redArg(lean_object* v_cmp_2906_, lean_object* v_mergeFn_2907_, lean_object* v_t_u2081_2908_, lean_object* v_t_u2082_2909_){
_start:
{
lean_object* v___f_2910_; lean_object* v___x_2911_; 
v___f_2910_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_mergeWith___redArg___lam__1), 5, 2);
lean_closure_set(v___f_2910_, 0, v_mergeFn_2907_);
lean_closure_set(v___f_2910_, 1, v_cmp_2906_);
v___x_2911_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2910_, v_t_u2081_2908_, v_t_u2082_2909_);
return v___x_2911_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_mergeWith(lean_object* v_00_u03b1_2912_, lean_object* v_00_u03b2_2913_, lean_object* v_cmp_2914_, lean_object* v_inst_2915_, lean_object* v_mergeFn_2916_, lean_object* v_t_u2081_2917_, lean_object* v_t_u2082_2918_){
_start:
{
lean_object* v___f_2919_; lean_object* v___x_2920_; 
v___f_2919_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_mergeWith___redArg___lam__1), 5, 2);
lean_closure_set(v___f_2919_, 0, v_mergeFn_2916_);
lean_closure_set(v___f_2919_, 1, v_cmp_2914_);
v___x_2920_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2919_, v_t_u2081_2917_, v_t_u2082_2918_);
return v___x_2920_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toList___redArg___lam__0(lean_object* v_x1_2921_, lean_object* v_x2_2922_, lean_object* v_x3_2923_){
_start:
{
lean_object* v___x_2924_; lean_object* v___x_2925_; 
v___x_2924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2924_, 0, v_x1_2921_);
lean_ctor_set(v___x_2924_, 1, v_x2_2922_);
v___x_2925_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2925_, 0, v___x_2924_);
lean_ctor_set(v___x_2925_, 1, v_x3_2923_);
return v___x_2925_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toList___redArg(lean_object* v_t_2927_){
_start:
{
lean_object* v___f_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; 
v___f_2928_ = ((lean_object*)(l_Std_DTreeMap_Raw_Const_toList___redArg___closed__0));
v___x_2929_ = lean_box(0);
v___x_2930_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2931_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_2930_, v___f_2928_, v___x_2929_, v_t_2927_);
return v___x_2931_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toList(lean_object* v_00_u03b1_2932_, lean_object* v_cmp_2933_, lean_object* v_00_u03b2_2934_, lean_object* v_t_2935_){
_start:
{
lean_object* v___f_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; 
v___f_2936_ = ((lean_object*)(l_Std_DTreeMap_Raw_Const_toList___redArg___closed__0));
v___x_2937_ = lean_box(0);
v___x_2938_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_2939_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_2938_, v___f_2936_, v___x_2937_, v_t_2935_);
return v___x_2939_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toList___boxed(lean_object* v_00_u03b1_2940_, lean_object* v_cmp_2941_, lean_object* v_00_u03b2_2942_, lean_object* v_t_2943_){
_start:
{
lean_object* v_res_2944_; 
v_res_2944_ = l_Std_DTreeMap_Raw_Const_toList(v_00_u03b1_2940_, v_cmp_2941_, v_00_u03b2_2942_, v_t_2943_);
lean_dec_ref(v_cmp_2941_);
return v_res_2944_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw_Const_ofList___auto__1(void){
_start:
{
lean_object* v___x_2945_; 
v___x_2945_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__25, &l_Std_DTreeMap_Raw___auto__1___closed__25_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__25);
return v___x_2945_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofList___redArg___lam__0(lean_object* v_cmp_2946_, lean_object* v_a_2947_, lean_object* v_x_2948_, lean_object* v___y_2949_){
_start:
{
lean_object* v_fst_2950_; lean_object* v_snd_2951_; lean_object* v_r_2952_; lean_object* v___x_2953_; 
v_fst_2950_ = lean_ctor_get(v_a_2947_, 0);
lean_inc(v_fst_2950_);
v_snd_2951_ = lean_ctor_get(v_a_2947_, 1);
lean_inc(v_snd_2951_);
lean_dec_ref(v_a_2947_);
v_r_2952_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v_cmp_2946_, v_fst_2950_, v_snd_2951_, v___y_2949_);
v___x_2953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2953_, 0, v_r_2952_);
return v___x_2953_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofList___redArg(lean_object* v_l_2954_, lean_object* v_cmp_2955_){
_start:
{
lean_object* v___f_2956_; lean_object* v___x_2957_; lean_object* v_r_2958_; lean_object* v___x_2959_; 
v___f_2956_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_ofList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2956_, 0, v_cmp_2955_);
v___x_2957_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_2958_ = lean_box(1);
v___x_2959_ = l_List_forIn_x27_loop___redArg(v___x_2957_, v___f_2956_, v_l_2954_, v_r_2958_);
return v___x_2959_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofList___redArg___boxed(lean_object* v_l_2960_, lean_object* v_cmp_2961_){
_start:
{
lean_object* v_res_2962_; 
v_res_2962_ = l_Std_DTreeMap_Raw_Const_ofList___redArg(v_l_2960_, v_cmp_2961_);
lean_dec(v_l_2960_);
return v_res_2962_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofList(lean_object* v_00_u03b1_2963_, lean_object* v_00_u03b2_2964_, lean_object* v_l_2965_, lean_object* v_cmp_2966_){
_start:
{
lean_object* v___f_2967_; lean_object* v___x_2968_; lean_object* v_r_2969_; lean_object* v___x_2970_; 
v___f_2967_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_ofList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2967_, 0, v_cmp_2966_);
v___x_2968_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_2969_ = lean_box(1);
v___x_2970_ = l_List_forIn_x27_loop___redArg(v___x_2968_, v___f_2967_, v_l_2965_, v_r_2969_);
return v___x_2970_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofList___boxed(lean_object* v_00_u03b1_2971_, lean_object* v_00_u03b2_2972_, lean_object* v_l_2973_, lean_object* v_cmp_2974_){
_start:
{
lean_object* v_res_2975_; 
v_res_2975_ = l_Std_DTreeMap_Raw_Const_ofList(v_00_u03b1_2971_, v_00_u03b2_2972_, v_l_2973_, v_cmp_2974_);
lean_dec(v_l_2973_);
return v_res_2975_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw_Const_unitOfList___auto__1(void){
_start:
{
lean_object* v___x_2976_; 
v___x_2976_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__25, &l_Std_DTreeMap_Raw___auto__1___closed__25_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__25);
return v___x_2976_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfList___redArg___lam__0(lean_object* v_cmp_2977_, lean_object* v_a_2978_, lean_object* v_x_2979_, lean_object* v___y_2980_){
_start:
{
uint8_t v___x_2981_; 
lean_inc(v___y_2980_);
lean_inc(v_a_2978_);
lean_inc_ref(v_cmp_2977_);
v___x_2981_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_2977_, v_a_2978_, v___y_2980_);
if (v___x_2981_ == 0)
{
lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; 
v___x_2982_ = lean_box(0);
v___x_2983_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v_cmp_2977_, v_a_2978_, v___x_2982_, v___y_2980_);
v___x_2984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2984_, 0, v___x_2983_);
return v___x_2984_;
}
else
{
lean_object* v___x_2985_; 
lean_dec(v_a_2978_);
lean_dec_ref(v_cmp_2977_);
v___x_2985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2985_, 0, v___y_2980_);
return v___x_2985_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfList___redArg(lean_object* v_l_2986_, lean_object* v_cmp_2987_){
_start:
{
lean_object* v___f_2988_; lean_object* v___x_2989_; lean_object* v_r_2990_; lean_object* v___x_2991_; 
v___f_2988_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_unitOfList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2988_, 0, v_cmp_2987_);
v___x_2989_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_2990_ = lean_box(1);
v___x_2991_ = l_List_forIn_x27_loop___redArg(v___x_2989_, v___f_2988_, v_l_2986_, v_r_2990_);
return v___x_2991_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfList___redArg___boxed(lean_object* v_l_2992_, lean_object* v_cmp_2993_){
_start:
{
lean_object* v_res_2994_; 
v_res_2994_ = l_Std_DTreeMap_Raw_Const_unitOfList___redArg(v_l_2992_, v_cmp_2993_);
lean_dec(v_l_2992_);
return v_res_2994_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfList(lean_object* v_00_u03b1_2995_, lean_object* v_l_2996_, lean_object* v_cmp_2997_){
_start:
{
lean_object* v___f_2998_; lean_object* v___x_2999_; lean_object* v_r_3000_; lean_object* v___x_3001_; 
v___f_2998_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_unitOfList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2998_, 0, v_cmp_2997_);
v___x_2999_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_3000_ = lean_box(1);
v___x_3001_ = l_List_forIn_x27_loop___redArg(v___x_2999_, v___f_2998_, v_l_2996_, v_r_3000_);
return v___x_3001_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfList___boxed(lean_object* v_00_u03b1_3002_, lean_object* v_l_3003_, lean_object* v_cmp_3004_){
_start:
{
lean_object* v_res_3005_; 
v_res_3005_ = l_Std_DTreeMap_Raw_Const_unitOfList(v_00_u03b1_3002_, v_l_3003_, v_cmp_3004_);
lean_dec(v_l_3003_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toArray___redArg___lam__0(lean_object* v_l_3006_, lean_object* v_k_3007_, lean_object* v_v_3008_){
_start:
{
lean_object* v___x_3009_; lean_object* v___x_3010_; 
v___x_3009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3009_, 0, v_k_3007_);
lean_ctor_set(v___x_3009_, 1, v_v_3008_);
v___x_3010_ = lean_array_push(v_l_3006_, v___x_3009_);
return v___x_3010_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toArray___redArg(lean_object* v_t_3012_){
_start:
{
lean_object* v___f_3013_; lean_object* v___y_3015_; 
v___f_3013_ = ((lean_object*)(l_Std_DTreeMap_Raw_Const_toArray___redArg___closed__0));
if (!lean_is_scalar(v_t_3012_))
{
lean_object* v_size_3018_; 
v_size_3018_ = lean_ctor_get(v_t_3012_, 0);
lean_inc(v_size_3018_);
v___y_3015_ = v_size_3018_;
goto v___jp_3014_;
}
else
{
lean_object* v___x_3019_; 
v___x_3019_ = lean_unsigned_to_nat(0u);
v___y_3015_ = v___x_3019_;
goto v___jp_3014_;
}
v___jp_3014_:
{
lean_object* v___x_3016_; lean_object* v___x_3017_; 
v___x_3016_ = lean_mk_empty_array_with_capacity(v___y_3015_);
lean_dec(v___y_3015_);
v___x_3017_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_3013_, v___x_3016_, v_t_3012_);
return v___x_3017_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toArray(lean_object* v_00_u03b1_3020_, lean_object* v_cmp_3021_, lean_object* v_00_u03b2_3022_, lean_object* v_t_3023_){
_start:
{
lean_object* v___f_3024_; lean_object* v___y_3026_; 
v___f_3024_ = ((lean_object*)(l_Std_DTreeMap_Raw_Const_toArray___redArg___closed__0));
if (!lean_is_scalar(v_t_3023_))
{
lean_object* v_size_3029_; 
v_size_3029_ = lean_ctor_get(v_t_3023_, 0);
lean_inc(v_size_3029_);
v___y_3026_ = v_size_3029_;
goto v___jp_3025_;
}
else
{
lean_object* v___x_3030_; 
v___x_3030_ = lean_unsigned_to_nat(0u);
v___y_3026_ = v___x_3030_;
goto v___jp_3025_;
}
v___jp_3025_:
{
lean_object* v___x_3027_; lean_object* v___x_3028_; 
v___x_3027_ = lean_mk_empty_array_with_capacity(v___y_3026_);
lean_dec(v___y_3026_);
v___x_3028_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_3024_, v___x_3027_, v_t_3023_);
return v___x_3028_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_toArray___boxed(lean_object* v_00_u03b1_3031_, lean_object* v_cmp_3032_, lean_object* v_00_u03b2_3033_, lean_object* v_t_3034_){
_start:
{
lean_object* v_res_3035_; 
v_res_3035_ = l_Std_DTreeMap_Raw_Const_toArray(v_00_u03b1_3031_, v_cmp_3032_, v_00_u03b2_3033_, v_t_3034_);
lean_dec_ref(v_cmp_3032_);
return v_res_3035_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw_Const_ofArray___auto__1(void){
_start:
{
lean_object* v___x_3036_; 
v___x_3036_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__25, &l_Std_DTreeMap_Raw___auto__1___closed__25_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__25);
return v___x_3036_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofArray___redArg(lean_object* v_a_3037_, lean_object* v_cmp_3038_){
_start:
{
lean_object* v___f_3039_; lean_object* v___x_3040_; lean_object* v_r_3041_; size_t v_sz_3042_; size_t v___x_3043_; lean_object* v___x_3044_; 
v___f_3039_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_ofList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3039_, 0, v_cmp_3038_);
v___x_3040_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_3041_ = lean_box(1);
v_sz_3042_ = lean_array_size(v_a_3037_);
v___x_3043_ = ((size_t)0ULL);
v___x_3044_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_3040_, v_a_3037_, v___f_3039_, v_sz_3042_, v___x_3043_, v_r_3041_);
return v___x_3044_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_ofArray(lean_object* v_00_u03b1_3045_, lean_object* v_00_u03b2_3046_, lean_object* v_a_3047_, lean_object* v_cmp_3048_){
_start:
{
lean_object* v___f_3049_; lean_object* v___x_3050_; lean_object* v_r_3051_; size_t v_sz_3052_; size_t v___x_3053_; lean_object* v___x_3054_; 
v___f_3049_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_ofList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3049_, 0, v_cmp_3048_);
v___x_3050_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_3051_ = lean_box(1);
v_sz_3052_ = lean_array_size(v_a_3047_);
v___x_3053_ = ((size_t)0ULL);
v___x_3054_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_3050_, v_a_3047_, v___f_3049_, v_sz_3052_, v___x_3053_, v_r_3051_);
return v___x_3054_;
}
}
static lean_object* _init_l_Std_DTreeMap_Raw_Const_unitOfArray___auto__1(void){
_start:
{
lean_object* v___x_3055_; 
v___x_3055_ = lean_obj_once(&l_Std_DTreeMap_Raw___auto__1___closed__25, &l_Std_DTreeMap_Raw___auto__1___closed__25_once, _init_l_Std_DTreeMap_Raw___auto__1___closed__25);
return v___x_3055_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfArray___redArg(lean_object* v_a_3056_, lean_object* v_cmp_3057_){
_start:
{
lean_object* v___f_3058_; lean_object* v___x_3059_; lean_object* v_r_3060_; size_t v_sz_3061_; size_t v___x_3062_; lean_object* v___x_3063_; 
v___f_3058_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_unitOfList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3058_, 0, v_cmp_3057_);
v___x_3059_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_3060_ = lean_box(1);
v_sz_3061_ = lean_array_size(v_a_3056_);
v___x_3062_ = ((size_t)0ULL);
v___x_3063_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_3059_, v_a_3056_, v___f_3058_, v_sz_3061_, v___x_3062_, v_r_3060_);
return v___x_3063_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_unitOfArray(lean_object* v_00_u03b1_3064_, lean_object* v_a_3065_, lean_object* v_cmp_3066_){
_start:
{
lean_object* v___f_3067_; lean_object* v___x_3068_; lean_object* v_r_3069_; size_t v_sz_3070_; size_t v___x_3071_; lean_object* v___x_3072_; 
v___f_3067_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_unitOfList___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3067_, 0, v_cmp_3066_);
v___x_3068_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v_r_3069_ = lean_box(1);
v_sz_3070_ = lean_array_size(v_a_3065_);
v___x_3071_ = ((size_t)0ULL);
v___x_3072_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_3068_, v_a_3065_, v___f_3067_, v_sz_3070_, v___x_3071_, v_r_3069_);
return v___x_3072_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_modify___redArg(lean_object* v_cmp_3073_, lean_object* v_t_3074_, lean_object* v_a_3075_, lean_object* v_f_3076_){
_start:
{
lean_object* v___x_3077_; 
v___x_3077_ = l_Std_DTreeMap_Internal_Impl_Const_modify___redArg(v_cmp_3073_, v_a_3075_, v_f_3076_, v_t_3074_);
return v___x_3077_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_modify(lean_object* v_00_u03b1_3078_, lean_object* v_cmp_3079_, lean_object* v_00_u03b2_3080_, lean_object* v_t_3081_, lean_object* v_a_3082_, lean_object* v_f_3083_){
_start:
{
lean_object* v___x_3084_; 
v___x_3084_ = l_Std_DTreeMap_Internal_Impl_Const_modify___redArg(v_cmp_3079_, v_a_3082_, v_f_3083_, v_t_3081_);
return v___x_3084_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_alter___redArg(lean_object* v_cmp_3085_, lean_object* v_t_3086_, lean_object* v_a_3087_, lean_object* v_f_3088_){
_start:
{
lean_object* v___x_3089_; 
v___x_3089_ = l_Std_DTreeMap_Internal_Impl_Const_alter_x21___redArg(v_cmp_3085_, v_a_3087_, v_f_3088_, v_t_3086_);
return v___x_3089_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_alter(lean_object* v_00_u03b1_3090_, lean_object* v_cmp_3091_, lean_object* v_00_u03b2_3092_, lean_object* v_t_3093_, lean_object* v_a_3094_, lean_object* v_f_3095_){
_start:
{
lean_object* v___x_3096_; 
v___x_3096_ = l_Std_DTreeMap_Internal_Impl_Const_alter_x21___redArg(v_cmp_3091_, v_a_3094_, v_f_3095_, v_t_3093_);
return v___x_3096_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_mergeWith___redArg___lam__1(lean_object* v_mergeFn_3097_, lean_object* v_cmp_3098_, lean_object* v_t_3099_, lean_object* v_a_3100_, lean_object* v_b_u2082_3101_){
_start:
{
lean_object* v___f_3102_; lean_object* v___x_3103_; 
lean_inc(v_a_3100_);
v___f_3102_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_mergeWith___redArg___lam__0), 4, 3);
lean_closure_set(v___f_3102_, 0, v_b_u2082_3101_);
lean_closure_set(v___f_3102_, 1, v_mergeFn_3097_);
lean_closure_set(v___f_3102_, 2, v_a_3100_);
v___x_3103_ = l_Std_DTreeMap_Internal_Impl_Const_alter_x21___redArg(v_cmp_3098_, v_a_3100_, v___f_3102_, v_t_3099_);
return v___x_3103_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_mergeWith___redArg(lean_object* v_cmp_3104_, lean_object* v_mergeFn_3105_, lean_object* v_t_u2081_3106_, lean_object* v_t_u2082_3107_){
_start:
{
lean_object* v___f_3108_; lean_object* v___x_3109_; 
v___f_3108_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_mergeWith___redArg___lam__1), 5, 2);
lean_closure_set(v___f_3108_, 0, v_mergeFn_3105_);
lean_closure_set(v___f_3108_, 1, v_cmp_3104_);
v___x_3109_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_3108_, v_t_u2081_3106_, v_t_u2082_3107_);
return v___x_3109_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_mergeWith(lean_object* v_00_u03b1_3110_, lean_object* v_cmp_3111_, lean_object* v_00_u03b2_3112_, lean_object* v_mergeFn_3113_, lean_object* v_t_u2081_3114_, lean_object* v_t_u2082_3115_){
_start:
{
lean_object* v___f_3116_; lean_object* v___x_3117_; 
v___f_3116_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_mergeWith___redArg___lam__1), 5, 2);
lean_closure_set(v___f_3116_, 0, v_mergeFn_3113_);
lean_closure_set(v___f_3116_, 1, v_cmp_3111_);
v___x_3117_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_3116_, v_t_u2081_3114_, v_t_u2082_3115_);
return v___x_3117_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insertMany___redArg___lam__0(lean_object* v_cmp_3118_, lean_object* v_x_3119_, lean_object* v_____s_3120_){
_start:
{
lean_object* v_fst_3121_; lean_object* v_snd_3122_; lean_object* v_r_3123_; lean_object* v___x_3124_; 
v_fst_3121_ = lean_ctor_get(v_x_3119_, 0);
lean_inc(v_fst_3121_);
v_snd_3122_ = lean_ctor_get(v_x_3119_, 1);
lean_inc(v_snd_3122_);
lean_dec_ref(v_x_3119_);
v_r_3123_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_3118_, v_fst_3121_, v_snd_3122_, v_____s_3120_);
v___x_3124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3124_, 0, v_r_3123_);
return v___x_3124_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insertMany___redArg(lean_object* v_cmp_3125_, lean_object* v_inst_3126_, lean_object* v_t_3127_, lean_object* v_l_3128_){
_start:
{
lean_object* v___f_3129_; lean_object* v___x_3130_; 
v___f_3129_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_insertMany___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3129_, 0, v_cmp_3125_);
v___x_3130_ = lean_apply_4(v_inst_3126_, lean_box(0), v_l_3128_, v_t_3127_, v___f_3129_);
return v___x_3130_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_insertMany(lean_object* v_00_u03b1_3131_, lean_object* v_00_u03b2_3132_, lean_object* v_cmp_3133_, lean_object* v_00_u03c1_3134_, lean_object* v_inst_3135_, lean_object* v_t_3136_, lean_object* v_l_3137_){
_start:
{
lean_object* v___f_3138_; lean_object* v___x_3139_; 
v___f_3138_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_insertMany___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3138_, 0, v_cmp_3133_);
v___x_3139_ = lean_apply_4(v_inst_3135_, lean_box(0), v_l_3137_, v_t_3136_, v___f_3138_);
return v___x_3139_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_3140_){
_start:
{
lean_object* v___x_3141_; lean_object* v___x_3142_; 
v___x_3141_ = lean_box(1);
v___x_3142_ = lean_panic_fn_borrowed(v___x_3141_, v_msg_3140_);
return v___x_3142_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; 
v___x_3146_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__2));
v___x_3147_ = lean_unsigned_to_nat(35u);
v___x_3148_ = lean_unsigned_to_nat(182u);
v___x_3149_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__1));
v___x_3150_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__0));
v___x_3151_ = l_mkPanicMessageWithDecl(v___x_3150_, v___x_3149_, v___x_3148_, v___x_3147_, v___x_3146_);
return v___x_3151_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___x_3152_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__2));
v___x_3153_ = lean_unsigned_to_nat(21u);
v___x_3154_ = lean_unsigned_to_nat(183u);
v___x_3155_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__1));
v___x_3156_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__0));
v___x_3157_ = l_mkPanicMessageWithDecl(v___x_3156_, v___x_3155_, v___x_3154_, v___x_3153_, v___x_3152_);
return v___x_3157_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; 
v___x_3160_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__6));
v___x_3161_ = lean_unsigned_to_nat(35u);
v___x_3162_ = lean_unsigned_to_nat(276u);
v___x_3163_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__5));
v___x_3164_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__0));
v___x_3165_ = l_mkPanicMessageWithDecl(v___x_3164_, v___x_3163_, v___x_3162_, v___x_3161_, v___x_3160_);
return v___x_3165_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; 
v___x_3166_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__6));
v___x_3167_ = lean_unsigned_to_nat(21u);
v___x_3168_ = lean_unsigned_to_nat(277u);
v___x_3169_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__5));
v___x_3170_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__0));
v___x_3171_ = l_mkPanicMessageWithDecl(v___x_3170_, v___x_3169_, v___x_3168_, v___x_3167_, v___x_3166_);
return v___x_3171_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg(lean_object* v_cmp_3172_, lean_object* v_k_3173_, lean_object* v_v_3174_, lean_object* v_t_3175_){
_start:
{
if (!lean_is_scalar(v_t_3175_))
{
lean_object* v_size_3176_; lean_object* v_k_3177_; lean_object* v_v_3178_; lean_object* v_l_3179_; lean_object* v_r_3180_; lean_object* v___x_3182_; uint8_t v_isShared_3183_; uint8_t v_isSharedCheck_3519_; 
v_size_3176_ = lean_ctor_get(v_t_3175_, 0);
v_k_3177_ = lean_ctor_get(v_t_3175_, 1);
v_v_3178_ = lean_ctor_get(v_t_3175_, 2);
v_l_3179_ = lean_ctor_get(v_t_3175_, 3);
v_r_3180_ = lean_ctor_get(v_t_3175_, 4);
v_isSharedCheck_3519_ = !lean_is_exclusive(v_t_3175_);
if (v_isSharedCheck_3519_ == 0)
{
v___x_3182_ = v_t_3175_;
v_isShared_3183_ = v_isSharedCheck_3519_;
goto v_resetjp_3181_;
}
else
{
lean_inc(v_r_3180_);
lean_inc(v_l_3179_);
lean_inc(v_v_3178_);
lean_inc(v_k_3177_);
lean_inc(v_size_3176_);
lean_dec(v_t_3175_);
v___x_3182_ = lean_box(0);
v_isShared_3183_ = v_isSharedCheck_3519_;
goto v_resetjp_3181_;
}
v_resetjp_3181_:
{
lean_object* v___x_3184_; uint8_t v___x_3185_; 
lean_inc_ref(v_cmp_3172_);
lean_inc(v_k_3177_);
lean_inc(v_k_3173_);
v___x_3184_ = lean_apply_2(v_cmp_3172_, v_k_3173_, v_k_3177_);
v___x_3185_ = lean_unbox(v___x_3184_);
switch(v___x_3185_)
{
case 0:
{
lean_object* v___x_3186_; 
lean_dec(v_size_3176_);
v___x_3186_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg(v_cmp_3172_, v_k_3173_, v_v_3174_, v_l_3179_);
if (!lean_is_scalar(v_r_3180_))
{
if (!lean_is_scalar(v___x_3186_))
{
lean_object* v_size_3187_; lean_object* v_size_3188_; lean_object* v_k_3189_; lean_object* v_v_3190_; lean_object* v_l_3191_; lean_object* v_r_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; uint8_t v___x_3195_; 
v_size_3187_ = lean_ctor_get(v_r_3180_, 0);
v_size_3188_ = lean_ctor_get(v___x_3186_, 0);
v_k_3189_ = lean_ctor_get(v___x_3186_, 1);
v_v_3190_ = lean_ctor_get(v___x_3186_, 2);
v_l_3191_ = lean_ctor_get(v___x_3186_, 3);
v_r_3192_ = lean_ctor_get(v___x_3186_, 4);
lean_inc(v_r_3192_);
v___x_3193_ = lean_unsigned_to_nat(3u);
v___x_3194_ = lean_nat_mul(v___x_3193_, v_size_3187_);
v___x_3195_ = lean_nat_dec_lt(v___x_3194_, v_size_3188_);
lean_dec(v___x_3194_);
if (v___x_3195_ == 0)
{
lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3200_; 
lean_dec(v_r_3192_);
v___x_3196_ = lean_unsigned_to_nat(1u);
v___x_3197_ = lean_nat_add(v___x_3196_, v_size_3188_);
v___x_3198_ = lean_nat_add(v___x_3197_, v_size_3187_);
lean_dec(v___x_3197_);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 3, v___x_3186_);
lean_ctor_set(v___x_3182_, 0, v___x_3198_);
v___x_3200_ = v___x_3182_;
goto v_reusejp_3199_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v___x_3198_);
lean_ctor_set(v_reuseFailAlloc_3201_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3201_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3201_, 3, v___x_3186_);
lean_ctor_set(v_reuseFailAlloc_3201_, 4, v_r_3180_);
v___x_3200_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3199_;
}
v_reusejp_3199_:
{
return v___x_3200_;
}
}
else
{
lean_object* v___x_3203_; uint8_t v_isShared_3204_; uint8_t v_isSharedCheck_3264_; 
lean_inc(v_l_3191_);
lean_inc(v_v_3190_);
lean_inc(v_k_3189_);
lean_inc(v_size_3188_);
v_isSharedCheck_3264_ = !lean_is_exclusive(v___x_3186_);
if (v_isSharedCheck_3264_ == 0)
{
lean_object* v_unused_3265_; lean_object* v_unused_3266_; lean_object* v_unused_3267_; lean_object* v_unused_3268_; lean_object* v_unused_3269_; 
v_unused_3265_ = lean_ctor_get(v___x_3186_, 4);
lean_dec(v_unused_3265_);
v_unused_3266_ = lean_ctor_get(v___x_3186_, 3);
lean_dec(v_unused_3266_);
v_unused_3267_ = lean_ctor_get(v___x_3186_, 2);
lean_dec(v_unused_3267_);
v_unused_3268_ = lean_ctor_get(v___x_3186_, 1);
lean_dec(v_unused_3268_);
v_unused_3269_ = lean_ctor_get(v___x_3186_, 0);
lean_dec(v_unused_3269_);
v___x_3203_ = v___x_3186_;
v_isShared_3204_ = v_isSharedCheck_3264_;
goto v_resetjp_3202_;
}
else
{
lean_dec(v___x_3186_);
v___x_3203_ = lean_box(0);
v_isShared_3204_ = v_isSharedCheck_3264_;
goto v_resetjp_3202_;
}
v_resetjp_3202_:
{
if (!lean_is_scalar(v_l_3191_))
{
if (!lean_is_scalar(v_r_3192_))
{
lean_object* v_size_3205_; lean_object* v_size_3206_; lean_object* v_k_3207_; lean_object* v_v_3208_; lean_object* v_l_3209_; lean_object* v_r_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; uint8_t v___x_3213_; 
v_size_3205_ = lean_ctor_get(v_l_3191_, 0);
v_size_3206_ = lean_ctor_get(v_r_3192_, 0);
v_k_3207_ = lean_ctor_get(v_r_3192_, 1);
v_v_3208_ = lean_ctor_get(v_r_3192_, 2);
v_l_3209_ = lean_ctor_get(v_r_3192_, 3);
v_r_3210_ = lean_ctor_get(v_r_3192_, 4);
v___x_3211_ = lean_unsigned_to_nat(2u);
v___x_3212_ = lean_nat_mul(v___x_3211_, v_size_3205_);
v___x_3213_ = lean_nat_dec_lt(v_size_3206_, v___x_3212_);
lean_dec(v___x_3212_);
if (v___x_3213_ == 0)
{
lean_object* v___x_3215_; uint8_t v_isShared_3216_; uint8_t v_isSharedCheck_3243_; 
lean_inc(v_r_3210_);
lean_inc(v_l_3209_);
lean_inc(v_v_3208_);
lean_inc(v_k_3207_);
v_isSharedCheck_3243_ = !lean_is_exclusive(v_r_3192_);
if (v_isSharedCheck_3243_ == 0)
{
lean_object* v_unused_3244_; lean_object* v_unused_3245_; lean_object* v_unused_3246_; lean_object* v_unused_3247_; lean_object* v_unused_3248_; 
v_unused_3244_ = lean_ctor_get(v_r_3192_, 4);
lean_dec(v_unused_3244_);
v_unused_3245_ = lean_ctor_get(v_r_3192_, 3);
lean_dec(v_unused_3245_);
v_unused_3246_ = lean_ctor_get(v_r_3192_, 2);
lean_dec(v_unused_3246_);
v_unused_3247_ = lean_ctor_get(v_r_3192_, 1);
lean_dec(v_unused_3247_);
v_unused_3248_ = lean_ctor_get(v_r_3192_, 0);
lean_dec(v_unused_3248_);
v___x_3215_ = v_r_3192_;
v_isShared_3216_ = v_isSharedCheck_3243_;
goto v_resetjp_3214_;
}
else
{
lean_dec(v_r_3192_);
v___x_3215_ = lean_box(0);
v_isShared_3216_ = v_isSharedCheck_3243_;
goto v_resetjp_3214_;
}
v_resetjp_3214_:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___y_3221_; lean_object* v___y_3222_; lean_object* v___y_3223_; lean_object* v___x_3231_; lean_object* v___y_3233_; 
v___x_3217_ = lean_unsigned_to_nat(1u);
v___x_3218_ = lean_nat_add(v___x_3217_, v_size_3188_);
lean_dec(v_size_3188_);
v___x_3219_ = lean_nat_add(v___x_3218_, v_size_3187_);
lean_dec(v___x_3218_);
v___x_3231_ = lean_nat_add(v___x_3217_, v_size_3205_);
if (!lean_is_scalar(v_l_3209_))
{
lean_object* v_size_3241_; 
v_size_3241_ = lean_ctor_get(v_l_3209_, 0);
lean_inc(v_size_3241_);
v___y_3233_ = v_size_3241_;
goto v___jp_3232_;
}
else
{
lean_object* v___x_3242_; 
v___x_3242_ = lean_unsigned_to_nat(0u);
v___y_3233_ = v___x_3242_;
goto v___jp_3232_;
}
v___jp_3220_:
{
lean_object* v___x_3224_; lean_object* v___x_3226_; 
v___x_3224_ = lean_nat_add(v___y_3221_, v___y_3223_);
lean_dec(v___y_3223_);
lean_dec(v___y_3221_);
if (v_isShared_3216_ == 0)
{
lean_ctor_set(v___x_3215_, 4, v_r_3180_);
lean_ctor_set(v___x_3215_, 3, v_r_3210_);
lean_ctor_set(v___x_3215_, 2, v_v_3178_);
lean_ctor_set(v___x_3215_, 1, v_k_3177_);
lean_ctor_set(v___x_3215_, 0, v___x_3224_);
v___x_3226_ = v___x_3215_;
goto v_reusejp_3225_;
}
else
{
lean_object* v_reuseFailAlloc_3230_; 
v_reuseFailAlloc_3230_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3230_, 0, v___x_3224_);
lean_ctor_set(v_reuseFailAlloc_3230_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3230_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3230_, 3, v_r_3210_);
lean_ctor_set(v_reuseFailAlloc_3230_, 4, v_r_3180_);
v___x_3226_ = v_reuseFailAlloc_3230_;
goto v_reusejp_3225_;
}
v_reusejp_3225_:
{
lean_object* v___x_3228_; 
if (v_isShared_3204_ == 0)
{
lean_ctor_set(v___x_3203_, 4, v___x_3226_);
lean_ctor_set(v___x_3203_, 3, v___y_3222_);
lean_ctor_set(v___x_3203_, 2, v_v_3208_);
lean_ctor_set(v___x_3203_, 1, v_k_3207_);
lean_ctor_set(v___x_3203_, 0, v___x_3219_);
v___x_3228_ = v___x_3203_;
goto v_reusejp_3227_;
}
else
{
lean_object* v_reuseFailAlloc_3229_; 
v_reuseFailAlloc_3229_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3229_, 0, v___x_3219_);
lean_ctor_set(v_reuseFailAlloc_3229_, 1, v_k_3207_);
lean_ctor_set(v_reuseFailAlloc_3229_, 2, v_v_3208_);
lean_ctor_set(v_reuseFailAlloc_3229_, 3, v___y_3222_);
lean_ctor_set(v_reuseFailAlloc_3229_, 4, v___x_3226_);
v___x_3228_ = v_reuseFailAlloc_3229_;
goto v_reusejp_3227_;
}
v_reusejp_3227_:
{
return v___x_3228_;
}
}
}
v___jp_3232_:
{
lean_object* v___x_3234_; lean_object* v___x_3236_; 
v___x_3234_ = lean_nat_add(v___x_3231_, v___y_3233_);
lean_dec(v___y_3233_);
lean_dec(v___x_3231_);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v_l_3209_);
lean_ctor_set(v___x_3182_, 3, v_l_3191_);
lean_ctor_set(v___x_3182_, 2, v_v_3190_);
lean_ctor_set(v___x_3182_, 1, v_k_3189_);
lean_ctor_set(v___x_3182_, 0, v___x_3234_);
v___x_3236_ = v___x_3182_;
goto v_reusejp_3235_;
}
else
{
lean_object* v_reuseFailAlloc_3240_; 
v_reuseFailAlloc_3240_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3240_, 0, v___x_3234_);
lean_ctor_set(v_reuseFailAlloc_3240_, 1, v_k_3189_);
lean_ctor_set(v_reuseFailAlloc_3240_, 2, v_v_3190_);
lean_ctor_set(v_reuseFailAlloc_3240_, 3, v_l_3191_);
lean_ctor_set(v_reuseFailAlloc_3240_, 4, v_l_3209_);
v___x_3236_ = v_reuseFailAlloc_3240_;
goto v_reusejp_3235_;
}
v_reusejp_3235_:
{
lean_object* v___x_3237_; 
v___x_3237_ = lean_nat_add(v___x_3217_, v_size_3187_);
if (!lean_is_scalar(v_r_3210_))
{
lean_object* v_size_3238_; 
v_size_3238_ = lean_ctor_get(v_r_3210_, 0);
lean_inc(v_size_3238_);
v___y_3221_ = v___x_3237_;
v___y_3222_ = v___x_3236_;
v___y_3223_ = v_size_3238_;
goto v___jp_3220_;
}
else
{
lean_object* v___x_3239_; 
v___x_3239_ = lean_unsigned_to_nat(0u);
v___y_3221_ = v___x_3237_;
v___y_3222_ = v___x_3236_;
v___y_3223_ = v___x_3239_;
goto v___jp_3220_;
}
}
}
}
}
else
{
lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3255_; 
v___x_3249_ = lean_unsigned_to_nat(1u);
v___x_3250_ = lean_nat_add(v___x_3249_, v_size_3188_);
lean_dec(v_size_3188_);
v___x_3251_ = lean_nat_add(v___x_3250_, v_size_3187_);
lean_dec(v___x_3250_);
v___x_3252_ = lean_nat_add(v___x_3249_, v_size_3187_);
v___x_3253_ = lean_nat_add(v___x_3252_, v_size_3206_);
lean_dec(v___x_3252_);
if (v_isShared_3204_ == 0)
{
lean_ctor_set(v___x_3203_, 4, v_r_3180_);
lean_ctor_set(v___x_3203_, 3, v_r_3192_);
lean_ctor_set(v___x_3203_, 2, v_v_3178_);
lean_ctor_set(v___x_3203_, 1, v_k_3177_);
lean_ctor_set(v___x_3203_, 0, v___x_3253_);
v___x_3255_ = v___x_3203_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v___x_3253_);
lean_ctor_set(v_reuseFailAlloc_3259_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3259_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3259_, 3, v_r_3192_);
lean_ctor_set(v_reuseFailAlloc_3259_, 4, v_r_3180_);
v___x_3255_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
lean_object* v___x_3257_; 
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v___x_3255_);
lean_ctor_set(v___x_3182_, 3, v_l_3191_);
lean_ctor_set(v___x_3182_, 2, v_v_3190_);
lean_ctor_set(v___x_3182_, 1, v_k_3189_);
lean_ctor_set(v___x_3182_, 0, v___x_3251_);
v___x_3257_ = v___x_3182_;
goto v_reusejp_3256_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v___x_3251_);
lean_ctor_set(v_reuseFailAlloc_3258_, 1, v_k_3189_);
lean_ctor_set(v_reuseFailAlloc_3258_, 2, v_v_3190_);
lean_ctor_set(v_reuseFailAlloc_3258_, 3, v_l_3191_);
lean_ctor_set(v_reuseFailAlloc_3258_, 4, v___x_3255_);
v___x_3257_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3256_;
}
v_reusejp_3256_:
{
return v___x_3257_;
}
}
}
}
else
{
lean_object* v___x_3260_; lean_object* v___x_3261_; 
lean_dec_ref_known(v_l_3191_, 5);
lean_del_object(v___x_3203_);
lean_dec(v_v_3190_);
lean_dec(v_k_3189_);
lean_dec(v_size_3188_);
lean_dec_ref_known(v_r_3180_, 5);
lean_del_object(v___x_3182_);
lean_dec(v_v_3178_);
lean_dec(v_k_3177_);
v___x_3260_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3);
v___x_3261_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_3260_);
return v___x_3261_;
}
}
else
{
lean_object* v___x_3262_; lean_object* v___x_3263_; 
lean_del_object(v___x_3203_);
lean_dec(v_r_3192_);
lean_dec(v_v_3190_);
lean_dec(v_k_3189_);
lean_dec(v_size_3188_);
lean_dec_ref_known(v_r_3180_, 5);
lean_del_object(v___x_3182_);
lean_dec(v_v_3178_);
lean_dec(v_k_3177_);
v___x_3262_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4);
v___x_3263_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_3262_);
return v___x_3263_;
}
}
}
}
else
{
lean_object* v_size_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3274_; 
v_size_3270_ = lean_ctor_get(v_r_3180_, 0);
v___x_3271_ = lean_unsigned_to_nat(1u);
v___x_3272_ = lean_nat_add(v___x_3271_, v_size_3270_);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 3, v___x_3186_);
lean_ctor_set(v___x_3182_, 0, v___x_3272_);
v___x_3274_ = v___x_3182_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3275_; 
v_reuseFailAlloc_3275_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3275_, 0, v___x_3272_);
lean_ctor_set(v_reuseFailAlloc_3275_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3275_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3275_, 3, v___x_3186_);
lean_ctor_set(v_reuseFailAlloc_3275_, 4, v_r_3180_);
v___x_3274_ = v_reuseFailAlloc_3275_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
return v___x_3274_;
}
}
}
else
{
if (!lean_is_scalar(v___x_3186_))
{
lean_object* v_l_3276_; 
v_l_3276_ = lean_ctor_get(v___x_3186_, 3);
if (!lean_is_scalar(v_l_3276_))
{
lean_object* v_r_3277_; 
lean_inc_ref(v_l_3276_);
v_r_3277_ = lean_ctor_get(v___x_3186_, 4);
lean_inc(v_r_3277_);
if (!lean_is_scalar(v_r_3277_))
{
lean_object* v_size_3278_; lean_object* v_k_3279_; lean_object* v_v_3280_; lean_object* v___x_3282_; uint8_t v_isShared_3283_; uint8_t v_isSharedCheck_3294_; 
v_size_3278_ = lean_ctor_get(v___x_3186_, 0);
v_k_3279_ = lean_ctor_get(v___x_3186_, 1);
v_v_3280_ = lean_ctor_get(v___x_3186_, 2);
v_isSharedCheck_3294_ = !lean_is_exclusive(v___x_3186_);
if (v_isSharedCheck_3294_ == 0)
{
lean_object* v_unused_3295_; lean_object* v_unused_3296_; 
v_unused_3295_ = lean_ctor_get(v___x_3186_, 4);
lean_dec(v_unused_3295_);
v_unused_3296_ = lean_ctor_get(v___x_3186_, 3);
lean_dec(v_unused_3296_);
v___x_3282_ = v___x_3186_;
v_isShared_3283_ = v_isSharedCheck_3294_;
goto v_resetjp_3281_;
}
else
{
lean_inc(v_v_3280_);
lean_inc(v_k_3279_);
lean_inc(v_size_3278_);
lean_dec(v___x_3186_);
v___x_3282_ = lean_box(0);
v_isShared_3283_ = v_isSharedCheck_3294_;
goto v_resetjp_3281_;
}
v_resetjp_3281_:
{
lean_object* v_size_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3289_; 
v_size_3284_ = lean_ctor_get(v_r_3277_, 0);
v___x_3285_ = lean_unsigned_to_nat(1u);
v___x_3286_ = lean_nat_add(v___x_3285_, v_size_3278_);
lean_dec(v_size_3278_);
v___x_3287_ = lean_nat_add(v___x_3285_, v_size_3284_);
if (v_isShared_3283_ == 0)
{
lean_ctor_set(v___x_3282_, 4, v_r_3180_);
lean_ctor_set(v___x_3282_, 3, v_r_3277_);
lean_ctor_set(v___x_3282_, 2, v_v_3178_);
lean_ctor_set(v___x_3282_, 1, v_k_3177_);
lean_ctor_set(v___x_3282_, 0, v___x_3287_);
v___x_3289_ = v___x_3282_;
goto v_reusejp_3288_;
}
else
{
lean_object* v_reuseFailAlloc_3293_; 
v_reuseFailAlloc_3293_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3293_, 0, v___x_3287_);
lean_ctor_set(v_reuseFailAlloc_3293_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3293_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3293_, 3, v_r_3277_);
lean_ctor_set(v_reuseFailAlloc_3293_, 4, v_r_3180_);
v___x_3289_ = v_reuseFailAlloc_3293_;
goto v_reusejp_3288_;
}
v_reusejp_3288_:
{
lean_object* v___x_3291_; 
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v___x_3289_);
lean_ctor_set(v___x_3182_, 3, v_l_3276_);
lean_ctor_set(v___x_3182_, 2, v_v_3280_);
lean_ctor_set(v___x_3182_, 1, v_k_3279_);
lean_ctor_set(v___x_3182_, 0, v___x_3286_);
v___x_3291_ = v___x_3182_;
goto v_reusejp_3290_;
}
else
{
lean_object* v_reuseFailAlloc_3292_; 
v_reuseFailAlloc_3292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3292_, 0, v___x_3286_);
lean_ctor_set(v_reuseFailAlloc_3292_, 1, v_k_3279_);
lean_ctor_set(v_reuseFailAlloc_3292_, 2, v_v_3280_);
lean_ctor_set(v_reuseFailAlloc_3292_, 3, v_l_3276_);
lean_ctor_set(v_reuseFailAlloc_3292_, 4, v___x_3289_);
v___x_3291_ = v_reuseFailAlloc_3292_;
goto v_reusejp_3290_;
}
v_reusejp_3290_:
{
return v___x_3291_;
}
}
}
}
else
{
lean_object* v_k_3297_; lean_object* v_v_3298_; lean_object* v___x_3300_; uint8_t v_isShared_3301_; uint8_t v_isSharedCheck_3310_; 
v_k_3297_ = lean_ctor_get(v___x_3186_, 1);
v_v_3298_ = lean_ctor_get(v___x_3186_, 2);
v_isSharedCheck_3310_ = !lean_is_exclusive(v___x_3186_);
if (v_isSharedCheck_3310_ == 0)
{
lean_object* v_unused_3311_; lean_object* v_unused_3312_; lean_object* v_unused_3313_; 
v_unused_3311_ = lean_ctor_get(v___x_3186_, 4);
lean_dec(v_unused_3311_);
v_unused_3312_ = lean_ctor_get(v___x_3186_, 3);
lean_dec(v_unused_3312_);
v_unused_3313_ = lean_ctor_get(v___x_3186_, 0);
lean_dec(v_unused_3313_);
v___x_3300_ = v___x_3186_;
v_isShared_3301_ = v_isSharedCheck_3310_;
goto v_resetjp_3299_;
}
else
{
lean_inc(v_v_3298_);
lean_inc(v_k_3297_);
lean_dec(v___x_3186_);
v___x_3300_ = lean_box(0);
v_isShared_3301_ = v_isSharedCheck_3310_;
goto v_resetjp_3299_;
}
v_resetjp_3299_:
{
lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_3305_; 
v___x_3302_ = lean_unsigned_to_nat(3u);
v___x_3303_ = lean_unsigned_to_nat(1u);
if (v_isShared_3301_ == 0)
{
lean_ctor_set(v___x_3300_, 3, v_r_3277_);
lean_ctor_set(v___x_3300_, 2, v_v_3178_);
lean_ctor_set(v___x_3300_, 1, v_k_3177_);
lean_ctor_set(v___x_3300_, 0, v___x_3303_);
v___x_3305_ = v___x_3300_;
goto v_reusejp_3304_;
}
else
{
lean_object* v_reuseFailAlloc_3309_; 
v_reuseFailAlloc_3309_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3309_, 0, v___x_3303_);
lean_ctor_set(v_reuseFailAlloc_3309_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3309_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3309_, 3, v_r_3277_);
lean_ctor_set(v_reuseFailAlloc_3309_, 4, v_r_3277_);
v___x_3305_ = v_reuseFailAlloc_3309_;
goto v_reusejp_3304_;
}
v_reusejp_3304_:
{
lean_object* v___x_3307_; 
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v___x_3305_);
lean_ctor_set(v___x_3182_, 3, v_l_3276_);
lean_ctor_set(v___x_3182_, 2, v_v_3298_);
lean_ctor_set(v___x_3182_, 1, v_k_3297_);
lean_ctor_set(v___x_3182_, 0, v___x_3302_);
v___x_3307_ = v___x_3182_;
goto v_reusejp_3306_;
}
else
{
lean_object* v_reuseFailAlloc_3308_; 
v_reuseFailAlloc_3308_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3308_, 0, v___x_3302_);
lean_ctor_set(v_reuseFailAlloc_3308_, 1, v_k_3297_);
lean_ctor_set(v_reuseFailAlloc_3308_, 2, v_v_3298_);
lean_ctor_set(v_reuseFailAlloc_3308_, 3, v_l_3276_);
lean_ctor_set(v_reuseFailAlloc_3308_, 4, v___x_3305_);
v___x_3307_ = v_reuseFailAlloc_3308_;
goto v_reusejp_3306_;
}
v_reusejp_3306_:
{
return v___x_3307_;
}
}
}
}
}
else
{
lean_object* v_r_3314_; 
v_r_3314_ = lean_ctor_get(v___x_3186_, 4);
lean_inc(v_r_3314_);
if (!lean_is_scalar(v_r_3314_))
{
lean_object* v_k_3315_; lean_object* v_v_3316_; lean_object* v___x_3318_; uint8_t v_isShared_3319_; uint8_t v_isSharedCheck_3340_; 
lean_inc(v_l_3276_);
v_k_3315_ = lean_ctor_get(v___x_3186_, 1);
v_v_3316_ = lean_ctor_get(v___x_3186_, 2);
v_isSharedCheck_3340_ = !lean_is_exclusive(v___x_3186_);
if (v_isSharedCheck_3340_ == 0)
{
lean_object* v_unused_3341_; lean_object* v_unused_3342_; lean_object* v_unused_3343_; 
v_unused_3341_ = lean_ctor_get(v___x_3186_, 4);
lean_dec(v_unused_3341_);
v_unused_3342_ = lean_ctor_get(v___x_3186_, 3);
lean_dec(v_unused_3342_);
v_unused_3343_ = lean_ctor_get(v___x_3186_, 0);
lean_dec(v_unused_3343_);
v___x_3318_ = v___x_3186_;
v_isShared_3319_ = v_isSharedCheck_3340_;
goto v_resetjp_3317_;
}
else
{
lean_inc(v_v_3316_);
lean_inc(v_k_3315_);
lean_dec(v___x_3186_);
v___x_3318_ = lean_box(0);
v_isShared_3319_ = v_isSharedCheck_3340_;
goto v_resetjp_3317_;
}
v_resetjp_3317_:
{
lean_object* v_k_3320_; lean_object* v_v_3321_; lean_object* v___x_3323_; uint8_t v_isShared_3324_; uint8_t v_isSharedCheck_3336_; 
v_k_3320_ = lean_ctor_get(v_r_3314_, 1);
v_v_3321_ = lean_ctor_get(v_r_3314_, 2);
v_isSharedCheck_3336_ = !lean_is_exclusive(v_r_3314_);
if (v_isSharedCheck_3336_ == 0)
{
lean_object* v_unused_3337_; lean_object* v_unused_3338_; lean_object* v_unused_3339_; 
v_unused_3337_ = lean_ctor_get(v_r_3314_, 4);
lean_dec(v_unused_3337_);
v_unused_3338_ = lean_ctor_get(v_r_3314_, 3);
lean_dec(v_unused_3338_);
v_unused_3339_ = lean_ctor_get(v_r_3314_, 0);
lean_dec(v_unused_3339_);
v___x_3323_ = v_r_3314_;
v_isShared_3324_ = v_isSharedCheck_3336_;
goto v_resetjp_3322_;
}
else
{
lean_inc(v_v_3321_);
lean_inc(v_k_3320_);
lean_dec(v_r_3314_);
v___x_3323_ = lean_box(0);
v_isShared_3324_ = v_isSharedCheck_3336_;
goto v_resetjp_3322_;
}
v_resetjp_3322_:
{
lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3328_; 
v___x_3325_ = lean_unsigned_to_nat(3u);
v___x_3326_ = lean_unsigned_to_nat(1u);
if (v_isShared_3324_ == 0)
{
lean_ctor_set(v___x_3323_, 4, v_l_3276_);
lean_ctor_set(v___x_3323_, 3, v_l_3276_);
lean_ctor_set(v___x_3323_, 2, v_v_3316_);
lean_ctor_set(v___x_3323_, 1, v_k_3315_);
lean_ctor_set(v___x_3323_, 0, v___x_3326_);
v___x_3328_ = v___x_3323_;
goto v_reusejp_3327_;
}
else
{
lean_object* v_reuseFailAlloc_3335_; 
v_reuseFailAlloc_3335_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3335_, 0, v___x_3326_);
lean_ctor_set(v_reuseFailAlloc_3335_, 1, v_k_3315_);
lean_ctor_set(v_reuseFailAlloc_3335_, 2, v_v_3316_);
lean_ctor_set(v_reuseFailAlloc_3335_, 3, v_l_3276_);
lean_ctor_set(v_reuseFailAlloc_3335_, 4, v_l_3276_);
v___x_3328_ = v_reuseFailAlloc_3335_;
goto v_reusejp_3327_;
}
v_reusejp_3327_:
{
lean_object* v___x_3330_; 
if (v_isShared_3319_ == 0)
{
lean_ctor_set(v___x_3318_, 4, v_l_3276_);
lean_ctor_set(v___x_3318_, 2, v_v_3178_);
lean_ctor_set(v___x_3318_, 1, v_k_3177_);
lean_ctor_set(v___x_3318_, 0, v___x_3326_);
v___x_3330_ = v___x_3318_;
goto v_reusejp_3329_;
}
else
{
lean_object* v_reuseFailAlloc_3334_; 
v_reuseFailAlloc_3334_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3334_, 0, v___x_3326_);
lean_ctor_set(v_reuseFailAlloc_3334_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3334_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3334_, 3, v_l_3276_);
lean_ctor_set(v_reuseFailAlloc_3334_, 4, v_l_3276_);
v___x_3330_ = v_reuseFailAlloc_3334_;
goto v_reusejp_3329_;
}
v_reusejp_3329_:
{
lean_object* v___x_3332_; 
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v___x_3330_);
lean_ctor_set(v___x_3182_, 3, v___x_3328_);
lean_ctor_set(v___x_3182_, 2, v_v_3321_);
lean_ctor_set(v___x_3182_, 1, v_k_3320_);
lean_ctor_set(v___x_3182_, 0, v___x_3325_);
v___x_3332_ = v___x_3182_;
goto v_reusejp_3331_;
}
else
{
lean_object* v_reuseFailAlloc_3333_; 
v_reuseFailAlloc_3333_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3333_, 0, v___x_3325_);
lean_ctor_set(v_reuseFailAlloc_3333_, 1, v_k_3320_);
lean_ctor_set(v_reuseFailAlloc_3333_, 2, v_v_3321_);
lean_ctor_set(v_reuseFailAlloc_3333_, 3, v___x_3328_);
lean_ctor_set(v_reuseFailAlloc_3333_, 4, v___x_3330_);
v___x_3332_ = v_reuseFailAlloc_3333_;
goto v_reusejp_3331_;
}
v_reusejp_3331_:
{
return v___x_3332_;
}
}
}
}
}
}
else
{
lean_object* v___x_3344_; lean_object* v___x_3346_; 
v___x_3344_ = lean_unsigned_to_nat(2u);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v_r_3314_);
lean_ctor_set(v___x_3182_, 3, v___x_3186_);
lean_ctor_set(v___x_3182_, 0, v___x_3344_);
v___x_3346_ = v___x_3182_;
goto v_reusejp_3345_;
}
else
{
lean_object* v_reuseFailAlloc_3347_; 
v_reuseFailAlloc_3347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3347_, 0, v___x_3344_);
lean_ctor_set(v_reuseFailAlloc_3347_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3347_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3347_, 3, v___x_3186_);
lean_ctor_set(v_reuseFailAlloc_3347_, 4, v_r_3314_);
v___x_3346_ = v_reuseFailAlloc_3347_;
goto v_reusejp_3345_;
}
v_reusejp_3345_:
{
return v___x_3346_;
}
}
}
}
else
{
lean_object* v___x_3348_; lean_object* v___x_3350_; 
v___x_3348_ = lean_unsigned_to_nat(1u);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v___x_3186_);
lean_ctor_set(v___x_3182_, 3, v___x_3186_);
lean_ctor_set(v___x_3182_, 0, v___x_3348_);
v___x_3350_ = v___x_3182_;
goto v_reusejp_3349_;
}
else
{
lean_object* v_reuseFailAlloc_3351_; 
v_reuseFailAlloc_3351_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3351_, 0, v___x_3348_);
lean_ctor_set(v_reuseFailAlloc_3351_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3351_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3351_, 3, v___x_3186_);
lean_ctor_set(v_reuseFailAlloc_3351_, 4, v___x_3186_);
v___x_3350_ = v_reuseFailAlloc_3351_;
goto v_reusejp_3349_;
}
v_reusejp_3349_:
{
return v___x_3350_;
}
}
}
}
case 1:
{
lean_object* v___x_3353_; 
lean_dec(v_v_3178_);
lean_dec(v_k_3177_);
lean_dec_ref(v_cmp_3172_);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 2, v_v_3174_);
lean_ctor_set(v___x_3182_, 1, v_k_3173_);
v___x_3353_ = v___x_3182_;
goto v_reusejp_3352_;
}
else
{
lean_object* v_reuseFailAlloc_3354_; 
v_reuseFailAlloc_3354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3354_, 0, v_size_3176_);
lean_ctor_set(v_reuseFailAlloc_3354_, 1, v_k_3173_);
lean_ctor_set(v_reuseFailAlloc_3354_, 2, v_v_3174_);
lean_ctor_set(v_reuseFailAlloc_3354_, 3, v_l_3179_);
lean_ctor_set(v_reuseFailAlloc_3354_, 4, v_r_3180_);
v___x_3353_ = v_reuseFailAlloc_3354_;
goto v_reusejp_3352_;
}
v_reusejp_3352_:
{
return v___x_3353_;
}
}
case 2:
{
lean_object* v___x_3355_; 
lean_dec(v_size_3176_);
v___x_3355_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg(v_cmp_3172_, v_k_3173_, v_v_3174_, v_r_3180_);
if (!lean_is_scalar(v_l_3179_))
{
if (!lean_is_scalar(v___x_3355_))
{
lean_object* v_size_3356_; lean_object* v_size_3357_; lean_object* v_k_3358_; lean_object* v_v_3359_; lean_object* v_l_3360_; lean_object* v_r_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; uint8_t v___x_3364_; 
v_size_3356_ = lean_ctor_get(v_l_3179_, 0);
v_size_3357_ = lean_ctor_get(v___x_3355_, 0);
v_k_3358_ = lean_ctor_get(v___x_3355_, 1);
v_v_3359_ = lean_ctor_get(v___x_3355_, 2);
v_l_3360_ = lean_ctor_get(v___x_3355_, 3);
lean_inc(v_l_3360_);
v_r_3361_ = lean_ctor_get(v___x_3355_, 4);
v___x_3362_ = lean_unsigned_to_nat(3u);
v___x_3363_ = lean_nat_mul(v___x_3362_, v_size_3356_);
v___x_3364_ = lean_nat_dec_lt(v___x_3363_, v_size_3357_);
lean_dec(v___x_3363_);
if (v___x_3364_ == 0)
{
lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3369_; 
lean_dec(v_l_3360_);
v___x_3365_ = lean_unsigned_to_nat(1u);
v___x_3366_ = lean_nat_add(v___x_3365_, v_size_3356_);
v___x_3367_ = lean_nat_add(v___x_3366_, v_size_3357_);
lean_dec(v___x_3366_);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v___x_3355_);
lean_ctor_set(v___x_3182_, 0, v___x_3367_);
v___x_3369_ = v___x_3182_;
goto v_reusejp_3368_;
}
else
{
lean_object* v_reuseFailAlloc_3370_; 
v_reuseFailAlloc_3370_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3370_, 0, v___x_3367_);
lean_ctor_set(v_reuseFailAlloc_3370_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3370_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3370_, 3, v_l_3179_);
lean_ctor_set(v_reuseFailAlloc_3370_, 4, v___x_3355_);
v___x_3369_ = v_reuseFailAlloc_3370_;
goto v_reusejp_3368_;
}
v_reusejp_3368_:
{
return v___x_3369_;
}
}
else
{
lean_object* v___x_3372_; uint8_t v_isShared_3373_; uint8_t v_isSharedCheck_3431_; 
lean_inc(v_r_3361_);
lean_inc(v_v_3359_);
lean_inc(v_k_3358_);
lean_inc(v_size_3357_);
v_isSharedCheck_3431_ = !lean_is_exclusive(v___x_3355_);
if (v_isSharedCheck_3431_ == 0)
{
lean_object* v_unused_3432_; lean_object* v_unused_3433_; lean_object* v_unused_3434_; lean_object* v_unused_3435_; lean_object* v_unused_3436_; 
v_unused_3432_ = lean_ctor_get(v___x_3355_, 4);
lean_dec(v_unused_3432_);
v_unused_3433_ = lean_ctor_get(v___x_3355_, 3);
lean_dec(v_unused_3433_);
v_unused_3434_ = lean_ctor_get(v___x_3355_, 2);
lean_dec(v_unused_3434_);
v_unused_3435_ = lean_ctor_get(v___x_3355_, 1);
lean_dec(v_unused_3435_);
v_unused_3436_ = lean_ctor_get(v___x_3355_, 0);
lean_dec(v_unused_3436_);
v___x_3372_ = v___x_3355_;
v_isShared_3373_ = v_isSharedCheck_3431_;
goto v_resetjp_3371_;
}
else
{
lean_dec(v___x_3355_);
v___x_3372_ = lean_box(0);
v_isShared_3373_ = v_isSharedCheck_3431_;
goto v_resetjp_3371_;
}
v_resetjp_3371_:
{
if (!lean_is_scalar(v_l_3360_))
{
if (!lean_is_scalar(v_r_3361_))
{
lean_object* v_size_3374_; lean_object* v_k_3375_; lean_object* v_v_3376_; lean_object* v_l_3377_; lean_object* v_r_3378_; lean_object* v_size_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; uint8_t v___x_3382_; 
v_size_3374_ = lean_ctor_get(v_l_3360_, 0);
v_k_3375_ = lean_ctor_get(v_l_3360_, 1);
v_v_3376_ = lean_ctor_get(v_l_3360_, 2);
v_l_3377_ = lean_ctor_get(v_l_3360_, 3);
v_r_3378_ = lean_ctor_get(v_l_3360_, 4);
v_size_3379_ = lean_ctor_get(v_r_3361_, 0);
v___x_3380_ = lean_unsigned_to_nat(2u);
v___x_3381_ = lean_nat_mul(v___x_3380_, v_size_3379_);
v___x_3382_ = lean_nat_dec_lt(v_size_3374_, v___x_3381_);
lean_dec(v___x_3381_);
if (v___x_3382_ == 0)
{
lean_object* v___x_3384_; uint8_t v_isShared_3385_; uint8_t v_isSharedCheck_3411_; 
lean_inc(v_r_3378_);
lean_inc(v_l_3377_);
lean_inc(v_v_3376_);
lean_inc(v_k_3375_);
v_isSharedCheck_3411_ = !lean_is_exclusive(v_l_3360_);
if (v_isSharedCheck_3411_ == 0)
{
lean_object* v_unused_3412_; lean_object* v_unused_3413_; lean_object* v_unused_3414_; lean_object* v_unused_3415_; lean_object* v_unused_3416_; 
v_unused_3412_ = lean_ctor_get(v_l_3360_, 4);
lean_dec(v_unused_3412_);
v_unused_3413_ = lean_ctor_get(v_l_3360_, 3);
lean_dec(v_unused_3413_);
v_unused_3414_ = lean_ctor_get(v_l_3360_, 2);
lean_dec(v_unused_3414_);
v_unused_3415_ = lean_ctor_get(v_l_3360_, 1);
lean_dec(v_unused_3415_);
v_unused_3416_ = lean_ctor_get(v_l_3360_, 0);
lean_dec(v_unused_3416_);
v___x_3384_ = v_l_3360_;
v_isShared_3385_ = v_isSharedCheck_3411_;
goto v_resetjp_3383_;
}
else
{
lean_dec(v_l_3360_);
v___x_3384_ = lean_box(0);
v_isShared_3385_ = v_isSharedCheck_3411_;
goto v_resetjp_3383_;
}
v_resetjp_3383_:
{
lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___y_3390_; lean_object* v___y_3391_; lean_object* v___y_3392_; lean_object* v___y_3401_; 
v___x_3386_ = lean_unsigned_to_nat(1u);
v___x_3387_ = lean_nat_add(v___x_3386_, v_size_3356_);
v___x_3388_ = lean_nat_add(v___x_3387_, v_size_3357_);
lean_dec(v_size_3357_);
if (!lean_is_scalar(v_l_3377_))
{
lean_object* v_size_3409_; 
v_size_3409_ = lean_ctor_get(v_l_3377_, 0);
lean_inc(v_size_3409_);
v___y_3401_ = v_size_3409_;
goto v___jp_3400_;
}
else
{
lean_object* v___x_3410_; 
v___x_3410_ = lean_unsigned_to_nat(0u);
v___y_3401_ = v___x_3410_;
goto v___jp_3400_;
}
v___jp_3389_:
{
lean_object* v___x_3393_; lean_object* v___x_3395_; 
v___x_3393_ = lean_nat_add(v___y_3390_, v___y_3392_);
lean_dec(v___y_3392_);
lean_dec(v___y_3390_);
if (v_isShared_3385_ == 0)
{
lean_ctor_set(v___x_3384_, 4, v_r_3361_);
lean_ctor_set(v___x_3384_, 3, v_r_3378_);
lean_ctor_set(v___x_3384_, 2, v_v_3359_);
lean_ctor_set(v___x_3384_, 1, v_k_3358_);
lean_ctor_set(v___x_3384_, 0, v___x_3393_);
v___x_3395_ = v___x_3384_;
goto v_reusejp_3394_;
}
else
{
lean_object* v_reuseFailAlloc_3399_; 
v_reuseFailAlloc_3399_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3399_, 0, v___x_3393_);
lean_ctor_set(v_reuseFailAlloc_3399_, 1, v_k_3358_);
lean_ctor_set(v_reuseFailAlloc_3399_, 2, v_v_3359_);
lean_ctor_set(v_reuseFailAlloc_3399_, 3, v_r_3378_);
lean_ctor_set(v_reuseFailAlloc_3399_, 4, v_r_3361_);
v___x_3395_ = v_reuseFailAlloc_3399_;
goto v_reusejp_3394_;
}
v_reusejp_3394_:
{
lean_object* v___x_3397_; 
if (v_isShared_3373_ == 0)
{
lean_ctor_set(v___x_3372_, 4, v___x_3395_);
lean_ctor_set(v___x_3372_, 3, v___y_3391_);
lean_ctor_set(v___x_3372_, 2, v_v_3376_);
lean_ctor_set(v___x_3372_, 1, v_k_3375_);
lean_ctor_set(v___x_3372_, 0, v___x_3388_);
v___x_3397_ = v___x_3372_;
goto v_reusejp_3396_;
}
else
{
lean_object* v_reuseFailAlloc_3398_; 
v_reuseFailAlloc_3398_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3398_, 0, v___x_3388_);
lean_ctor_set(v_reuseFailAlloc_3398_, 1, v_k_3375_);
lean_ctor_set(v_reuseFailAlloc_3398_, 2, v_v_3376_);
lean_ctor_set(v_reuseFailAlloc_3398_, 3, v___y_3391_);
lean_ctor_set(v_reuseFailAlloc_3398_, 4, v___x_3395_);
v___x_3397_ = v_reuseFailAlloc_3398_;
goto v_reusejp_3396_;
}
v_reusejp_3396_:
{
return v___x_3397_;
}
}
}
v___jp_3400_:
{
lean_object* v___x_3402_; lean_object* v___x_3404_; 
v___x_3402_ = lean_nat_add(v___x_3387_, v___y_3401_);
lean_dec(v___y_3401_);
lean_dec(v___x_3387_);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v_l_3377_);
lean_ctor_set(v___x_3182_, 0, v___x_3402_);
v___x_3404_ = v___x_3182_;
goto v_reusejp_3403_;
}
else
{
lean_object* v_reuseFailAlloc_3408_; 
v_reuseFailAlloc_3408_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3408_, 0, v___x_3402_);
lean_ctor_set(v_reuseFailAlloc_3408_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3408_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3408_, 3, v_l_3179_);
lean_ctor_set(v_reuseFailAlloc_3408_, 4, v_l_3377_);
v___x_3404_ = v_reuseFailAlloc_3408_;
goto v_reusejp_3403_;
}
v_reusejp_3403_:
{
lean_object* v___x_3405_; 
v___x_3405_ = lean_nat_add(v___x_3386_, v_size_3379_);
if (!lean_is_scalar(v_r_3378_))
{
lean_object* v_size_3406_; 
v_size_3406_ = lean_ctor_get(v_r_3378_, 0);
lean_inc(v_size_3406_);
v___y_3390_ = v___x_3405_;
v___y_3391_ = v___x_3404_;
v___y_3392_ = v_size_3406_;
goto v___jp_3389_;
}
else
{
lean_object* v___x_3407_; 
v___x_3407_ = lean_unsigned_to_nat(0u);
v___y_3390_ = v___x_3405_;
v___y_3391_ = v___x_3404_;
v___y_3392_ = v___x_3407_;
goto v___jp_3389_;
}
}
}
}
}
else
{
lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3422_; 
v___x_3417_ = lean_unsigned_to_nat(1u);
v___x_3418_ = lean_nat_add(v___x_3417_, v_size_3356_);
v___x_3419_ = lean_nat_add(v___x_3418_, v_size_3357_);
lean_dec(v_size_3357_);
v___x_3420_ = lean_nat_add(v___x_3418_, v_size_3374_);
lean_dec(v___x_3418_);
if (v_isShared_3373_ == 0)
{
lean_ctor_set(v___x_3372_, 4, v_l_3360_);
lean_ctor_set(v___x_3372_, 3, v_l_3179_);
lean_ctor_set(v___x_3372_, 2, v_v_3178_);
lean_ctor_set(v___x_3372_, 1, v_k_3177_);
lean_ctor_set(v___x_3372_, 0, v___x_3420_);
v___x_3422_ = v___x_3372_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3426_; 
v_reuseFailAlloc_3426_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3426_, 0, v___x_3420_);
lean_ctor_set(v_reuseFailAlloc_3426_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3426_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3426_, 3, v_l_3179_);
lean_ctor_set(v_reuseFailAlloc_3426_, 4, v_l_3360_);
v___x_3422_ = v_reuseFailAlloc_3426_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
lean_object* v___x_3424_; 
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v_r_3361_);
lean_ctor_set(v___x_3182_, 3, v___x_3422_);
lean_ctor_set(v___x_3182_, 2, v_v_3359_);
lean_ctor_set(v___x_3182_, 1, v_k_3358_);
lean_ctor_set(v___x_3182_, 0, v___x_3419_);
v___x_3424_ = v___x_3182_;
goto v_reusejp_3423_;
}
else
{
lean_object* v_reuseFailAlloc_3425_; 
v_reuseFailAlloc_3425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3425_, 0, v___x_3419_);
lean_ctor_set(v_reuseFailAlloc_3425_, 1, v_k_3358_);
lean_ctor_set(v_reuseFailAlloc_3425_, 2, v_v_3359_);
lean_ctor_set(v_reuseFailAlloc_3425_, 3, v___x_3422_);
lean_ctor_set(v_reuseFailAlloc_3425_, 4, v_r_3361_);
v___x_3424_ = v_reuseFailAlloc_3425_;
goto v_reusejp_3423_;
}
v_reusejp_3423_:
{
return v___x_3424_;
}
}
}
}
else
{
lean_object* v___x_3427_; lean_object* v___x_3428_; 
lean_dec_ref_known(v_l_3360_, 5);
lean_del_object(v___x_3372_);
lean_dec(v_v_3359_);
lean_dec(v_k_3358_);
lean_dec(v_size_3357_);
lean_dec_ref_known(v_l_3179_, 5);
lean_del_object(v___x_3182_);
lean_dec(v_v_3178_);
lean_dec(v_k_3177_);
v___x_3427_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7);
v___x_3428_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_3427_);
return v___x_3428_;
}
}
else
{
lean_object* v___x_3429_; lean_object* v___x_3430_; 
lean_del_object(v___x_3372_);
lean_dec(v_r_3361_);
lean_dec(v_v_3359_);
lean_dec(v_k_3358_);
lean_dec(v_size_3357_);
lean_dec_ref_known(v_l_3179_, 5);
lean_del_object(v___x_3182_);
lean_dec(v_v_3178_);
lean_dec(v_k_3177_);
v___x_3429_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8);
v___x_3430_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_3429_);
return v___x_3430_;
}
}
}
}
else
{
lean_object* v_size_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3441_; 
v_size_3437_ = lean_ctor_get(v_l_3179_, 0);
v___x_3438_ = lean_unsigned_to_nat(1u);
v___x_3439_ = lean_nat_add(v___x_3438_, v_size_3437_);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v___x_3355_);
lean_ctor_set(v___x_3182_, 0, v___x_3439_);
v___x_3441_ = v___x_3182_;
goto v_reusejp_3440_;
}
else
{
lean_object* v_reuseFailAlloc_3442_; 
v_reuseFailAlloc_3442_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3442_, 0, v___x_3439_);
lean_ctor_set(v_reuseFailAlloc_3442_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3442_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3442_, 3, v_l_3179_);
lean_ctor_set(v_reuseFailAlloc_3442_, 4, v___x_3355_);
v___x_3441_ = v_reuseFailAlloc_3442_;
goto v_reusejp_3440_;
}
v_reusejp_3440_:
{
return v___x_3441_;
}
}
}
else
{
if (!lean_is_scalar(v___x_3355_))
{
lean_object* v_l_3443_; 
v_l_3443_ = lean_ctor_get(v___x_3355_, 3);
lean_inc(v_l_3443_);
if (!lean_is_scalar(v_l_3443_))
{
lean_object* v_r_3444_; 
v_r_3444_ = lean_ctor_get(v___x_3355_, 4);
lean_inc(v_r_3444_);
if (!lean_is_scalar(v_r_3444_))
{
lean_object* v_size_3445_; lean_object* v_k_3446_; lean_object* v_v_3447_; lean_object* v___x_3449_; uint8_t v_isShared_3450_; uint8_t v_isSharedCheck_3461_; 
v_size_3445_ = lean_ctor_get(v___x_3355_, 0);
v_k_3446_ = lean_ctor_get(v___x_3355_, 1);
v_v_3447_ = lean_ctor_get(v___x_3355_, 2);
v_isSharedCheck_3461_ = !lean_is_exclusive(v___x_3355_);
if (v_isSharedCheck_3461_ == 0)
{
lean_object* v_unused_3462_; lean_object* v_unused_3463_; 
v_unused_3462_ = lean_ctor_get(v___x_3355_, 4);
lean_dec(v_unused_3462_);
v_unused_3463_ = lean_ctor_get(v___x_3355_, 3);
lean_dec(v_unused_3463_);
v___x_3449_ = v___x_3355_;
v_isShared_3450_ = v_isSharedCheck_3461_;
goto v_resetjp_3448_;
}
else
{
lean_inc(v_v_3447_);
lean_inc(v_k_3446_);
lean_inc(v_size_3445_);
lean_dec(v___x_3355_);
v___x_3449_ = lean_box(0);
v_isShared_3450_ = v_isSharedCheck_3461_;
goto v_resetjp_3448_;
}
v_resetjp_3448_:
{
lean_object* v_size_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3456_; 
v_size_3451_ = lean_ctor_get(v_l_3443_, 0);
v___x_3452_ = lean_unsigned_to_nat(1u);
v___x_3453_ = lean_nat_add(v___x_3452_, v_size_3445_);
lean_dec(v_size_3445_);
v___x_3454_ = lean_nat_add(v___x_3452_, v_size_3451_);
if (v_isShared_3450_ == 0)
{
lean_ctor_set(v___x_3449_, 4, v_l_3443_);
lean_ctor_set(v___x_3449_, 3, v_l_3179_);
lean_ctor_set(v___x_3449_, 2, v_v_3178_);
lean_ctor_set(v___x_3449_, 1, v_k_3177_);
lean_ctor_set(v___x_3449_, 0, v___x_3454_);
v___x_3456_ = v___x_3449_;
goto v_reusejp_3455_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v___x_3454_);
lean_ctor_set(v_reuseFailAlloc_3460_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3460_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3460_, 3, v_l_3179_);
lean_ctor_set(v_reuseFailAlloc_3460_, 4, v_l_3443_);
v___x_3456_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3455_;
}
v_reusejp_3455_:
{
lean_object* v___x_3458_; 
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v_r_3444_);
lean_ctor_set(v___x_3182_, 3, v___x_3456_);
lean_ctor_set(v___x_3182_, 2, v_v_3447_);
lean_ctor_set(v___x_3182_, 1, v_k_3446_);
lean_ctor_set(v___x_3182_, 0, v___x_3453_);
v___x_3458_ = v___x_3182_;
goto v_reusejp_3457_;
}
else
{
lean_object* v_reuseFailAlloc_3459_; 
v_reuseFailAlloc_3459_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3459_, 0, v___x_3453_);
lean_ctor_set(v_reuseFailAlloc_3459_, 1, v_k_3446_);
lean_ctor_set(v_reuseFailAlloc_3459_, 2, v_v_3447_);
lean_ctor_set(v_reuseFailAlloc_3459_, 3, v___x_3456_);
lean_ctor_set(v_reuseFailAlloc_3459_, 4, v_r_3444_);
v___x_3458_ = v_reuseFailAlloc_3459_;
goto v_reusejp_3457_;
}
v_reusejp_3457_:
{
return v___x_3458_;
}
}
}
}
else
{
lean_object* v_k_3464_; lean_object* v_v_3465_; lean_object* v___x_3467_; uint8_t v_isShared_3468_; uint8_t v_isSharedCheck_3489_; 
v_k_3464_ = lean_ctor_get(v___x_3355_, 1);
v_v_3465_ = lean_ctor_get(v___x_3355_, 2);
v_isSharedCheck_3489_ = !lean_is_exclusive(v___x_3355_);
if (v_isSharedCheck_3489_ == 0)
{
lean_object* v_unused_3490_; lean_object* v_unused_3491_; lean_object* v_unused_3492_; 
v_unused_3490_ = lean_ctor_get(v___x_3355_, 4);
lean_dec(v_unused_3490_);
v_unused_3491_ = lean_ctor_get(v___x_3355_, 3);
lean_dec(v_unused_3491_);
v_unused_3492_ = lean_ctor_get(v___x_3355_, 0);
lean_dec(v_unused_3492_);
v___x_3467_ = v___x_3355_;
v_isShared_3468_ = v_isSharedCheck_3489_;
goto v_resetjp_3466_;
}
else
{
lean_inc(v_v_3465_);
lean_inc(v_k_3464_);
lean_dec(v___x_3355_);
v___x_3467_ = lean_box(0);
v_isShared_3468_ = v_isSharedCheck_3489_;
goto v_resetjp_3466_;
}
v_resetjp_3466_:
{
lean_object* v_k_3469_; lean_object* v_v_3470_; lean_object* v___x_3472_; uint8_t v_isShared_3473_; uint8_t v_isSharedCheck_3485_; 
v_k_3469_ = lean_ctor_get(v_l_3443_, 1);
v_v_3470_ = lean_ctor_get(v_l_3443_, 2);
v_isSharedCheck_3485_ = !lean_is_exclusive(v_l_3443_);
if (v_isSharedCheck_3485_ == 0)
{
lean_object* v_unused_3486_; lean_object* v_unused_3487_; lean_object* v_unused_3488_; 
v_unused_3486_ = lean_ctor_get(v_l_3443_, 4);
lean_dec(v_unused_3486_);
v_unused_3487_ = lean_ctor_get(v_l_3443_, 3);
lean_dec(v_unused_3487_);
v_unused_3488_ = lean_ctor_get(v_l_3443_, 0);
lean_dec(v_unused_3488_);
v___x_3472_ = v_l_3443_;
v_isShared_3473_ = v_isSharedCheck_3485_;
goto v_resetjp_3471_;
}
else
{
lean_inc(v_v_3470_);
lean_inc(v_k_3469_);
lean_dec(v_l_3443_);
v___x_3472_ = lean_box(0);
v_isShared_3473_ = v_isSharedCheck_3485_;
goto v_resetjp_3471_;
}
v_resetjp_3471_:
{
lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3477_; 
v___x_3474_ = lean_unsigned_to_nat(3u);
v___x_3475_ = lean_unsigned_to_nat(1u);
if (v_isShared_3473_ == 0)
{
lean_ctor_set(v___x_3472_, 4, v_r_3444_);
lean_ctor_set(v___x_3472_, 3, v_r_3444_);
lean_ctor_set(v___x_3472_, 2, v_v_3178_);
lean_ctor_set(v___x_3472_, 1, v_k_3177_);
lean_ctor_set(v___x_3472_, 0, v___x_3475_);
v___x_3477_ = v___x_3472_;
goto v_reusejp_3476_;
}
else
{
lean_object* v_reuseFailAlloc_3484_; 
v_reuseFailAlloc_3484_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3484_, 0, v___x_3475_);
lean_ctor_set(v_reuseFailAlloc_3484_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3484_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3484_, 3, v_r_3444_);
lean_ctor_set(v_reuseFailAlloc_3484_, 4, v_r_3444_);
v___x_3477_ = v_reuseFailAlloc_3484_;
goto v_reusejp_3476_;
}
v_reusejp_3476_:
{
lean_object* v___x_3479_; 
if (v_isShared_3468_ == 0)
{
lean_ctor_set(v___x_3467_, 3, v_r_3444_);
lean_ctor_set(v___x_3467_, 0, v___x_3475_);
v___x_3479_ = v___x_3467_;
goto v_reusejp_3478_;
}
else
{
lean_object* v_reuseFailAlloc_3483_; 
v_reuseFailAlloc_3483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3483_, 0, v___x_3475_);
lean_ctor_set(v_reuseFailAlloc_3483_, 1, v_k_3464_);
lean_ctor_set(v_reuseFailAlloc_3483_, 2, v_v_3465_);
lean_ctor_set(v_reuseFailAlloc_3483_, 3, v_r_3444_);
lean_ctor_set(v_reuseFailAlloc_3483_, 4, v_r_3444_);
v___x_3479_ = v_reuseFailAlloc_3483_;
goto v_reusejp_3478_;
}
v_reusejp_3478_:
{
lean_object* v___x_3481_; 
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v___x_3479_);
lean_ctor_set(v___x_3182_, 3, v___x_3477_);
lean_ctor_set(v___x_3182_, 2, v_v_3470_);
lean_ctor_set(v___x_3182_, 1, v_k_3469_);
lean_ctor_set(v___x_3182_, 0, v___x_3474_);
v___x_3481_ = v___x_3182_;
goto v_reusejp_3480_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v___x_3474_);
lean_ctor_set(v_reuseFailAlloc_3482_, 1, v_k_3469_);
lean_ctor_set(v_reuseFailAlloc_3482_, 2, v_v_3470_);
lean_ctor_set(v_reuseFailAlloc_3482_, 3, v___x_3477_);
lean_ctor_set(v_reuseFailAlloc_3482_, 4, v___x_3479_);
v___x_3481_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3480_;
}
v_reusejp_3480_:
{
return v___x_3481_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_3493_; 
v_r_3493_ = lean_ctor_get(v___x_3355_, 4);
lean_inc(v_r_3493_);
if (!lean_is_scalar(v_r_3493_))
{
lean_object* v_k_3494_; lean_object* v_v_3495_; lean_object* v___x_3497_; uint8_t v_isShared_3498_; uint8_t v_isSharedCheck_3507_; 
v_k_3494_ = lean_ctor_get(v___x_3355_, 1);
v_v_3495_ = lean_ctor_get(v___x_3355_, 2);
v_isSharedCheck_3507_ = !lean_is_exclusive(v___x_3355_);
if (v_isSharedCheck_3507_ == 0)
{
lean_object* v_unused_3508_; lean_object* v_unused_3509_; lean_object* v_unused_3510_; 
v_unused_3508_ = lean_ctor_get(v___x_3355_, 4);
lean_dec(v_unused_3508_);
v_unused_3509_ = lean_ctor_get(v___x_3355_, 3);
lean_dec(v_unused_3509_);
v_unused_3510_ = lean_ctor_get(v___x_3355_, 0);
lean_dec(v_unused_3510_);
v___x_3497_ = v___x_3355_;
v_isShared_3498_ = v_isSharedCheck_3507_;
goto v_resetjp_3496_;
}
else
{
lean_inc(v_v_3495_);
lean_inc(v_k_3494_);
lean_dec(v___x_3355_);
v___x_3497_ = lean_box(0);
v_isShared_3498_ = v_isSharedCheck_3507_;
goto v_resetjp_3496_;
}
v_resetjp_3496_:
{
lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3502_; 
v___x_3499_ = lean_unsigned_to_nat(3u);
v___x_3500_ = lean_unsigned_to_nat(1u);
if (v_isShared_3498_ == 0)
{
lean_ctor_set(v___x_3497_, 4, v_l_3443_);
lean_ctor_set(v___x_3497_, 2, v_v_3178_);
lean_ctor_set(v___x_3497_, 1, v_k_3177_);
lean_ctor_set(v___x_3497_, 0, v___x_3500_);
v___x_3502_ = v___x_3497_;
goto v_reusejp_3501_;
}
else
{
lean_object* v_reuseFailAlloc_3506_; 
v_reuseFailAlloc_3506_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3506_, 0, v___x_3500_);
lean_ctor_set(v_reuseFailAlloc_3506_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3506_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3506_, 3, v_l_3443_);
lean_ctor_set(v_reuseFailAlloc_3506_, 4, v_l_3443_);
v___x_3502_ = v_reuseFailAlloc_3506_;
goto v_reusejp_3501_;
}
v_reusejp_3501_:
{
lean_object* v___x_3504_; 
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v_r_3493_);
lean_ctor_set(v___x_3182_, 3, v___x_3502_);
lean_ctor_set(v___x_3182_, 2, v_v_3495_);
lean_ctor_set(v___x_3182_, 1, v_k_3494_);
lean_ctor_set(v___x_3182_, 0, v___x_3499_);
v___x_3504_ = v___x_3182_;
goto v_reusejp_3503_;
}
else
{
lean_object* v_reuseFailAlloc_3505_; 
v_reuseFailAlloc_3505_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3505_, 0, v___x_3499_);
lean_ctor_set(v_reuseFailAlloc_3505_, 1, v_k_3494_);
lean_ctor_set(v_reuseFailAlloc_3505_, 2, v_v_3495_);
lean_ctor_set(v_reuseFailAlloc_3505_, 3, v___x_3502_);
lean_ctor_set(v_reuseFailAlloc_3505_, 4, v_r_3493_);
v___x_3504_ = v_reuseFailAlloc_3505_;
goto v_reusejp_3503_;
}
v_reusejp_3503_:
{
return v___x_3504_;
}
}
}
}
else
{
lean_object* v___x_3511_; lean_object* v___x_3513_; 
v___x_3511_ = lean_unsigned_to_nat(2u);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v___x_3355_);
lean_ctor_set(v___x_3182_, 3, v_r_3493_);
lean_ctor_set(v___x_3182_, 0, v___x_3511_);
v___x_3513_ = v___x_3182_;
goto v_reusejp_3512_;
}
else
{
lean_object* v_reuseFailAlloc_3514_; 
v_reuseFailAlloc_3514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3514_, 0, v___x_3511_);
lean_ctor_set(v_reuseFailAlloc_3514_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3514_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3514_, 3, v_r_3493_);
lean_ctor_set(v_reuseFailAlloc_3514_, 4, v___x_3355_);
v___x_3513_ = v_reuseFailAlloc_3514_;
goto v_reusejp_3512_;
}
v_reusejp_3512_:
{
return v___x_3513_;
}
}
}
}
else
{
lean_object* v___x_3515_; lean_object* v___x_3517_; 
v___x_3515_ = lean_unsigned_to_nat(1u);
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 4, v___x_3355_);
lean_ctor_set(v___x_3182_, 3, v___x_3355_);
lean_ctor_set(v___x_3182_, 0, v___x_3515_);
v___x_3517_ = v___x_3182_;
goto v_reusejp_3516_;
}
else
{
lean_object* v_reuseFailAlloc_3518_; 
v_reuseFailAlloc_3518_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3518_, 0, v___x_3515_);
lean_ctor_set(v_reuseFailAlloc_3518_, 1, v_k_3177_);
lean_ctor_set(v_reuseFailAlloc_3518_, 2, v_v_3178_);
lean_ctor_set(v_reuseFailAlloc_3518_, 3, v___x_3355_);
lean_ctor_set(v_reuseFailAlloc_3518_, 4, v___x_3355_);
v___x_3517_ = v_reuseFailAlloc_3518_;
goto v_reusejp_3516_;
}
v_reusejp_3516_:
{
return v___x_3517_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_3520_; lean_object* v___x_3521_; 
lean_dec_ref(v_cmp_3172_);
v___x_3520_ = lean_unsigned_to_nat(1u);
v___x_3521_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3521_, 0, v___x_3520_);
lean_ctor_set(v___x_3521_, 1, v_k_3173_);
lean_ctor_set(v___x_3521_, 2, v_v_3174_);
lean_ctor_set(v___x_3521_, 3, v_t_3175_);
lean_ctor_set(v___x_3521_, 4, v_t_3175_);
return v___x_3521_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__2___redArg(lean_object* v_cmp_3522_, lean_object* v_init_3523_, lean_object* v_x_3524_){
_start:
{
if (!lean_is_scalar(v_x_3524_))
{
lean_object* v_k_3525_; lean_object* v_v_3526_; lean_object* v_l_3527_; lean_object* v_r_3528_; lean_object* v___x_3529_; lean_object* v_a_3530_; lean_object* v_r_3531_; 
v_k_3525_ = lean_ctor_get(v_x_3524_, 1);
lean_inc(v_k_3525_);
v_v_3526_ = lean_ctor_get(v_x_3524_, 2);
lean_inc(v_v_3526_);
v_l_3527_ = lean_ctor_get(v_x_3524_, 3);
lean_inc(v_l_3527_);
v_r_3528_ = lean_ctor_get(v_x_3524_, 4);
lean_inc(v_r_3528_);
lean_dec_ref_known(v_x_3524_, 5);
lean_inc_ref_n(v_cmp_3522_, 2);
v___x_3529_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__2___redArg(v_cmp_3522_, v_init_3523_, v_l_3527_);
v_a_3530_ = lean_ctor_get(v___x_3529_, 0);
lean_inc(v_a_3530_);
lean_dec_ref(v___x_3529_);
v_r_3531_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg(v_cmp_3522_, v_k_3525_, v_v_3526_, v_a_3530_);
v_init_3523_ = v_r_3531_;
v_x_3524_ = v_r_3528_;
goto _start;
}
else
{
lean_object* v___x_3533_; 
lean_dec_ref(v_cmp_3522_);
v___x_3533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3533_, 0, v_init_3523_);
return v___x_3533_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1___redArg(lean_object* v_cmp_3534_, lean_object* v_k_3535_, lean_object* v_t_3536_){
_start:
{
if (!lean_is_scalar(v_t_3536_))
{
lean_object* v_k_3537_; lean_object* v_l_3538_; lean_object* v_r_3539_; lean_object* v___x_3540_; uint8_t v___x_3541_; 
v_k_3537_ = lean_ctor_get(v_t_3536_, 1);
lean_inc(v_k_3537_);
v_l_3538_ = lean_ctor_get(v_t_3536_, 3);
lean_inc(v_l_3538_);
v_r_3539_ = lean_ctor_get(v_t_3536_, 4);
lean_inc(v_r_3539_);
lean_dec_ref_known(v_t_3536_, 5);
lean_inc_ref(v_cmp_3534_);
lean_inc(v_k_3535_);
v___x_3540_ = lean_apply_2(v_cmp_3534_, v_k_3535_, v_k_3537_);
v___x_3541_ = lean_unbox(v___x_3540_);
switch(v___x_3541_)
{
case 0:
{
lean_dec(v_r_3539_);
v_t_3536_ = v_l_3538_;
goto _start;
}
case 1:
{
uint8_t v___x_3543_; 
lean_dec(v_r_3539_);
lean_dec(v_l_3538_);
lean_dec(v_k_3535_);
lean_dec_ref(v_cmp_3534_);
v___x_3543_ = 1;
return v___x_3543_;
}
case 2:
{
lean_dec(v_l_3538_);
v_t_3536_ = v_r_3539_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_3545_; 
lean_dec(v_k_3535_);
lean_dec_ref(v_cmp_3534_);
v___x_3545_ = 0;
return v___x_3545_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1___redArg___boxed(lean_object* v_cmp_3546_, lean_object* v_k_3547_, lean_object* v_t_3548_){
_start:
{
uint8_t v_res_3549_; lean_object* v_r_3550_; 
v_res_3549_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1___redArg(v_cmp_3546_, v_k_3547_, v_t_3548_);
v_r_3550_ = lean_box(v_res_3549_);
return v_r_3550_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__3___redArg(lean_object* v_cmp_3551_, lean_object* v_init_3552_, lean_object* v_x_3553_){
_start:
{
if (!lean_is_scalar(v_x_3553_))
{
lean_object* v_k_3554_; lean_object* v_v_3555_; lean_object* v_l_3556_; lean_object* v_r_3557_; lean_object* v___x_3558_; lean_object* v_a_3559_; uint8_t v___x_3560_; 
v_k_3554_ = lean_ctor_get(v_x_3553_, 1);
lean_inc_n(v_k_3554_, 2);
v_v_3555_ = lean_ctor_get(v_x_3553_, 2);
lean_inc(v_v_3555_);
v_l_3556_ = lean_ctor_get(v_x_3553_, 3);
lean_inc(v_l_3556_);
v_r_3557_ = lean_ctor_get(v_x_3553_, 4);
lean_inc(v_r_3557_);
lean_dec_ref_known(v_x_3553_, 5);
lean_inc_ref_n(v_cmp_3551_, 2);
v___x_3558_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__3___redArg(v_cmp_3551_, v_init_3552_, v_l_3556_);
v_a_3559_ = lean_ctor_get(v___x_3558_, 0);
lean_inc_n(v_a_3559_, 2);
lean_dec_ref(v___x_3558_);
v___x_3560_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1___redArg(v_cmp_3551_, v_k_3554_, v_a_3559_);
if (v___x_3560_ == 0)
{
lean_object* v___x_3561_; 
lean_inc_ref(v_cmp_3551_);
v___x_3561_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg(v_cmp_3551_, v_k_3554_, v_v_3555_, v_a_3559_);
v_init_3552_ = v___x_3561_;
v_x_3553_ = v_r_3557_;
goto _start;
}
else
{
lean_dec(v_v_3555_);
lean_dec(v_k_3554_);
v_init_3552_ = v_a_3559_;
v_x_3553_ = v_r_3557_;
goto _start;
}
}
else
{
lean_object* v___x_3564_; 
lean_dec_ref(v_cmp_3551_);
v___x_3564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3564_, 0, v_init_3552_);
return v___x_3564_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0___redArg(lean_object* v_cmp_3565_, lean_object* v_t_u2081_3566_, lean_object* v_t_u2082_3567_){
_start:
{
lean_object* v___y_3569_; lean_object* v___y_3570_; lean_object* v___y_3577_; 
if (!lean_is_scalar(v_t_u2081_3566_))
{
lean_object* v_size_3580_; 
v_size_3580_ = lean_ctor_get(v_t_u2081_3566_, 0);
lean_inc(v_size_3580_);
v___y_3577_ = v_size_3580_;
goto v___jp_3576_;
}
else
{
lean_object* v___x_3581_; 
v___x_3581_ = lean_unsigned_to_nat(0u);
v___y_3577_ = v___x_3581_;
goto v___jp_3576_;
}
v___jp_3568_:
{
uint8_t v___x_3571_; 
v___x_3571_ = lean_nat_dec_le(v___y_3569_, v___y_3570_);
lean_dec(v___y_3570_);
lean_dec(v___y_3569_);
if (v___x_3571_ == 0)
{
lean_object* v___x_3572_; lean_object* v_a_3573_; 
v___x_3572_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__2___redArg(v_cmp_3565_, v_t_u2081_3566_, v_t_u2082_3567_);
v_a_3573_ = lean_ctor_get(v___x_3572_, 0);
lean_inc(v_a_3573_);
lean_dec_ref(v___x_3572_);
return v_a_3573_;
}
else
{
lean_object* v___x_3574_; lean_object* v_a_3575_; 
v___x_3574_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__3___redArg(v_cmp_3565_, v_t_u2082_3567_, v_t_u2081_3566_);
v_a_3575_ = lean_ctor_get(v___x_3574_, 0);
lean_inc(v_a_3575_);
lean_dec_ref(v___x_3574_);
return v_a_3575_;
}
}
v___jp_3576_:
{
if (!lean_is_scalar(v_t_u2082_3567_))
{
lean_object* v_size_3578_; 
v_size_3578_ = lean_ctor_get(v_t_u2082_3567_, 0);
lean_inc(v_size_3578_);
v___y_3569_ = v___y_3577_;
v___y_3570_ = v_size_3578_;
goto v___jp_3568_;
}
else
{
lean_object* v___x_3579_; 
v___x_3579_ = lean_unsigned_to_nat(0u);
v___y_3569_ = v___y_3577_;
v___y_3570_ = v___x_3579_;
goto v___jp_3568_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_union___redArg(lean_object* v_cmp_3582_, lean_object* v_t_u2081_3583_, lean_object* v_t_u2082_3584_){
_start:
{
lean_object* v___x_3585_; 
v___x_3585_ = l_Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0___redArg(v_cmp_3582_, v_t_u2081_3583_, v_t_u2082_3584_);
return v___x_3585_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_union(lean_object* v_00_u03b1_3586_, lean_object* v_00_u03b2_3587_, lean_object* v_cmp_3588_, lean_object* v_t_u2081_3589_, lean_object* v_t_u2082_3590_){
_start:
{
lean_object* v___x_3591_; 
v___x_3591_ = l_Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0___redArg(v_cmp_3588_, v_t_u2081_3589_, v_t_u2082_3590_);
return v___x_3591_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0(lean_object* v_00_u03b1_3592_, lean_object* v_cmp_3593_, lean_object* v_00_u03b2_3594_, lean_object* v_t_u2081_3595_, lean_object* v_t_u2082_3596_){
_start:
{
lean_object* v___x_3597_; 
v___x_3597_ = l_Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0___redArg(v_cmp_3593_, v_t_u2081_3595_, v_t_u2082_3596_);
return v___x_3597_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3598_, lean_object* v_00_u03b2_3599_, lean_object* v_msg_3600_){
_start:
{
lean_object* v___x_3601_; 
v___x_3601_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v_msg_3600_);
return v___x_3601_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0(lean_object* v_00_u03b1_3602_, lean_object* v_cmp_3603_, lean_object* v_00_u03b2_3604_, lean_object* v_k_3605_, lean_object* v_v_3606_, lean_object* v_t_3607_){
_start:
{
lean_object* v___x_3608_; 
v___x_3608_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg(v_cmp_3603_, v_k_3605_, v_v_3606_, v_t_3607_);
return v___x_3608_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1(lean_object* v_00_u03b1_3609_, lean_object* v_cmp_3610_, lean_object* v_00_u03b2_3611_, lean_object* v_k_3612_, lean_object* v_t_3613_){
_start:
{
uint8_t v___x_3614_; 
v___x_3614_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1___redArg(v_cmp_3610_, v_k_3612_, v_t_3613_);
return v___x_3614_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3615_, lean_object* v_cmp_3616_, lean_object* v_00_u03b2_3617_, lean_object* v_k_3618_, lean_object* v_t_3619_){
_start:
{
uint8_t v_res_3620_; lean_object* v_r_3621_; 
v_res_3620_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1(v_00_u03b1_3615_, v_cmp_3616_, v_00_u03b2_3617_, v_k_3618_, v_t_3619_);
v_r_3621_ = lean_box(v_res_3620_);
return v_r_3621_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__2(lean_object* v_00_u03b1_3622_, lean_object* v_00_u03b2_3623_, lean_object* v_cmp_3624_, lean_object* v_init_3625_, lean_object* v_x_3626_){
_start:
{
lean_object* v___x_3627_; 
v___x_3627_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__2___redArg(v_cmp_3624_, v_init_3625_, v_x_3626_);
return v___x_3627_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__3(lean_object* v_00_u03b1_3628_, lean_object* v_00_u03b2_3629_, lean_object* v_cmp_3630_, lean_object* v_init_3631_, lean_object* v_x_3632_){
_start:
{
lean_object* v___x_3633_; 
v___x_3633_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__3___redArg(v_cmp_3630_, v_init_3631_, v_x_3632_);
return v___x_3633_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instUnion___redArg(lean_object* v_cmp_3634_){
_start:
{
lean_object* v___x_3635_; 
v___x_3635_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_union), 5, 3);
lean_closure_set(v___x_3635_, 0, lean_box(0));
lean_closure_set(v___x_3635_, 1, lean_box(0));
lean_closure_set(v___x_3635_, 2, v_cmp_3634_);
return v___x_3635_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instUnion(lean_object* v_00_u03b1_3636_, lean_object* v_00_u03b2_3637_, lean_object* v_cmp_3638_){
_start:
{
lean_object* v___x_3639_; 
v___x_3639_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_union), 5, 3);
lean_closure_set(v___x_3639_, 0, lean_box(0));
lean_closure_set(v___x_3639_, 1, lean_box(0));
lean_closure_set(v___x_3639_, 2, v_cmp_3638_);
return v___x_3639_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__2___redArg(lean_object* v_cmp_3640_, lean_object* v_k_3641_, lean_object* v_v_3642_, lean_object* v_t_3643_){
_start:
{
if (!lean_is_scalar(v_t_3643_))
{
lean_object* v_size_3644_; lean_object* v_k_3645_; lean_object* v_v_3646_; lean_object* v_l_3647_; lean_object* v_r_3648_; lean_object* v___x_3650_; uint8_t v_isShared_3651_; uint8_t v_isSharedCheck_3911_; 
v_size_3644_ = lean_ctor_get(v_t_3643_, 0);
v_k_3645_ = lean_ctor_get(v_t_3643_, 1);
v_v_3646_ = lean_ctor_get(v_t_3643_, 2);
v_l_3647_ = lean_ctor_get(v_t_3643_, 3);
v_r_3648_ = lean_ctor_get(v_t_3643_, 4);
v_isSharedCheck_3911_ = !lean_is_exclusive(v_t_3643_);
if (v_isSharedCheck_3911_ == 0)
{
v___x_3650_ = v_t_3643_;
v_isShared_3651_ = v_isSharedCheck_3911_;
goto v_resetjp_3649_;
}
else
{
lean_inc(v_r_3648_);
lean_inc(v_l_3647_);
lean_inc(v_v_3646_);
lean_inc(v_k_3645_);
lean_inc(v_size_3644_);
lean_dec(v_t_3643_);
v___x_3650_ = lean_box(0);
v_isShared_3651_ = v_isSharedCheck_3911_;
goto v_resetjp_3649_;
}
v_resetjp_3649_:
{
lean_object* v___x_3652_; uint8_t v___x_3653_; 
lean_inc_ref(v_cmp_3640_);
lean_inc(v_k_3645_);
lean_inc(v_k_3641_);
v___x_3652_ = lean_apply_2(v_cmp_3640_, v_k_3641_, v_k_3645_);
v___x_3653_ = lean_unbox(v___x_3652_);
switch(v___x_3653_)
{
case 0:
{
lean_object* v_impl_3654_; lean_object* v___x_3655_; 
lean_dec(v_size_3644_);
v_impl_3654_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__2___redArg(v_cmp_3640_, v_k_3641_, v_v_3642_, v_l_3647_);
v___x_3655_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_3648_))
{
lean_object* v_size_3656_; lean_object* v_size_3657_; lean_object* v_k_3658_; lean_object* v_v_3659_; lean_object* v_l_3660_; lean_object* v_r_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; uint8_t v___x_3664_; 
v_size_3656_ = lean_ctor_get(v_r_3648_, 0);
v_size_3657_ = lean_ctor_get(v_impl_3654_, 0);
v_k_3658_ = lean_ctor_get(v_impl_3654_, 1);
v_v_3659_ = lean_ctor_get(v_impl_3654_, 2);
v_l_3660_ = lean_ctor_get(v_impl_3654_, 3);
v_r_3661_ = lean_ctor_get(v_impl_3654_, 4);
lean_inc(v_r_3661_);
v___x_3662_ = lean_unsigned_to_nat(3u);
v___x_3663_ = lean_nat_mul(v___x_3662_, v_size_3656_);
v___x_3664_ = lean_nat_dec_lt(v___x_3663_, v_size_3657_);
lean_dec(v___x_3663_);
if (v___x_3664_ == 0)
{
lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3668_; 
lean_dec(v_r_3661_);
v___x_3665_ = lean_nat_add(v___x_3655_, v_size_3657_);
v___x_3666_ = lean_nat_add(v___x_3665_, v_size_3656_);
lean_dec(v___x_3665_);
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 3, v_impl_3654_);
lean_ctor_set(v___x_3650_, 0, v___x_3666_);
v___x_3668_ = v___x_3650_;
goto v_reusejp_3667_;
}
else
{
lean_object* v_reuseFailAlloc_3669_; 
v_reuseFailAlloc_3669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3669_, 0, v___x_3666_);
lean_ctor_set(v_reuseFailAlloc_3669_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3669_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3669_, 3, v_impl_3654_);
lean_ctor_set(v_reuseFailAlloc_3669_, 4, v_r_3648_);
v___x_3668_ = v_reuseFailAlloc_3669_;
goto v_reusejp_3667_;
}
v_reusejp_3667_:
{
return v___x_3668_;
}
}
else
{
lean_object* v___x_3671_; uint8_t v_isShared_3672_; uint8_t v_isSharedCheck_3726_; 
lean_inc(v_l_3660_);
lean_inc(v_v_3659_);
lean_inc(v_k_3658_);
lean_inc(v_size_3657_);
v_isSharedCheck_3726_ = !lean_is_exclusive(v_impl_3654_);
if (v_isSharedCheck_3726_ == 0)
{
lean_object* v_unused_3727_; lean_object* v_unused_3728_; lean_object* v_unused_3729_; lean_object* v_unused_3730_; lean_object* v_unused_3731_; 
v_unused_3727_ = lean_ctor_get(v_impl_3654_, 4);
lean_dec(v_unused_3727_);
v_unused_3728_ = lean_ctor_get(v_impl_3654_, 3);
lean_dec(v_unused_3728_);
v_unused_3729_ = lean_ctor_get(v_impl_3654_, 2);
lean_dec(v_unused_3729_);
v_unused_3730_ = lean_ctor_get(v_impl_3654_, 1);
lean_dec(v_unused_3730_);
v_unused_3731_ = lean_ctor_get(v_impl_3654_, 0);
lean_dec(v_unused_3731_);
v___x_3671_ = v_impl_3654_;
v_isShared_3672_ = v_isSharedCheck_3726_;
goto v_resetjp_3670_;
}
else
{
lean_dec(v_impl_3654_);
v___x_3671_ = lean_box(0);
v_isShared_3672_ = v_isSharedCheck_3726_;
goto v_resetjp_3670_;
}
v_resetjp_3670_:
{
lean_object* v_size_3673_; lean_object* v_size_3674_; lean_object* v_k_3675_; lean_object* v_v_3676_; lean_object* v_l_3677_; lean_object* v_r_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; uint8_t v___x_3681_; 
v_size_3673_ = lean_ctor_get(v_l_3660_, 0);
v_size_3674_ = lean_ctor_get(v_r_3661_, 0);
v_k_3675_ = lean_ctor_get(v_r_3661_, 1);
v_v_3676_ = lean_ctor_get(v_r_3661_, 2);
v_l_3677_ = lean_ctor_get(v_r_3661_, 3);
v_r_3678_ = lean_ctor_get(v_r_3661_, 4);
v___x_3679_ = lean_unsigned_to_nat(2u);
v___x_3680_ = lean_nat_mul(v___x_3679_, v_size_3673_);
v___x_3681_ = lean_nat_dec_lt(v_size_3674_, v___x_3680_);
lean_dec(v___x_3680_);
if (v___x_3681_ == 0)
{
lean_object* v___x_3683_; uint8_t v_isShared_3684_; uint8_t v_isSharedCheck_3710_; 
lean_inc(v_r_3678_);
lean_inc(v_l_3677_);
lean_inc(v_v_3676_);
lean_inc(v_k_3675_);
v_isSharedCheck_3710_ = !lean_is_exclusive(v_r_3661_);
if (v_isSharedCheck_3710_ == 0)
{
lean_object* v_unused_3711_; lean_object* v_unused_3712_; lean_object* v_unused_3713_; lean_object* v_unused_3714_; lean_object* v_unused_3715_; 
v_unused_3711_ = lean_ctor_get(v_r_3661_, 4);
lean_dec(v_unused_3711_);
v_unused_3712_ = lean_ctor_get(v_r_3661_, 3);
lean_dec(v_unused_3712_);
v_unused_3713_ = lean_ctor_get(v_r_3661_, 2);
lean_dec(v_unused_3713_);
v_unused_3714_ = lean_ctor_get(v_r_3661_, 1);
lean_dec(v_unused_3714_);
v_unused_3715_ = lean_ctor_get(v_r_3661_, 0);
lean_dec(v_unused_3715_);
v___x_3683_ = v_r_3661_;
v_isShared_3684_ = v_isSharedCheck_3710_;
goto v_resetjp_3682_;
}
else
{
lean_dec(v_r_3661_);
v___x_3683_ = lean_box(0);
v_isShared_3684_ = v_isSharedCheck_3710_;
goto v_resetjp_3682_;
}
v_resetjp_3682_:
{
lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___y_3688_; lean_object* v___y_3689_; lean_object* v___y_3690_; lean_object* v___x_3698_; lean_object* v___y_3700_; 
v___x_3685_ = lean_nat_add(v___x_3655_, v_size_3657_);
lean_dec(v_size_3657_);
v___x_3686_ = lean_nat_add(v___x_3685_, v_size_3656_);
lean_dec(v___x_3685_);
v___x_3698_ = lean_nat_add(v___x_3655_, v_size_3673_);
if (!lean_is_scalar(v_l_3677_))
{
lean_object* v_size_3708_; 
v_size_3708_ = lean_ctor_get(v_l_3677_, 0);
lean_inc(v_size_3708_);
v___y_3700_ = v_size_3708_;
goto v___jp_3699_;
}
else
{
lean_object* v___x_3709_; 
v___x_3709_ = lean_unsigned_to_nat(0u);
v___y_3700_ = v___x_3709_;
goto v___jp_3699_;
}
v___jp_3687_:
{
lean_object* v___x_3691_; lean_object* v___x_3693_; 
v___x_3691_ = lean_nat_add(v___y_3689_, v___y_3690_);
lean_dec(v___y_3690_);
lean_dec(v___y_3689_);
if (v_isShared_3684_ == 0)
{
lean_ctor_set(v___x_3683_, 4, v_r_3648_);
lean_ctor_set(v___x_3683_, 3, v_r_3678_);
lean_ctor_set(v___x_3683_, 2, v_v_3646_);
lean_ctor_set(v___x_3683_, 1, v_k_3645_);
lean_ctor_set(v___x_3683_, 0, v___x_3691_);
v___x_3693_ = v___x_3683_;
goto v_reusejp_3692_;
}
else
{
lean_object* v_reuseFailAlloc_3697_; 
v_reuseFailAlloc_3697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3697_, 0, v___x_3691_);
lean_ctor_set(v_reuseFailAlloc_3697_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3697_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3697_, 3, v_r_3678_);
lean_ctor_set(v_reuseFailAlloc_3697_, 4, v_r_3648_);
v___x_3693_ = v_reuseFailAlloc_3697_;
goto v_reusejp_3692_;
}
v_reusejp_3692_:
{
lean_object* v___x_3695_; 
if (v_isShared_3672_ == 0)
{
lean_ctor_set(v___x_3671_, 4, v___x_3693_);
lean_ctor_set(v___x_3671_, 3, v___y_3688_);
lean_ctor_set(v___x_3671_, 2, v_v_3676_);
lean_ctor_set(v___x_3671_, 1, v_k_3675_);
lean_ctor_set(v___x_3671_, 0, v___x_3686_);
v___x_3695_ = v___x_3671_;
goto v_reusejp_3694_;
}
else
{
lean_object* v_reuseFailAlloc_3696_; 
v_reuseFailAlloc_3696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3696_, 0, v___x_3686_);
lean_ctor_set(v_reuseFailAlloc_3696_, 1, v_k_3675_);
lean_ctor_set(v_reuseFailAlloc_3696_, 2, v_v_3676_);
lean_ctor_set(v_reuseFailAlloc_3696_, 3, v___y_3688_);
lean_ctor_set(v_reuseFailAlloc_3696_, 4, v___x_3693_);
v___x_3695_ = v_reuseFailAlloc_3696_;
goto v_reusejp_3694_;
}
v_reusejp_3694_:
{
return v___x_3695_;
}
}
}
v___jp_3699_:
{
lean_object* v___x_3701_; lean_object* v___x_3703_; 
v___x_3701_ = lean_nat_add(v___x_3698_, v___y_3700_);
lean_dec(v___y_3700_);
lean_dec(v___x_3698_);
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 4, v_l_3677_);
lean_ctor_set(v___x_3650_, 3, v_l_3660_);
lean_ctor_set(v___x_3650_, 2, v_v_3659_);
lean_ctor_set(v___x_3650_, 1, v_k_3658_);
lean_ctor_set(v___x_3650_, 0, v___x_3701_);
v___x_3703_ = v___x_3650_;
goto v_reusejp_3702_;
}
else
{
lean_object* v_reuseFailAlloc_3707_; 
v_reuseFailAlloc_3707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3707_, 0, v___x_3701_);
lean_ctor_set(v_reuseFailAlloc_3707_, 1, v_k_3658_);
lean_ctor_set(v_reuseFailAlloc_3707_, 2, v_v_3659_);
lean_ctor_set(v_reuseFailAlloc_3707_, 3, v_l_3660_);
lean_ctor_set(v_reuseFailAlloc_3707_, 4, v_l_3677_);
v___x_3703_ = v_reuseFailAlloc_3707_;
goto v_reusejp_3702_;
}
v_reusejp_3702_:
{
lean_object* v___x_3704_; 
v___x_3704_ = lean_nat_add(v___x_3655_, v_size_3656_);
if (!lean_is_scalar(v_r_3678_))
{
lean_object* v_size_3705_; 
v_size_3705_ = lean_ctor_get(v_r_3678_, 0);
lean_inc(v_size_3705_);
v___y_3688_ = v___x_3703_;
v___y_3689_ = v___x_3704_;
v___y_3690_ = v_size_3705_;
goto v___jp_3687_;
}
else
{
lean_object* v___x_3706_; 
v___x_3706_ = lean_unsigned_to_nat(0u);
v___y_3688_ = v___x_3703_;
v___y_3689_ = v___x_3704_;
v___y_3690_ = v___x_3706_;
goto v___jp_3687_;
}
}
}
}
}
else
{
lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3721_; 
v___x_3716_ = lean_nat_add(v___x_3655_, v_size_3657_);
lean_dec(v_size_3657_);
v___x_3717_ = lean_nat_add(v___x_3716_, v_size_3656_);
lean_dec(v___x_3716_);
v___x_3718_ = lean_nat_add(v___x_3655_, v_size_3656_);
v___x_3719_ = lean_nat_add(v___x_3718_, v_size_3674_);
lean_dec(v___x_3718_);
if (v_isShared_3672_ == 0)
{
lean_ctor_set(v___x_3671_, 4, v_r_3648_);
lean_ctor_set(v___x_3671_, 3, v_r_3661_);
lean_ctor_set(v___x_3671_, 2, v_v_3646_);
lean_ctor_set(v___x_3671_, 1, v_k_3645_);
lean_ctor_set(v___x_3671_, 0, v___x_3719_);
v___x_3721_ = v___x_3671_;
goto v_reusejp_3720_;
}
else
{
lean_object* v_reuseFailAlloc_3725_; 
v_reuseFailAlloc_3725_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3725_, 0, v___x_3719_);
lean_ctor_set(v_reuseFailAlloc_3725_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3725_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3725_, 3, v_r_3661_);
lean_ctor_set(v_reuseFailAlloc_3725_, 4, v_r_3648_);
v___x_3721_ = v_reuseFailAlloc_3725_;
goto v_reusejp_3720_;
}
v_reusejp_3720_:
{
lean_object* v___x_3723_; 
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 4, v___x_3721_);
lean_ctor_set(v___x_3650_, 3, v_l_3660_);
lean_ctor_set(v___x_3650_, 2, v_v_3659_);
lean_ctor_set(v___x_3650_, 1, v_k_3658_);
lean_ctor_set(v___x_3650_, 0, v___x_3717_);
v___x_3723_ = v___x_3650_;
goto v_reusejp_3722_;
}
else
{
lean_object* v_reuseFailAlloc_3724_; 
v_reuseFailAlloc_3724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3724_, 0, v___x_3717_);
lean_ctor_set(v_reuseFailAlloc_3724_, 1, v_k_3658_);
lean_ctor_set(v_reuseFailAlloc_3724_, 2, v_v_3659_);
lean_ctor_set(v_reuseFailAlloc_3724_, 3, v_l_3660_);
lean_ctor_set(v_reuseFailAlloc_3724_, 4, v___x_3721_);
v___x_3723_ = v_reuseFailAlloc_3724_;
goto v_reusejp_3722_;
}
v_reusejp_3722_:
{
return v___x_3723_;
}
}
}
}
}
}
else
{
lean_object* v_l_3732_; 
v_l_3732_ = lean_ctor_get(v_impl_3654_, 3);
if (!lean_is_scalar(v_l_3732_))
{
lean_object* v_r_3733_; lean_object* v_k_3734_; lean_object* v_v_3735_; lean_object* v___x_3737_; uint8_t v_isShared_3738_; uint8_t v_isSharedCheck_3746_; 
lean_inc_ref(v_l_3732_);
v_r_3733_ = lean_ctor_get(v_impl_3654_, 4);
v_k_3734_ = lean_ctor_get(v_impl_3654_, 1);
v_v_3735_ = lean_ctor_get(v_impl_3654_, 2);
v_isSharedCheck_3746_ = !lean_is_exclusive(v_impl_3654_);
if (v_isSharedCheck_3746_ == 0)
{
lean_object* v_unused_3747_; lean_object* v_unused_3748_; 
v_unused_3747_ = lean_ctor_get(v_impl_3654_, 3);
lean_dec(v_unused_3747_);
v_unused_3748_ = lean_ctor_get(v_impl_3654_, 0);
lean_dec(v_unused_3748_);
v___x_3737_ = v_impl_3654_;
v_isShared_3738_ = v_isSharedCheck_3746_;
goto v_resetjp_3736_;
}
else
{
lean_inc(v_r_3733_);
lean_inc(v_v_3735_);
lean_inc(v_k_3734_);
lean_dec(v_impl_3654_);
v___x_3737_ = lean_box(0);
v_isShared_3738_ = v_isSharedCheck_3746_;
goto v_resetjp_3736_;
}
v_resetjp_3736_:
{
lean_object* v___x_3739_; lean_object* v___x_3741_; 
v___x_3739_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_3733_);
if (v_isShared_3738_ == 0)
{
lean_ctor_set(v___x_3737_, 3, v_r_3733_);
lean_ctor_set(v___x_3737_, 2, v_v_3646_);
lean_ctor_set(v___x_3737_, 1, v_k_3645_);
lean_ctor_set(v___x_3737_, 0, v___x_3655_);
v___x_3741_ = v___x_3737_;
goto v_reusejp_3740_;
}
else
{
lean_object* v_reuseFailAlloc_3745_; 
v_reuseFailAlloc_3745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3745_, 0, v___x_3655_);
lean_ctor_set(v_reuseFailAlloc_3745_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3745_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3745_, 3, v_r_3733_);
lean_ctor_set(v_reuseFailAlloc_3745_, 4, v_r_3733_);
v___x_3741_ = v_reuseFailAlloc_3745_;
goto v_reusejp_3740_;
}
v_reusejp_3740_:
{
lean_object* v___x_3743_; 
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 4, v___x_3741_);
lean_ctor_set(v___x_3650_, 3, v_l_3732_);
lean_ctor_set(v___x_3650_, 2, v_v_3735_);
lean_ctor_set(v___x_3650_, 1, v_k_3734_);
lean_ctor_set(v___x_3650_, 0, v___x_3739_);
v___x_3743_ = v___x_3650_;
goto v_reusejp_3742_;
}
else
{
lean_object* v_reuseFailAlloc_3744_; 
v_reuseFailAlloc_3744_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3744_, 0, v___x_3739_);
lean_ctor_set(v_reuseFailAlloc_3744_, 1, v_k_3734_);
lean_ctor_set(v_reuseFailAlloc_3744_, 2, v_v_3735_);
lean_ctor_set(v_reuseFailAlloc_3744_, 3, v_l_3732_);
lean_ctor_set(v_reuseFailAlloc_3744_, 4, v___x_3741_);
v___x_3743_ = v_reuseFailAlloc_3744_;
goto v_reusejp_3742_;
}
v_reusejp_3742_:
{
return v___x_3743_;
}
}
}
}
else
{
lean_object* v_r_3749_; 
v_r_3749_ = lean_ctor_get(v_impl_3654_, 4);
lean_inc(v_r_3749_);
if (!lean_is_scalar(v_r_3749_))
{
lean_object* v_k_3750_; lean_object* v_v_3751_; lean_object* v___x_3753_; uint8_t v_isShared_3754_; uint8_t v_isSharedCheck_3774_; 
lean_inc(v_l_3732_);
v_k_3750_ = lean_ctor_get(v_impl_3654_, 1);
v_v_3751_ = lean_ctor_get(v_impl_3654_, 2);
v_isSharedCheck_3774_ = !lean_is_exclusive(v_impl_3654_);
if (v_isSharedCheck_3774_ == 0)
{
lean_object* v_unused_3775_; lean_object* v_unused_3776_; lean_object* v_unused_3777_; 
v_unused_3775_ = lean_ctor_get(v_impl_3654_, 4);
lean_dec(v_unused_3775_);
v_unused_3776_ = lean_ctor_get(v_impl_3654_, 3);
lean_dec(v_unused_3776_);
v_unused_3777_ = lean_ctor_get(v_impl_3654_, 0);
lean_dec(v_unused_3777_);
v___x_3753_ = v_impl_3654_;
v_isShared_3754_ = v_isSharedCheck_3774_;
goto v_resetjp_3752_;
}
else
{
lean_inc(v_v_3751_);
lean_inc(v_k_3750_);
lean_dec(v_impl_3654_);
v___x_3753_ = lean_box(0);
v_isShared_3754_ = v_isSharedCheck_3774_;
goto v_resetjp_3752_;
}
v_resetjp_3752_:
{
lean_object* v_k_3755_; lean_object* v_v_3756_; lean_object* v___x_3758_; uint8_t v_isShared_3759_; uint8_t v_isSharedCheck_3770_; 
v_k_3755_ = lean_ctor_get(v_r_3749_, 1);
v_v_3756_ = lean_ctor_get(v_r_3749_, 2);
v_isSharedCheck_3770_ = !lean_is_exclusive(v_r_3749_);
if (v_isSharedCheck_3770_ == 0)
{
lean_object* v_unused_3771_; lean_object* v_unused_3772_; lean_object* v_unused_3773_; 
v_unused_3771_ = lean_ctor_get(v_r_3749_, 4);
lean_dec(v_unused_3771_);
v_unused_3772_ = lean_ctor_get(v_r_3749_, 3);
lean_dec(v_unused_3772_);
v_unused_3773_ = lean_ctor_get(v_r_3749_, 0);
lean_dec(v_unused_3773_);
v___x_3758_ = v_r_3749_;
v_isShared_3759_ = v_isSharedCheck_3770_;
goto v_resetjp_3757_;
}
else
{
lean_inc(v_v_3756_);
lean_inc(v_k_3755_);
lean_dec(v_r_3749_);
v___x_3758_ = lean_box(0);
v_isShared_3759_ = v_isSharedCheck_3770_;
goto v_resetjp_3757_;
}
v_resetjp_3757_:
{
lean_object* v___x_3760_; lean_object* v___x_3762_; 
v___x_3760_ = lean_unsigned_to_nat(3u);
if (v_isShared_3759_ == 0)
{
lean_ctor_set(v___x_3758_, 4, v_l_3732_);
lean_ctor_set(v___x_3758_, 3, v_l_3732_);
lean_ctor_set(v___x_3758_, 2, v_v_3751_);
lean_ctor_set(v___x_3758_, 1, v_k_3750_);
lean_ctor_set(v___x_3758_, 0, v___x_3655_);
v___x_3762_ = v___x_3758_;
goto v_reusejp_3761_;
}
else
{
lean_object* v_reuseFailAlloc_3769_; 
v_reuseFailAlloc_3769_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3769_, 0, v___x_3655_);
lean_ctor_set(v_reuseFailAlloc_3769_, 1, v_k_3750_);
lean_ctor_set(v_reuseFailAlloc_3769_, 2, v_v_3751_);
lean_ctor_set(v_reuseFailAlloc_3769_, 3, v_l_3732_);
lean_ctor_set(v_reuseFailAlloc_3769_, 4, v_l_3732_);
v___x_3762_ = v_reuseFailAlloc_3769_;
goto v_reusejp_3761_;
}
v_reusejp_3761_:
{
lean_object* v___x_3764_; 
if (v_isShared_3754_ == 0)
{
lean_ctor_set(v___x_3753_, 4, v_l_3732_);
lean_ctor_set(v___x_3753_, 2, v_v_3646_);
lean_ctor_set(v___x_3753_, 1, v_k_3645_);
lean_ctor_set(v___x_3753_, 0, v___x_3655_);
v___x_3764_ = v___x_3753_;
goto v_reusejp_3763_;
}
else
{
lean_object* v_reuseFailAlloc_3768_; 
v_reuseFailAlloc_3768_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3768_, 0, v___x_3655_);
lean_ctor_set(v_reuseFailAlloc_3768_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3768_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3768_, 3, v_l_3732_);
lean_ctor_set(v_reuseFailAlloc_3768_, 4, v_l_3732_);
v___x_3764_ = v_reuseFailAlloc_3768_;
goto v_reusejp_3763_;
}
v_reusejp_3763_:
{
lean_object* v___x_3766_; 
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 4, v___x_3764_);
lean_ctor_set(v___x_3650_, 3, v___x_3762_);
lean_ctor_set(v___x_3650_, 2, v_v_3756_);
lean_ctor_set(v___x_3650_, 1, v_k_3755_);
lean_ctor_set(v___x_3650_, 0, v___x_3760_);
v___x_3766_ = v___x_3650_;
goto v_reusejp_3765_;
}
else
{
lean_object* v_reuseFailAlloc_3767_; 
v_reuseFailAlloc_3767_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3767_, 0, v___x_3760_);
lean_ctor_set(v_reuseFailAlloc_3767_, 1, v_k_3755_);
lean_ctor_set(v_reuseFailAlloc_3767_, 2, v_v_3756_);
lean_ctor_set(v_reuseFailAlloc_3767_, 3, v___x_3762_);
lean_ctor_set(v_reuseFailAlloc_3767_, 4, v___x_3764_);
v___x_3766_ = v_reuseFailAlloc_3767_;
goto v_reusejp_3765_;
}
v_reusejp_3765_:
{
return v___x_3766_;
}
}
}
}
}
}
else
{
lean_object* v___x_3778_; lean_object* v___x_3780_; 
v___x_3778_ = lean_unsigned_to_nat(2u);
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 4, v_r_3749_);
lean_ctor_set(v___x_3650_, 3, v_impl_3654_);
lean_ctor_set(v___x_3650_, 0, v___x_3778_);
v___x_3780_ = v___x_3650_;
goto v_reusejp_3779_;
}
else
{
lean_object* v_reuseFailAlloc_3781_; 
v_reuseFailAlloc_3781_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3781_, 0, v___x_3778_);
lean_ctor_set(v_reuseFailAlloc_3781_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3781_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3781_, 3, v_impl_3654_);
lean_ctor_set(v_reuseFailAlloc_3781_, 4, v_r_3749_);
v___x_3780_ = v_reuseFailAlloc_3781_;
goto v_reusejp_3779_;
}
v_reusejp_3779_:
{
return v___x_3780_;
}
}
}
}
}
case 1:
{
lean_object* v___x_3783_; 
lean_dec(v_v_3646_);
lean_dec(v_k_3645_);
lean_dec_ref(v_cmp_3640_);
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 2, v_v_3642_);
lean_ctor_set(v___x_3650_, 1, v_k_3641_);
v___x_3783_ = v___x_3650_;
goto v_reusejp_3782_;
}
else
{
lean_object* v_reuseFailAlloc_3784_; 
v_reuseFailAlloc_3784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3784_, 0, v_size_3644_);
lean_ctor_set(v_reuseFailAlloc_3784_, 1, v_k_3641_);
lean_ctor_set(v_reuseFailAlloc_3784_, 2, v_v_3642_);
lean_ctor_set(v_reuseFailAlloc_3784_, 3, v_l_3647_);
lean_ctor_set(v_reuseFailAlloc_3784_, 4, v_r_3648_);
v___x_3783_ = v_reuseFailAlloc_3784_;
goto v_reusejp_3782_;
}
v_reusejp_3782_:
{
return v___x_3783_;
}
}
case 2:
{
lean_object* v_impl_3785_; lean_object* v___x_3786_; 
lean_dec(v_size_3644_);
v_impl_3785_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__2___redArg(v_cmp_3640_, v_k_3641_, v_v_3642_, v_r_3648_);
v___x_3786_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_3647_))
{
lean_object* v_size_3787_; lean_object* v_size_3788_; lean_object* v_k_3789_; lean_object* v_v_3790_; lean_object* v_l_3791_; lean_object* v_r_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; uint8_t v___x_3795_; 
v_size_3787_ = lean_ctor_get(v_l_3647_, 0);
v_size_3788_ = lean_ctor_get(v_impl_3785_, 0);
v_k_3789_ = lean_ctor_get(v_impl_3785_, 1);
v_v_3790_ = lean_ctor_get(v_impl_3785_, 2);
v_l_3791_ = lean_ctor_get(v_impl_3785_, 3);
lean_inc(v_l_3791_);
v_r_3792_ = lean_ctor_get(v_impl_3785_, 4);
v___x_3793_ = lean_unsigned_to_nat(3u);
v___x_3794_ = lean_nat_mul(v___x_3793_, v_size_3787_);
v___x_3795_ = lean_nat_dec_lt(v___x_3794_, v_size_3788_);
lean_dec(v___x_3794_);
if (v___x_3795_ == 0)
{
lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3799_; 
lean_dec(v_l_3791_);
v___x_3796_ = lean_nat_add(v___x_3786_, v_size_3787_);
v___x_3797_ = lean_nat_add(v___x_3796_, v_size_3788_);
lean_dec(v___x_3796_);
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 4, v_impl_3785_);
lean_ctor_set(v___x_3650_, 0, v___x_3797_);
v___x_3799_ = v___x_3650_;
goto v_reusejp_3798_;
}
else
{
lean_object* v_reuseFailAlloc_3800_; 
v_reuseFailAlloc_3800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3800_, 0, v___x_3797_);
lean_ctor_set(v_reuseFailAlloc_3800_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3800_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3800_, 3, v_l_3647_);
lean_ctor_set(v_reuseFailAlloc_3800_, 4, v_impl_3785_);
v___x_3799_ = v_reuseFailAlloc_3800_;
goto v_reusejp_3798_;
}
v_reusejp_3798_:
{
return v___x_3799_;
}
}
else
{
lean_object* v___x_3802_; uint8_t v_isShared_3803_; uint8_t v_isSharedCheck_3855_; 
lean_inc(v_r_3792_);
lean_inc(v_v_3790_);
lean_inc(v_k_3789_);
lean_inc(v_size_3788_);
v_isSharedCheck_3855_ = !lean_is_exclusive(v_impl_3785_);
if (v_isSharedCheck_3855_ == 0)
{
lean_object* v_unused_3856_; lean_object* v_unused_3857_; lean_object* v_unused_3858_; lean_object* v_unused_3859_; lean_object* v_unused_3860_; 
v_unused_3856_ = lean_ctor_get(v_impl_3785_, 4);
lean_dec(v_unused_3856_);
v_unused_3857_ = lean_ctor_get(v_impl_3785_, 3);
lean_dec(v_unused_3857_);
v_unused_3858_ = lean_ctor_get(v_impl_3785_, 2);
lean_dec(v_unused_3858_);
v_unused_3859_ = lean_ctor_get(v_impl_3785_, 1);
lean_dec(v_unused_3859_);
v_unused_3860_ = lean_ctor_get(v_impl_3785_, 0);
lean_dec(v_unused_3860_);
v___x_3802_ = v_impl_3785_;
v_isShared_3803_ = v_isSharedCheck_3855_;
goto v_resetjp_3801_;
}
else
{
lean_dec(v_impl_3785_);
v___x_3802_ = lean_box(0);
v_isShared_3803_ = v_isSharedCheck_3855_;
goto v_resetjp_3801_;
}
v_resetjp_3801_:
{
lean_object* v_size_3804_; lean_object* v_k_3805_; lean_object* v_v_3806_; lean_object* v_l_3807_; lean_object* v_r_3808_; lean_object* v_size_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; uint8_t v___x_3812_; 
v_size_3804_ = lean_ctor_get(v_l_3791_, 0);
v_k_3805_ = lean_ctor_get(v_l_3791_, 1);
v_v_3806_ = lean_ctor_get(v_l_3791_, 2);
v_l_3807_ = lean_ctor_get(v_l_3791_, 3);
v_r_3808_ = lean_ctor_get(v_l_3791_, 4);
v_size_3809_ = lean_ctor_get(v_r_3792_, 0);
v___x_3810_ = lean_unsigned_to_nat(2u);
v___x_3811_ = lean_nat_mul(v___x_3810_, v_size_3809_);
v___x_3812_ = lean_nat_dec_lt(v_size_3804_, v___x_3811_);
lean_dec(v___x_3811_);
if (v___x_3812_ == 0)
{
lean_object* v___x_3814_; uint8_t v_isShared_3815_; uint8_t v_isSharedCheck_3840_; 
lean_inc(v_r_3808_);
lean_inc(v_l_3807_);
lean_inc(v_v_3806_);
lean_inc(v_k_3805_);
v_isSharedCheck_3840_ = !lean_is_exclusive(v_l_3791_);
if (v_isSharedCheck_3840_ == 0)
{
lean_object* v_unused_3841_; lean_object* v_unused_3842_; lean_object* v_unused_3843_; lean_object* v_unused_3844_; lean_object* v_unused_3845_; 
v_unused_3841_ = lean_ctor_get(v_l_3791_, 4);
lean_dec(v_unused_3841_);
v_unused_3842_ = lean_ctor_get(v_l_3791_, 3);
lean_dec(v_unused_3842_);
v_unused_3843_ = lean_ctor_get(v_l_3791_, 2);
lean_dec(v_unused_3843_);
v_unused_3844_ = lean_ctor_get(v_l_3791_, 1);
lean_dec(v_unused_3844_);
v_unused_3845_ = lean_ctor_get(v_l_3791_, 0);
lean_dec(v_unused_3845_);
v___x_3814_ = v_l_3791_;
v_isShared_3815_ = v_isSharedCheck_3840_;
goto v_resetjp_3813_;
}
else
{
lean_dec(v_l_3791_);
v___x_3814_ = lean_box(0);
v_isShared_3815_ = v_isSharedCheck_3840_;
goto v_resetjp_3813_;
}
v_resetjp_3813_:
{
lean_object* v___x_3816_; lean_object* v___x_3817_; lean_object* v___y_3819_; lean_object* v___y_3820_; lean_object* v___y_3821_; lean_object* v___y_3830_; 
v___x_3816_ = lean_nat_add(v___x_3786_, v_size_3787_);
v___x_3817_ = lean_nat_add(v___x_3816_, v_size_3788_);
lean_dec(v_size_3788_);
if (!lean_is_scalar(v_l_3807_))
{
lean_object* v_size_3838_; 
v_size_3838_ = lean_ctor_get(v_l_3807_, 0);
lean_inc(v_size_3838_);
v___y_3830_ = v_size_3838_;
goto v___jp_3829_;
}
else
{
lean_object* v___x_3839_; 
v___x_3839_ = lean_unsigned_to_nat(0u);
v___y_3830_ = v___x_3839_;
goto v___jp_3829_;
}
v___jp_3818_:
{
lean_object* v___x_3822_; lean_object* v___x_3824_; 
v___x_3822_ = lean_nat_add(v___y_3820_, v___y_3821_);
lean_dec(v___y_3821_);
lean_dec(v___y_3820_);
if (v_isShared_3815_ == 0)
{
lean_ctor_set(v___x_3814_, 4, v_r_3792_);
lean_ctor_set(v___x_3814_, 3, v_r_3808_);
lean_ctor_set(v___x_3814_, 2, v_v_3790_);
lean_ctor_set(v___x_3814_, 1, v_k_3789_);
lean_ctor_set(v___x_3814_, 0, v___x_3822_);
v___x_3824_ = v___x_3814_;
goto v_reusejp_3823_;
}
else
{
lean_object* v_reuseFailAlloc_3828_; 
v_reuseFailAlloc_3828_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3828_, 0, v___x_3822_);
lean_ctor_set(v_reuseFailAlloc_3828_, 1, v_k_3789_);
lean_ctor_set(v_reuseFailAlloc_3828_, 2, v_v_3790_);
lean_ctor_set(v_reuseFailAlloc_3828_, 3, v_r_3808_);
lean_ctor_set(v_reuseFailAlloc_3828_, 4, v_r_3792_);
v___x_3824_ = v_reuseFailAlloc_3828_;
goto v_reusejp_3823_;
}
v_reusejp_3823_:
{
lean_object* v___x_3826_; 
if (v_isShared_3803_ == 0)
{
lean_ctor_set(v___x_3802_, 4, v___x_3824_);
lean_ctor_set(v___x_3802_, 3, v___y_3819_);
lean_ctor_set(v___x_3802_, 2, v_v_3806_);
lean_ctor_set(v___x_3802_, 1, v_k_3805_);
lean_ctor_set(v___x_3802_, 0, v___x_3817_);
v___x_3826_ = v___x_3802_;
goto v_reusejp_3825_;
}
else
{
lean_object* v_reuseFailAlloc_3827_; 
v_reuseFailAlloc_3827_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3827_, 0, v___x_3817_);
lean_ctor_set(v_reuseFailAlloc_3827_, 1, v_k_3805_);
lean_ctor_set(v_reuseFailAlloc_3827_, 2, v_v_3806_);
lean_ctor_set(v_reuseFailAlloc_3827_, 3, v___y_3819_);
lean_ctor_set(v_reuseFailAlloc_3827_, 4, v___x_3824_);
v___x_3826_ = v_reuseFailAlloc_3827_;
goto v_reusejp_3825_;
}
v_reusejp_3825_:
{
return v___x_3826_;
}
}
}
v___jp_3829_:
{
lean_object* v___x_3831_; lean_object* v___x_3833_; 
v___x_3831_ = lean_nat_add(v___x_3816_, v___y_3830_);
lean_dec(v___y_3830_);
lean_dec(v___x_3816_);
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 4, v_l_3807_);
lean_ctor_set(v___x_3650_, 0, v___x_3831_);
v___x_3833_ = v___x_3650_;
goto v_reusejp_3832_;
}
else
{
lean_object* v_reuseFailAlloc_3837_; 
v_reuseFailAlloc_3837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3837_, 0, v___x_3831_);
lean_ctor_set(v_reuseFailAlloc_3837_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3837_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3837_, 3, v_l_3647_);
lean_ctor_set(v_reuseFailAlloc_3837_, 4, v_l_3807_);
v___x_3833_ = v_reuseFailAlloc_3837_;
goto v_reusejp_3832_;
}
v_reusejp_3832_:
{
lean_object* v___x_3834_; 
v___x_3834_ = lean_nat_add(v___x_3786_, v_size_3809_);
if (!lean_is_scalar(v_r_3808_))
{
lean_object* v_size_3835_; 
v_size_3835_ = lean_ctor_get(v_r_3808_, 0);
lean_inc(v_size_3835_);
v___y_3819_ = v___x_3833_;
v___y_3820_ = v___x_3834_;
v___y_3821_ = v_size_3835_;
goto v___jp_3818_;
}
else
{
lean_object* v___x_3836_; 
v___x_3836_ = lean_unsigned_to_nat(0u);
v___y_3819_ = v___x_3833_;
v___y_3820_ = v___x_3834_;
v___y_3821_ = v___x_3836_;
goto v___jp_3818_;
}
}
}
}
}
else
{
lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; lean_object* v___x_3850_; 
v___x_3846_ = lean_nat_add(v___x_3786_, v_size_3787_);
v___x_3847_ = lean_nat_add(v___x_3846_, v_size_3788_);
lean_dec(v_size_3788_);
v___x_3848_ = lean_nat_add(v___x_3846_, v_size_3804_);
lean_dec(v___x_3846_);
if (v_isShared_3803_ == 0)
{
lean_ctor_set(v___x_3802_, 4, v_l_3791_);
lean_ctor_set(v___x_3802_, 3, v_l_3647_);
lean_ctor_set(v___x_3802_, 2, v_v_3646_);
lean_ctor_set(v___x_3802_, 1, v_k_3645_);
lean_ctor_set(v___x_3802_, 0, v___x_3848_);
v___x_3850_ = v___x_3802_;
goto v_reusejp_3849_;
}
else
{
lean_object* v_reuseFailAlloc_3854_; 
v_reuseFailAlloc_3854_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3854_, 0, v___x_3848_);
lean_ctor_set(v_reuseFailAlloc_3854_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3854_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3854_, 3, v_l_3647_);
lean_ctor_set(v_reuseFailAlloc_3854_, 4, v_l_3791_);
v___x_3850_ = v_reuseFailAlloc_3854_;
goto v_reusejp_3849_;
}
v_reusejp_3849_:
{
lean_object* v___x_3852_; 
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 4, v_r_3792_);
lean_ctor_set(v___x_3650_, 3, v___x_3850_);
lean_ctor_set(v___x_3650_, 2, v_v_3790_);
lean_ctor_set(v___x_3650_, 1, v_k_3789_);
lean_ctor_set(v___x_3650_, 0, v___x_3847_);
v___x_3852_ = v___x_3650_;
goto v_reusejp_3851_;
}
else
{
lean_object* v_reuseFailAlloc_3853_; 
v_reuseFailAlloc_3853_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3853_, 0, v___x_3847_);
lean_ctor_set(v_reuseFailAlloc_3853_, 1, v_k_3789_);
lean_ctor_set(v_reuseFailAlloc_3853_, 2, v_v_3790_);
lean_ctor_set(v_reuseFailAlloc_3853_, 3, v___x_3850_);
lean_ctor_set(v_reuseFailAlloc_3853_, 4, v_r_3792_);
v___x_3852_ = v_reuseFailAlloc_3853_;
goto v_reusejp_3851_;
}
v_reusejp_3851_:
{
return v___x_3852_;
}
}
}
}
}
}
else
{
lean_object* v_l_3861_; 
v_l_3861_ = lean_ctor_get(v_impl_3785_, 3);
lean_inc(v_l_3861_);
if (!lean_is_scalar(v_l_3861_))
{
lean_object* v_r_3862_; lean_object* v_k_3863_; lean_object* v_v_3864_; lean_object* v___x_3866_; uint8_t v_isShared_3867_; uint8_t v_isSharedCheck_3887_; 
v_r_3862_ = lean_ctor_get(v_impl_3785_, 4);
v_k_3863_ = lean_ctor_get(v_impl_3785_, 1);
v_v_3864_ = lean_ctor_get(v_impl_3785_, 2);
v_isSharedCheck_3887_ = !lean_is_exclusive(v_impl_3785_);
if (v_isSharedCheck_3887_ == 0)
{
lean_object* v_unused_3888_; lean_object* v_unused_3889_; 
v_unused_3888_ = lean_ctor_get(v_impl_3785_, 3);
lean_dec(v_unused_3888_);
v_unused_3889_ = lean_ctor_get(v_impl_3785_, 0);
lean_dec(v_unused_3889_);
v___x_3866_ = v_impl_3785_;
v_isShared_3867_ = v_isSharedCheck_3887_;
goto v_resetjp_3865_;
}
else
{
lean_inc(v_r_3862_);
lean_inc(v_v_3864_);
lean_inc(v_k_3863_);
lean_dec(v_impl_3785_);
v___x_3866_ = lean_box(0);
v_isShared_3867_ = v_isSharedCheck_3887_;
goto v_resetjp_3865_;
}
v_resetjp_3865_:
{
lean_object* v_k_3868_; lean_object* v_v_3869_; lean_object* v___x_3871_; uint8_t v_isShared_3872_; uint8_t v_isSharedCheck_3883_; 
v_k_3868_ = lean_ctor_get(v_l_3861_, 1);
v_v_3869_ = lean_ctor_get(v_l_3861_, 2);
v_isSharedCheck_3883_ = !lean_is_exclusive(v_l_3861_);
if (v_isSharedCheck_3883_ == 0)
{
lean_object* v_unused_3884_; lean_object* v_unused_3885_; lean_object* v_unused_3886_; 
v_unused_3884_ = lean_ctor_get(v_l_3861_, 4);
lean_dec(v_unused_3884_);
v_unused_3885_ = lean_ctor_get(v_l_3861_, 3);
lean_dec(v_unused_3885_);
v_unused_3886_ = lean_ctor_get(v_l_3861_, 0);
lean_dec(v_unused_3886_);
v___x_3871_ = v_l_3861_;
v_isShared_3872_ = v_isSharedCheck_3883_;
goto v_resetjp_3870_;
}
else
{
lean_inc(v_v_3869_);
lean_inc(v_k_3868_);
lean_dec(v_l_3861_);
v___x_3871_ = lean_box(0);
v_isShared_3872_ = v_isSharedCheck_3883_;
goto v_resetjp_3870_;
}
v_resetjp_3870_:
{
lean_object* v___x_3873_; lean_object* v___x_3875_; 
v___x_3873_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_3862_, 2);
if (v_isShared_3872_ == 0)
{
lean_ctor_set(v___x_3871_, 4, v_r_3862_);
lean_ctor_set(v___x_3871_, 3, v_r_3862_);
lean_ctor_set(v___x_3871_, 2, v_v_3646_);
lean_ctor_set(v___x_3871_, 1, v_k_3645_);
lean_ctor_set(v___x_3871_, 0, v___x_3786_);
v___x_3875_ = v___x_3871_;
goto v_reusejp_3874_;
}
else
{
lean_object* v_reuseFailAlloc_3882_; 
v_reuseFailAlloc_3882_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3882_, 0, v___x_3786_);
lean_ctor_set(v_reuseFailAlloc_3882_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3882_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3882_, 3, v_r_3862_);
lean_ctor_set(v_reuseFailAlloc_3882_, 4, v_r_3862_);
v___x_3875_ = v_reuseFailAlloc_3882_;
goto v_reusejp_3874_;
}
v_reusejp_3874_:
{
lean_object* v___x_3877_; 
lean_inc(v_r_3862_);
if (v_isShared_3867_ == 0)
{
lean_ctor_set(v___x_3866_, 3, v_r_3862_);
lean_ctor_set(v___x_3866_, 0, v___x_3786_);
v___x_3877_ = v___x_3866_;
goto v_reusejp_3876_;
}
else
{
lean_object* v_reuseFailAlloc_3881_; 
v_reuseFailAlloc_3881_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3881_, 0, v___x_3786_);
lean_ctor_set(v_reuseFailAlloc_3881_, 1, v_k_3863_);
lean_ctor_set(v_reuseFailAlloc_3881_, 2, v_v_3864_);
lean_ctor_set(v_reuseFailAlloc_3881_, 3, v_r_3862_);
lean_ctor_set(v_reuseFailAlloc_3881_, 4, v_r_3862_);
v___x_3877_ = v_reuseFailAlloc_3881_;
goto v_reusejp_3876_;
}
v_reusejp_3876_:
{
lean_object* v___x_3879_; 
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 4, v___x_3877_);
lean_ctor_set(v___x_3650_, 3, v___x_3875_);
lean_ctor_set(v___x_3650_, 2, v_v_3869_);
lean_ctor_set(v___x_3650_, 1, v_k_3868_);
lean_ctor_set(v___x_3650_, 0, v___x_3873_);
v___x_3879_ = v___x_3650_;
goto v_reusejp_3878_;
}
else
{
lean_object* v_reuseFailAlloc_3880_; 
v_reuseFailAlloc_3880_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3880_, 0, v___x_3873_);
lean_ctor_set(v_reuseFailAlloc_3880_, 1, v_k_3868_);
lean_ctor_set(v_reuseFailAlloc_3880_, 2, v_v_3869_);
lean_ctor_set(v_reuseFailAlloc_3880_, 3, v___x_3875_);
lean_ctor_set(v_reuseFailAlloc_3880_, 4, v___x_3877_);
v___x_3879_ = v_reuseFailAlloc_3880_;
goto v_reusejp_3878_;
}
v_reusejp_3878_:
{
return v___x_3879_;
}
}
}
}
}
}
else
{
lean_object* v_r_3890_; 
v_r_3890_ = lean_ctor_get(v_impl_3785_, 4);
lean_inc(v_r_3890_);
if (!lean_is_scalar(v_r_3890_))
{
lean_object* v_k_3891_; lean_object* v_v_3892_; lean_object* v___x_3894_; uint8_t v_isShared_3895_; uint8_t v_isSharedCheck_3903_; 
v_k_3891_ = lean_ctor_get(v_impl_3785_, 1);
v_v_3892_ = lean_ctor_get(v_impl_3785_, 2);
v_isSharedCheck_3903_ = !lean_is_exclusive(v_impl_3785_);
if (v_isSharedCheck_3903_ == 0)
{
lean_object* v_unused_3904_; lean_object* v_unused_3905_; lean_object* v_unused_3906_; 
v_unused_3904_ = lean_ctor_get(v_impl_3785_, 4);
lean_dec(v_unused_3904_);
v_unused_3905_ = lean_ctor_get(v_impl_3785_, 3);
lean_dec(v_unused_3905_);
v_unused_3906_ = lean_ctor_get(v_impl_3785_, 0);
lean_dec(v_unused_3906_);
v___x_3894_ = v_impl_3785_;
v_isShared_3895_ = v_isSharedCheck_3903_;
goto v_resetjp_3893_;
}
else
{
lean_inc(v_v_3892_);
lean_inc(v_k_3891_);
lean_dec(v_impl_3785_);
v___x_3894_ = lean_box(0);
v_isShared_3895_ = v_isSharedCheck_3903_;
goto v_resetjp_3893_;
}
v_resetjp_3893_:
{
lean_object* v___x_3896_; lean_object* v___x_3898_; 
v___x_3896_ = lean_unsigned_to_nat(3u);
if (v_isShared_3895_ == 0)
{
lean_ctor_set(v___x_3894_, 4, v_l_3861_);
lean_ctor_set(v___x_3894_, 2, v_v_3646_);
lean_ctor_set(v___x_3894_, 1, v_k_3645_);
lean_ctor_set(v___x_3894_, 0, v___x_3786_);
v___x_3898_ = v___x_3894_;
goto v_reusejp_3897_;
}
else
{
lean_object* v_reuseFailAlloc_3902_; 
v_reuseFailAlloc_3902_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3902_, 0, v___x_3786_);
lean_ctor_set(v_reuseFailAlloc_3902_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3902_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3902_, 3, v_l_3861_);
lean_ctor_set(v_reuseFailAlloc_3902_, 4, v_l_3861_);
v___x_3898_ = v_reuseFailAlloc_3902_;
goto v_reusejp_3897_;
}
v_reusejp_3897_:
{
lean_object* v___x_3900_; 
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 4, v_r_3890_);
lean_ctor_set(v___x_3650_, 3, v___x_3898_);
lean_ctor_set(v___x_3650_, 2, v_v_3892_);
lean_ctor_set(v___x_3650_, 1, v_k_3891_);
lean_ctor_set(v___x_3650_, 0, v___x_3896_);
v___x_3900_ = v___x_3650_;
goto v_reusejp_3899_;
}
else
{
lean_object* v_reuseFailAlloc_3901_; 
v_reuseFailAlloc_3901_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3901_, 0, v___x_3896_);
lean_ctor_set(v_reuseFailAlloc_3901_, 1, v_k_3891_);
lean_ctor_set(v_reuseFailAlloc_3901_, 2, v_v_3892_);
lean_ctor_set(v_reuseFailAlloc_3901_, 3, v___x_3898_);
lean_ctor_set(v_reuseFailAlloc_3901_, 4, v_r_3890_);
v___x_3900_ = v_reuseFailAlloc_3901_;
goto v_reusejp_3899_;
}
v_reusejp_3899_:
{
return v___x_3900_;
}
}
}
}
else
{
lean_object* v___x_3907_; lean_object* v___x_3909_; 
v___x_3907_ = lean_unsigned_to_nat(2u);
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 4, v_impl_3785_);
lean_ctor_set(v___x_3650_, 3, v_r_3890_);
lean_ctor_set(v___x_3650_, 0, v___x_3907_);
v___x_3909_ = v___x_3650_;
goto v_reusejp_3908_;
}
else
{
lean_object* v_reuseFailAlloc_3910_; 
v_reuseFailAlloc_3910_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3910_, 0, v___x_3907_);
lean_ctor_set(v_reuseFailAlloc_3910_, 1, v_k_3645_);
lean_ctor_set(v_reuseFailAlloc_3910_, 2, v_v_3646_);
lean_ctor_set(v_reuseFailAlloc_3910_, 3, v_r_3890_);
lean_ctor_set(v_reuseFailAlloc_3910_, 4, v_impl_3785_);
v___x_3909_ = v_reuseFailAlloc_3910_;
goto v_reusejp_3908_;
}
v_reusejp_3908_:
{
return v___x_3909_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_3912_; lean_object* v___x_3913_; 
lean_dec_ref(v_cmp_3640_);
v___x_3912_ = lean_unsigned_to_nat(1u);
v___x_3913_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3913_, 0, v___x_3912_);
lean_ctor_set(v___x_3913_, 1, v_k_3641_);
lean_ctor_set(v___x_3913_, 2, v_v_3642_);
lean_ctor_set(v___x_3913_, 3, v_t_3643_);
lean_ctor_set(v___x_3913_, 4, v_t_3643_);
return v___x_3913_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__1___redArg(lean_object* v_cmp_3914_, lean_object* v_t_3915_, lean_object* v_k_3916_){
_start:
{
if (!lean_is_scalar(v_t_3915_))
{
lean_object* v_k_3917_; lean_object* v_v_3918_; lean_object* v_l_3919_; lean_object* v_r_3920_; lean_object* v___x_3921_; uint8_t v___x_3922_; 
v_k_3917_ = lean_ctor_get(v_t_3915_, 1);
lean_inc_n(v_k_3917_, 2);
v_v_3918_ = lean_ctor_get(v_t_3915_, 2);
lean_inc(v_v_3918_);
v_l_3919_ = lean_ctor_get(v_t_3915_, 3);
lean_inc(v_l_3919_);
v_r_3920_ = lean_ctor_get(v_t_3915_, 4);
lean_inc(v_r_3920_);
lean_dec_ref_known(v_t_3915_, 5);
lean_inc_ref(v_cmp_3914_);
lean_inc(v_k_3916_);
v___x_3921_ = lean_apply_2(v_cmp_3914_, v_k_3916_, v_k_3917_);
v___x_3922_ = lean_unbox(v___x_3921_);
switch(v___x_3922_)
{
case 0:
{
lean_dec(v_r_3920_);
lean_dec(v_v_3918_);
lean_dec(v_k_3917_);
v_t_3915_ = v_l_3919_;
goto _start;
}
case 1:
{
lean_object* v___x_3924_; lean_object* v___x_3925_; 
lean_dec(v_r_3920_);
lean_dec(v_l_3919_);
lean_dec(v_k_3916_);
lean_dec_ref(v_cmp_3914_);
v___x_3924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3924_, 0, v_k_3917_);
lean_ctor_set(v___x_3924_, 1, v_v_3918_);
v___x_3925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3925_, 0, v___x_3924_);
return v___x_3925_;
}
case 2:
{
lean_dec(v_l_3919_);
lean_dec(v_v_3918_);
lean_dec(v_k_3917_);
v_t_3915_ = v_r_3920_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_3927_; 
lean_dec(v_k_3916_);
lean_dec_ref(v_cmp_3914_);
v___x_3927_ = lean_box(0);
return v___x_3927_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3_spec__4___redArg(lean_object* v_cmp_3928_, lean_object* v_m_u2081_3929_, lean_object* v_init_3930_, lean_object* v_x_3931_){
_start:
{
if (!lean_is_scalar(v_x_3931_))
{
lean_object* v_k_3932_; lean_object* v_l_3933_; lean_object* v_r_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; 
v_k_3932_ = lean_ctor_get(v_x_3931_, 1);
lean_inc(v_k_3932_);
v_l_3933_ = lean_ctor_get(v_x_3931_, 3);
lean_inc(v_l_3933_);
v_r_3934_ = lean_ctor_get(v_x_3931_, 4);
lean_inc(v_r_3934_);
lean_dec_ref_known(v_x_3931_, 5);
lean_inc_n(v_m_u2081_3929_, 2);
lean_inc_ref_n(v_cmp_3928_, 2);
v___x_3935_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3_spec__4___redArg(v_cmp_3928_, v_m_u2081_3929_, v_init_3930_, v_l_3933_);
v___x_3936_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__1___redArg(v_cmp_3928_, v_m_u2081_3929_, v_k_3932_);
if (!lean_is_scalar(v___x_3936_))
{
lean_object* v_val_3938_; lean_object* v_fst_3939_; lean_object* v_snd_3940_; lean_object* v_impl_3941_; 
v_val_3938_ = lean_ctor_get(v___x_3936_, 0);
lean_inc(v_val_3938_);
lean_dec_ref_known(v___x_3936_, 1);
v_fst_3939_ = lean_ctor_get(v_val_3938_, 0);
lean_inc(v_fst_3939_);
v_snd_3940_ = lean_ctor_get(v_val_3938_, 1);
lean_inc(v_snd_3940_);
lean_dec(v_val_3938_);
lean_inc_ref(v_cmp_3928_);
v_impl_3941_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__2___redArg(v_cmp_3928_, v_fst_3939_, v_snd_3940_, v___x_3935_);
v_init_3930_ = v_impl_3941_;
v_x_3931_ = v_r_3934_;
goto _start;
}
else
{
v_init_3930_ = v___x_3935_;
v_x_3931_ = v_r_3934_;
goto _start;
}
}
else
{
lean_dec(v_m_u2081_3929_);
lean_dec_ref(v_cmp_3928_);
return v_init_3930_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0___redArg(lean_object* v_cmp_3943_, lean_object* v_m_u2081_3944_, lean_object* v_m_u2082_3945_){
_start:
{
lean_object* v___x_3946_; lean_object* v___x_3947_; 
v___x_3946_ = lean_box(1);
v___x_3947_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3_spec__4___redArg(v_cmp_3943_, v_m_u2081_3944_, v___x_3946_, v_m_u2082_3945_);
return v___x_3947_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__1___redArg(lean_object* v_cmp_3948_, lean_object* v_m_u2082_3949_, lean_object* v_t_3950_){
_start:
{
if (!lean_is_scalar(v_t_3950_))
{
lean_object* v_k_3951_; lean_object* v_v_3952_; lean_object* v_l_3953_; lean_object* v_r_3954_; uint8_t v___x_3955_; 
v_k_3951_ = lean_ctor_get(v_t_3950_, 1);
lean_inc_n(v_k_3951_, 2);
v_v_3952_ = lean_ctor_get(v_t_3950_, 2);
lean_inc(v_v_3952_);
v_l_3953_ = lean_ctor_get(v_t_3950_, 3);
lean_inc(v_l_3953_);
v_r_3954_ = lean_ctor_get(v_t_3950_, 4);
lean_inc(v_r_3954_);
lean_dec_ref_known(v_t_3950_, 5);
lean_inc(v_m_u2082_3949_);
lean_inc_ref(v_cmp_3948_);
v___x_3955_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1___redArg(v_cmp_3948_, v_k_3951_, v_m_u2082_3949_);
if (v___x_3955_ == 0)
{
lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; 
lean_dec(v_v_3952_);
lean_dec(v_k_3951_);
lean_inc(v_m_u2082_3949_);
lean_inc_ref(v_cmp_3948_);
v___x_3956_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__1___redArg(v_cmp_3948_, v_m_u2082_3949_, v_l_3953_);
v___x_3957_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__1___redArg(v_cmp_3948_, v_m_u2082_3949_, v_r_3954_);
v___x_3958_ = l_Std_DTreeMap_Internal_Impl_link2_x21___redArg(v___x_3956_, v___x_3957_);
return v___x_3958_;
}
else
{
lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; 
lean_inc(v_m_u2082_3949_);
lean_inc_ref(v_cmp_3948_);
v___x_3959_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__1___redArg(v_cmp_3948_, v_m_u2082_3949_, v_l_3953_);
v___x_3960_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__1___redArg(v_cmp_3948_, v_m_u2082_3949_, v_r_3954_);
v___x_3961_ = l_Std_DTreeMap_Internal_Impl_link_x21___redArg(v_k_3951_, v_v_3952_, v___x_3959_, v___x_3960_);
return v___x_3961_;
}
}
else
{
lean_dec(v_m_u2082_3949_);
lean_dec_ref(v_cmp_3948_);
return v_t_3950_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0___redArg(lean_object* v_cmp_3962_, lean_object* v_m_u2081_3963_, lean_object* v_m_u2082_3964_){
_start:
{
lean_object* v___y_3966_; lean_object* v___y_3967_; lean_object* v___y_3972_; 
if (!lean_is_scalar(v_m_u2081_3963_))
{
lean_object* v_size_3975_; 
v_size_3975_ = lean_ctor_get(v_m_u2081_3963_, 0);
lean_inc(v_size_3975_);
v___y_3972_ = v_size_3975_;
goto v___jp_3971_;
}
else
{
lean_object* v___x_3976_; 
v___x_3976_ = lean_unsigned_to_nat(0u);
v___y_3972_ = v___x_3976_;
goto v___jp_3971_;
}
v___jp_3965_:
{
uint8_t v___x_3968_; 
v___x_3968_ = lean_nat_dec_le(v___y_3966_, v___y_3967_);
lean_dec(v___y_3967_);
lean_dec(v___y_3966_);
if (v___x_3968_ == 0)
{
lean_object* v___x_3969_; 
v___x_3969_ = l_Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0___redArg(v_cmp_3962_, v_m_u2081_3963_, v_m_u2082_3964_);
return v___x_3969_;
}
else
{
lean_object* v___x_3970_; 
v___x_3970_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__1___redArg(v_cmp_3962_, v_m_u2082_3964_, v_m_u2081_3963_);
return v___x_3970_;
}
}
v___jp_3971_:
{
if (!lean_is_scalar(v_m_u2082_3964_))
{
lean_object* v_size_3973_; 
v_size_3973_ = lean_ctor_get(v_m_u2082_3964_, 0);
lean_inc(v_size_3973_);
v___y_3966_ = v___y_3972_;
v___y_3967_ = v_size_3973_;
goto v___jp_3965_;
}
else
{
lean_object* v___x_3974_; 
v___x_3974_ = lean_unsigned_to_nat(0u);
v___y_3966_ = v___y_3972_;
v___y_3967_ = v___x_3974_;
goto v___jp_3965_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_inter___redArg(lean_object* v_cmp_3977_, lean_object* v_t_u2081_3978_, lean_object* v_t_u2082_3979_){
_start:
{
lean_object* v___x_3980_; 
v___x_3980_ = l_Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0___redArg(v_cmp_3977_, v_t_u2081_3978_, v_t_u2082_3979_);
return v___x_3980_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_inter(lean_object* v_00_u03b1_3981_, lean_object* v_00_u03b2_3982_, lean_object* v_cmp_3983_, lean_object* v_t_u2081_3984_, lean_object* v_t_u2082_3985_){
_start:
{
lean_object* v___x_3986_; 
v___x_3986_ = l_Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0___redArg(v_cmp_3983_, v_t_u2081_3984_, v_t_u2082_3985_);
return v___x_3986_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0(lean_object* v_00_u03b1_3987_, lean_object* v_cmp_3988_, lean_object* v_00_u03b2_3989_, lean_object* v_m_u2081_3990_, lean_object* v_m_u2082_3991_){
_start:
{
lean_object* v___x_3992_; 
v___x_3992_ = l_Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0___redArg(v_cmp_3988_, v_m_u2081_3990_, v_m_u2082_3991_);
return v___x_3992_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0(lean_object* v_00_u03b1_3993_, lean_object* v_cmp_3994_, lean_object* v_00_u03b2_3995_, lean_object* v_m_u2081_3996_, lean_object* v_m_u2082_3997_){
_start:
{
lean_object* v___x_3998_; 
v___x_3998_ = l_Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0___redArg(v_cmp_3994_, v_m_u2081_3996_, v_m_u2082_3997_);
return v___x_3998_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__1(lean_object* v_00_u03b1_3999_, lean_object* v_00_u03b2_4000_, lean_object* v_cmp_4001_, lean_object* v_m_u2082_4002_, lean_object* v_t_4003_){
_start:
{
lean_object* v___x_4004_; 
v___x_4004_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__1___redArg(v_cmp_4001_, v_m_u2082_4002_, v_t_4003_);
return v___x_4004_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4005_, lean_object* v_cmp_4006_, lean_object* v_00_u03b2_4007_, lean_object* v_t_4008_, lean_object* v_k_4009_){
_start:
{
lean_object* v___x_4010_; 
v___x_4010_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__1___redArg(v_cmp_4006_, v_t_4008_, v_k_4009_);
return v___x_4010_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4011_, lean_object* v_cmp_4012_, lean_object* v_00_u03b2_4013_, lean_object* v_k_4014_, lean_object* v_v_4015_, lean_object* v_t_4016_, lean_object* v_hl_4017_){
_start:
{
lean_object* v___x_4018_; 
v___x_4018_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__2___redArg(v_cmp_4012_, v_k_4014_, v_v_4015_, v_t_4016_);
return v___x_4018_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3___redArg(lean_object* v_cmp_4019_, lean_object* v_m_u2081_4020_, lean_object* v_init_4021_, lean_object* v_t_4022_){
_start:
{
lean_object* v___x_4023_; 
v___x_4023_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3_spec__4___redArg(v_cmp_4019_, v_m_u2081_4020_, v_init_4021_, v_t_4022_);
return v___x_4023_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_4024_, lean_object* v_00_u03b2_4025_, lean_object* v_cmp_4026_, lean_object* v_m_u2081_4027_, lean_object* v_init_4028_, lean_object* v_t_4029_){
_start:
{
lean_object* v___x_4030_; 
v___x_4030_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3_spec__4___redArg(v_cmp_4026_, v_m_u2081_4027_, v_init_4028_, v_t_4029_);
return v___x_4030_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3_spec__4(lean_object* v_00_u03b1_4031_, lean_object* v_00_u03b2_4032_, lean_object* v_cmp_4033_, lean_object* v_m_u2081_4034_, lean_object* v_init_4035_, lean_object* v_x_4036_){
_start:
{
lean_object* v___x_4037_; 
v___x_4037_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Std_DTreeMap_Internal_Impl_interSmaller___at___00Std_DTreeMap_Internal_Impl_inter_x21___at___00Std_DTreeMap_Raw_inter_spec__0_spec__0_spec__3_spec__4___redArg(v_cmp_4033_, v_m_u2081_4034_, v_init_4035_, v_x_4036_);
return v___x_4037_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInter___redArg(lean_object* v_cmp_4038_){
_start:
{
lean_object* v___x_4039_; 
v___x_4039_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_inter), 5, 3);
lean_closure_set(v___x_4039_, 0, lean_box(0));
lean_closure_set(v___x_4039_, 1, lean_box(0));
lean_closure_set(v___x_4039_, 2, v_cmp_4038_);
return v___x_4039_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instInter(lean_object* v_00_u03b1_4040_, lean_object* v_00_u03b2_4041_, lean_object* v_cmp_4042_){
_start:
{
lean_object* v___x_4043_; 
v___x_4043_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_inter), 5, 3);
lean_closure_set(v___x_4043_, 0, lean_box(0));
lean_closure_set(v___x_4043_, 1, lean_box(0));
lean_closure_set(v___x_4043_, 2, v_cmp_4042_);
return v___x_4043_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_beq___redArg(lean_object* v_cmp_4044_, lean_object* v_inst_4045_, lean_object* v_t_u2081_4046_, lean_object* v_t_u2082_4047_){
_start:
{
uint8_t v___x_4048_; 
v___x_4048_ = l_Std_DTreeMap_Internal_Impl_beq___redArg(v_cmp_4044_, v_inst_4045_, v_t_u2081_4046_, v_t_u2082_4047_);
return v___x_4048_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_beq___redArg___boxed(lean_object* v_cmp_4049_, lean_object* v_inst_4050_, lean_object* v_t_u2081_4051_, lean_object* v_t_u2082_4052_){
_start:
{
uint8_t v_res_4053_; lean_object* v_r_4054_; 
v_res_4053_ = l_Std_DTreeMap_Raw_beq___redArg(v_cmp_4049_, v_inst_4050_, v_t_u2081_4051_, v_t_u2082_4052_);
v_r_4054_ = lean_box(v_res_4053_);
return v_r_4054_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_beq(lean_object* v_00_u03b1_4055_, lean_object* v_00_u03b2_4056_, lean_object* v_cmp_4057_, lean_object* v_inst_4058_, lean_object* v_inst_4059_, lean_object* v_t_u2081_4060_, lean_object* v_t_u2082_4061_){
_start:
{
uint8_t v___x_4062_; 
v___x_4062_ = l_Std_DTreeMap_Internal_Impl_beq___redArg(v_cmp_4057_, v_inst_4059_, v_t_u2081_4060_, v_t_u2082_4061_);
return v___x_4062_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_beq___boxed(lean_object* v_00_u03b1_4063_, lean_object* v_00_u03b2_4064_, lean_object* v_cmp_4065_, lean_object* v_inst_4066_, lean_object* v_inst_4067_, lean_object* v_t_u2081_4068_, lean_object* v_t_u2082_4069_){
_start:
{
uint8_t v_res_4070_; lean_object* v_r_4071_; 
v_res_4070_ = l_Std_DTreeMap_Raw_beq(v_00_u03b1_4063_, v_00_u03b2_4064_, v_cmp_4065_, v_inst_4066_, v_inst_4067_, v_t_u2081_4068_, v_t_u2082_4069_);
v_r_4071_ = lean_box(v_res_4070_);
return v_r_4071_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instBEqOfLawfulEqCmp___redArg(lean_object* v_cmp_4072_, lean_object* v_inst_4073_){
_start:
{
lean_object* v___x_4074_; 
v___x_4074_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_beq___boxed), 7, 5);
lean_closure_set(v___x_4074_, 0, lean_box(0));
lean_closure_set(v___x_4074_, 1, lean_box(0));
lean_closure_set(v___x_4074_, 2, v_cmp_4072_);
lean_closure_set(v___x_4074_, 3, lean_box(0));
lean_closure_set(v___x_4074_, 4, v_inst_4073_);
return v___x_4074_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instBEqOfLawfulEqCmp(lean_object* v_00_u03b1_4075_, lean_object* v_00_u03b2_4076_, lean_object* v_cmp_4077_, lean_object* v_inst_4078_, lean_object* v_inst_4079_){
_start:
{
lean_object* v___x_4080_; 
v___x_4080_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_beq___boxed), 7, 5);
lean_closure_set(v___x_4080_, 0, lean_box(0));
lean_closure_set(v___x_4080_, 1, lean_box(0));
lean_closure_set(v___x_4080_, 2, v_cmp_4077_);
lean_closure_set(v___x_4080_, 3, lean_box(0));
lean_closure_set(v___x_4080_, 4, v_inst_4079_);
return v___x_4080_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_Const_beq___redArg(lean_object* v_cmp_4081_, lean_object* v_inst_4082_, lean_object* v_t_u2081_4083_, lean_object* v_t_u2082_4084_){
_start:
{
uint8_t v___x_4085_; 
v___x_4085_ = l_Std_DTreeMap_Internal_Impl_Const_beq___redArg(v_cmp_4081_, v_inst_4082_, v_t_u2081_4083_, v_t_u2082_4084_);
return v___x_4085_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_beq___redArg___boxed(lean_object* v_cmp_4086_, lean_object* v_inst_4087_, lean_object* v_t_u2081_4088_, lean_object* v_t_u2082_4089_){
_start:
{
uint8_t v_res_4090_; lean_object* v_r_4091_; 
v_res_4090_ = l_Std_DTreeMap_Raw_Const_beq___redArg(v_cmp_4086_, v_inst_4087_, v_t_u2081_4088_, v_t_u2082_4089_);
v_r_4091_ = lean_box(v_res_4090_);
return v_r_4091_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Raw_Const_beq(lean_object* v_00_u03b1_4092_, lean_object* v_cmp_4093_, lean_object* v_00_u03b2_4094_, lean_object* v_inst_4095_, lean_object* v_t_u2081_4096_, lean_object* v_t_u2082_4097_){
_start:
{
uint8_t v___x_4098_; 
v___x_4098_ = l_Std_DTreeMap_Internal_Impl_Const_beq___redArg(v_cmp_4093_, v_inst_4095_, v_t_u2081_4096_, v_t_u2082_4097_);
return v___x_4098_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_beq___boxed(lean_object* v_00_u03b1_4099_, lean_object* v_cmp_4100_, lean_object* v_00_u03b2_4101_, lean_object* v_inst_4102_, lean_object* v_t_u2081_4103_, lean_object* v_t_u2082_4104_){
_start:
{
uint8_t v_res_4105_; lean_object* v_r_4106_; 
v_res_4105_ = l_Std_DTreeMap_Raw_Const_beq(v_00_u03b1_4099_, v_cmp_4100_, v_00_u03b2_4101_, v_inst_4102_, v_t_u2081_4103_, v_t_u2082_4104_);
v_r_4106_ = lean_box(v_res_4105_);
return v_r_4106_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___redArg(lean_object* v_cmp_4107_, lean_object* v_t_u2082_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_, lean_object* v_t_4111_){
_start:
{
if (!lean_is_scalar(v_t_4111_))
{
lean_object* v_k_4112_; lean_object* v_v_4113_; lean_object* v_l_4114_; lean_object* v_r_4115_; uint8_t v___x_4120_; 
v_k_4112_ = lean_ctor_get(v_t_4111_, 1);
lean_inc_n(v_k_4112_, 2);
v_v_4113_ = lean_ctor_get(v_t_4111_, 2);
lean_inc(v_v_4113_);
v_l_4114_ = lean_ctor_get(v_t_4111_, 3);
lean_inc(v_l_4114_);
v_r_4115_ = lean_ctor_get(v_t_4111_, 4);
lean_inc(v_r_4115_);
lean_dec_ref_known(v_t_4111_, 5);
lean_inc(v_t_u2082_4108_);
lean_inc_ref(v_cmp_4107_);
v___x_4120_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__1___redArg(v_cmp_4107_, v_k_4112_, v_t_u2082_4108_);
if (v___x_4120_ == 0)
{
uint8_t v___x_4121_; 
v___x_4121_ = lean_nat_dec_le(v___y_4109_, v___y_4110_);
if (v___x_4121_ == 0)
{
lean_dec(v_v_4113_);
lean_dec(v_k_4112_);
goto v___jp_4116_;
}
else
{
lean_object* v___x_4122_; lean_object* v___x_4123_; lean_object* v___x_4124_; 
lean_inc(v_t_u2082_4108_);
lean_inc_ref(v_cmp_4107_);
v___x_4122_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___redArg(v_cmp_4107_, v_t_u2082_4108_, v___y_4109_, v___y_4110_, v_l_4114_);
v___x_4123_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___redArg(v_cmp_4107_, v_t_u2082_4108_, v___y_4109_, v___y_4110_, v_r_4115_);
v___x_4124_ = l_Std_DTreeMap_Internal_Impl_link_x21___redArg(v_k_4112_, v_v_4113_, v___x_4122_, v___x_4123_);
return v___x_4124_;
}
}
else
{
lean_dec(v_v_4113_);
lean_dec(v_k_4112_);
goto v___jp_4116_;
}
v___jp_4116_:
{
lean_object* v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4119_; 
lean_inc(v_t_u2082_4108_);
lean_inc_ref(v_cmp_4107_);
v___x_4117_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___redArg(v_cmp_4107_, v_t_u2082_4108_, v___y_4109_, v___y_4110_, v_l_4114_);
v___x_4118_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___redArg(v_cmp_4107_, v_t_u2082_4108_, v___y_4109_, v___y_4110_, v_r_4115_);
v___x_4119_ = l_Std_DTreeMap_Internal_Impl_link2_x21___redArg(v___x_4117_, v___x_4118_);
return v___x_4119_;
}
}
else
{
lean_dec(v_t_u2082_4108_);
lean_dec_ref(v_cmp_4107_);
return v_t_4111_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___redArg___boxed(lean_object* v_cmp_4125_, lean_object* v_t_u2082_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_, lean_object* v_t_4129_){
_start:
{
lean_object* v_res_4130_; 
v_res_4130_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___redArg(v_cmp_4125_, v_t_u2082_4126_, v___y_4127_, v___y_4128_, v_t_4129_);
lean_dec(v___y_4128_);
lean_dec(v___y_4127_);
return v_res_4130_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__0___redArg(lean_object* v_cmp_4131_, lean_object* v_k_4132_, lean_object* v_t_4133_){
_start:
{
if (!lean_is_scalar(v_t_4133_))
{
lean_object* v_k_4134_; lean_object* v_v_4135_; lean_object* v_l_4136_; lean_object* v_r_4137_; lean_object* v___x_4139_; uint8_t v_isShared_4140_; uint8_t v_isSharedCheck_4800_; 
v_k_4134_ = lean_ctor_get(v_t_4133_, 1);
v_v_4135_ = lean_ctor_get(v_t_4133_, 2);
v_l_4136_ = lean_ctor_get(v_t_4133_, 3);
v_r_4137_ = lean_ctor_get(v_t_4133_, 4);
v_isSharedCheck_4800_ = !lean_is_exclusive(v_t_4133_);
if (v_isSharedCheck_4800_ == 0)
{
lean_object* v_unused_4801_; 
v_unused_4801_ = lean_ctor_get(v_t_4133_, 0);
lean_dec(v_unused_4801_);
v___x_4139_ = v_t_4133_;
v_isShared_4140_ = v_isSharedCheck_4800_;
goto v_resetjp_4138_;
}
else
{
lean_inc(v_r_4137_);
lean_inc(v_l_4136_);
lean_inc(v_v_4135_);
lean_inc(v_k_4134_);
lean_dec(v_t_4133_);
v___x_4139_ = lean_box(0);
v_isShared_4140_ = v_isSharedCheck_4800_;
goto v_resetjp_4138_;
}
v_resetjp_4138_:
{
lean_object* v___x_4141_; uint8_t v___x_4142_; 
lean_inc_ref(v_cmp_4131_);
lean_inc(v_k_4134_);
lean_inc(v_k_4132_);
v___x_4141_ = lean_apply_2(v_cmp_4131_, v_k_4132_, v_k_4134_);
v___x_4142_ = lean_unbox(v___x_4141_);
switch(v___x_4142_)
{
case 0:
{
lean_object* v___x_4143_; 
v___x_4143_ = l_Std_DTreeMap_Internal_Impl_erase_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__0___redArg(v_cmp_4131_, v_k_4132_, v_l_4136_);
if (!lean_is_scalar(v___x_4143_))
{
if (!lean_is_scalar(v_r_4137_))
{
lean_object* v_size_4144_; lean_object* v_size_4145_; lean_object* v_k_4146_; lean_object* v_v_4147_; lean_object* v_l_4148_; lean_object* v_r_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; uint8_t v___x_4152_; 
v_size_4144_ = lean_ctor_get(v___x_4143_, 0);
v_size_4145_ = lean_ctor_get(v_r_4137_, 0);
v_k_4146_ = lean_ctor_get(v_r_4137_, 1);
v_v_4147_ = lean_ctor_get(v_r_4137_, 2);
v_l_4148_ = lean_ctor_get(v_r_4137_, 3);
lean_inc(v_l_4148_);
v_r_4149_ = lean_ctor_get(v_r_4137_, 4);
v___x_4150_ = lean_unsigned_to_nat(3u);
v___x_4151_ = lean_nat_mul(v___x_4150_, v_size_4144_);
v___x_4152_ = lean_nat_dec_lt(v___x_4151_, v_size_4145_);
lean_dec(v___x_4151_);
if (v___x_4152_ == 0)
{
lean_object* v___x_4153_; lean_object* v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4157_; 
lean_dec(v_l_4148_);
v___x_4153_ = lean_unsigned_to_nat(1u);
v___x_4154_ = lean_nat_add(v___x_4153_, v_size_4144_);
v___x_4155_ = lean_nat_add(v___x_4154_, v_size_4145_);
lean_dec(v___x_4154_);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 3, v___x_4143_);
lean_ctor_set(v___x_4139_, 0, v___x_4155_);
v___x_4157_ = v___x_4139_;
goto v_reusejp_4156_;
}
else
{
lean_object* v_reuseFailAlloc_4158_; 
v_reuseFailAlloc_4158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4158_, 0, v___x_4155_);
lean_ctor_set(v_reuseFailAlloc_4158_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4158_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4158_, 3, v___x_4143_);
lean_ctor_set(v_reuseFailAlloc_4158_, 4, v_r_4137_);
v___x_4157_ = v_reuseFailAlloc_4158_;
goto v_reusejp_4156_;
}
v_reusejp_4156_:
{
return v___x_4157_;
}
}
else
{
lean_object* v___x_4160_; uint8_t v_isShared_4161_; uint8_t v_isSharedCheck_4219_; 
lean_inc(v_r_4149_);
lean_inc(v_v_4147_);
lean_inc(v_k_4146_);
lean_inc(v_size_4145_);
v_isSharedCheck_4219_ = !lean_is_exclusive(v_r_4137_);
if (v_isSharedCheck_4219_ == 0)
{
lean_object* v_unused_4220_; lean_object* v_unused_4221_; lean_object* v_unused_4222_; lean_object* v_unused_4223_; lean_object* v_unused_4224_; 
v_unused_4220_ = lean_ctor_get(v_r_4137_, 4);
lean_dec(v_unused_4220_);
v_unused_4221_ = lean_ctor_get(v_r_4137_, 3);
lean_dec(v_unused_4221_);
v_unused_4222_ = lean_ctor_get(v_r_4137_, 2);
lean_dec(v_unused_4222_);
v_unused_4223_ = lean_ctor_get(v_r_4137_, 1);
lean_dec(v_unused_4223_);
v_unused_4224_ = lean_ctor_get(v_r_4137_, 0);
lean_dec(v_unused_4224_);
v___x_4160_ = v_r_4137_;
v_isShared_4161_ = v_isSharedCheck_4219_;
goto v_resetjp_4159_;
}
else
{
lean_dec(v_r_4137_);
v___x_4160_ = lean_box(0);
v_isShared_4161_ = v_isSharedCheck_4219_;
goto v_resetjp_4159_;
}
v_resetjp_4159_:
{
if (!lean_is_scalar(v_l_4148_))
{
if (!lean_is_scalar(v_r_4149_))
{
lean_object* v_size_4162_; lean_object* v_k_4163_; lean_object* v_v_4164_; lean_object* v_l_4165_; lean_object* v_r_4166_; lean_object* v_size_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; uint8_t v___x_4170_; 
v_size_4162_ = lean_ctor_get(v_l_4148_, 0);
v_k_4163_ = lean_ctor_get(v_l_4148_, 1);
v_v_4164_ = lean_ctor_get(v_l_4148_, 2);
v_l_4165_ = lean_ctor_get(v_l_4148_, 3);
v_r_4166_ = lean_ctor_get(v_l_4148_, 4);
v_size_4167_ = lean_ctor_get(v_r_4149_, 0);
v___x_4168_ = lean_unsigned_to_nat(2u);
v___x_4169_ = lean_nat_mul(v___x_4168_, v_size_4167_);
v___x_4170_ = lean_nat_dec_lt(v_size_4162_, v___x_4169_);
lean_dec(v___x_4169_);
if (v___x_4170_ == 0)
{
lean_object* v___x_4172_; uint8_t v_isShared_4173_; uint8_t v_isSharedCheck_4199_; 
lean_inc(v_r_4166_);
lean_inc(v_l_4165_);
lean_inc(v_v_4164_);
lean_inc(v_k_4163_);
v_isSharedCheck_4199_ = !lean_is_exclusive(v_l_4148_);
if (v_isSharedCheck_4199_ == 0)
{
lean_object* v_unused_4200_; lean_object* v_unused_4201_; lean_object* v_unused_4202_; lean_object* v_unused_4203_; lean_object* v_unused_4204_; 
v_unused_4200_ = lean_ctor_get(v_l_4148_, 4);
lean_dec(v_unused_4200_);
v_unused_4201_ = lean_ctor_get(v_l_4148_, 3);
lean_dec(v_unused_4201_);
v_unused_4202_ = lean_ctor_get(v_l_4148_, 2);
lean_dec(v_unused_4202_);
v_unused_4203_ = lean_ctor_get(v_l_4148_, 1);
lean_dec(v_unused_4203_);
v_unused_4204_ = lean_ctor_get(v_l_4148_, 0);
lean_dec(v_unused_4204_);
v___x_4172_ = v_l_4148_;
v_isShared_4173_ = v_isSharedCheck_4199_;
goto v_resetjp_4171_;
}
else
{
lean_dec(v_l_4148_);
v___x_4172_ = lean_box(0);
v_isShared_4173_ = v_isSharedCheck_4199_;
goto v_resetjp_4171_;
}
v_resetjp_4171_:
{
lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v___y_4178_; lean_object* v___y_4179_; lean_object* v___y_4180_; lean_object* v___y_4189_; 
v___x_4174_ = lean_unsigned_to_nat(1u);
v___x_4175_ = lean_nat_add(v___x_4174_, v_size_4144_);
v___x_4176_ = lean_nat_add(v___x_4175_, v_size_4145_);
lean_dec(v_size_4145_);
if (!lean_is_scalar(v_l_4165_))
{
lean_object* v_size_4197_; 
v_size_4197_ = lean_ctor_get(v_l_4165_, 0);
lean_inc(v_size_4197_);
v___y_4189_ = v_size_4197_;
goto v___jp_4188_;
}
else
{
lean_object* v___x_4198_; 
v___x_4198_ = lean_unsigned_to_nat(0u);
v___y_4189_ = v___x_4198_;
goto v___jp_4188_;
}
v___jp_4177_:
{
lean_object* v___x_4181_; lean_object* v___x_4183_; 
v___x_4181_ = lean_nat_add(v___y_4178_, v___y_4180_);
lean_dec(v___y_4180_);
lean_dec(v___y_4178_);
if (v_isShared_4173_ == 0)
{
lean_ctor_set(v___x_4172_, 4, v_r_4149_);
lean_ctor_set(v___x_4172_, 3, v_r_4166_);
lean_ctor_set(v___x_4172_, 2, v_v_4147_);
lean_ctor_set(v___x_4172_, 1, v_k_4146_);
lean_ctor_set(v___x_4172_, 0, v___x_4181_);
v___x_4183_ = v___x_4172_;
goto v_reusejp_4182_;
}
else
{
lean_object* v_reuseFailAlloc_4187_; 
v_reuseFailAlloc_4187_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4187_, 0, v___x_4181_);
lean_ctor_set(v_reuseFailAlloc_4187_, 1, v_k_4146_);
lean_ctor_set(v_reuseFailAlloc_4187_, 2, v_v_4147_);
lean_ctor_set(v_reuseFailAlloc_4187_, 3, v_r_4166_);
lean_ctor_set(v_reuseFailAlloc_4187_, 4, v_r_4149_);
v___x_4183_ = v_reuseFailAlloc_4187_;
goto v_reusejp_4182_;
}
v_reusejp_4182_:
{
lean_object* v___x_4185_; 
if (v_isShared_4161_ == 0)
{
lean_ctor_set(v___x_4160_, 4, v___x_4183_);
lean_ctor_set(v___x_4160_, 3, v___y_4179_);
lean_ctor_set(v___x_4160_, 2, v_v_4164_);
lean_ctor_set(v___x_4160_, 1, v_k_4163_);
lean_ctor_set(v___x_4160_, 0, v___x_4176_);
v___x_4185_ = v___x_4160_;
goto v_reusejp_4184_;
}
else
{
lean_object* v_reuseFailAlloc_4186_; 
v_reuseFailAlloc_4186_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4186_, 0, v___x_4176_);
lean_ctor_set(v_reuseFailAlloc_4186_, 1, v_k_4163_);
lean_ctor_set(v_reuseFailAlloc_4186_, 2, v_v_4164_);
lean_ctor_set(v_reuseFailAlloc_4186_, 3, v___y_4179_);
lean_ctor_set(v_reuseFailAlloc_4186_, 4, v___x_4183_);
v___x_4185_ = v_reuseFailAlloc_4186_;
goto v_reusejp_4184_;
}
v_reusejp_4184_:
{
return v___x_4185_;
}
}
}
v___jp_4188_:
{
lean_object* v___x_4190_; lean_object* v___x_4192_; 
v___x_4190_ = lean_nat_add(v___x_4175_, v___y_4189_);
lean_dec(v___y_4189_);
lean_dec(v___x_4175_);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v_l_4165_);
lean_ctor_set(v___x_4139_, 3, v___x_4143_);
lean_ctor_set(v___x_4139_, 0, v___x_4190_);
v___x_4192_ = v___x_4139_;
goto v_reusejp_4191_;
}
else
{
lean_object* v_reuseFailAlloc_4196_; 
v_reuseFailAlloc_4196_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4196_, 0, v___x_4190_);
lean_ctor_set(v_reuseFailAlloc_4196_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4196_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4196_, 3, v___x_4143_);
lean_ctor_set(v_reuseFailAlloc_4196_, 4, v_l_4165_);
v___x_4192_ = v_reuseFailAlloc_4196_;
goto v_reusejp_4191_;
}
v_reusejp_4191_:
{
lean_object* v___x_4193_; 
v___x_4193_ = lean_nat_add(v___x_4174_, v_size_4167_);
if (!lean_is_scalar(v_r_4166_))
{
lean_object* v_size_4194_; 
v_size_4194_ = lean_ctor_get(v_r_4166_, 0);
lean_inc(v_size_4194_);
v___y_4178_ = v___x_4193_;
v___y_4179_ = v___x_4192_;
v___y_4180_ = v_size_4194_;
goto v___jp_4177_;
}
else
{
lean_object* v___x_4195_; 
v___x_4195_ = lean_unsigned_to_nat(0u);
v___y_4178_ = v___x_4193_;
v___y_4179_ = v___x_4192_;
v___y_4180_ = v___x_4195_;
goto v___jp_4177_;
}
}
}
}
}
else
{
lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4210_; 
v___x_4205_ = lean_unsigned_to_nat(1u);
v___x_4206_ = lean_nat_add(v___x_4205_, v_size_4144_);
v___x_4207_ = lean_nat_add(v___x_4206_, v_size_4145_);
lean_dec(v_size_4145_);
v___x_4208_ = lean_nat_add(v___x_4206_, v_size_4162_);
lean_dec(v___x_4206_);
if (v_isShared_4161_ == 0)
{
lean_ctor_set(v___x_4160_, 4, v_l_4148_);
lean_ctor_set(v___x_4160_, 3, v___x_4143_);
lean_ctor_set(v___x_4160_, 2, v_v_4135_);
lean_ctor_set(v___x_4160_, 1, v_k_4134_);
lean_ctor_set(v___x_4160_, 0, v___x_4208_);
v___x_4210_ = v___x_4160_;
goto v_reusejp_4209_;
}
else
{
lean_object* v_reuseFailAlloc_4214_; 
v_reuseFailAlloc_4214_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4214_, 0, v___x_4208_);
lean_ctor_set(v_reuseFailAlloc_4214_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4214_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4214_, 3, v___x_4143_);
lean_ctor_set(v_reuseFailAlloc_4214_, 4, v_l_4148_);
v___x_4210_ = v_reuseFailAlloc_4214_;
goto v_reusejp_4209_;
}
v_reusejp_4209_:
{
lean_object* v___x_4212_; 
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v_r_4149_);
lean_ctor_set(v___x_4139_, 3, v___x_4210_);
lean_ctor_set(v___x_4139_, 2, v_v_4147_);
lean_ctor_set(v___x_4139_, 1, v_k_4146_);
lean_ctor_set(v___x_4139_, 0, v___x_4207_);
v___x_4212_ = v___x_4139_;
goto v_reusejp_4211_;
}
else
{
lean_object* v_reuseFailAlloc_4213_; 
v_reuseFailAlloc_4213_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4213_, 0, v___x_4207_);
lean_ctor_set(v_reuseFailAlloc_4213_, 1, v_k_4146_);
lean_ctor_set(v_reuseFailAlloc_4213_, 2, v_v_4147_);
lean_ctor_set(v_reuseFailAlloc_4213_, 3, v___x_4210_);
lean_ctor_set(v_reuseFailAlloc_4213_, 4, v_r_4149_);
v___x_4212_ = v_reuseFailAlloc_4213_;
goto v_reusejp_4211_;
}
v_reusejp_4211_:
{
return v___x_4212_;
}
}
}
}
else
{
lean_object* v___x_4215_; lean_object* v___x_4216_; 
lean_dec_ref_known(v_l_4148_, 5);
lean_del_object(v___x_4160_);
lean_dec(v_v_4147_);
lean_dec(v_k_4146_);
lean_dec(v_size_4145_);
lean_dec_ref_known(v___x_4143_, 5);
lean_del_object(v___x_4139_);
lean_dec(v_v_4135_);
lean_dec(v_k_4134_);
v___x_4215_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7);
v___x_4216_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_4215_);
return v___x_4216_;
}
}
else
{
lean_object* v___x_4217_; lean_object* v___x_4218_; 
lean_del_object(v___x_4160_);
lean_dec(v_r_4149_);
lean_dec(v_v_4147_);
lean_dec(v_k_4146_);
lean_dec(v_size_4145_);
lean_dec_ref_known(v___x_4143_, 5);
lean_del_object(v___x_4139_);
lean_dec(v_v_4135_);
lean_dec(v_k_4134_);
v___x_4217_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8);
v___x_4218_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_4217_);
return v___x_4218_;
}
}
}
}
else
{
lean_object* v_size_4225_; lean_object* v___x_4226_; lean_object* v___x_4227_; lean_object* v___x_4229_; 
v_size_4225_ = lean_ctor_get(v___x_4143_, 0);
v___x_4226_ = lean_unsigned_to_nat(1u);
v___x_4227_ = lean_nat_add(v___x_4226_, v_size_4225_);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 3, v___x_4143_);
lean_ctor_set(v___x_4139_, 0, v___x_4227_);
v___x_4229_ = v___x_4139_;
goto v_reusejp_4228_;
}
else
{
lean_object* v_reuseFailAlloc_4230_; 
v_reuseFailAlloc_4230_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4230_, 0, v___x_4227_);
lean_ctor_set(v_reuseFailAlloc_4230_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4230_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4230_, 3, v___x_4143_);
lean_ctor_set(v_reuseFailAlloc_4230_, 4, v_r_4137_);
v___x_4229_ = v_reuseFailAlloc_4230_;
goto v_reusejp_4228_;
}
v_reusejp_4228_:
{
return v___x_4229_;
}
}
}
else
{
if (!lean_is_scalar(v_r_4137_))
{
lean_object* v_l_4231_; 
v_l_4231_ = lean_ctor_get(v_r_4137_, 3);
lean_inc(v_l_4231_);
if (!lean_is_scalar(v_l_4231_))
{
lean_object* v_r_4232_; 
v_r_4232_ = lean_ctor_get(v_r_4137_, 4);
lean_inc(v_r_4232_);
if (!lean_is_scalar(v_r_4232_))
{
lean_object* v_size_4233_; lean_object* v_k_4234_; lean_object* v_v_4235_; lean_object* v___x_4237_; uint8_t v_isShared_4238_; uint8_t v_isSharedCheck_4249_; 
v_size_4233_ = lean_ctor_get(v_r_4137_, 0);
v_k_4234_ = lean_ctor_get(v_r_4137_, 1);
v_v_4235_ = lean_ctor_get(v_r_4137_, 2);
v_isSharedCheck_4249_ = !lean_is_exclusive(v_r_4137_);
if (v_isSharedCheck_4249_ == 0)
{
lean_object* v_unused_4250_; lean_object* v_unused_4251_; 
v_unused_4250_ = lean_ctor_get(v_r_4137_, 4);
lean_dec(v_unused_4250_);
v_unused_4251_ = lean_ctor_get(v_r_4137_, 3);
lean_dec(v_unused_4251_);
v___x_4237_ = v_r_4137_;
v_isShared_4238_ = v_isSharedCheck_4249_;
goto v_resetjp_4236_;
}
else
{
lean_inc(v_v_4235_);
lean_inc(v_k_4234_);
lean_inc(v_size_4233_);
lean_dec(v_r_4137_);
v___x_4237_ = lean_box(0);
v_isShared_4238_ = v_isSharedCheck_4249_;
goto v_resetjp_4236_;
}
v_resetjp_4236_:
{
lean_object* v_size_4239_; lean_object* v___x_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4244_; 
v_size_4239_ = lean_ctor_get(v_l_4231_, 0);
v___x_4240_ = lean_unsigned_to_nat(1u);
v___x_4241_ = lean_nat_add(v___x_4240_, v_size_4233_);
lean_dec(v_size_4233_);
v___x_4242_ = lean_nat_add(v___x_4240_, v_size_4239_);
if (v_isShared_4238_ == 0)
{
lean_ctor_set(v___x_4237_, 4, v_l_4231_);
lean_ctor_set(v___x_4237_, 3, v___x_4143_);
lean_ctor_set(v___x_4237_, 2, v_v_4135_);
lean_ctor_set(v___x_4237_, 1, v_k_4134_);
lean_ctor_set(v___x_4237_, 0, v___x_4242_);
v___x_4244_ = v___x_4237_;
goto v_reusejp_4243_;
}
else
{
lean_object* v_reuseFailAlloc_4248_; 
v_reuseFailAlloc_4248_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4248_, 0, v___x_4242_);
lean_ctor_set(v_reuseFailAlloc_4248_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4248_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4248_, 3, v___x_4143_);
lean_ctor_set(v_reuseFailAlloc_4248_, 4, v_l_4231_);
v___x_4244_ = v_reuseFailAlloc_4248_;
goto v_reusejp_4243_;
}
v_reusejp_4243_:
{
lean_object* v___x_4246_; 
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v_r_4232_);
lean_ctor_set(v___x_4139_, 3, v___x_4244_);
lean_ctor_set(v___x_4139_, 2, v_v_4235_);
lean_ctor_set(v___x_4139_, 1, v_k_4234_);
lean_ctor_set(v___x_4139_, 0, v___x_4241_);
v___x_4246_ = v___x_4139_;
goto v_reusejp_4245_;
}
else
{
lean_object* v_reuseFailAlloc_4247_; 
v_reuseFailAlloc_4247_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4247_, 0, v___x_4241_);
lean_ctor_set(v_reuseFailAlloc_4247_, 1, v_k_4234_);
lean_ctor_set(v_reuseFailAlloc_4247_, 2, v_v_4235_);
lean_ctor_set(v_reuseFailAlloc_4247_, 3, v___x_4244_);
lean_ctor_set(v_reuseFailAlloc_4247_, 4, v_r_4232_);
v___x_4246_ = v_reuseFailAlloc_4247_;
goto v_reusejp_4245_;
}
v_reusejp_4245_:
{
return v___x_4246_;
}
}
}
}
else
{
lean_object* v_k_4252_; lean_object* v_v_4253_; lean_object* v___x_4255_; uint8_t v_isShared_4256_; uint8_t v_isSharedCheck_4277_; 
v_k_4252_ = lean_ctor_get(v_r_4137_, 1);
v_v_4253_ = lean_ctor_get(v_r_4137_, 2);
v_isSharedCheck_4277_ = !lean_is_exclusive(v_r_4137_);
if (v_isSharedCheck_4277_ == 0)
{
lean_object* v_unused_4278_; lean_object* v_unused_4279_; lean_object* v_unused_4280_; 
v_unused_4278_ = lean_ctor_get(v_r_4137_, 4);
lean_dec(v_unused_4278_);
v_unused_4279_ = lean_ctor_get(v_r_4137_, 3);
lean_dec(v_unused_4279_);
v_unused_4280_ = lean_ctor_get(v_r_4137_, 0);
lean_dec(v_unused_4280_);
v___x_4255_ = v_r_4137_;
v_isShared_4256_ = v_isSharedCheck_4277_;
goto v_resetjp_4254_;
}
else
{
lean_inc(v_v_4253_);
lean_inc(v_k_4252_);
lean_dec(v_r_4137_);
v___x_4255_ = lean_box(0);
v_isShared_4256_ = v_isSharedCheck_4277_;
goto v_resetjp_4254_;
}
v_resetjp_4254_:
{
lean_object* v_k_4257_; lean_object* v_v_4258_; lean_object* v___x_4260_; uint8_t v_isShared_4261_; uint8_t v_isSharedCheck_4273_; 
v_k_4257_ = lean_ctor_get(v_l_4231_, 1);
v_v_4258_ = lean_ctor_get(v_l_4231_, 2);
v_isSharedCheck_4273_ = !lean_is_exclusive(v_l_4231_);
if (v_isSharedCheck_4273_ == 0)
{
lean_object* v_unused_4274_; lean_object* v_unused_4275_; lean_object* v_unused_4276_; 
v_unused_4274_ = lean_ctor_get(v_l_4231_, 4);
lean_dec(v_unused_4274_);
v_unused_4275_ = lean_ctor_get(v_l_4231_, 3);
lean_dec(v_unused_4275_);
v_unused_4276_ = lean_ctor_get(v_l_4231_, 0);
lean_dec(v_unused_4276_);
v___x_4260_ = v_l_4231_;
v_isShared_4261_ = v_isSharedCheck_4273_;
goto v_resetjp_4259_;
}
else
{
lean_inc(v_v_4258_);
lean_inc(v_k_4257_);
lean_dec(v_l_4231_);
v___x_4260_ = lean_box(0);
v_isShared_4261_ = v_isSharedCheck_4273_;
goto v_resetjp_4259_;
}
v_resetjp_4259_:
{
lean_object* v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4265_; 
v___x_4262_ = lean_unsigned_to_nat(3u);
v___x_4263_ = lean_unsigned_to_nat(1u);
if (v_isShared_4261_ == 0)
{
lean_ctor_set(v___x_4260_, 4, v_r_4232_);
lean_ctor_set(v___x_4260_, 3, v_r_4232_);
lean_ctor_set(v___x_4260_, 2, v_v_4135_);
lean_ctor_set(v___x_4260_, 1, v_k_4134_);
lean_ctor_set(v___x_4260_, 0, v___x_4263_);
v___x_4265_ = v___x_4260_;
goto v_reusejp_4264_;
}
else
{
lean_object* v_reuseFailAlloc_4272_; 
v_reuseFailAlloc_4272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4272_, 0, v___x_4263_);
lean_ctor_set(v_reuseFailAlloc_4272_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4272_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4272_, 3, v_r_4232_);
lean_ctor_set(v_reuseFailAlloc_4272_, 4, v_r_4232_);
v___x_4265_ = v_reuseFailAlloc_4272_;
goto v_reusejp_4264_;
}
v_reusejp_4264_:
{
lean_object* v___x_4267_; 
if (v_isShared_4256_ == 0)
{
lean_ctor_set(v___x_4255_, 3, v_r_4232_);
lean_ctor_set(v___x_4255_, 0, v___x_4263_);
v___x_4267_ = v___x_4255_;
goto v_reusejp_4266_;
}
else
{
lean_object* v_reuseFailAlloc_4271_; 
v_reuseFailAlloc_4271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4271_, 0, v___x_4263_);
lean_ctor_set(v_reuseFailAlloc_4271_, 1, v_k_4252_);
lean_ctor_set(v_reuseFailAlloc_4271_, 2, v_v_4253_);
lean_ctor_set(v_reuseFailAlloc_4271_, 3, v_r_4232_);
lean_ctor_set(v_reuseFailAlloc_4271_, 4, v_r_4232_);
v___x_4267_ = v_reuseFailAlloc_4271_;
goto v_reusejp_4266_;
}
v_reusejp_4266_:
{
lean_object* v___x_4269_; 
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v___x_4267_);
lean_ctor_set(v___x_4139_, 3, v___x_4265_);
lean_ctor_set(v___x_4139_, 2, v_v_4258_);
lean_ctor_set(v___x_4139_, 1, v_k_4257_);
lean_ctor_set(v___x_4139_, 0, v___x_4262_);
v___x_4269_ = v___x_4139_;
goto v_reusejp_4268_;
}
else
{
lean_object* v_reuseFailAlloc_4270_; 
v_reuseFailAlloc_4270_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4270_, 0, v___x_4262_);
lean_ctor_set(v_reuseFailAlloc_4270_, 1, v_k_4257_);
lean_ctor_set(v_reuseFailAlloc_4270_, 2, v_v_4258_);
lean_ctor_set(v_reuseFailAlloc_4270_, 3, v___x_4265_);
lean_ctor_set(v_reuseFailAlloc_4270_, 4, v___x_4267_);
v___x_4269_ = v_reuseFailAlloc_4270_;
goto v_reusejp_4268_;
}
v_reusejp_4268_:
{
return v___x_4269_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_4281_; 
v_r_4281_ = lean_ctor_get(v_r_4137_, 4);
lean_inc(v_r_4281_);
if (!lean_is_scalar(v_r_4281_))
{
lean_object* v_k_4282_; lean_object* v_v_4283_; lean_object* v___x_4285_; uint8_t v_isShared_4286_; uint8_t v_isSharedCheck_4295_; 
v_k_4282_ = lean_ctor_get(v_r_4137_, 1);
v_v_4283_ = lean_ctor_get(v_r_4137_, 2);
v_isSharedCheck_4295_ = !lean_is_exclusive(v_r_4137_);
if (v_isSharedCheck_4295_ == 0)
{
lean_object* v_unused_4296_; lean_object* v_unused_4297_; lean_object* v_unused_4298_; 
v_unused_4296_ = lean_ctor_get(v_r_4137_, 4);
lean_dec(v_unused_4296_);
v_unused_4297_ = lean_ctor_get(v_r_4137_, 3);
lean_dec(v_unused_4297_);
v_unused_4298_ = lean_ctor_get(v_r_4137_, 0);
lean_dec(v_unused_4298_);
v___x_4285_ = v_r_4137_;
v_isShared_4286_ = v_isSharedCheck_4295_;
goto v_resetjp_4284_;
}
else
{
lean_inc(v_v_4283_);
lean_inc(v_k_4282_);
lean_dec(v_r_4137_);
v___x_4285_ = lean_box(0);
v_isShared_4286_ = v_isSharedCheck_4295_;
goto v_resetjp_4284_;
}
v_resetjp_4284_:
{
lean_object* v___x_4287_; lean_object* v___x_4288_; lean_object* v___x_4290_; 
v___x_4287_ = lean_unsigned_to_nat(3u);
v___x_4288_ = lean_unsigned_to_nat(1u);
if (v_isShared_4286_ == 0)
{
lean_ctor_set(v___x_4285_, 4, v_l_4231_);
lean_ctor_set(v___x_4285_, 2, v_v_4135_);
lean_ctor_set(v___x_4285_, 1, v_k_4134_);
lean_ctor_set(v___x_4285_, 0, v___x_4288_);
v___x_4290_ = v___x_4285_;
goto v_reusejp_4289_;
}
else
{
lean_object* v_reuseFailAlloc_4294_; 
v_reuseFailAlloc_4294_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4294_, 0, v___x_4288_);
lean_ctor_set(v_reuseFailAlloc_4294_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4294_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4294_, 3, v_l_4231_);
lean_ctor_set(v_reuseFailAlloc_4294_, 4, v_l_4231_);
v___x_4290_ = v_reuseFailAlloc_4294_;
goto v_reusejp_4289_;
}
v_reusejp_4289_:
{
lean_object* v___x_4292_; 
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v_r_4281_);
lean_ctor_set(v___x_4139_, 3, v___x_4290_);
lean_ctor_set(v___x_4139_, 2, v_v_4283_);
lean_ctor_set(v___x_4139_, 1, v_k_4282_);
lean_ctor_set(v___x_4139_, 0, v___x_4287_);
v___x_4292_ = v___x_4139_;
goto v_reusejp_4291_;
}
else
{
lean_object* v_reuseFailAlloc_4293_; 
v_reuseFailAlloc_4293_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4293_, 0, v___x_4287_);
lean_ctor_set(v_reuseFailAlloc_4293_, 1, v_k_4282_);
lean_ctor_set(v_reuseFailAlloc_4293_, 2, v_v_4283_);
lean_ctor_set(v_reuseFailAlloc_4293_, 3, v___x_4290_);
lean_ctor_set(v_reuseFailAlloc_4293_, 4, v_r_4281_);
v___x_4292_ = v_reuseFailAlloc_4293_;
goto v_reusejp_4291_;
}
v_reusejp_4291_:
{
return v___x_4292_;
}
}
}
}
else
{
lean_object* v___x_4299_; lean_object* v___x_4301_; 
v___x_4299_ = lean_unsigned_to_nat(2u);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 3, v_r_4281_);
lean_ctor_set(v___x_4139_, 0, v___x_4299_);
v___x_4301_ = v___x_4139_;
goto v_reusejp_4300_;
}
else
{
lean_object* v_reuseFailAlloc_4302_; 
v_reuseFailAlloc_4302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4302_, 0, v___x_4299_);
lean_ctor_set(v_reuseFailAlloc_4302_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4302_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4302_, 3, v_r_4281_);
lean_ctor_set(v_reuseFailAlloc_4302_, 4, v_r_4137_);
v___x_4301_ = v_reuseFailAlloc_4302_;
goto v_reusejp_4300_;
}
v_reusejp_4300_:
{
return v___x_4301_;
}
}
}
}
else
{
lean_object* v___x_4303_; lean_object* v___x_4305_; 
v___x_4303_ = lean_unsigned_to_nat(1u);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 3, v_r_4137_);
lean_ctor_set(v___x_4139_, 0, v___x_4303_);
v___x_4305_ = v___x_4139_;
goto v_reusejp_4304_;
}
else
{
lean_object* v_reuseFailAlloc_4306_; 
v_reuseFailAlloc_4306_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4306_, 0, v___x_4303_);
lean_ctor_set(v_reuseFailAlloc_4306_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4306_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4306_, 3, v_r_4137_);
lean_ctor_set(v_reuseFailAlloc_4306_, 4, v_r_4137_);
v___x_4305_ = v_reuseFailAlloc_4306_;
goto v_reusejp_4304_;
}
v_reusejp_4304_:
{
return v___x_4305_;
}
}
}
}
case 1:
{
lean_del_object(v___x_4139_);
lean_dec(v_v_4135_);
lean_dec(v_k_4134_);
lean_dec(v_k_4132_);
lean_dec_ref(v_cmp_4131_);
if (!lean_is_scalar(v_l_4136_))
{
if (!lean_is_scalar(v_r_4137_))
{
lean_object* v_size_4307_; lean_object* v_k_4308_; lean_object* v_v_4309_; lean_object* v_l_4310_; lean_object* v_r_4311_; lean_object* v_size_4312_; lean_object* v_k_4313_; lean_object* v_v_4314_; lean_object* v_l_4315_; lean_object* v_r_4316_; uint8_t v___x_4317_; 
v_size_4307_ = lean_ctor_get(v_l_4136_, 0);
v_k_4308_ = lean_ctor_get(v_l_4136_, 1);
v_v_4309_ = lean_ctor_get(v_l_4136_, 2);
v_l_4310_ = lean_ctor_get(v_l_4136_, 3);
v_r_4311_ = lean_ctor_get(v_l_4136_, 4);
lean_inc(v_r_4311_);
v_size_4312_ = lean_ctor_get(v_r_4137_, 0);
v_k_4313_ = lean_ctor_get(v_r_4137_, 1);
v_v_4314_ = lean_ctor_get(v_r_4137_, 2);
v_l_4315_ = lean_ctor_get(v_r_4137_, 3);
lean_inc(v_l_4315_);
v_r_4316_ = lean_ctor_get(v_r_4137_, 4);
v___x_4317_ = lean_nat_dec_lt(v_size_4307_, v_size_4312_);
if (v___x_4317_ == 0)
{
lean_object* v___x_4319_; uint8_t v_isShared_4320_; uint8_t v_isSharedCheck_4469_; 
lean_inc(v_l_4310_);
lean_inc(v_v_4309_);
lean_inc(v_k_4308_);
v_isSharedCheck_4469_ = !lean_is_exclusive(v_l_4136_);
if (v_isSharedCheck_4469_ == 0)
{
lean_object* v_unused_4470_; lean_object* v_unused_4471_; lean_object* v_unused_4472_; lean_object* v_unused_4473_; lean_object* v_unused_4474_; 
v_unused_4470_ = lean_ctor_get(v_l_4136_, 4);
lean_dec(v_unused_4470_);
v_unused_4471_ = lean_ctor_get(v_l_4136_, 3);
lean_dec(v_unused_4471_);
v_unused_4472_ = lean_ctor_get(v_l_4136_, 2);
lean_dec(v_unused_4472_);
v_unused_4473_ = lean_ctor_get(v_l_4136_, 1);
lean_dec(v_unused_4473_);
v_unused_4474_ = lean_ctor_get(v_l_4136_, 0);
lean_dec(v_unused_4474_);
v___x_4319_ = v_l_4136_;
v_isShared_4320_ = v_isSharedCheck_4469_;
goto v_resetjp_4318_;
}
else
{
lean_dec(v_l_4136_);
v___x_4319_ = lean_box(0);
v_isShared_4320_ = v_isSharedCheck_4469_;
goto v_resetjp_4318_;
}
v_resetjp_4318_:
{
lean_object* v_d_4321_; lean_object* v_tree_4322_; 
v_d_4321_ = l_Std_DTreeMap_Internal_Impl_maxView_x21___redArg(v_k_4308_, v_v_4309_, v_l_4310_, v_r_4311_);
v_tree_4322_ = lean_ctor_get(v_d_4321_, 2);
if (!lean_is_scalar(v_tree_4322_))
{
lean_object* v_k_4323_; lean_object* v_v_4324_; lean_object* v_size_4325_; lean_object* v___x_4326_; lean_object* v___x_4327_; uint8_t v___x_4328_; 
lean_inc_ref(v_tree_4322_);
v_k_4323_ = lean_ctor_get(v_d_4321_, 0);
lean_inc(v_k_4323_);
v_v_4324_ = lean_ctor_get(v_d_4321_, 1);
lean_inc(v_v_4324_);
lean_dec_ref(v_d_4321_);
v_size_4325_ = lean_ctor_get(v_tree_4322_, 0);
v___x_4326_ = lean_unsigned_to_nat(3u);
v___x_4327_ = lean_nat_mul(v___x_4326_, v_size_4325_);
v___x_4328_ = lean_nat_dec_lt(v___x_4327_, v_size_4312_);
lean_dec(v___x_4327_);
if (v___x_4328_ == 0)
{
lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4331_; lean_object* v___x_4333_; 
lean_dec(v_l_4315_);
v___x_4329_ = lean_unsigned_to_nat(1u);
v___x_4330_ = lean_nat_add(v___x_4329_, v_size_4325_);
v___x_4331_ = lean_nat_add(v___x_4330_, v_size_4312_);
lean_dec(v___x_4330_);
if (v_isShared_4320_ == 0)
{
lean_ctor_set(v___x_4319_, 4, v_r_4137_);
lean_ctor_set(v___x_4319_, 3, v_tree_4322_);
lean_ctor_set(v___x_4319_, 2, v_v_4324_);
lean_ctor_set(v___x_4319_, 1, v_k_4323_);
lean_ctor_set(v___x_4319_, 0, v___x_4331_);
v___x_4333_ = v___x_4319_;
goto v_reusejp_4332_;
}
else
{
lean_object* v_reuseFailAlloc_4334_; 
v_reuseFailAlloc_4334_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4334_, 0, v___x_4331_);
lean_ctor_set(v_reuseFailAlloc_4334_, 1, v_k_4323_);
lean_ctor_set(v_reuseFailAlloc_4334_, 2, v_v_4324_);
lean_ctor_set(v_reuseFailAlloc_4334_, 3, v_tree_4322_);
lean_ctor_set(v_reuseFailAlloc_4334_, 4, v_r_4137_);
v___x_4333_ = v_reuseFailAlloc_4334_;
goto v_reusejp_4332_;
}
v_reusejp_4332_:
{
return v___x_4333_;
}
}
else
{
lean_object* v___x_4336_; uint8_t v_isShared_4337_; uint8_t v_isSharedCheck_4395_; 
lean_inc(v_r_4316_);
lean_inc(v_v_4314_);
lean_inc(v_k_4313_);
lean_inc(v_size_4312_);
v_isSharedCheck_4395_ = !lean_is_exclusive(v_r_4137_);
if (v_isSharedCheck_4395_ == 0)
{
lean_object* v_unused_4396_; lean_object* v_unused_4397_; lean_object* v_unused_4398_; lean_object* v_unused_4399_; lean_object* v_unused_4400_; 
v_unused_4396_ = lean_ctor_get(v_r_4137_, 4);
lean_dec(v_unused_4396_);
v_unused_4397_ = lean_ctor_get(v_r_4137_, 3);
lean_dec(v_unused_4397_);
v_unused_4398_ = lean_ctor_get(v_r_4137_, 2);
lean_dec(v_unused_4398_);
v_unused_4399_ = lean_ctor_get(v_r_4137_, 1);
lean_dec(v_unused_4399_);
v_unused_4400_ = lean_ctor_get(v_r_4137_, 0);
lean_dec(v_unused_4400_);
v___x_4336_ = v_r_4137_;
v_isShared_4337_ = v_isSharedCheck_4395_;
goto v_resetjp_4335_;
}
else
{
lean_dec(v_r_4137_);
v___x_4336_ = lean_box(0);
v_isShared_4337_ = v_isSharedCheck_4395_;
goto v_resetjp_4335_;
}
v_resetjp_4335_:
{
if (!lean_is_scalar(v_l_4315_))
{
if (!lean_is_scalar(v_r_4316_))
{
lean_object* v_size_4338_; lean_object* v_k_4339_; lean_object* v_v_4340_; lean_object* v_l_4341_; lean_object* v_r_4342_; lean_object* v_size_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; uint8_t v___x_4346_; 
v_size_4338_ = lean_ctor_get(v_l_4315_, 0);
v_k_4339_ = lean_ctor_get(v_l_4315_, 1);
v_v_4340_ = lean_ctor_get(v_l_4315_, 2);
v_l_4341_ = lean_ctor_get(v_l_4315_, 3);
v_r_4342_ = lean_ctor_get(v_l_4315_, 4);
v_size_4343_ = lean_ctor_get(v_r_4316_, 0);
v___x_4344_ = lean_unsigned_to_nat(2u);
v___x_4345_ = lean_nat_mul(v___x_4344_, v_size_4343_);
v___x_4346_ = lean_nat_dec_lt(v_size_4338_, v___x_4345_);
lean_dec(v___x_4345_);
if (v___x_4346_ == 0)
{
lean_object* v___x_4348_; uint8_t v_isShared_4349_; uint8_t v_isSharedCheck_4375_; 
lean_inc(v_r_4342_);
lean_inc(v_l_4341_);
lean_inc(v_v_4340_);
lean_inc(v_k_4339_);
v_isSharedCheck_4375_ = !lean_is_exclusive(v_l_4315_);
if (v_isSharedCheck_4375_ == 0)
{
lean_object* v_unused_4376_; lean_object* v_unused_4377_; lean_object* v_unused_4378_; lean_object* v_unused_4379_; lean_object* v_unused_4380_; 
v_unused_4376_ = lean_ctor_get(v_l_4315_, 4);
lean_dec(v_unused_4376_);
v_unused_4377_ = lean_ctor_get(v_l_4315_, 3);
lean_dec(v_unused_4377_);
v_unused_4378_ = lean_ctor_get(v_l_4315_, 2);
lean_dec(v_unused_4378_);
v_unused_4379_ = lean_ctor_get(v_l_4315_, 1);
lean_dec(v_unused_4379_);
v_unused_4380_ = lean_ctor_get(v_l_4315_, 0);
lean_dec(v_unused_4380_);
v___x_4348_ = v_l_4315_;
v_isShared_4349_ = v_isSharedCheck_4375_;
goto v_resetjp_4347_;
}
else
{
lean_dec(v_l_4315_);
v___x_4348_ = lean_box(0);
v_isShared_4349_ = v_isSharedCheck_4375_;
goto v_resetjp_4347_;
}
v_resetjp_4347_:
{
lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___y_4354_; lean_object* v___y_4355_; lean_object* v___y_4356_; lean_object* v___y_4365_; 
v___x_4350_ = lean_unsigned_to_nat(1u);
v___x_4351_ = lean_nat_add(v___x_4350_, v_size_4325_);
v___x_4352_ = lean_nat_add(v___x_4351_, v_size_4312_);
lean_dec(v_size_4312_);
if (!lean_is_scalar(v_l_4341_))
{
lean_object* v_size_4373_; 
v_size_4373_ = lean_ctor_get(v_l_4341_, 0);
lean_inc(v_size_4373_);
v___y_4365_ = v_size_4373_;
goto v___jp_4364_;
}
else
{
lean_object* v___x_4374_; 
v___x_4374_ = lean_unsigned_to_nat(0u);
v___y_4365_ = v___x_4374_;
goto v___jp_4364_;
}
v___jp_4353_:
{
lean_object* v___x_4357_; lean_object* v___x_4359_; 
v___x_4357_ = lean_nat_add(v___y_4354_, v___y_4356_);
lean_dec(v___y_4356_);
lean_dec(v___y_4354_);
if (v_isShared_4349_ == 0)
{
lean_ctor_set(v___x_4348_, 4, v_r_4316_);
lean_ctor_set(v___x_4348_, 3, v_r_4342_);
lean_ctor_set(v___x_4348_, 2, v_v_4314_);
lean_ctor_set(v___x_4348_, 1, v_k_4313_);
lean_ctor_set(v___x_4348_, 0, v___x_4357_);
v___x_4359_ = v___x_4348_;
goto v_reusejp_4358_;
}
else
{
lean_object* v_reuseFailAlloc_4363_; 
v_reuseFailAlloc_4363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4363_, 0, v___x_4357_);
lean_ctor_set(v_reuseFailAlloc_4363_, 1, v_k_4313_);
lean_ctor_set(v_reuseFailAlloc_4363_, 2, v_v_4314_);
lean_ctor_set(v_reuseFailAlloc_4363_, 3, v_r_4342_);
lean_ctor_set(v_reuseFailAlloc_4363_, 4, v_r_4316_);
v___x_4359_ = v_reuseFailAlloc_4363_;
goto v_reusejp_4358_;
}
v_reusejp_4358_:
{
lean_object* v___x_4361_; 
if (v_isShared_4337_ == 0)
{
lean_ctor_set(v___x_4336_, 4, v___x_4359_);
lean_ctor_set(v___x_4336_, 3, v___y_4355_);
lean_ctor_set(v___x_4336_, 2, v_v_4340_);
lean_ctor_set(v___x_4336_, 1, v_k_4339_);
lean_ctor_set(v___x_4336_, 0, v___x_4352_);
v___x_4361_ = v___x_4336_;
goto v_reusejp_4360_;
}
else
{
lean_object* v_reuseFailAlloc_4362_; 
v_reuseFailAlloc_4362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4362_, 0, v___x_4352_);
lean_ctor_set(v_reuseFailAlloc_4362_, 1, v_k_4339_);
lean_ctor_set(v_reuseFailAlloc_4362_, 2, v_v_4340_);
lean_ctor_set(v_reuseFailAlloc_4362_, 3, v___y_4355_);
lean_ctor_set(v_reuseFailAlloc_4362_, 4, v___x_4359_);
v___x_4361_ = v_reuseFailAlloc_4362_;
goto v_reusejp_4360_;
}
v_reusejp_4360_:
{
return v___x_4361_;
}
}
}
v___jp_4364_:
{
lean_object* v___x_4366_; lean_object* v___x_4368_; 
v___x_4366_ = lean_nat_add(v___x_4351_, v___y_4365_);
lean_dec(v___y_4365_);
lean_dec(v___x_4351_);
if (v_isShared_4320_ == 0)
{
lean_ctor_set(v___x_4319_, 4, v_l_4341_);
lean_ctor_set(v___x_4319_, 3, v_tree_4322_);
lean_ctor_set(v___x_4319_, 2, v_v_4324_);
lean_ctor_set(v___x_4319_, 1, v_k_4323_);
lean_ctor_set(v___x_4319_, 0, v___x_4366_);
v___x_4368_ = v___x_4319_;
goto v_reusejp_4367_;
}
else
{
lean_object* v_reuseFailAlloc_4372_; 
v_reuseFailAlloc_4372_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4372_, 0, v___x_4366_);
lean_ctor_set(v_reuseFailAlloc_4372_, 1, v_k_4323_);
lean_ctor_set(v_reuseFailAlloc_4372_, 2, v_v_4324_);
lean_ctor_set(v_reuseFailAlloc_4372_, 3, v_tree_4322_);
lean_ctor_set(v_reuseFailAlloc_4372_, 4, v_l_4341_);
v___x_4368_ = v_reuseFailAlloc_4372_;
goto v_reusejp_4367_;
}
v_reusejp_4367_:
{
lean_object* v___x_4369_; 
v___x_4369_ = lean_nat_add(v___x_4350_, v_size_4343_);
if (!lean_is_scalar(v_r_4342_))
{
lean_object* v_size_4370_; 
v_size_4370_ = lean_ctor_get(v_r_4342_, 0);
lean_inc(v_size_4370_);
v___y_4354_ = v___x_4369_;
v___y_4355_ = v___x_4368_;
v___y_4356_ = v_size_4370_;
goto v___jp_4353_;
}
else
{
lean_object* v___x_4371_; 
v___x_4371_ = lean_unsigned_to_nat(0u);
v___y_4354_ = v___x_4369_;
v___y_4355_ = v___x_4368_;
v___y_4356_ = v___x_4371_;
goto v___jp_4353_;
}
}
}
}
}
else
{
lean_object* v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; lean_object* v___x_4384_; lean_object* v___x_4386_; 
v___x_4381_ = lean_unsigned_to_nat(1u);
v___x_4382_ = lean_nat_add(v___x_4381_, v_size_4325_);
v___x_4383_ = lean_nat_add(v___x_4382_, v_size_4312_);
lean_dec(v_size_4312_);
v___x_4384_ = lean_nat_add(v___x_4382_, v_size_4338_);
lean_dec(v___x_4382_);
if (v_isShared_4337_ == 0)
{
lean_ctor_set(v___x_4336_, 4, v_l_4315_);
lean_ctor_set(v___x_4336_, 3, v_tree_4322_);
lean_ctor_set(v___x_4336_, 2, v_v_4324_);
lean_ctor_set(v___x_4336_, 1, v_k_4323_);
lean_ctor_set(v___x_4336_, 0, v___x_4384_);
v___x_4386_ = v___x_4336_;
goto v_reusejp_4385_;
}
else
{
lean_object* v_reuseFailAlloc_4390_; 
v_reuseFailAlloc_4390_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4390_, 0, v___x_4384_);
lean_ctor_set(v_reuseFailAlloc_4390_, 1, v_k_4323_);
lean_ctor_set(v_reuseFailAlloc_4390_, 2, v_v_4324_);
lean_ctor_set(v_reuseFailAlloc_4390_, 3, v_tree_4322_);
lean_ctor_set(v_reuseFailAlloc_4390_, 4, v_l_4315_);
v___x_4386_ = v_reuseFailAlloc_4390_;
goto v_reusejp_4385_;
}
v_reusejp_4385_:
{
lean_object* v___x_4388_; 
if (v_isShared_4320_ == 0)
{
lean_ctor_set(v___x_4319_, 4, v_r_4316_);
lean_ctor_set(v___x_4319_, 3, v___x_4386_);
lean_ctor_set(v___x_4319_, 2, v_v_4314_);
lean_ctor_set(v___x_4319_, 1, v_k_4313_);
lean_ctor_set(v___x_4319_, 0, v___x_4383_);
v___x_4388_ = v___x_4319_;
goto v_reusejp_4387_;
}
else
{
lean_object* v_reuseFailAlloc_4389_; 
v_reuseFailAlloc_4389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4389_, 0, v___x_4383_);
lean_ctor_set(v_reuseFailAlloc_4389_, 1, v_k_4313_);
lean_ctor_set(v_reuseFailAlloc_4389_, 2, v_v_4314_);
lean_ctor_set(v_reuseFailAlloc_4389_, 3, v___x_4386_);
lean_ctor_set(v_reuseFailAlloc_4389_, 4, v_r_4316_);
v___x_4388_ = v_reuseFailAlloc_4389_;
goto v_reusejp_4387_;
}
v_reusejp_4387_:
{
return v___x_4388_;
}
}
}
}
else
{
lean_object* v___x_4391_; lean_object* v___x_4392_; 
lean_dec_ref_known(v_l_4315_, 5);
lean_del_object(v___x_4336_);
lean_dec(v_v_4324_);
lean_dec_ref_known(v_tree_4322_, 5);
lean_dec(v_k_4323_);
lean_del_object(v___x_4319_);
lean_dec(v_v_4314_);
lean_dec(v_k_4313_);
lean_dec(v_size_4312_);
v___x_4391_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__7);
v___x_4392_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_4391_);
return v___x_4392_;
}
}
else
{
lean_object* v___x_4393_; lean_object* v___x_4394_; 
lean_del_object(v___x_4336_);
lean_dec(v_v_4324_);
lean_dec(v_k_4323_);
lean_dec_ref_known(v_tree_4322_, 5);
lean_del_object(v___x_4319_);
lean_dec(v_r_4316_);
lean_dec(v_v_4314_);
lean_dec(v_k_4313_);
lean_dec(v_size_4312_);
v___x_4393_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__8);
v___x_4394_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_4393_);
return v___x_4394_;
}
}
}
}
else
{
lean_inc(v_r_4316_);
if (!lean_is_scalar(v_l_4315_))
{
lean_object* v___x_4402_; uint8_t v_isShared_4403_; uint8_t v_isSharedCheck_4438_; 
lean_inc(v_v_4314_);
lean_inc(v_k_4313_);
lean_inc(v_size_4312_);
v_isSharedCheck_4438_ = !lean_is_exclusive(v_r_4137_);
if (v_isSharedCheck_4438_ == 0)
{
lean_object* v_unused_4439_; lean_object* v_unused_4440_; lean_object* v_unused_4441_; lean_object* v_unused_4442_; lean_object* v_unused_4443_; 
v_unused_4439_ = lean_ctor_get(v_r_4137_, 4);
lean_dec(v_unused_4439_);
v_unused_4440_ = lean_ctor_get(v_r_4137_, 3);
lean_dec(v_unused_4440_);
v_unused_4441_ = lean_ctor_get(v_r_4137_, 2);
lean_dec(v_unused_4441_);
v_unused_4442_ = lean_ctor_get(v_r_4137_, 1);
lean_dec(v_unused_4442_);
v_unused_4443_ = lean_ctor_get(v_r_4137_, 0);
lean_dec(v_unused_4443_);
v___x_4402_ = v_r_4137_;
v_isShared_4403_ = v_isSharedCheck_4438_;
goto v_resetjp_4401_;
}
else
{
lean_dec(v_r_4137_);
v___x_4402_ = lean_box(0);
v_isShared_4403_ = v_isSharedCheck_4438_;
goto v_resetjp_4401_;
}
v_resetjp_4401_:
{
if (!lean_is_scalar(v_r_4316_))
{
lean_object* v_k_4404_; lean_object* v_v_4405_; lean_object* v_size_4406_; lean_object* v___x_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4411_; 
lean_inc(v_tree_4322_);
v_k_4404_ = lean_ctor_get(v_d_4321_, 0);
lean_inc(v_k_4404_);
v_v_4405_ = lean_ctor_get(v_d_4321_, 1);
lean_inc(v_v_4405_);
lean_dec_ref(v_d_4321_);
v_size_4406_ = lean_ctor_get(v_l_4315_, 0);
v___x_4407_ = lean_unsigned_to_nat(1u);
v___x_4408_ = lean_nat_add(v___x_4407_, v_size_4312_);
lean_dec(v_size_4312_);
v___x_4409_ = lean_nat_add(v___x_4407_, v_size_4406_);
if (v_isShared_4403_ == 0)
{
lean_ctor_set(v___x_4402_, 4, v_l_4315_);
lean_ctor_set(v___x_4402_, 3, v_tree_4322_);
lean_ctor_set(v___x_4402_, 2, v_v_4405_);
lean_ctor_set(v___x_4402_, 1, v_k_4404_);
lean_ctor_set(v___x_4402_, 0, v___x_4409_);
v___x_4411_ = v___x_4402_;
goto v_reusejp_4410_;
}
else
{
lean_object* v_reuseFailAlloc_4415_; 
v_reuseFailAlloc_4415_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4415_, 0, v___x_4409_);
lean_ctor_set(v_reuseFailAlloc_4415_, 1, v_k_4404_);
lean_ctor_set(v_reuseFailAlloc_4415_, 2, v_v_4405_);
lean_ctor_set(v_reuseFailAlloc_4415_, 3, v_tree_4322_);
lean_ctor_set(v_reuseFailAlloc_4415_, 4, v_l_4315_);
v___x_4411_ = v_reuseFailAlloc_4415_;
goto v_reusejp_4410_;
}
v_reusejp_4410_:
{
lean_object* v___x_4413_; 
if (v_isShared_4320_ == 0)
{
lean_ctor_set(v___x_4319_, 4, v_r_4316_);
lean_ctor_set(v___x_4319_, 3, v___x_4411_);
lean_ctor_set(v___x_4319_, 2, v_v_4314_);
lean_ctor_set(v___x_4319_, 1, v_k_4313_);
lean_ctor_set(v___x_4319_, 0, v___x_4408_);
v___x_4413_ = v___x_4319_;
goto v_reusejp_4412_;
}
else
{
lean_object* v_reuseFailAlloc_4414_; 
v_reuseFailAlloc_4414_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4414_, 0, v___x_4408_);
lean_ctor_set(v_reuseFailAlloc_4414_, 1, v_k_4313_);
lean_ctor_set(v_reuseFailAlloc_4414_, 2, v_v_4314_);
lean_ctor_set(v_reuseFailAlloc_4414_, 3, v___x_4411_);
lean_ctor_set(v_reuseFailAlloc_4414_, 4, v_r_4316_);
v___x_4413_ = v_reuseFailAlloc_4414_;
goto v_reusejp_4412_;
}
v_reusejp_4412_:
{
return v___x_4413_;
}
}
}
else
{
lean_object* v_k_4416_; lean_object* v_v_4417_; lean_object* v_k_4418_; lean_object* v_v_4419_; lean_object* v___x_4421_; uint8_t v_isShared_4422_; uint8_t v_isSharedCheck_4434_; 
lean_dec(v_size_4312_);
v_k_4416_ = lean_ctor_get(v_d_4321_, 0);
lean_inc(v_k_4416_);
v_v_4417_ = lean_ctor_get(v_d_4321_, 1);
lean_inc(v_v_4417_);
lean_dec_ref(v_d_4321_);
v_k_4418_ = lean_ctor_get(v_l_4315_, 1);
v_v_4419_ = lean_ctor_get(v_l_4315_, 2);
v_isSharedCheck_4434_ = !lean_is_exclusive(v_l_4315_);
if (v_isSharedCheck_4434_ == 0)
{
lean_object* v_unused_4435_; lean_object* v_unused_4436_; lean_object* v_unused_4437_; 
v_unused_4435_ = lean_ctor_get(v_l_4315_, 4);
lean_dec(v_unused_4435_);
v_unused_4436_ = lean_ctor_get(v_l_4315_, 3);
lean_dec(v_unused_4436_);
v_unused_4437_ = lean_ctor_get(v_l_4315_, 0);
lean_dec(v_unused_4437_);
v___x_4421_ = v_l_4315_;
v_isShared_4422_ = v_isSharedCheck_4434_;
goto v_resetjp_4420_;
}
else
{
lean_inc(v_v_4419_);
lean_inc(v_k_4418_);
lean_dec(v_l_4315_);
v___x_4421_ = lean_box(0);
v_isShared_4422_ = v_isSharedCheck_4434_;
goto v_resetjp_4420_;
}
v_resetjp_4420_:
{
lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4426_; 
v___x_4423_ = lean_unsigned_to_nat(3u);
v___x_4424_ = lean_unsigned_to_nat(1u);
if (v_isShared_4422_ == 0)
{
lean_ctor_set(v___x_4421_, 4, v_r_4316_);
lean_ctor_set(v___x_4421_, 3, v_r_4316_);
lean_ctor_set(v___x_4421_, 2, v_v_4417_);
lean_ctor_set(v___x_4421_, 1, v_k_4416_);
lean_ctor_set(v___x_4421_, 0, v___x_4424_);
v___x_4426_ = v___x_4421_;
goto v_reusejp_4425_;
}
else
{
lean_object* v_reuseFailAlloc_4433_; 
v_reuseFailAlloc_4433_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4433_, 0, v___x_4424_);
lean_ctor_set(v_reuseFailAlloc_4433_, 1, v_k_4416_);
lean_ctor_set(v_reuseFailAlloc_4433_, 2, v_v_4417_);
lean_ctor_set(v_reuseFailAlloc_4433_, 3, v_r_4316_);
lean_ctor_set(v_reuseFailAlloc_4433_, 4, v_r_4316_);
v___x_4426_ = v_reuseFailAlloc_4433_;
goto v_reusejp_4425_;
}
v_reusejp_4425_:
{
lean_object* v___x_4428_; 
if (v_isShared_4403_ == 0)
{
lean_ctor_set(v___x_4402_, 3, v_r_4316_);
lean_ctor_set(v___x_4402_, 0, v___x_4424_);
v___x_4428_ = v___x_4402_;
goto v_reusejp_4427_;
}
else
{
lean_object* v_reuseFailAlloc_4432_; 
v_reuseFailAlloc_4432_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4432_, 0, v___x_4424_);
lean_ctor_set(v_reuseFailAlloc_4432_, 1, v_k_4313_);
lean_ctor_set(v_reuseFailAlloc_4432_, 2, v_v_4314_);
lean_ctor_set(v_reuseFailAlloc_4432_, 3, v_r_4316_);
lean_ctor_set(v_reuseFailAlloc_4432_, 4, v_r_4316_);
v___x_4428_ = v_reuseFailAlloc_4432_;
goto v_reusejp_4427_;
}
v_reusejp_4427_:
{
lean_object* v___x_4430_; 
if (v_isShared_4320_ == 0)
{
lean_ctor_set(v___x_4319_, 4, v___x_4428_);
lean_ctor_set(v___x_4319_, 3, v___x_4426_);
lean_ctor_set(v___x_4319_, 2, v_v_4419_);
lean_ctor_set(v___x_4319_, 1, v_k_4418_);
lean_ctor_set(v___x_4319_, 0, v___x_4423_);
v___x_4430_ = v___x_4319_;
goto v_reusejp_4429_;
}
else
{
lean_object* v_reuseFailAlloc_4431_; 
v_reuseFailAlloc_4431_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4431_, 0, v___x_4423_);
lean_ctor_set(v_reuseFailAlloc_4431_, 1, v_k_4418_);
lean_ctor_set(v_reuseFailAlloc_4431_, 2, v_v_4419_);
lean_ctor_set(v_reuseFailAlloc_4431_, 3, v___x_4426_);
lean_ctor_set(v_reuseFailAlloc_4431_, 4, v___x_4428_);
v___x_4430_ = v_reuseFailAlloc_4431_;
goto v_reusejp_4429_;
}
v_reusejp_4429_:
{
return v___x_4430_;
}
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_4316_))
{
lean_object* v___x_4445_; uint8_t v_isShared_4446_; uint8_t v_isSharedCheck_4457_; 
lean_inc(v_v_4314_);
lean_inc(v_k_4313_);
v_isSharedCheck_4457_ = !lean_is_exclusive(v_r_4137_);
if (v_isSharedCheck_4457_ == 0)
{
lean_object* v_unused_4458_; lean_object* v_unused_4459_; lean_object* v_unused_4460_; lean_object* v_unused_4461_; lean_object* v_unused_4462_; 
v_unused_4458_ = lean_ctor_get(v_r_4137_, 4);
lean_dec(v_unused_4458_);
v_unused_4459_ = lean_ctor_get(v_r_4137_, 3);
lean_dec(v_unused_4459_);
v_unused_4460_ = lean_ctor_get(v_r_4137_, 2);
lean_dec(v_unused_4460_);
v_unused_4461_ = lean_ctor_get(v_r_4137_, 1);
lean_dec(v_unused_4461_);
v_unused_4462_ = lean_ctor_get(v_r_4137_, 0);
lean_dec(v_unused_4462_);
v___x_4445_ = v_r_4137_;
v_isShared_4446_ = v_isSharedCheck_4457_;
goto v_resetjp_4444_;
}
else
{
lean_dec(v_r_4137_);
v___x_4445_ = lean_box(0);
v_isShared_4446_ = v_isSharedCheck_4457_;
goto v_resetjp_4444_;
}
v_resetjp_4444_:
{
lean_object* v_k_4447_; lean_object* v_v_4448_; lean_object* v___x_4449_; lean_object* v___x_4450_; lean_object* v___x_4452_; 
v_k_4447_ = lean_ctor_get(v_d_4321_, 0);
lean_inc(v_k_4447_);
v_v_4448_ = lean_ctor_get(v_d_4321_, 1);
lean_inc(v_v_4448_);
lean_dec_ref(v_d_4321_);
v___x_4449_ = lean_unsigned_to_nat(3u);
v___x_4450_ = lean_unsigned_to_nat(1u);
if (v_isShared_4446_ == 0)
{
lean_ctor_set(v___x_4445_, 4, v_l_4315_);
lean_ctor_set(v___x_4445_, 2, v_v_4448_);
lean_ctor_set(v___x_4445_, 1, v_k_4447_);
lean_ctor_set(v___x_4445_, 0, v___x_4450_);
v___x_4452_ = v___x_4445_;
goto v_reusejp_4451_;
}
else
{
lean_object* v_reuseFailAlloc_4456_; 
v_reuseFailAlloc_4456_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4456_, 0, v___x_4450_);
lean_ctor_set(v_reuseFailAlloc_4456_, 1, v_k_4447_);
lean_ctor_set(v_reuseFailAlloc_4456_, 2, v_v_4448_);
lean_ctor_set(v_reuseFailAlloc_4456_, 3, v_l_4315_);
lean_ctor_set(v_reuseFailAlloc_4456_, 4, v_l_4315_);
v___x_4452_ = v_reuseFailAlloc_4456_;
goto v_reusejp_4451_;
}
v_reusejp_4451_:
{
lean_object* v___x_4454_; 
if (v_isShared_4320_ == 0)
{
lean_ctor_set(v___x_4319_, 4, v_r_4316_);
lean_ctor_set(v___x_4319_, 3, v___x_4452_);
lean_ctor_set(v___x_4319_, 2, v_v_4314_);
lean_ctor_set(v___x_4319_, 1, v_k_4313_);
lean_ctor_set(v___x_4319_, 0, v___x_4449_);
v___x_4454_ = v___x_4319_;
goto v_reusejp_4453_;
}
else
{
lean_object* v_reuseFailAlloc_4455_; 
v_reuseFailAlloc_4455_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4455_, 0, v___x_4449_);
lean_ctor_set(v_reuseFailAlloc_4455_, 1, v_k_4313_);
lean_ctor_set(v_reuseFailAlloc_4455_, 2, v_v_4314_);
lean_ctor_set(v_reuseFailAlloc_4455_, 3, v___x_4452_);
lean_ctor_set(v_reuseFailAlloc_4455_, 4, v_r_4316_);
v___x_4454_ = v_reuseFailAlloc_4455_;
goto v_reusejp_4453_;
}
v_reusejp_4453_:
{
return v___x_4454_;
}
}
}
}
else
{
lean_object* v_k_4463_; lean_object* v_v_4464_; lean_object* v___x_4465_; lean_object* v___x_4467_; 
v_k_4463_ = lean_ctor_get(v_d_4321_, 0);
lean_inc(v_k_4463_);
v_v_4464_ = lean_ctor_get(v_d_4321_, 1);
lean_inc(v_v_4464_);
lean_dec_ref(v_d_4321_);
v___x_4465_ = lean_unsigned_to_nat(2u);
if (v_isShared_4320_ == 0)
{
lean_ctor_set(v___x_4319_, 4, v_r_4137_);
lean_ctor_set(v___x_4319_, 3, v_r_4316_);
lean_ctor_set(v___x_4319_, 2, v_v_4464_);
lean_ctor_set(v___x_4319_, 1, v_k_4463_);
lean_ctor_set(v___x_4319_, 0, v___x_4465_);
v___x_4467_ = v___x_4319_;
goto v_reusejp_4466_;
}
else
{
lean_object* v_reuseFailAlloc_4468_; 
v_reuseFailAlloc_4468_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4468_, 0, v___x_4465_);
lean_ctor_set(v_reuseFailAlloc_4468_, 1, v_k_4463_);
lean_ctor_set(v_reuseFailAlloc_4468_, 2, v_v_4464_);
lean_ctor_set(v_reuseFailAlloc_4468_, 3, v_r_4316_);
lean_ctor_set(v_reuseFailAlloc_4468_, 4, v_r_4137_);
v___x_4467_ = v_reuseFailAlloc_4468_;
goto v_reusejp_4466_;
}
v_reusejp_4466_:
{
return v___x_4467_;
}
}
}
}
}
}
else
{
lean_object* v___x_4476_; uint8_t v_isShared_4477_; uint8_t v_isSharedCheck_4628_; 
lean_inc(v_r_4316_);
lean_inc(v_v_4314_);
lean_inc(v_k_4313_);
v_isSharedCheck_4628_ = !lean_is_exclusive(v_r_4137_);
if (v_isSharedCheck_4628_ == 0)
{
lean_object* v_unused_4629_; lean_object* v_unused_4630_; lean_object* v_unused_4631_; lean_object* v_unused_4632_; lean_object* v_unused_4633_; 
v_unused_4629_ = lean_ctor_get(v_r_4137_, 4);
lean_dec(v_unused_4629_);
v_unused_4630_ = lean_ctor_get(v_r_4137_, 3);
lean_dec(v_unused_4630_);
v_unused_4631_ = lean_ctor_get(v_r_4137_, 2);
lean_dec(v_unused_4631_);
v_unused_4632_ = lean_ctor_get(v_r_4137_, 1);
lean_dec(v_unused_4632_);
v_unused_4633_ = lean_ctor_get(v_r_4137_, 0);
lean_dec(v_unused_4633_);
v___x_4476_ = v_r_4137_;
v_isShared_4477_ = v_isSharedCheck_4628_;
goto v_resetjp_4475_;
}
else
{
lean_dec(v_r_4137_);
v___x_4476_ = lean_box(0);
v_isShared_4477_ = v_isSharedCheck_4628_;
goto v_resetjp_4475_;
}
v_resetjp_4475_:
{
lean_object* v_d_4478_; lean_object* v_tree_4479_; 
v_d_4478_ = l_Std_DTreeMap_Internal_Impl_minView_x21___redArg(v_k_4313_, v_v_4314_, v_l_4315_, v_r_4316_);
v_tree_4479_ = lean_ctor_get(v_d_4478_, 2);
if (!lean_is_scalar(v_tree_4479_))
{
lean_object* v_k_4480_; lean_object* v_v_4481_; lean_object* v_size_4482_; lean_object* v___x_4483_; lean_object* v___x_4484_; uint8_t v___x_4485_; 
lean_inc_ref(v_tree_4479_);
v_k_4480_ = lean_ctor_get(v_d_4478_, 0);
lean_inc(v_k_4480_);
v_v_4481_ = lean_ctor_get(v_d_4478_, 1);
lean_inc(v_v_4481_);
lean_dec_ref(v_d_4478_);
v_size_4482_ = lean_ctor_get(v_tree_4479_, 0);
v___x_4483_ = lean_unsigned_to_nat(3u);
v___x_4484_ = lean_nat_mul(v___x_4483_, v_size_4482_);
v___x_4485_ = lean_nat_dec_lt(v___x_4484_, v_size_4307_);
lean_dec(v___x_4484_);
if (v___x_4485_ == 0)
{
lean_object* v___x_4486_; lean_object* v___x_4487_; lean_object* v___x_4488_; lean_object* v___x_4490_; 
lean_dec(v_r_4311_);
v___x_4486_ = lean_unsigned_to_nat(1u);
v___x_4487_ = lean_nat_add(v___x_4486_, v_size_4307_);
v___x_4488_ = lean_nat_add(v___x_4487_, v_size_4482_);
lean_dec(v___x_4487_);
if (v_isShared_4477_ == 0)
{
lean_ctor_set(v___x_4476_, 4, v_tree_4479_);
lean_ctor_set(v___x_4476_, 3, v_l_4136_);
lean_ctor_set(v___x_4476_, 2, v_v_4481_);
lean_ctor_set(v___x_4476_, 1, v_k_4480_);
lean_ctor_set(v___x_4476_, 0, v___x_4488_);
v___x_4490_ = v___x_4476_;
goto v_reusejp_4489_;
}
else
{
lean_object* v_reuseFailAlloc_4491_; 
v_reuseFailAlloc_4491_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4491_, 0, v___x_4488_);
lean_ctor_set(v_reuseFailAlloc_4491_, 1, v_k_4480_);
lean_ctor_set(v_reuseFailAlloc_4491_, 2, v_v_4481_);
lean_ctor_set(v_reuseFailAlloc_4491_, 3, v_l_4136_);
lean_ctor_set(v_reuseFailAlloc_4491_, 4, v_tree_4479_);
v___x_4490_ = v_reuseFailAlloc_4491_;
goto v_reusejp_4489_;
}
v_reusejp_4489_:
{
return v___x_4490_;
}
}
else
{
lean_object* v___x_4493_; uint8_t v_isShared_4494_; uint8_t v_isSharedCheck_4554_; 
lean_inc(v_l_4310_);
lean_inc(v_v_4309_);
lean_inc(v_k_4308_);
lean_inc(v_size_4307_);
v_isSharedCheck_4554_ = !lean_is_exclusive(v_l_4136_);
if (v_isSharedCheck_4554_ == 0)
{
lean_object* v_unused_4555_; lean_object* v_unused_4556_; lean_object* v_unused_4557_; lean_object* v_unused_4558_; lean_object* v_unused_4559_; 
v_unused_4555_ = lean_ctor_get(v_l_4136_, 4);
lean_dec(v_unused_4555_);
v_unused_4556_ = lean_ctor_get(v_l_4136_, 3);
lean_dec(v_unused_4556_);
v_unused_4557_ = lean_ctor_get(v_l_4136_, 2);
lean_dec(v_unused_4557_);
v_unused_4558_ = lean_ctor_get(v_l_4136_, 1);
lean_dec(v_unused_4558_);
v_unused_4559_ = lean_ctor_get(v_l_4136_, 0);
lean_dec(v_unused_4559_);
v___x_4493_ = v_l_4136_;
v_isShared_4494_ = v_isSharedCheck_4554_;
goto v_resetjp_4492_;
}
else
{
lean_dec(v_l_4136_);
v___x_4493_ = lean_box(0);
v_isShared_4494_ = v_isSharedCheck_4554_;
goto v_resetjp_4492_;
}
v_resetjp_4492_:
{
if (!lean_is_scalar(v_l_4310_))
{
if (!lean_is_scalar(v_r_4311_))
{
lean_object* v_size_4495_; lean_object* v_size_4496_; lean_object* v_k_4497_; lean_object* v_v_4498_; lean_object* v_l_4499_; lean_object* v_r_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; uint8_t v___x_4503_; 
v_size_4495_ = lean_ctor_get(v_l_4310_, 0);
v_size_4496_ = lean_ctor_get(v_r_4311_, 0);
v_k_4497_ = lean_ctor_get(v_r_4311_, 1);
v_v_4498_ = lean_ctor_get(v_r_4311_, 2);
v_l_4499_ = lean_ctor_get(v_r_4311_, 3);
v_r_4500_ = lean_ctor_get(v_r_4311_, 4);
v___x_4501_ = lean_unsigned_to_nat(2u);
v___x_4502_ = lean_nat_mul(v___x_4501_, v_size_4495_);
v___x_4503_ = lean_nat_dec_lt(v_size_4496_, v___x_4502_);
lean_dec(v___x_4502_);
if (v___x_4503_ == 0)
{
lean_object* v___x_4505_; uint8_t v_isShared_4506_; uint8_t v_isSharedCheck_4533_; 
lean_inc(v_r_4500_);
lean_inc(v_l_4499_);
lean_inc(v_v_4498_);
lean_inc(v_k_4497_);
v_isSharedCheck_4533_ = !lean_is_exclusive(v_r_4311_);
if (v_isSharedCheck_4533_ == 0)
{
lean_object* v_unused_4534_; lean_object* v_unused_4535_; lean_object* v_unused_4536_; lean_object* v_unused_4537_; lean_object* v_unused_4538_; 
v_unused_4534_ = lean_ctor_get(v_r_4311_, 4);
lean_dec(v_unused_4534_);
v_unused_4535_ = lean_ctor_get(v_r_4311_, 3);
lean_dec(v_unused_4535_);
v_unused_4536_ = lean_ctor_get(v_r_4311_, 2);
lean_dec(v_unused_4536_);
v_unused_4537_ = lean_ctor_get(v_r_4311_, 1);
lean_dec(v_unused_4537_);
v_unused_4538_ = lean_ctor_get(v_r_4311_, 0);
lean_dec(v_unused_4538_);
v___x_4505_ = v_r_4311_;
v_isShared_4506_ = v_isSharedCheck_4533_;
goto v_resetjp_4504_;
}
else
{
lean_dec(v_r_4311_);
v___x_4505_ = lean_box(0);
v_isShared_4506_ = v_isSharedCheck_4533_;
goto v_resetjp_4504_;
}
v_resetjp_4504_:
{
lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v___y_4511_; lean_object* v___y_4512_; lean_object* v___y_4513_; lean_object* v___x_4521_; lean_object* v___y_4523_; 
v___x_4507_ = lean_unsigned_to_nat(1u);
v___x_4508_ = lean_nat_add(v___x_4507_, v_size_4307_);
lean_dec(v_size_4307_);
v___x_4509_ = lean_nat_add(v___x_4508_, v_size_4482_);
lean_dec(v___x_4508_);
v___x_4521_ = lean_nat_add(v___x_4507_, v_size_4495_);
if (!lean_is_scalar(v_l_4499_))
{
lean_object* v_size_4531_; 
v_size_4531_ = lean_ctor_get(v_l_4499_, 0);
lean_inc(v_size_4531_);
v___y_4523_ = v_size_4531_;
goto v___jp_4522_;
}
else
{
lean_object* v___x_4532_; 
v___x_4532_ = lean_unsigned_to_nat(0u);
v___y_4523_ = v___x_4532_;
goto v___jp_4522_;
}
v___jp_4510_:
{
lean_object* v___x_4514_; lean_object* v___x_4516_; 
v___x_4514_ = lean_nat_add(v___y_4511_, v___y_4513_);
lean_dec(v___y_4513_);
lean_dec(v___y_4511_);
if (v_isShared_4506_ == 0)
{
lean_ctor_set(v___x_4505_, 4, v_tree_4479_);
lean_ctor_set(v___x_4505_, 3, v_r_4500_);
lean_ctor_set(v___x_4505_, 2, v_v_4481_);
lean_ctor_set(v___x_4505_, 1, v_k_4480_);
lean_ctor_set(v___x_4505_, 0, v___x_4514_);
v___x_4516_ = v___x_4505_;
goto v_reusejp_4515_;
}
else
{
lean_object* v_reuseFailAlloc_4520_; 
v_reuseFailAlloc_4520_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4520_, 0, v___x_4514_);
lean_ctor_set(v_reuseFailAlloc_4520_, 1, v_k_4480_);
lean_ctor_set(v_reuseFailAlloc_4520_, 2, v_v_4481_);
lean_ctor_set(v_reuseFailAlloc_4520_, 3, v_r_4500_);
lean_ctor_set(v_reuseFailAlloc_4520_, 4, v_tree_4479_);
v___x_4516_ = v_reuseFailAlloc_4520_;
goto v_reusejp_4515_;
}
v_reusejp_4515_:
{
lean_object* v___x_4518_; 
if (v_isShared_4477_ == 0)
{
lean_ctor_set(v___x_4476_, 4, v___x_4516_);
lean_ctor_set(v___x_4476_, 3, v___y_4512_);
lean_ctor_set(v___x_4476_, 2, v_v_4498_);
lean_ctor_set(v___x_4476_, 1, v_k_4497_);
lean_ctor_set(v___x_4476_, 0, v___x_4509_);
v___x_4518_ = v___x_4476_;
goto v_reusejp_4517_;
}
else
{
lean_object* v_reuseFailAlloc_4519_; 
v_reuseFailAlloc_4519_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4519_, 0, v___x_4509_);
lean_ctor_set(v_reuseFailAlloc_4519_, 1, v_k_4497_);
lean_ctor_set(v_reuseFailAlloc_4519_, 2, v_v_4498_);
lean_ctor_set(v_reuseFailAlloc_4519_, 3, v___y_4512_);
lean_ctor_set(v_reuseFailAlloc_4519_, 4, v___x_4516_);
v___x_4518_ = v_reuseFailAlloc_4519_;
goto v_reusejp_4517_;
}
v_reusejp_4517_:
{
return v___x_4518_;
}
}
}
v___jp_4522_:
{
lean_object* v___x_4524_; lean_object* v___x_4526_; 
v___x_4524_ = lean_nat_add(v___x_4521_, v___y_4523_);
lean_dec(v___y_4523_);
lean_dec(v___x_4521_);
if (v_isShared_4494_ == 0)
{
lean_ctor_set(v___x_4493_, 4, v_l_4499_);
lean_ctor_set(v___x_4493_, 0, v___x_4524_);
v___x_4526_ = v___x_4493_;
goto v_reusejp_4525_;
}
else
{
lean_object* v_reuseFailAlloc_4530_; 
v_reuseFailAlloc_4530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4530_, 0, v___x_4524_);
lean_ctor_set(v_reuseFailAlloc_4530_, 1, v_k_4308_);
lean_ctor_set(v_reuseFailAlloc_4530_, 2, v_v_4309_);
lean_ctor_set(v_reuseFailAlloc_4530_, 3, v_l_4310_);
lean_ctor_set(v_reuseFailAlloc_4530_, 4, v_l_4499_);
v___x_4526_ = v_reuseFailAlloc_4530_;
goto v_reusejp_4525_;
}
v_reusejp_4525_:
{
lean_object* v___x_4527_; 
v___x_4527_ = lean_nat_add(v___x_4507_, v_size_4482_);
if (!lean_is_scalar(v_r_4500_))
{
lean_object* v_size_4528_; 
v_size_4528_ = lean_ctor_get(v_r_4500_, 0);
lean_inc(v_size_4528_);
v___y_4511_ = v___x_4527_;
v___y_4512_ = v___x_4526_;
v___y_4513_ = v_size_4528_;
goto v___jp_4510_;
}
else
{
lean_object* v___x_4529_; 
v___x_4529_ = lean_unsigned_to_nat(0u);
v___y_4511_ = v___x_4527_;
v___y_4512_ = v___x_4526_;
v___y_4513_ = v___x_4529_;
goto v___jp_4510_;
}
}
}
}
}
else
{
lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; lean_object* v___x_4543_; lean_object* v___x_4545_; 
v___x_4539_ = lean_unsigned_to_nat(1u);
v___x_4540_ = lean_nat_add(v___x_4539_, v_size_4307_);
lean_dec(v_size_4307_);
v___x_4541_ = lean_nat_add(v___x_4540_, v_size_4482_);
lean_dec(v___x_4540_);
v___x_4542_ = lean_nat_add(v___x_4539_, v_size_4482_);
v___x_4543_ = lean_nat_add(v___x_4542_, v_size_4496_);
lean_dec(v___x_4542_);
if (v_isShared_4477_ == 0)
{
lean_ctor_set(v___x_4476_, 4, v_tree_4479_);
lean_ctor_set(v___x_4476_, 3, v_r_4311_);
lean_ctor_set(v___x_4476_, 2, v_v_4481_);
lean_ctor_set(v___x_4476_, 1, v_k_4480_);
lean_ctor_set(v___x_4476_, 0, v___x_4543_);
v___x_4545_ = v___x_4476_;
goto v_reusejp_4544_;
}
else
{
lean_object* v_reuseFailAlloc_4549_; 
v_reuseFailAlloc_4549_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4549_, 0, v___x_4543_);
lean_ctor_set(v_reuseFailAlloc_4549_, 1, v_k_4480_);
lean_ctor_set(v_reuseFailAlloc_4549_, 2, v_v_4481_);
lean_ctor_set(v_reuseFailAlloc_4549_, 3, v_r_4311_);
lean_ctor_set(v_reuseFailAlloc_4549_, 4, v_tree_4479_);
v___x_4545_ = v_reuseFailAlloc_4549_;
goto v_reusejp_4544_;
}
v_reusejp_4544_:
{
lean_object* v___x_4547_; 
if (v_isShared_4494_ == 0)
{
lean_ctor_set(v___x_4493_, 4, v___x_4545_);
lean_ctor_set(v___x_4493_, 0, v___x_4541_);
v___x_4547_ = v___x_4493_;
goto v_reusejp_4546_;
}
else
{
lean_object* v_reuseFailAlloc_4548_; 
v_reuseFailAlloc_4548_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4548_, 0, v___x_4541_);
lean_ctor_set(v_reuseFailAlloc_4548_, 1, v_k_4308_);
lean_ctor_set(v_reuseFailAlloc_4548_, 2, v_v_4309_);
lean_ctor_set(v_reuseFailAlloc_4548_, 3, v_l_4310_);
lean_ctor_set(v_reuseFailAlloc_4548_, 4, v___x_4545_);
v___x_4547_ = v_reuseFailAlloc_4548_;
goto v_reusejp_4546_;
}
v_reusejp_4546_:
{
return v___x_4547_;
}
}
}
}
else
{
lean_object* v___x_4550_; lean_object* v___x_4551_; 
lean_dec_ref_known(v_l_4310_, 5);
lean_del_object(v___x_4493_);
lean_dec(v_v_4481_);
lean_dec_ref_known(v_tree_4479_, 5);
lean_dec(v_k_4480_);
lean_del_object(v___x_4476_);
lean_dec(v_v_4309_);
lean_dec(v_k_4308_);
lean_dec(v_size_4307_);
v___x_4550_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3);
v___x_4551_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_4550_);
return v___x_4551_;
}
}
else
{
lean_object* v___x_4552_; lean_object* v___x_4553_; 
lean_del_object(v___x_4493_);
lean_dec(v_v_4481_);
lean_dec(v_k_4480_);
lean_dec_ref_known(v_tree_4479_, 5);
lean_del_object(v___x_4476_);
lean_dec(v_r_4311_);
lean_dec(v_v_4309_);
lean_dec(v_k_4308_);
lean_dec(v_size_4307_);
v___x_4552_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4);
v___x_4553_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_4552_);
return v___x_4553_;
}
}
}
}
else
{
if (!lean_is_scalar(v_l_4310_))
{
lean_object* v___x_4561_; uint8_t v_isShared_4562_; uint8_t v_isSharedCheck_4585_; 
lean_inc_ref(v_l_4310_);
lean_inc(v_v_4309_);
lean_inc(v_k_4308_);
lean_inc(v_size_4307_);
v_isSharedCheck_4585_ = !lean_is_exclusive(v_l_4136_);
if (v_isSharedCheck_4585_ == 0)
{
lean_object* v_unused_4586_; lean_object* v_unused_4587_; lean_object* v_unused_4588_; lean_object* v_unused_4589_; lean_object* v_unused_4590_; 
v_unused_4586_ = lean_ctor_get(v_l_4136_, 4);
lean_dec(v_unused_4586_);
v_unused_4587_ = lean_ctor_get(v_l_4136_, 3);
lean_dec(v_unused_4587_);
v_unused_4588_ = lean_ctor_get(v_l_4136_, 2);
lean_dec(v_unused_4588_);
v_unused_4589_ = lean_ctor_get(v_l_4136_, 1);
lean_dec(v_unused_4589_);
v_unused_4590_ = lean_ctor_get(v_l_4136_, 0);
lean_dec(v_unused_4590_);
v___x_4561_ = v_l_4136_;
v_isShared_4562_ = v_isSharedCheck_4585_;
goto v_resetjp_4560_;
}
else
{
lean_dec(v_l_4136_);
v___x_4561_ = lean_box(0);
v_isShared_4562_ = v_isSharedCheck_4585_;
goto v_resetjp_4560_;
}
v_resetjp_4560_:
{
if (!lean_is_scalar(v_r_4311_))
{
lean_object* v_k_4563_; lean_object* v_v_4564_; lean_object* v_size_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4570_; 
lean_inc(v_tree_4479_);
v_k_4563_ = lean_ctor_get(v_d_4478_, 0);
lean_inc(v_k_4563_);
v_v_4564_ = lean_ctor_get(v_d_4478_, 1);
lean_inc(v_v_4564_);
lean_dec_ref(v_d_4478_);
v_size_4565_ = lean_ctor_get(v_r_4311_, 0);
v___x_4566_ = lean_unsigned_to_nat(1u);
v___x_4567_ = lean_nat_add(v___x_4566_, v_size_4307_);
lean_dec(v_size_4307_);
v___x_4568_ = lean_nat_add(v___x_4566_, v_size_4565_);
if (v_isShared_4477_ == 0)
{
lean_ctor_set(v___x_4476_, 4, v_tree_4479_);
lean_ctor_set(v___x_4476_, 3, v_r_4311_);
lean_ctor_set(v___x_4476_, 2, v_v_4564_);
lean_ctor_set(v___x_4476_, 1, v_k_4563_);
lean_ctor_set(v___x_4476_, 0, v___x_4568_);
v___x_4570_ = v___x_4476_;
goto v_reusejp_4569_;
}
else
{
lean_object* v_reuseFailAlloc_4574_; 
v_reuseFailAlloc_4574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4574_, 0, v___x_4568_);
lean_ctor_set(v_reuseFailAlloc_4574_, 1, v_k_4563_);
lean_ctor_set(v_reuseFailAlloc_4574_, 2, v_v_4564_);
lean_ctor_set(v_reuseFailAlloc_4574_, 3, v_r_4311_);
lean_ctor_set(v_reuseFailAlloc_4574_, 4, v_tree_4479_);
v___x_4570_ = v_reuseFailAlloc_4574_;
goto v_reusejp_4569_;
}
v_reusejp_4569_:
{
lean_object* v___x_4572_; 
if (v_isShared_4562_ == 0)
{
lean_ctor_set(v___x_4561_, 4, v___x_4570_);
lean_ctor_set(v___x_4561_, 0, v___x_4567_);
v___x_4572_ = v___x_4561_;
goto v_reusejp_4571_;
}
else
{
lean_object* v_reuseFailAlloc_4573_; 
v_reuseFailAlloc_4573_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4573_, 0, v___x_4567_);
lean_ctor_set(v_reuseFailAlloc_4573_, 1, v_k_4308_);
lean_ctor_set(v_reuseFailAlloc_4573_, 2, v_v_4309_);
lean_ctor_set(v_reuseFailAlloc_4573_, 3, v_l_4310_);
lean_ctor_set(v_reuseFailAlloc_4573_, 4, v___x_4570_);
v___x_4572_ = v_reuseFailAlloc_4573_;
goto v_reusejp_4571_;
}
v_reusejp_4571_:
{
return v___x_4572_;
}
}
}
else
{
lean_object* v_k_4575_; lean_object* v_v_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4580_; 
lean_dec(v_size_4307_);
v_k_4575_ = lean_ctor_get(v_d_4478_, 0);
lean_inc(v_k_4575_);
v_v_4576_ = lean_ctor_get(v_d_4478_, 1);
lean_inc(v_v_4576_);
lean_dec_ref(v_d_4478_);
v___x_4577_ = lean_unsigned_to_nat(3u);
v___x_4578_ = lean_unsigned_to_nat(1u);
if (v_isShared_4477_ == 0)
{
lean_ctor_set(v___x_4476_, 4, v_r_4311_);
lean_ctor_set(v___x_4476_, 3, v_r_4311_);
lean_ctor_set(v___x_4476_, 2, v_v_4576_);
lean_ctor_set(v___x_4476_, 1, v_k_4575_);
lean_ctor_set(v___x_4476_, 0, v___x_4578_);
v___x_4580_ = v___x_4476_;
goto v_reusejp_4579_;
}
else
{
lean_object* v_reuseFailAlloc_4584_; 
v_reuseFailAlloc_4584_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4584_, 0, v___x_4578_);
lean_ctor_set(v_reuseFailAlloc_4584_, 1, v_k_4575_);
lean_ctor_set(v_reuseFailAlloc_4584_, 2, v_v_4576_);
lean_ctor_set(v_reuseFailAlloc_4584_, 3, v_r_4311_);
lean_ctor_set(v_reuseFailAlloc_4584_, 4, v_r_4311_);
v___x_4580_ = v_reuseFailAlloc_4584_;
goto v_reusejp_4579_;
}
v_reusejp_4579_:
{
lean_object* v___x_4582_; 
if (v_isShared_4562_ == 0)
{
lean_ctor_set(v___x_4561_, 4, v___x_4580_);
lean_ctor_set(v___x_4561_, 0, v___x_4577_);
v___x_4582_ = v___x_4561_;
goto v_reusejp_4581_;
}
else
{
lean_object* v_reuseFailAlloc_4583_; 
v_reuseFailAlloc_4583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4583_, 0, v___x_4577_);
lean_ctor_set(v_reuseFailAlloc_4583_, 1, v_k_4308_);
lean_ctor_set(v_reuseFailAlloc_4583_, 2, v_v_4309_);
lean_ctor_set(v_reuseFailAlloc_4583_, 3, v_l_4310_);
lean_ctor_set(v_reuseFailAlloc_4583_, 4, v___x_4580_);
v___x_4582_ = v_reuseFailAlloc_4583_;
goto v_reusejp_4581_;
}
v_reusejp_4581_:
{
return v___x_4582_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_4311_))
{
lean_object* v___x_4592_; uint8_t v_isShared_4593_; uint8_t v_isSharedCheck_4616_; 
lean_inc(v_l_4310_);
lean_inc(v_v_4309_);
lean_inc(v_k_4308_);
v_isSharedCheck_4616_ = !lean_is_exclusive(v_l_4136_);
if (v_isSharedCheck_4616_ == 0)
{
lean_object* v_unused_4617_; lean_object* v_unused_4618_; lean_object* v_unused_4619_; lean_object* v_unused_4620_; lean_object* v_unused_4621_; 
v_unused_4617_ = lean_ctor_get(v_l_4136_, 4);
lean_dec(v_unused_4617_);
v_unused_4618_ = lean_ctor_get(v_l_4136_, 3);
lean_dec(v_unused_4618_);
v_unused_4619_ = lean_ctor_get(v_l_4136_, 2);
lean_dec(v_unused_4619_);
v_unused_4620_ = lean_ctor_get(v_l_4136_, 1);
lean_dec(v_unused_4620_);
v_unused_4621_ = lean_ctor_get(v_l_4136_, 0);
lean_dec(v_unused_4621_);
v___x_4592_ = v_l_4136_;
v_isShared_4593_ = v_isSharedCheck_4616_;
goto v_resetjp_4591_;
}
else
{
lean_dec(v_l_4136_);
v___x_4592_ = lean_box(0);
v_isShared_4593_ = v_isSharedCheck_4616_;
goto v_resetjp_4591_;
}
v_resetjp_4591_:
{
lean_object* v_k_4594_; lean_object* v_v_4595_; lean_object* v_k_4596_; lean_object* v_v_4597_; lean_object* v___x_4599_; uint8_t v_isShared_4600_; uint8_t v_isSharedCheck_4612_; 
v_k_4594_ = lean_ctor_get(v_d_4478_, 0);
lean_inc(v_k_4594_);
v_v_4595_ = lean_ctor_get(v_d_4478_, 1);
lean_inc(v_v_4595_);
lean_dec_ref(v_d_4478_);
v_k_4596_ = lean_ctor_get(v_r_4311_, 1);
v_v_4597_ = lean_ctor_get(v_r_4311_, 2);
v_isSharedCheck_4612_ = !lean_is_exclusive(v_r_4311_);
if (v_isSharedCheck_4612_ == 0)
{
lean_object* v_unused_4613_; lean_object* v_unused_4614_; lean_object* v_unused_4615_; 
v_unused_4613_ = lean_ctor_get(v_r_4311_, 4);
lean_dec(v_unused_4613_);
v_unused_4614_ = lean_ctor_get(v_r_4311_, 3);
lean_dec(v_unused_4614_);
v_unused_4615_ = lean_ctor_get(v_r_4311_, 0);
lean_dec(v_unused_4615_);
v___x_4599_ = v_r_4311_;
v_isShared_4600_ = v_isSharedCheck_4612_;
goto v_resetjp_4598_;
}
else
{
lean_inc(v_v_4597_);
lean_inc(v_k_4596_);
lean_dec(v_r_4311_);
v___x_4599_ = lean_box(0);
v_isShared_4600_ = v_isSharedCheck_4612_;
goto v_resetjp_4598_;
}
v_resetjp_4598_:
{
lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4604_; 
v___x_4601_ = lean_unsigned_to_nat(3u);
v___x_4602_ = lean_unsigned_to_nat(1u);
if (v_isShared_4600_ == 0)
{
lean_ctor_set(v___x_4599_, 4, v_l_4310_);
lean_ctor_set(v___x_4599_, 3, v_l_4310_);
lean_ctor_set(v___x_4599_, 2, v_v_4309_);
lean_ctor_set(v___x_4599_, 1, v_k_4308_);
lean_ctor_set(v___x_4599_, 0, v___x_4602_);
v___x_4604_ = v___x_4599_;
goto v_reusejp_4603_;
}
else
{
lean_object* v_reuseFailAlloc_4611_; 
v_reuseFailAlloc_4611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4611_, 0, v___x_4602_);
lean_ctor_set(v_reuseFailAlloc_4611_, 1, v_k_4308_);
lean_ctor_set(v_reuseFailAlloc_4611_, 2, v_v_4309_);
lean_ctor_set(v_reuseFailAlloc_4611_, 3, v_l_4310_);
lean_ctor_set(v_reuseFailAlloc_4611_, 4, v_l_4310_);
v___x_4604_ = v_reuseFailAlloc_4611_;
goto v_reusejp_4603_;
}
v_reusejp_4603_:
{
lean_object* v___x_4606_; 
if (v_isShared_4477_ == 0)
{
lean_ctor_set(v___x_4476_, 4, v_l_4310_);
lean_ctor_set(v___x_4476_, 3, v_l_4310_);
lean_ctor_set(v___x_4476_, 2, v_v_4595_);
lean_ctor_set(v___x_4476_, 1, v_k_4594_);
lean_ctor_set(v___x_4476_, 0, v___x_4602_);
v___x_4606_ = v___x_4476_;
goto v_reusejp_4605_;
}
else
{
lean_object* v_reuseFailAlloc_4610_; 
v_reuseFailAlloc_4610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4610_, 0, v___x_4602_);
lean_ctor_set(v_reuseFailAlloc_4610_, 1, v_k_4594_);
lean_ctor_set(v_reuseFailAlloc_4610_, 2, v_v_4595_);
lean_ctor_set(v_reuseFailAlloc_4610_, 3, v_l_4310_);
lean_ctor_set(v_reuseFailAlloc_4610_, 4, v_l_4310_);
v___x_4606_ = v_reuseFailAlloc_4610_;
goto v_reusejp_4605_;
}
v_reusejp_4605_:
{
lean_object* v___x_4608_; 
if (v_isShared_4593_ == 0)
{
lean_ctor_set(v___x_4592_, 4, v___x_4606_);
lean_ctor_set(v___x_4592_, 3, v___x_4604_);
lean_ctor_set(v___x_4592_, 2, v_v_4597_);
lean_ctor_set(v___x_4592_, 1, v_k_4596_);
lean_ctor_set(v___x_4592_, 0, v___x_4601_);
v___x_4608_ = v___x_4592_;
goto v_reusejp_4607_;
}
else
{
lean_object* v_reuseFailAlloc_4609_; 
v_reuseFailAlloc_4609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4609_, 0, v___x_4601_);
lean_ctor_set(v_reuseFailAlloc_4609_, 1, v_k_4596_);
lean_ctor_set(v_reuseFailAlloc_4609_, 2, v_v_4597_);
lean_ctor_set(v_reuseFailAlloc_4609_, 3, v___x_4604_);
lean_ctor_set(v_reuseFailAlloc_4609_, 4, v___x_4606_);
v___x_4608_ = v_reuseFailAlloc_4609_;
goto v_reusejp_4607_;
}
v_reusejp_4607_:
{
return v___x_4608_;
}
}
}
}
}
}
else
{
lean_object* v_k_4622_; lean_object* v_v_4623_; lean_object* v___x_4624_; lean_object* v___x_4626_; 
v_k_4622_ = lean_ctor_get(v_d_4478_, 0);
lean_inc(v_k_4622_);
v_v_4623_ = lean_ctor_get(v_d_4478_, 1);
lean_inc(v_v_4623_);
lean_dec_ref(v_d_4478_);
v___x_4624_ = lean_unsigned_to_nat(2u);
if (v_isShared_4477_ == 0)
{
lean_ctor_set(v___x_4476_, 4, v_r_4311_);
lean_ctor_set(v___x_4476_, 3, v_l_4136_);
lean_ctor_set(v___x_4476_, 2, v_v_4623_);
lean_ctor_set(v___x_4476_, 1, v_k_4622_);
lean_ctor_set(v___x_4476_, 0, v___x_4624_);
v___x_4626_ = v___x_4476_;
goto v_reusejp_4625_;
}
else
{
lean_object* v_reuseFailAlloc_4627_; 
v_reuseFailAlloc_4627_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4627_, 0, v___x_4624_);
lean_ctor_set(v_reuseFailAlloc_4627_, 1, v_k_4622_);
lean_ctor_set(v_reuseFailAlloc_4627_, 2, v_v_4623_);
lean_ctor_set(v_reuseFailAlloc_4627_, 3, v_l_4136_);
lean_ctor_set(v_reuseFailAlloc_4627_, 4, v_r_4311_);
v___x_4626_ = v_reuseFailAlloc_4627_;
goto v_reusejp_4625_;
}
v_reusejp_4625_:
{
return v___x_4626_;
}
}
}
}
}
}
}
else
{
return v_l_4136_;
}
}
else
{
return v_r_4137_;
}
}
case 2:
{
lean_object* v___x_4634_; 
v___x_4634_ = l_Std_DTreeMap_Internal_Impl_erase_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__0___redArg(v_cmp_4131_, v_k_4132_, v_r_4137_);
if (!lean_is_scalar(v___x_4634_))
{
if (!lean_is_scalar(v_l_4136_))
{
lean_object* v_size_4635_; lean_object* v_size_4636_; lean_object* v_k_4637_; lean_object* v_v_4638_; lean_object* v_l_4639_; lean_object* v_r_4640_; lean_object* v___x_4641_; lean_object* v___x_4642_; uint8_t v___x_4643_; 
v_size_4635_ = lean_ctor_get(v___x_4634_, 0);
v_size_4636_ = lean_ctor_get(v_l_4136_, 0);
v_k_4637_ = lean_ctor_get(v_l_4136_, 1);
v_v_4638_ = lean_ctor_get(v_l_4136_, 2);
v_l_4639_ = lean_ctor_get(v_l_4136_, 3);
v_r_4640_ = lean_ctor_get(v_l_4136_, 4);
lean_inc(v_r_4640_);
v___x_4641_ = lean_unsigned_to_nat(3u);
v___x_4642_ = lean_nat_mul(v___x_4641_, v_size_4635_);
v___x_4643_ = lean_nat_dec_lt(v___x_4642_, v_size_4636_);
lean_dec(v___x_4642_);
if (v___x_4643_ == 0)
{
lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4648_; 
lean_dec(v_r_4640_);
v___x_4644_ = lean_unsigned_to_nat(1u);
v___x_4645_ = lean_nat_add(v___x_4644_, v_size_4636_);
v___x_4646_ = lean_nat_add(v___x_4645_, v_size_4635_);
lean_dec(v___x_4645_);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v___x_4634_);
lean_ctor_set(v___x_4139_, 0, v___x_4646_);
v___x_4648_ = v___x_4139_;
goto v_reusejp_4647_;
}
else
{
lean_object* v_reuseFailAlloc_4649_; 
v_reuseFailAlloc_4649_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4649_, 0, v___x_4646_);
lean_ctor_set(v_reuseFailAlloc_4649_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4649_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4649_, 3, v_l_4136_);
lean_ctor_set(v_reuseFailAlloc_4649_, 4, v___x_4634_);
v___x_4648_ = v_reuseFailAlloc_4649_;
goto v_reusejp_4647_;
}
v_reusejp_4647_:
{
return v___x_4648_;
}
}
else
{
lean_object* v___x_4651_; uint8_t v_isShared_4652_; uint8_t v_isSharedCheck_4712_; 
lean_inc(v_l_4639_);
lean_inc(v_v_4638_);
lean_inc(v_k_4637_);
lean_inc(v_size_4636_);
v_isSharedCheck_4712_ = !lean_is_exclusive(v_l_4136_);
if (v_isSharedCheck_4712_ == 0)
{
lean_object* v_unused_4713_; lean_object* v_unused_4714_; lean_object* v_unused_4715_; lean_object* v_unused_4716_; lean_object* v_unused_4717_; 
v_unused_4713_ = lean_ctor_get(v_l_4136_, 4);
lean_dec(v_unused_4713_);
v_unused_4714_ = lean_ctor_get(v_l_4136_, 3);
lean_dec(v_unused_4714_);
v_unused_4715_ = lean_ctor_get(v_l_4136_, 2);
lean_dec(v_unused_4715_);
v_unused_4716_ = lean_ctor_get(v_l_4136_, 1);
lean_dec(v_unused_4716_);
v_unused_4717_ = lean_ctor_get(v_l_4136_, 0);
lean_dec(v_unused_4717_);
v___x_4651_ = v_l_4136_;
v_isShared_4652_ = v_isSharedCheck_4712_;
goto v_resetjp_4650_;
}
else
{
lean_dec(v_l_4136_);
v___x_4651_ = lean_box(0);
v_isShared_4652_ = v_isSharedCheck_4712_;
goto v_resetjp_4650_;
}
v_resetjp_4650_:
{
if (!lean_is_scalar(v_l_4639_))
{
if (!lean_is_scalar(v_r_4640_))
{
lean_object* v_size_4653_; lean_object* v_size_4654_; lean_object* v_k_4655_; lean_object* v_v_4656_; lean_object* v_l_4657_; lean_object* v_r_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; uint8_t v___x_4661_; 
v_size_4653_ = lean_ctor_get(v_l_4639_, 0);
v_size_4654_ = lean_ctor_get(v_r_4640_, 0);
v_k_4655_ = lean_ctor_get(v_r_4640_, 1);
v_v_4656_ = lean_ctor_get(v_r_4640_, 2);
v_l_4657_ = lean_ctor_get(v_r_4640_, 3);
v_r_4658_ = lean_ctor_get(v_r_4640_, 4);
v___x_4659_ = lean_unsigned_to_nat(2u);
v___x_4660_ = lean_nat_mul(v___x_4659_, v_size_4653_);
v___x_4661_ = lean_nat_dec_lt(v_size_4654_, v___x_4660_);
lean_dec(v___x_4660_);
if (v___x_4661_ == 0)
{
lean_object* v___x_4663_; uint8_t v_isShared_4664_; uint8_t v_isSharedCheck_4691_; 
lean_inc(v_r_4658_);
lean_inc(v_l_4657_);
lean_inc(v_v_4656_);
lean_inc(v_k_4655_);
v_isSharedCheck_4691_ = !lean_is_exclusive(v_r_4640_);
if (v_isSharedCheck_4691_ == 0)
{
lean_object* v_unused_4692_; lean_object* v_unused_4693_; lean_object* v_unused_4694_; lean_object* v_unused_4695_; lean_object* v_unused_4696_; 
v_unused_4692_ = lean_ctor_get(v_r_4640_, 4);
lean_dec(v_unused_4692_);
v_unused_4693_ = lean_ctor_get(v_r_4640_, 3);
lean_dec(v_unused_4693_);
v_unused_4694_ = lean_ctor_get(v_r_4640_, 2);
lean_dec(v_unused_4694_);
v_unused_4695_ = lean_ctor_get(v_r_4640_, 1);
lean_dec(v_unused_4695_);
v_unused_4696_ = lean_ctor_get(v_r_4640_, 0);
lean_dec(v_unused_4696_);
v___x_4663_ = v_r_4640_;
v_isShared_4664_ = v_isSharedCheck_4691_;
goto v_resetjp_4662_;
}
else
{
lean_dec(v_r_4640_);
v___x_4663_ = lean_box(0);
v_isShared_4664_ = v_isSharedCheck_4691_;
goto v_resetjp_4662_;
}
v_resetjp_4662_:
{
lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; lean_object* v___y_4669_; lean_object* v___y_4670_; lean_object* v___y_4671_; lean_object* v___x_4679_; lean_object* v___y_4681_; 
v___x_4665_ = lean_unsigned_to_nat(1u);
v___x_4666_ = lean_nat_add(v___x_4665_, v_size_4636_);
lean_dec(v_size_4636_);
v___x_4667_ = lean_nat_add(v___x_4666_, v_size_4635_);
lean_dec(v___x_4666_);
v___x_4679_ = lean_nat_add(v___x_4665_, v_size_4653_);
if (!lean_is_scalar(v_l_4657_))
{
lean_object* v_size_4689_; 
v_size_4689_ = lean_ctor_get(v_l_4657_, 0);
lean_inc(v_size_4689_);
v___y_4681_ = v_size_4689_;
goto v___jp_4680_;
}
else
{
lean_object* v___x_4690_; 
v___x_4690_ = lean_unsigned_to_nat(0u);
v___y_4681_ = v___x_4690_;
goto v___jp_4680_;
}
v___jp_4668_:
{
lean_object* v___x_4672_; lean_object* v___x_4674_; 
v___x_4672_ = lean_nat_add(v___y_4670_, v___y_4671_);
lean_dec(v___y_4671_);
lean_dec(v___y_4670_);
if (v_isShared_4664_ == 0)
{
lean_ctor_set(v___x_4663_, 4, v___x_4634_);
lean_ctor_set(v___x_4663_, 3, v_r_4658_);
lean_ctor_set(v___x_4663_, 2, v_v_4135_);
lean_ctor_set(v___x_4663_, 1, v_k_4134_);
lean_ctor_set(v___x_4663_, 0, v___x_4672_);
v___x_4674_ = v___x_4663_;
goto v_reusejp_4673_;
}
else
{
lean_object* v_reuseFailAlloc_4678_; 
v_reuseFailAlloc_4678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4678_, 0, v___x_4672_);
lean_ctor_set(v_reuseFailAlloc_4678_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4678_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4678_, 3, v_r_4658_);
lean_ctor_set(v_reuseFailAlloc_4678_, 4, v___x_4634_);
v___x_4674_ = v_reuseFailAlloc_4678_;
goto v_reusejp_4673_;
}
v_reusejp_4673_:
{
lean_object* v___x_4676_; 
if (v_isShared_4652_ == 0)
{
lean_ctor_set(v___x_4651_, 4, v___x_4674_);
lean_ctor_set(v___x_4651_, 3, v___y_4669_);
lean_ctor_set(v___x_4651_, 2, v_v_4656_);
lean_ctor_set(v___x_4651_, 1, v_k_4655_);
lean_ctor_set(v___x_4651_, 0, v___x_4667_);
v___x_4676_ = v___x_4651_;
goto v_reusejp_4675_;
}
else
{
lean_object* v_reuseFailAlloc_4677_; 
v_reuseFailAlloc_4677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4677_, 0, v___x_4667_);
lean_ctor_set(v_reuseFailAlloc_4677_, 1, v_k_4655_);
lean_ctor_set(v_reuseFailAlloc_4677_, 2, v_v_4656_);
lean_ctor_set(v_reuseFailAlloc_4677_, 3, v___y_4669_);
lean_ctor_set(v_reuseFailAlloc_4677_, 4, v___x_4674_);
v___x_4676_ = v_reuseFailAlloc_4677_;
goto v_reusejp_4675_;
}
v_reusejp_4675_:
{
return v___x_4676_;
}
}
}
v___jp_4680_:
{
lean_object* v___x_4682_; lean_object* v___x_4684_; 
v___x_4682_ = lean_nat_add(v___x_4679_, v___y_4681_);
lean_dec(v___y_4681_);
lean_dec(v___x_4679_);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v_l_4657_);
lean_ctor_set(v___x_4139_, 3, v_l_4639_);
lean_ctor_set(v___x_4139_, 2, v_v_4638_);
lean_ctor_set(v___x_4139_, 1, v_k_4637_);
lean_ctor_set(v___x_4139_, 0, v___x_4682_);
v___x_4684_ = v___x_4139_;
goto v_reusejp_4683_;
}
else
{
lean_object* v_reuseFailAlloc_4688_; 
v_reuseFailAlloc_4688_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4688_, 0, v___x_4682_);
lean_ctor_set(v_reuseFailAlloc_4688_, 1, v_k_4637_);
lean_ctor_set(v_reuseFailAlloc_4688_, 2, v_v_4638_);
lean_ctor_set(v_reuseFailAlloc_4688_, 3, v_l_4639_);
lean_ctor_set(v_reuseFailAlloc_4688_, 4, v_l_4657_);
v___x_4684_ = v_reuseFailAlloc_4688_;
goto v_reusejp_4683_;
}
v_reusejp_4683_:
{
lean_object* v___x_4685_; 
v___x_4685_ = lean_nat_add(v___x_4665_, v_size_4635_);
if (!lean_is_scalar(v_r_4658_))
{
lean_object* v_size_4686_; 
v_size_4686_ = lean_ctor_get(v_r_4658_, 0);
lean_inc(v_size_4686_);
v___y_4669_ = v___x_4684_;
v___y_4670_ = v___x_4685_;
v___y_4671_ = v_size_4686_;
goto v___jp_4668_;
}
else
{
lean_object* v___x_4687_; 
v___x_4687_ = lean_unsigned_to_nat(0u);
v___y_4669_ = v___x_4684_;
v___y_4670_ = v___x_4685_;
v___y_4671_ = v___x_4687_;
goto v___jp_4668_;
}
}
}
}
}
else
{
lean_object* v___x_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v___x_4703_; 
v___x_4697_ = lean_unsigned_to_nat(1u);
v___x_4698_ = lean_nat_add(v___x_4697_, v_size_4636_);
lean_dec(v_size_4636_);
v___x_4699_ = lean_nat_add(v___x_4698_, v_size_4635_);
lean_dec(v___x_4698_);
v___x_4700_ = lean_nat_add(v___x_4697_, v_size_4635_);
v___x_4701_ = lean_nat_add(v___x_4700_, v_size_4654_);
lean_dec(v___x_4700_);
if (v_isShared_4652_ == 0)
{
lean_ctor_set(v___x_4651_, 4, v___x_4634_);
lean_ctor_set(v___x_4651_, 3, v_r_4640_);
lean_ctor_set(v___x_4651_, 2, v_v_4135_);
lean_ctor_set(v___x_4651_, 1, v_k_4134_);
lean_ctor_set(v___x_4651_, 0, v___x_4701_);
v___x_4703_ = v___x_4651_;
goto v_reusejp_4702_;
}
else
{
lean_object* v_reuseFailAlloc_4707_; 
v_reuseFailAlloc_4707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4707_, 0, v___x_4701_);
lean_ctor_set(v_reuseFailAlloc_4707_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4707_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4707_, 3, v_r_4640_);
lean_ctor_set(v_reuseFailAlloc_4707_, 4, v___x_4634_);
v___x_4703_ = v_reuseFailAlloc_4707_;
goto v_reusejp_4702_;
}
v_reusejp_4702_:
{
lean_object* v___x_4705_; 
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v___x_4703_);
lean_ctor_set(v___x_4139_, 3, v_l_4639_);
lean_ctor_set(v___x_4139_, 2, v_v_4638_);
lean_ctor_set(v___x_4139_, 1, v_k_4637_);
lean_ctor_set(v___x_4139_, 0, v___x_4699_);
v___x_4705_ = v___x_4139_;
goto v_reusejp_4704_;
}
else
{
lean_object* v_reuseFailAlloc_4706_; 
v_reuseFailAlloc_4706_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4706_, 0, v___x_4699_);
lean_ctor_set(v_reuseFailAlloc_4706_, 1, v_k_4637_);
lean_ctor_set(v_reuseFailAlloc_4706_, 2, v_v_4638_);
lean_ctor_set(v_reuseFailAlloc_4706_, 3, v_l_4639_);
lean_ctor_set(v_reuseFailAlloc_4706_, 4, v___x_4703_);
v___x_4705_ = v_reuseFailAlloc_4706_;
goto v_reusejp_4704_;
}
v_reusejp_4704_:
{
return v___x_4705_;
}
}
}
}
else
{
lean_object* v___x_4708_; lean_object* v___x_4709_; 
lean_dec_ref_known(v_l_4639_, 5);
lean_del_object(v___x_4651_);
lean_dec(v_v_4638_);
lean_dec(v_k_4637_);
lean_dec(v_size_4636_);
lean_dec_ref_known(v___x_4634_, 5);
lean_del_object(v___x_4139_);
lean_dec(v_v_4135_);
lean_dec(v_k_4134_);
v___x_4708_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__3);
v___x_4709_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_4708_);
return v___x_4709_;
}
}
else
{
lean_object* v___x_4710_; lean_object* v___x_4711_; 
lean_del_object(v___x_4651_);
lean_dec(v_r_4640_);
lean_dec(v_v_4638_);
lean_dec(v_k_4637_);
lean_dec(v_size_4636_);
lean_dec_ref_known(v___x_4634_, 5);
lean_del_object(v___x_4139_);
lean_dec(v_v_4135_);
lean_dec(v_k_4134_);
v___x_4710_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0___redArg___closed__4);
v___x_4711_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00Std_DTreeMap_Internal_Impl_union_x21___at___00Std_DTreeMap_Raw_union_spec__0_spec__0_spec__1___redArg(v___x_4710_);
return v___x_4711_;
}
}
}
}
else
{
lean_object* v_size_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; lean_object* v___x_4722_; 
v_size_4718_ = lean_ctor_get(v___x_4634_, 0);
v___x_4719_ = lean_unsigned_to_nat(1u);
v___x_4720_ = lean_nat_add(v___x_4719_, v_size_4718_);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v___x_4634_);
lean_ctor_set(v___x_4139_, 0, v___x_4720_);
v___x_4722_ = v___x_4139_;
goto v_reusejp_4721_;
}
else
{
lean_object* v_reuseFailAlloc_4723_; 
v_reuseFailAlloc_4723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4723_, 0, v___x_4720_);
lean_ctor_set(v_reuseFailAlloc_4723_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4723_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4723_, 3, v_l_4136_);
lean_ctor_set(v_reuseFailAlloc_4723_, 4, v___x_4634_);
v___x_4722_ = v_reuseFailAlloc_4723_;
goto v_reusejp_4721_;
}
v_reusejp_4721_:
{
return v___x_4722_;
}
}
}
else
{
if (!lean_is_scalar(v_l_4136_))
{
lean_object* v_l_4724_; 
v_l_4724_ = lean_ctor_get(v_l_4136_, 3);
if (!lean_is_scalar(v_l_4724_))
{
lean_object* v_r_4725_; 
lean_inc_ref(v_l_4724_);
v_r_4725_ = lean_ctor_get(v_l_4136_, 4);
lean_inc(v_r_4725_);
if (!lean_is_scalar(v_r_4725_))
{
lean_object* v_size_4726_; lean_object* v_k_4727_; lean_object* v_v_4728_; lean_object* v___x_4730_; uint8_t v_isShared_4731_; uint8_t v_isSharedCheck_4742_; 
v_size_4726_ = lean_ctor_get(v_l_4136_, 0);
v_k_4727_ = lean_ctor_get(v_l_4136_, 1);
v_v_4728_ = lean_ctor_get(v_l_4136_, 2);
v_isSharedCheck_4742_ = !lean_is_exclusive(v_l_4136_);
if (v_isSharedCheck_4742_ == 0)
{
lean_object* v_unused_4743_; lean_object* v_unused_4744_; 
v_unused_4743_ = lean_ctor_get(v_l_4136_, 4);
lean_dec(v_unused_4743_);
v_unused_4744_ = lean_ctor_get(v_l_4136_, 3);
lean_dec(v_unused_4744_);
v___x_4730_ = v_l_4136_;
v_isShared_4731_ = v_isSharedCheck_4742_;
goto v_resetjp_4729_;
}
else
{
lean_inc(v_v_4728_);
lean_inc(v_k_4727_);
lean_inc(v_size_4726_);
lean_dec(v_l_4136_);
v___x_4730_ = lean_box(0);
v_isShared_4731_ = v_isSharedCheck_4742_;
goto v_resetjp_4729_;
}
v_resetjp_4729_:
{
lean_object* v_size_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; lean_object* v___x_4735_; lean_object* v___x_4737_; 
v_size_4732_ = lean_ctor_get(v_r_4725_, 0);
v___x_4733_ = lean_unsigned_to_nat(1u);
v___x_4734_ = lean_nat_add(v___x_4733_, v_size_4726_);
lean_dec(v_size_4726_);
v___x_4735_ = lean_nat_add(v___x_4733_, v_size_4732_);
if (v_isShared_4731_ == 0)
{
lean_ctor_set(v___x_4730_, 4, v___x_4634_);
lean_ctor_set(v___x_4730_, 3, v_r_4725_);
lean_ctor_set(v___x_4730_, 2, v_v_4135_);
lean_ctor_set(v___x_4730_, 1, v_k_4134_);
lean_ctor_set(v___x_4730_, 0, v___x_4735_);
v___x_4737_ = v___x_4730_;
goto v_reusejp_4736_;
}
else
{
lean_object* v_reuseFailAlloc_4741_; 
v_reuseFailAlloc_4741_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4741_, 0, v___x_4735_);
lean_ctor_set(v_reuseFailAlloc_4741_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4741_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4741_, 3, v_r_4725_);
lean_ctor_set(v_reuseFailAlloc_4741_, 4, v___x_4634_);
v___x_4737_ = v_reuseFailAlloc_4741_;
goto v_reusejp_4736_;
}
v_reusejp_4736_:
{
lean_object* v___x_4739_; 
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v___x_4737_);
lean_ctor_set(v___x_4139_, 3, v_l_4724_);
lean_ctor_set(v___x_4139_, 2, v_v_4728_);
lean_ctor_set(v___x_4139_, 1, v_k_4727_);
lean_ctor_set(v___x_4139_, 0, v___x_4734_);
v___x_4739_ = v___x_4139_;
goto v_reusejp_4738_;
}
else
{
lean_object* v_reuseFailAlloc_4740_; 
v_reuseFailAlloc_4740_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4740_, 0, v___x_4734_);
lean_ctor_set(v_reuseFailAlloc_4740_, 1, v_k_4727_);
lean_ctor_set(v_reuseFailAlloc_4740_, 2, v_v_4728_);
lean_ctor_set(v_reuseFailAlloc_4740_, 3, v_l_4724_);
lean_ctor_set(v_reuseFailAlloc_4740_, 4, v___x_4737_);
v___x_4739_ = v_reuseFailAlloc_4740_;
goto v_reusejp_4738_;
}
v_reusejp_4738_:
{
return v___x_4739_;
}
}
}
}
else
{
lean_object* v_k_4745_; lean_object* v_v_4746_; lean_object* v___x_4748_; uint8_t v_isShared_4749_; uint8_t v_isSharedCheck_4758_; 
v_k_4745_ = lean_ctor_get(v_l_4136_, 1);
v_v_4746_ = lean_ctor_get(v_l_4136_, 2);
v_isSharedCheck_4758_ = !lean_is_exclusive(v_l_4136_);
if (v_isSharedCheck_4758_ == 0)
{
lean_object* v_unused_4759_; lean_object* v_unused_4760_; lean_object* v_unused_4761_; 
v_unused_4759_ = lean_ctor_get(v_l_4136_, 4);
lean_dec(v_unused_4759_);
v_unused_4760_ = lean_ctor_get(v_l_4136_, 3);
lean_dec(v_unused_4760_);
v_unused_4761_ = lean_ctor_get(v_l_4136_, 0);
lean_dec(v_unused_4761_);
v___x_4748_ = v_l_4136_;
v_isShared_4749_ = v_isSharedCheck_4758_;
goto v_resetjp_4747_;
}
else
{
lean_inc(v_v_4746_);
lean_inc(v_k_4745_);
lean_dec(v_l_4136_);
v___x_4748_ = lean_box(0);
v_isShared_4749_ = v_isSharedCheck_4758_;
goto v_resetjp_4747_;
}
v_resetjp_4747_:
{
lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_4753_; 
v___x_4750_ = lean_unsigned_to_nat(3u);
v___x_4751_ = lean_unsigned_to_nat(1u);
if (v_isShared_4749_ == 0)
{
lean_ctor_set(v___x_4748_, 3, v_r_4725_);
lean_ctor_set(v___x_4748_, 2, v_v_4135_);
lean_ctor_set(v___x_4748_, 1, v_k_4134_);
lean_ctor_set(v___x_4748_, 0, v___x_4751_);
v___x_4753_ = v___x_4748_;
goto v_reusejp_4752_;
}
else
{
lean_object* v_reuseFailAlloc_4757_; 
v_reuseFailAlloc_4757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4757_, 0, v___x_4751_);
lean_ctor_set(v_reuseFailAlloc_4757_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4757_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4757_, 3, v_r_4725_);
lean_ctor_set(v_reuseFailAlloc_4757_, 4, v_r_4725_);
v___x_4753_ = v_reuseFailAlloc_4757_;
goto v_reusejp_4752_;
}
v_reusejp_4752_:
{
lean_object* v___x_4755_; 
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v___x_4753_);
lean_ctor_set(v___x_4139_, 3, v_l_4724_);
lean_ctor_set(v___x_4139_, 2, v_v_4746_);
lean_ctor_set(v___x_4139_, 1, v_k_4745_);
lean_ctor_set(v___x_4139_, 0, v___x_4750_);
v___x_4755_ = v___x_4139_;
goto v_reusejp_4754_;
}
else
{
lean_object* v_reuseFailAlloc_4756_; 
v_reuseFailAlloc_4756_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4756_, 0, v___x_4750_);
lean_ctor_set(v_reuseFailAlloc_4756_, 1, v_k_4745_);
lean_ctor_set(v_reuseFailAlloc_4756_, 2, v_v_4746_);
lean_ctor_set(v_reuseFailAlloc_4756_, 3, v_l_4724_);
lean_ctor_set(v_reuseFailAlloc_4756_, 4, v___x_4753_);
v___x_4755_ = v_reuseFailAlloc_4756_;
goto v_reusejp_4754_;
}
v_reusejp_4754_:
{
return v___x_4755_;
}
}
}
}
}
else
{
lean_object* v_r_4762_; 
v_r_4762_ = lean_ctor_get(v_l_4136_, 4);
lean_inc(v_r_4762_);
if (!lean_is_scalar(v_r_4762_))
{
lean_object* v_k_4763_; lean_object* v_v_4764_; lean_object* v___x_4766_; uint8_t v_isShared_4767_; uint8_t v_isSharedCheck_4788_; 
lean_inc(v_l_4724_);
v_k_4763_ = lean_ctor_get(v_l_4136_, 1);
v_v_4764_ = lean_ctor_get(v_l_4136_, 2);
v_isSharedCheck_4788_ = !lean_is_exclusive(v_l_4136_);
if (v_isSharedCheck_4788_ == 0)
{
lean_object* v_unused_4789_; lean_object* v_unused_4790_; lean_object* v_unused_4791_; 
v_unused_4789_ = lean_ctor_get(v_l_4136_, 4);
lean_dec(v_unused_4789_);
v_unused_4790_ = lean_ctor_get(v_l_4136_, 3);
lean_dec(v_unused_4790_);
v_unused_4791_ = lean_ctor_get(v_l_4136_, 0);
lean_dec(v_unused_4791_);
v___x_4766_ = v_l_4136_;
v_isShared_4767_ = v_isSharedCheck_4788_;
goto v_resetjp_4765_;
}
else
{
lean_inc(v_v_4764_);
lean_inc(v_k_4763_);
lean_dec(v_l_4136_);
v___x_4766_ = lean_box(0);
v_isShared_4767_ = v_isSharedCheck_4788_;
goto v_resetjp_4765_;
}
v_resetjp_4765_:
{
lean_object* v_k_4768_; lean_object* v_v_4769_; lean_object* v___x_4771_; uint8_t v_isShared_4772_; uint8_t v_isSharedCheck_4784_; 
v_k_4768_ = lean_ctor_get(v_r_4762_, 1);
v_v_4769_ = lean_ctor_get(v_r_4762_, 2);
v_isSharedCheck_4784_ = !lean_is_exclusive(v_r_4762_);
if (v_isSharedCheck_4784_ == 0)
{
lean_object* v_unused_4785_; lean_object* v_unused_4786_; lean_object* v_unused_4787_; 
v_unused_4785_ = lean_ctor_get(v_r_4762_, 4);
lean_dec(v_unused_4785_);
v_unused_4786_ = lean_ctor_get(v_r_4762_, 3);
lean_dec(v_unused_4786_);
v_unused_4787_ = lean_ctor_get(v_r_4762_, 0);
lean_dec(v_unused_4787_);
v___x_4771_ = v_r_4762_;
v_isShared_4772_ = v_isSharedCheck_4784_;
goto v_resetjp_4770_;
}
else
{
lean_inc(v_v_4769_);
lean_inc(v_k_4768_);
lean_dec(v_r_4762_);
v___x_4771_ = lean_box(0);
v_isShared_4772_ = v_isSharedCheck_4784_;
goto v_resetjp_4770_;
}
v_resetjp_4770_:
{
lean_object* v___x_4773_; lean_object* v___x_4774_; lean_object* v___x_4776_; 
v___x_4773_ = lean_unsigned_to_nat(3u);
v___x_4774_ = lean_unsigned_to_nat(1u);
if (v_isShared_4772_ == 0)
{
lean_ctor_set(v___x_4771_, 4, v_l_4724_);
lean_ctor_set(v___x_4771_, 3, v_l_4724_);
lean_ctor_set(v___x_4771_, 2, v_v_4764_);
lean_ctor_set(v___x_4771_, 1, v_k_4763_);
lean_ctor_set(v___x_4771_, 0, v___x_4774_);
v___x_4776_ = v___x_4771_;
goto v_reusejp_4775_;
}
else
{
lean_object* v_reuseFailAlloc_4783_; 
v_reuseFailAlloc_4783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4783_, 0, v___x_4774_);
lean_ctor_set(v_reuseFailAlloc_4783_, 1, v_k_4763_);
lean_ctor_set(v_reuseFailAlloc_4783_, 2, v_v_4764_);
lean_ctor_set(v_reuseFailAlloc_4783_, 3, v_l_4724_);
lean_ctor_set(v_reuseFailAlloc_4783_, 4, v_l_4724_);
v___x_4776_ = v_reuseFailAlloc_4783_;
goto v_reusejp_4775_;
}
v_reusejp_4775_:
{
lean_object* v___x_4778_; 
if (v_isShared_4767_ == 0)
{
lean_ctor_set(v___x_4766_, 4, v_l_4724_);
lean_ctor_set(v___x_4766_, 2, v_v_4135_);
lean_ctor_set(v___x_4766_, 1, v_k_4134_);
lean_ctor_set(v___x_4766_, 0, v___x_4774_);
v___x_4778_ = v___x_4766_;
goto v_reusejp_4777_;
}
else
{
lean_object* v_reuseFailAlloc_4782_; 
v_reuseFailAlloc_4782_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4782_, 0, v___x_4774_);
lean_ctor_set(v_reuseFailAlloc_4782_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4782_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4782_, 3, v_l_4724_);
lean_ctor_set(v_reuseFailAlloc_4782_, 4, v_l_4724_);
v___x_4778_ = v_reuseFailAlloc_4782_;
goto v_reusejp_4777_;
}
v_reusejp_4777_:
{
lean_object* v___x_4780_; 
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v___x_4778_);
lean_ctor_set(v___x_4139_, 3, v___x_4776_);
lean_ctor_set(v___x_4139_, 2, v_v_4769_);
lean_ctor_set(v___x_4139_, 1, v_k_4768_);
lean_ctor_set(v___x_4139_, 0, v___x_4773_);
v___x_4780_ = v___x_4139_;
goto v_reusejp_4779_;
}
else
{
lean_object* v_reuseFailAlloc_4781_; 
v_reuseFailAlloc_4781_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4781_, 0, v___x_4773_);
lean_ctor_set(v_reuseFailAlloc_4781_, 1, v_k_4768_);
lean_ctor_set(v_reuseFailAlloc_4781_, 2, v_v_4769_);
lean_ctor_set(v_reuseFailAlloc_4781_, 3, v___x_4776_);
lean_ctor_set(v_reuseFailAlloc_4781_, 4, v___x_4778_);
v___x_4780_ = v_reuseFailAlloc_4781_;
goto v_reusejp_4779_;
}
v_reusejp_4779_:
{
return v___x_4780_;
}
}
}
}
}
}
else
{
lean_object* v___x_4792_; lean_object* v___x_4794_; 
v___x_4792_ = lean_unsigned_to_nat(2u);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v_r_4762_);
lean_ctor_set(v___x_4139_, 0, v___x_4792_);
v___x_4794_ = v___x_4139_;
goto v_reusejp_4793_;
}
else
{
lean_object* v_reuseFailAlloc_4795_; 
v_reuseFailAlloc_4795_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4795_, 0, v___x_4792_);
lean_ctor_set(v_reuseFailAlloc_4795_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4795_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4795_, 3, v_l_4136_);
lean_ctor_set(v_reuseFailAlloc_4795_, 4, v_r_4762_);
v___x_4794_ = v_reuseFailAlloc_4795_;
goto v_reusejp_4793_;
}
v_reusejp_4793_:
{
return v___x_4794_;
}
}
}
}
else
{
lean_object* v___x_4796_; lean_object* v___x_4798_; 
v___x_4796_ = lean_unsigned_to_nat(1u);
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 4, v_l_4136_);
lean_ctor_set(v___x_4139_, 0, v___x_4796_);
v___x_4798_ = v___x_4139_;
goto v_reusejp_4797_;
}
else
{
lean_object* v_reuseFailAlloc_4799_; 
v_reuseFailAlloc_4799_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4799_, 0, v___x_4796_);
lean_ctor_set(v_reuseFailAlloc_4799_, 1, v_k_4134_);
lean_ctor_set(v_reuseFailAlloc_4799_, 2, v_v_4135_);
lean_ctor_set(v_reuseFailAlloc_4799_, 3, v_l_4136_);
lean_ctor_set(v_reuseFailAlloc_4799_, 4, v_l_4136_);
v___x_4798_ = v_reuseFailAlloc_4799_;
goto v_reusejp_4797_;
}
v_reusejp_4797_:
{
return v___x_4798_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec(v_k_4132_);
lean_dec_ref(v_cmp_4131_);
return v_t_4133_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__1___redArg(lean_object* v_cmp_4802_, lean_object* v_init_4803_, lean_object* v_x_4804_){
_start:
{
if (!lean_is_scalar(v_x_4804_))
{
lean_object* v_k_4805_; lean_object* v_l_4806_; lean_object* v_r_4807_; lean_object* v___x_4808_; lean_object* v_a_4809_; lean_object* v_r_4810_; 
v_k_4805_ = lean_ctor_get(v_x_4804_, 1);
lean_inc(v_k_4805_);
v_l_4806_ = lean_ctor_get(v_x_4804_, 3);
lean_inc(v_l_4806_);
v_r_4807_ = lean_ctor_get(v_x_4804_, 4);
lean_inc(v_r_4807_);
lean_dec_ref_known(v_x_4804_, 5);
lean_inc_ref_n(v_cmp_4802_, 2);
v___x_4808_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__1___redArg(v_cmp_4802_, v_init_4803_, v_l_4806_);
v_a_4809_ = lean_ctor_get(v___x_4808_, 0);
lean_inc(v_a_4809_);
lean_dec_ref(v___x_4808_);
v_r_4810_ = l_Std_DTreeMap_Internal_Impl_erase_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__0___redArg(v_cmp_4802_, v_k_4805_, v_a_4809_);
v_init_4803_ = v_r_4810_;
v_x_4804_ = v_r_4807_;
goto _start;
}
else
{
lean_object* v___x_4812_; 
lean_dec_ref(v_cmp_4802_);
v___x_4812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4812_, 0, v_init_4803_);
return v___x_4812_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0___redArg(lean_object* v_cmp_4813_, lean_object* v_t_u2081_4814_, lean_object* v_t_u2082_4815_){
_start:
{
lean_object* v___y_4817_; lean_object* v___y_4818_; lean_object* v___y_4824_; 
if (!lean_is_scalar(v_t_u2081_4814_))
{
lean_object* v_size_4827_; 
v_size_4827_ = lean_ctor_get(v_t_u2081_4814_, 0);
lean_inc(v_size_4827_);
v___y_4824_ = v_size_4827_;
goto v___jp_4823_;
}
else
{
lean_object* v___x_4828_; 
v___x_4828_ = lean_unsigned_to_nat(0u);
v___y_4824_ = v___x_4828_;
goto v___jp_4823_;
}
v___jp_4816_:
{
uint8_t v___x_4819_; 
v___x_4819_ = lean_nat_dec_le(v___y_4817_, v___y_4818_);
if (v___x_4819_ == 0)
{
lean_object* v___x_4820_; lean_object* v_a_4821_; 
lean_dec(v___y_4818_);
lean_dec(v___y_4817_);
v___x_4820_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__1___redArg(v_cmp_4813_, v_t_u2081_4814_, v_t_u2082_4815_);
v_a_4821_ = lean_ctor_get(v___x_4820_, 0);
lean_inc(v_a_4821_);
lean_dec_ref(v___x_4820_);
return v_a_4821_;
}
else
{
lean_object* v___x_4822_; 
v___x_4822_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___redArg(v_cmp_4813_, v_t_u2082_4815_, v___y_4817_, v___y_4818_, v_t_u2081_4814_);
lean_dec(v___y_4818_);
lean_dec(v___y_4817_);
return v___x_4822_;
}
}
v___jp_4823_:
{
if (!lean_is_scalar(v_t_u2082_4815_))
{
lean_object* v_size_4825_; 
v_size_4825_ = lean_ctor_get(v_t_u2082_4815_, 0);
lean_inc(v_size_4825_);
v___y_4817_ = v___y_4824_;
v___y_4818_ = v_size_4825_;
goto v___jp_4816_;
}
else
{
lean_object* v___x_4826_; 
v___x_4826_ = lean_unsigned_to_nat(0u);
v___y_4817_ = v___y_4824_;
v___y_4818_ = v___x_4826_;
goto v___jp_4816_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_diff___redArg(lean_object* v_cmp_4829_, lean_object* v_t_u2081_4830_, lean_object* v_t_u2082_4831_){
_start:
{
lean_object* v___x_4832_; 
v___x_4832_ = l_Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0___redArg(v_cmp_4829_, v_t_u2081_4830_, v_t_u2082_4831_);
return v___x_4832_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_diff(lean_object* v_00_u03b1_4833_, lean_object* v_00_u03b2_4834_, lean_object* v_cmp_4835_, lean_object* v_t_u2081_4836_, lean_object* v_t_u2082_4837_){
_start:
{
lean_object* v___x_4838_; 
v___x_4838_ = l_Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0___redArg(v_cmp_4835_, v_t_u2081_4836_, v_t_u2082_4837_);
return v___x_4838_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0(lean_object* v_00_u03b1_4839_, lean_object* v_cmp_4840_, lean_object* v_00_u03b2_4841_, lean_object* v_t_u2081_4842_, lean_object* v_t_u2082_4843_){
_start:
{
lean_object* v___x_4844_; 
v___x_4844_ = l_Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0___redArg(v_cmp_4840_, v_t_u2081_4842_, v_t_u2082_4843_);
return v___x_4844_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__0(lean_object* v_00_u03b1_4845_, lean_object* v_cmp_4846_, lean_object* v_00_u03b2_4847_, lean_object* v_k_4848_, lean_object* v_t_4849_){
_start:
{
lean_object* v___x_4850_; 
v___x_4850_ = l_Std_DTreeMap_Internal_Impl_erase_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__0___redArg(v_cmp_4846_, v_k_4848_, v_t_4849_);
return v___x_4850_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__1(lean_object* v_00_u03b1_4851_, lean_object* v_00_u03b2_4852_, lean_object* v_cmp_4853_, lean_object* v_init_4854_, lean_object* v_x_4855_){
_start:
{
lean_object* v___x_4856_; 
v___x_4856_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__1___redArg(v_cmp_4853_, v_init_4854_, v_x_4855_);
return v___x_4856_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2(lean_object* v_00_u03b1_4857_, lean_object* v_00_u03b2_4858_, lean_object* v_cmp_4859_, lean_object* v_t_u2082_4860_, lean_object* v___y_4861_, lean_object* v___y_4862_, lean_object* v_t_4863_){
_start:
{
lean_object* v___x_4864_; 
v___x_4864_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___redArg(v_cmp_4859_, v_t_u2082_4860_, v___y_4861_, v___y_4862_, v_t_4863_);
return v___x_4864_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4865_, lean_object* v_00_u03b2_4866_, lean_object* v_cmp_4867_, lean_object* v_t_u2082_4868_, lean_object* v___y_4869_, lean_object* v___y_4870_, lean_object* v_t_4871_){
_start:
{
lean_object* v_res_4872_; 
v_res_4872_ = l_Std_DTreeMap_Internal_Impl_filter_x21___at___00Std_DTreeMap_Internal_Impl_diff_x21___at___00Std_DTreeMap_Raw_diff_spec__0_spec__2(v_00_u03b1_4865_, v_00_u03b2_4866_, v_cmp_4867_, v_t_u2082_4868_, v___y_4869_, v___y_4870_, v_t_4871_);
lean_dec(v___y_4870_);
lean_dec(v___y_4869_);
return v_res_4872_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instSDiff___redArg(lean_object* v_cmp_4873_){
_start:
{
lean_object* v___x_4874_; 
v___x_4874_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_diff), 5, 3);
lean_closure_set(v___x_4874_, 0, lean_box(0));
lean_closure_set(v___x_4874_, 1, lean_box(0));
lean_closure_set(v___x_4874_, 2, v_cmp_4873_);
return v___x_4874_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instSDiff(lean_object* v_00_u03b1_4875_, lean_object* v_00_u03b2_4876_, lean_object* v_cmp_4877_){
_start:
{
lean_object* v___x_4878_; 
v___x_4878_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_diff), 5, 3);
lean_closure_set(v___x_4878_, 0, lean_box(0));
lean_closure_set(v___x_4878_, 1, lean_box(0));
lean_closure_set(v___x_4878_, 2, v_cmp_4877_);
return v___x_4878_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_eraseMany___redArg___lam__0(lean_object* v_cmp_4879_, lean_object* v_a_4880_, lean_object* v_____s_4881_){
_start:
{
lean_object* v_r_4882_; lean_object* v___x_4883_; 
v_r_4882_ = l_Std_DTreeMap_Internal_Impl_erase_x21___redArg(v_cmp_4879_, v_a_4880_, v_____s_4881_);
v___x_4883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4883_, 0, v_r_4882_);
return v___x_4883_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_eraseMany___redArg(lean_object* v_cmp_4884_, lean_object* v_inst_4885_, lean_object* v_t_4886_, lean_object* v_l_4887_){
_start:
{
lean_object* v___f_4888_; lean_object* v___x_4889_; 
v___f_4888_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_eraseMany___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4888_, 0, v_cmp_4884_);
v___x_4889_ = lean_apply_4(v_inst_4885_, lean_box(0), v_l_4887_, v_t_4886_, v___f_4888_);
return v___x_4889_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_eraseMany(lean_object* v_00_u03b1_4890_, lean_object* v_00_u03b2_4891_, lean_object* v_cmp_4892_, lean_object* v_00_u03c1_4893_, lean_object* v_inst_4894_, lean_object* v_t_4895_, lean_object* v_l_4896_){
_start:
{
lean_object* v___f_4897_; lean_object* v___x_4898_; 
v___f_4897_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_eraseMany___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4897_, 0, v_cmp_4892_);
v___x_4898_ = lean_apply_4(v_inst_4894_, lean_box(0), v_l_4896_, v_t_4895_, v___f_4897_);
return v___x_4898_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertMany___redArg___lam__0(lean_object* v_cmp_4899_, lean_object* v_x_4900_, lean_object* v_____s_4901_){
_start:
{
lean_object* v_fst_4902_; lean_object* v_snd_4903_; lean_object* v_r_4904_; lean_object* v___x_4905_; 
v_fst_4902_ = lean_ctor_get(v_x_4900_, 0);
lean_inc(v_fst_4902_);
v_snd_4903_ = lean_ctor_get(v_x_4900_, 1);
lean_inc(v_snd_4903_);
lean_dec_ref(v_x_4900_);
v_r_4904_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_4899_, v_fst_4902_, v_snd_4903_, v_____s_4901_);
v___x_4905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4905_, 0, v_r_4904_);
return v___x_4905_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertMany___redArg(lean_object* v_cmp_4906_, lean_object* v_inst_4907_, lean_object* v_t_4908_, lean_object* v_l_4909_){
_start:
{
lean_object* v___f_4910_; lean_object* v___x_4911_; 
v___f_4910_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_insertMany___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4910_, 0, v_cmp_4906_);
v___x_4911_ = lean_apply_4(v_inst_4907_, lean_box(0), v_l_4909_, v_t_4908_, v___f_4910_);
return v___x_4911_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertMany(lean_object* v_00_u03b1_4912_, lean_object* v_cmp_4913_, lean_object* v_00_u03b2_4914_, lean_object* v_00_u03c1_4915_, lean_object* v_inst_4916_, lean_object* v_t_4917_, lean_object* v_l_4918_){
_start:
{
lean_object* v___f_4919_; lean_object* v___x_4920_; 
v___f_4919_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_insertMany___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4919_, 0, v_cmp_4913_);
v___x_4920_ = lean_apply_4(v_inst_4916_, lean_box(0), v_l_4918_, v_t_4917_, v___f_4919_);
return v___x_4920_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertManyIfNewUnit___redArg___lam__0(lean_object* v_cmp_4921_, lean_object* v_a_4922_, lean_object* v_____s_4923_){
_start:
{
uint8_t v___x_4924_; 
lean_inc(v_____s_4923_);
lean_inc(v_a_4922_);
lean_inc_ref(v_cmp_4921_);
v___x_4924_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_4921_, v_a_4922_, v_____s_4923_);
if (v___x_4924_ == 0)
{
lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; 
v___x_4925_ = lean_box(0);
v___x_4926_ = l_Std_DTreeMap_Internal_Impl_insert_x21___redArg(v_cmp_4921_, v_a_4922_, v___x_4925_, v_____s_4923_);
v___x_4927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4927_, 0, v___x_4926_);
return v___x_4927_;
}
else
{
lean_object* v___x_4928_; 
lean_dec(v_a_4922_);
lean_dec_ref(v_cmp_4921_);
v___x_4928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4928_, 0, v_____s_4923_);
return v___x_4928_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertManyIfNewUnit___redArg(lean_object* v_cmp_4929_, lean_object* v_inst_4930_, lean_object* v_t_4931_, lean_object* v_l_4932_){
_start:
{
lean_object* v___f_4933_; lean_object* v___x_4934_; 
v___f_4933_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_insertManyIfNewUnit___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4933_, 0, v_cmp_4929_);
v___x_4934_ = lean_apply_4(v_inst_4930_, lean_box(0), v_l_4932_, v_t_4931_, v___f_4933_);
return v___x_4934_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_Const_insertManyIfNewUnit(lean_object* v_00_u03b1_4935_, lean_object* v_cmp_4936_, lean_object* v_00_u03c1_4937_, lean_object* v_inst_4938_, lean_object* v_t_4939_, lean_object* v_l_4940_){
_start:
{
lean_object* v___f_4941_; lean_object* v___x_4942_; 
v___f_4941_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_Const_insertManyIfNewUnit___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4941_, 0, v_cmp_4936_);
v___x_4942_ = lean_apply_4(v_inst_4938_, lean_box(0), v_l_4940_, v_t_4939_, v___f_4941_);
return v___x_4942_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instRepr___redArg___lam__1(lean_object* v___f_4946_, lean_object* v___x_4947_, lean_object* v_m_4948_, lean_object* v_prec_4949_){
_start:
{
lean_object* v___x_4950_; lean_object* v___x_4951_; lean_object* v___x_4952_; lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4956_; 
v___x_4950_ = ((lean_object*)(l_Std_DTreeMap_Raw_instRepr___redArg___lam__1___closed__1));
v___x_4951_ = lean_box(0);
v___x_4952_ = ((lean_object*)(l_Std_DTreeMap_Raw_foldr___redArg___closed__9));
v___x_4953_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_4952_, v___f_4946_, v___x_4951_, v_m_4948_);
v___x_4954_ = l_List_repr___redArg(v___x_4947_, v___x_4953_);
v___x_4955_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4955_, 0, v___x_4950_);
lean_ctor_set(v___x_4955_, 1, v___x_4954_);
v___x_4956_ = l_Repr_addAppParen(v___x_4955_, v_prec_4949_);
return v___x_4956_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instRepr___redArg___lam__1___boxed(lean_object* v___f_4957_, lean_object* v___x_4958_, lean_object* v_m_4959_, lean_object* v_prec_4960_){
_start:
{
lean_object* v_res_4961_; 
v_res_4961_ = l_Std_DTreeMap_Raw_instRepr___redArg___lam__1(v___f_4957_, v___x_4958_, v_m_4959_, v_prec_4960_);
lean_dec(v_prec_4960_);
return v_res_4961_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instRepr___redArg(lean_object* v_inst_4962_, lean_object* v_inst_4963_){
_start:
{
lean_object* v___f_4964_; lean_object* v___x_4965_; lean_object* v___f_4966_; 
v___f_4964_ = ((lean_object*)(l_Std_DTreeMap_Raw_toList___redArg___closed__0));
v___x_4965_ = lean_alloc_closure((void*)(l_Sigma_repr___boxed), 6, 4);
lean_closure_set(v___x_4965_, 0, lean_box(0));
lean_closure_set(v___x_4965_, 1, lean_box(0));
lean_closure_set(v___x_4965_, 2, v_inst_4962_);
lean_closure_set(v___x_4965_, 3, v_inst_4963_);
v___f_4966_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Raw_instRepr___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_4966_, 0, v___f_4964_);
lean_closure_set(v___f_4966_, 1, v___x_4965_);
return v___f_4966_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instRepr(lean_object* v_00_u03b1_4967_, lean_object* v_00_u03b2_4968_, lean_object* v_cmp_4969_, lean_object* v_inst_4970_, lean_object* v_inst_4971_){
_start:
{
lean_object* v___x_4972_; 
v___x_4972_ = l_Std_DTreeMap_Raw_instRepr___redArg(v_inst_4970_, v_inst_4971_);
return v___x_4972_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Raw_instRepr___boxed(lean_object* v_00_u03b1_4973_, lean_object* v_00_u03b2_4974_, lean_object* v_cmp_4975_, lean_object* v_inst_4976_, lean_object* v_inst_4977_){
_start:
{
lean_object* v_res_4978_; 
v_res_4978_ = l_Std_DTreeMap_Raw_instRepr(v_00_u03b1_4973_, v_00_u03b2_4974_, v_cmp_4975_, v_inst_4976_, v_inst_4977_);
lean_dec_ref(v_cmp_4975_);
return v_res_4978_;
}
}
lean_object* runtime_initialize_Std_Data_DTreeMap_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_DTreeMap_Raw_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_DTreeMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_DTreeMap_Raw_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Std_DTreeMap_Raw___auto__1 = _init_l_Std_DTreeMap_Raw___auto__1();
lean_mark_persistent(l_Std_DTreeMap_Raw___auto__1);
l_Std_DTreeMap_Raw_ofList___auto__1 = _init_l_Std_DTreeMap_Raw_ofList___auto__1();
lean_mark_persistent(l_Std_DTreeMap_Raw_ofList___auto__1);
l_Std_DTreeMap_Raw_ofArray___auto__1 = _init_l_Std_DTreeMap_Raw_ofArray___auto__1();
lean_mark_persistent(l_Std_DTreeMap_Raw_ofArray___auto__1);
l_Std_DTreeMap_Raw_Const_ofList___auto__1 = _init_l_Std_DTreeMap_Raw_Const_ofList___auto__1();
lean_mark_persistent(l_Std_DTreeMap_Raw_Const_ofList___auto__1);
l_Std_DTreeMap_Raw_Const_unitOfList___auto__1 = _init_l_Std_DTreeMap_Raw_Const_unitOfList___auto__1();
lean_mark_persistent(l_Std_DTreeMap_Raw_Const_unitOfList___auto__1);
l_Std_DTreeMap_Raw_Const_ofArray___auto__1 = _init_l_Std_DTreeMap_Raw_Const_ofArray___auto__1();
lean_mark_persistent(l_Std_DTreeMap_Raw_Const_ofArray___auto__1);
l_Std_DTreeMap_Raw_Const_unitOfArray___auto__1 = _init_l_Std_DTreeMap_Raw_Const_unitOfArray___auto__1();
lean_mark_persistent(l_Std_DTreeMap_Raw_Const_unitOfArray___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_DTreeMap_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_DTreeMap_Raw_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_DTreeMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DTreeMap_Raw_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_DTreeMap_Raw_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_DTreeMap_Raw_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
