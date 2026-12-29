// Lean compiler output
// Module: Std.Data.DTreeMap.Internal.Queries
// Imports: public import Init.Data.Nat.Compare public import Std.Data.DTreeMap.Internal.Balanced public import Std.Data.DTreeMap.Internal.Ordered public import Init.BinderPredicates public import Init.Data.Option.BasicAux import Init.Data.Nat.Lemmas import Init.Data.Nat.Internal.Linear import Init.Omega import Init.RCases import Init.WFTactics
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
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall___redArg();
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "DTreeMap"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Internal"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__2_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Impl"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__3_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_~m_"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__4_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 1, 106, 2, 110, 100, 218, 30)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(27, 108, 102, 221, 169, 83, 94, 148)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__3_value),LEAN_SCALAR_PTR_LITERAL(7, 90, 101, 118, 142, 120, 198, 229)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5_value_aux_3),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__4_value),LEAN_SCALAR_PTR_LITERAL(173, 252, 101, 70, 173, 83, 175, 204)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__6_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__6_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__7 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__7_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " ~m "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__8 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__8_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__8_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__9 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__9_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__10 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__10_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__10_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__11 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__11_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__11_value),((lean_object*)(((size_t)(51) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__12 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__12_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__7_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__9_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__12_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__13 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__13_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 4}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(51) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__13_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__14 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__14_value;
LEAN_EXPORT const lean_object* l_Std_DTreeMap_Internal_Impl_term___x7em__ = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__14_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__2_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__3_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__4_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__4_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__4_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__4_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Equiv"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__5_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__6;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(0, 253, 123, 237, 128, 91, 245, 83)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__7 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__7_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 1, 106, 2, 110, 100, 218, 30)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(27, 108, 102, 221, 169, 83, 94, 148)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__3_value),LEAN_SCALAR_PTR_LITERAL(7, 90, 101, 118, 142, 120, 198, 229)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value_aux_3),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(108, 66, 18, 64, 176, 254, 8, 146)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__9 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__9_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__8_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__10 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__10_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__11 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__11_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__9_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__11_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__12 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__12_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__13 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__13_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__13_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__14 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__14_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instMembershipOfOrd___redArg();
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instMembershipOfOrd___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instMembershipOfOrd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instMembershipOfOrd___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_instDecidableMem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instDecidableMem___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_instDecidableMem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instDecidableMem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_isEmpty(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_isEmpty___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.Data.DTreeMap.Internal.Queries"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Std.DTreeMap.Internal.Impl.get!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Key is not present in map"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__3;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.getEntry!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___closed__0_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.DTreeMap.Internal.Impl.getKey!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___closed__0_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Std.DTreeMap.Internal.Impl.Const.get!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___closed__0_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__0_value;
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__1_value;
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__2_value;
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__3_value;
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__4_value;
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__5_value;
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__6_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__0_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__1_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__7 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__7_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__7_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__2_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__3_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__4_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__5_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__8 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__8_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__8_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__6_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forIn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instForInSigmaOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instForInSigmaOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instForInSigmaOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instForInSigmaOfMonad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_any___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_any___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_any___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_any___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_any___redArg___closed__0_value;
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_any___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_any___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_any(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_all___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_all___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_all(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keys___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keys___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_keys___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_keys___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_keys___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_keys___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keys___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keys(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keysArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keysArray___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_keysArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_keysArray___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_keysArray___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_keysArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keysArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keysArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_values___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_values___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_values___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_values___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_values___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_values___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_values___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_values(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_valuesArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_valuesArray___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_valuesArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_valuesArray___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_valuesArray___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_valuesArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_valuesArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_valuesArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toList___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_toList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_toList___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_toList___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_toList___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_toArray___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_toArray___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_toArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toList___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_Const_toList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_Const_toList___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_toList___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_toList___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DTreeMap_Internal_Impl_Const_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DTreeMap_Internal_Impl_Const_toArray___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_toArray___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_toArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.minEntry!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Map is empty"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__1_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntryD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntryD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntryD(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.maxEntry!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___closed__0_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntryD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntryD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntryD(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.DTreeMap.Internal.Impl.minKey!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___closed__0_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKeyD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKeyD(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKeyD___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.DTreeMap.Internal.Impl.maxKey!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___closed__0_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKeyD(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKeyD___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Std.DTreeMap.Internal.Impl.entryAtIdx!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Out-of-bounds access"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__1_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdxD___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdxD___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdxD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdxD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.keyAtIdx!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___closed__0_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdxD___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdxD___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdxD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdxD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Std.DTreeMap.Internal.Impl.Const.minEntry!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___closed__0_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntryD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntryD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntryD(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Std.DTreeMap.Internal.Impl.Const.maxEntry!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___closed__0_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntryD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntryD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntryD(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Std.DTreeMap.Internal.Impl.Const.entryAtIdx!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___closed__0_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLED___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLED___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLED(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLED___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLTD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLTD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLTD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLTD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall___redArg(){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_box(0);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall___redArg___boxed(lean_object* v___dummy_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Std_DTreeMap_Internal_Impl_instCoeTypeForall___redArg();
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instCoeTypeForall(lean_object* v_00_u03b1_5_){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_box(0);
return v___x_6_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__6(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_50_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__5));
v___x_51_ = l_String_toRawSubstring_x27(v___x_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1(lean_object* v_x_74_, lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
lean_object* v___x_77_; uint8_t v___x_78_; 
v___x_77_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5));
lean_inc(v_x_74_);
v___x_78_ = l_Lean_Syntax_isOfKind(v_x_74_, v___x_77_);
if (v___x_78_ == 0)
{
lean_object* v___x_79_; lean_object* v___x_80_; 
lean_dec(v_x_74_);
v___x_79_ = lean_box(1);
v___x_80_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_79_);
lean_ctor_set(v___x_80_, 1, v_a_76_);
return v___x_80_;
}
else
{
lean_object* v_quotContext_81_; lean_object* v_currMacroScope_82_; lean_object* v_ref_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; uint8_t v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v_quotContext_81_ = lean_ctor_get(v_a_75_, 1);
v_currMacroScope_82_ = lean_ctor_get(v_a_75_, 2);
v_ref_83_ = lean_ctor_get(v_a_75_, 5);
v___x_84_ = lean_unsigned_to_nat(0u);
v___x_85_ = l_Lean_Syntax_getArg(v_x_74_, v___x_84_);
v___x_86_ = lean_unsigned_to_nat(2u);
v___x_87_ = l_Lean_Syntax_getArg(v_x_74_, v___x_86_);
lean_dec(v_x_74_);
v___x_88_ = 0;
v___x_89_ = l_Lean_SourceInfo_fromRef(v_ref_83_, v___x_88_);
v___x_90_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__4));
v___x_91_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__6, &l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__6_once, _init_l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__6);
v___x_92_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__7));
lean_inc(v_currMacroScope_82_);
lean_inc(v_quotContext_81_);
v___x_93_ = l_Lean_addMacroScope(v_quotContext_81_, v___x_92_, v_currMacroScope_82_);
v___x_94_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__12));
lean_inc_n(v___x_89_, 2);
v___x_95_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_95_, 0, v___x_89_);
lean_ctor_set(v___x_95_, 1, v___x_91_);
lean_ctor_set(v___x_95_, 2, v___x_93_);
lean_ctor_set(v___x_95_, 3, v___x_94_);
v___x_96_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__14));
v___x_97_ = l_Lean_Syntax_node2(v___x_89_, v___x_96_, v___x_85_, v___x_87_);
v___x_98_ = l_Lean_Syntax_node2(v___x_89_, v___x_90_, v___x_95_, v___x_97_);
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v_a_76_);
return v___x_99_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___boxed(lean_object* v_x_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1(v_x_100_, v_a_101_, v_a_102_);
lean_dec_ref(v_a_101_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1(lean_object* v_x_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v___x_110_; uint8_t v___x_111_; 
v___x_110_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______macroRules__Std__DTreeMap__Internal__Impl__term___x7em____1___closed__4));
lean_inc(v_x_107_);
v___x_111_ = l_Lean_Syntax_isOfKind(v_x_107_, v___x_110_);
if (v___x_111_ == 0)
{
lean_object* v___x_112_; lean_object* v___x_113_; 
lean_dec(v_x_107_);
v___x_112_ = lean_box(0);
v___x_113_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_113_, 0, v___x_112_);
lean_ctor_set(v___x_113_, 1, v_a_109_);
return v___x_113_;
}
else
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_114_ = lean_unsigned_to_nat(0u);
v___x_115_ = l_Lean_Syntax_getArg(v_x_107_, v___x_114_);
v___x_116_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1___closed__1));
lean_inc(v___x_115_);
v___x_117_ = l_Lean_Syntax_isOfKind(v___x_115_, v___x_116_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; lean_object* v___x_119_; 
lean_dec(v___x_115_);
lean_dec(v_x_107_);
v___x_118_ = lean_box(0);
v___x_119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
lean_ctor_set(v___x_119_, 1, v_a_109_);
return v___x_119_;
}
else
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; uint8_t v___x_123_; 
v___x_120_ = lean_unsigned_to_nat(1u);
v___x_121_ = l_Lean_Syntax_getArg(v_x_107_, v___x_120_);
lean_dec(v_x_107_);
v___x_122_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_121_);
v___x_123_ = l_Lean_Syntax_matchesNull(v___x_121_, v___x_122_);
if (v___x_123_ == 0)
{
lean_object* v___x_124_; lean_object* v___x_125_; 
lean_dec(v___x_121_);
lean_dec(v___x_115_);
v___x_124_ = lean_box(0);
v___x_125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v_a_109_);
return v___x_125_;
}
else
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v_ref_128_; uint8_t v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_126_ = l_Lean_Syntax_getArg(v___x_121_, v___x_114_);
v___x_127_ = l_Lean_Syntax_getArg(v___x_121_, v___x_120_);
lean_dec(v___x_121_);
v_ref_128_ = l_Lean_replaceRef(v___x_115_, v_a_108_);
lean_dec(v___x_115_);
v___x_129_ = 0;
v___x_130_ = l_Lean_SourceInfo_fromRef(v_ref_128_, v___x_129_);
lean_dec(v_ref_128_);
v___x_131_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__5));
v___x_132_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_term___x7em___00__closed__8));
lean_inc(v___x_130_);
v___x_133_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_133_, 0, v___x_130_);
lean_ctor_set(v___x_133_, 1, v___x_132_);
v___x_134_ = l_Lean_Syntax_node3(v___x_130_, v___x_131_, v___x_126_, v___x_133_, v___x_127_);
v___x_135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_135_, 0, v___x_134_);
lean_ctor_set(v___x_135_, 1, v_a_109_);
return v___x_135_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1___boxed(lean_object* v_x_136_, lean_object* v_a_137_, lean_object* v_a_138_){
_start:
{
lean_object* v_res_139_; 
v_res_139_ = l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Queries______unexpand__Std__DTreeMap__Internal__Impl__Equiv__1(v_x_136_, v_a_137_, v_a_138_);
lean_dec(v_a_137_);
return v_res_139_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___redArg(lean_object* v_inst_140_, lean_object* v_k_141_, lean_object* v_t_142_){
_start:
{
if (!lean_is_scalar(v_t_142_))
{
lean_object* v_k_143_; lean_object* v_l_144_; lean_object* v_r_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
v_k_143_ = lean_ctor_get(v_t_142_, 1);
lean_inc(v_k_143_);
v_l_144_ = lean_ctor_get(v_t_142_, 3);
lean_inc(v_l_144_);
v_r_145_ = lean_ctor_get(v_t_142_, 4);
lean_inc(v_r_145_);
lean_dec_ref_known(v_t_142_, 5);
lean_inc_ref(v_inst_140_);
lean_inc(v_k_141_);
v___x_146_ = lean_apply_2(v_inst_140_, v_k_141_, v_k_143_);
v___x_147_ = lean_unbox(v___x_146_);
switch(v___x_147_)
{
case 0:
{
lean_dec(v_r_145_);
v_t_142_ = v_l_144_;
goto _start;
}
case 1:
{
uint8_t v___x_149_; 
lean_dec(v_r_145_);
lean_dec(v_l_144_);
lean_dec(v_k_141_);
lean_dec_ref(v_inst_140_);
v___x_149_ = 1;
return v___x_149_;
}
case 2:
{
lean_dec(v_l_144_);
v_t_142_ = v_r_145_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_151_; 
lean_dec(v_k_141_);
lean_dec_ref(v_inst_140_);
v___x_151_ = 0;
return v___x_151_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___redArg___boxed(lean_object* v_inst_152_, lean_object* v_k_153_, lean_object* v_t_154_){
_start:
{
uint8_t v_res_155_; lean_object* v_r_156_; 
v_res_155_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_inst_152_, v_k_153_, v_t_154_);
v_r_156_ = lean_box(v_res_155_);
return v_r_156_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains(lean_object* v_00_u03b1_157_, lean_object* v_00_u03b2_158_, lean_object* v_inst_159_, lean_object* v_k_160_, lean_object* v_t_161_){
_start:
{
uint8_t v___x_162_; 
v___x_162_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_inst_159_, v_k_160_, v_t_161_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___boxed(lean_object* v_00_u03b1_163_, lean_object* v_00_u03b2_164_, lean_object* v_inst_165_, lean_object* v_k_166_, lean_object* v_t_167_){
_start:
{
uint8_t v_res_168_; lean_object* v_r_169_; 
v_res_168_ = l_Std_DTreeMap_Internal_Impl_contains(v_00_u03b1_163_, v_00_u03b2_164_, v_inst_165_, v_k_166_, v_t_167_);
v_r_169_ = lean_box(v_res_168_);
return v_r_169_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instMembershipOfOrd___redArg(){
_start:
{
lean_object* v___x_171_; 
v___x_171_ = lean_box(0);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instMembershipOfOrd___redArg___boxed(lean_object* v___dummy_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l_Std_DTreeMap_Internal_Impl_instMembershipOfOrd___redArg();
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instMembershipOfOrd(lean_object* v_00_u03b1_174_, lean_object* v_00_u03b2_175_, lean_object* v_inst_176_){
_start:
{
lean_object* v___x_177_; 
v___x_177_ = lean_box(0);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instMembershipOfOrd___boxed(lean_object* v_00_u03b1_178_, lean_object* v_00_u03b2_179_, lean_object* v_inst_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l_Std_DTreeMap_Internal_Impl_instMembershipOfOrd(v_00_u03b1_178_, v_00_u03b2_179_, v_inst_180_);
lean_dec_ref(v_inst_180_);
return v_res_181_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_instDecidableMem___redArg(lean_object* v_inst_182_, lean_object* v_m_183_, lean_object* v_a_184_){
_start:
{
uint8_t v___x_185_; 
v___x_185_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_inst_182_, v_a_184_, v_m_183_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instDecidableMem___redArg___boxed(lean_object* v_inst_186_, lean_object* v_m_187_, lean_object* v_a_188_){
_start:
{
uint8_t v_res_189_; lean_object* v_r_190_; 
v_res_189_ = l_Std_DTreeMap_Internal_Impl_instDecidableMem___redArg(v_inst_186_, v_m_187_, v_a_188_);
v_r_190_ = lean_box(v_res_189_);
return v_r_190_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_instDecidableMem(lean_object* v_00_u03b1_191_, lean_object* v_00_u03b2_192_, lean_object* v_inst_193_, lean_object* v_m_194_, lean_object* v_a_195_){
_start:
{
uint8_t v___x_196_; 
v___x_196_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_inst_193_, v_a_195_, v_m_194_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instDecidableMem___boxed(lean_object* v_00_u03b1_197_, lean_object* v_00_u03b2_198_, lean_object* v_inst_199_, lean_object* v_m_200_, lean_object* v_a_201_){
_start:
{
uint8_t v_res_202_; lean_object* v_r_203_; 
v_res_202_ = l_Std_DTreeMap_Internal_Impl_instDecidableMem(v_00_u03b1_197_, v_00_u03b2_198_, v_inst_199_, v_m_200_, v_a_201_);
v_r_203_ = lean_box(v_res_202_);
return v_r_203_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_isEmpty___redArg(lean_object* v_t_204_){
_start:
{
if (!lean_is_scalar(v_t_204_))
{
uint8_t v___x_205_; 
v___x_205_ = 0;
return v___x_205_;
}
else
{
uint8_t v___x_206_; 
v___x_206_ = 1;
return v___x_206_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_isEmpty___redArg___boxed(lean_object* v_t_207_){
_start:
{
uint8_t v_res_208_; lean_object* v_r_209_; 
v_res_208_ = l_Std_DTreeMap_Internal_Impl_isEmpty___redArg(v_t_207_);
lean_dec(v_t_207_);
v_r_209_ = lean_box(v_res_208_);
return v_r_209_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_isEmpty(lean_object* v_00_u03b1_210_, lean_object* v_00_u03b2_211_, lean_object* v_t_212_){
_start:
{
if (!lean_is_scalar(v_t_212_))
{
uint8_t v___x_213_; 
v___x_213_ = 0;
return v___x_213_;
}
else
{
uint8_t v___x_214_; 
v___x_214_ = 1;
return v___x_214_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_isEmpty___boxed(lean_object* v_00_u03b1_215_, lean_object* v_00_u03b2_216_, lean_object* v_t_217_){
_start:
{
uint8_t v_res_218_; lean_object* v_r_219_; 
v_res_218_ = l_Std_DTreeMap_Internal_Impl_isEmpty(v_00_u03b1_215_, v_00_u03b2_216_, v_t_217_);
lean_dec(v_t_217_);
v_r_219_ = lean_box(v_res_218_);
return v_r_219_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f___redArg(lean_object* v_inst_220_, lean_object* v_t_221_, lean_object* v_k_222_){
_start:
{
if (!lean_is_scalar(v_t_221_))
{
lean_object* v_k_223_; lean_object* v_v_224_; lean_object* v_l_225_; lean_object* v_r_226_; lean_object* v___x_227_; uint8_t v___x_228_; 
v_k_223_ = lean_ctor_get(v_t_221_, 1);
lean_inc(v_k_223_);
v_v_224_ = lean_ctor_get(v_t_221_, 2);
lean_inc(v_v_224_);
v_l_225_ = lean_ctor_get(v_t_221_, 3);
lean_inc(v_l_225_);
v_r_226_ = lean_ctor_get(v_t_221_, 4);
lean_inc(v_r_226_);
lean_dec_ref_known(v_t_221_, 5);
lean_inc_ref(v_inst_220_);
lean_inc(v_k_222_);
v___x_227_ = lean_apply_2(v_inst_220_, v_k_222_, v_k_223_);
v___x_228_ = lean_unbox(v___x_227_);
switch(v___x_228_)
{
case 0:
{
lean_dec(v_r_226_);
lean_dec(v_v_224_);
v_t_221_ = v_l_225_;
goto _start;
}
case 1:
{
lean_object* v___x_230_; 
lean_dec(v_r_226_);
lean_dec(v_l_225_);
lean_dec(v_k_222_);
lean_dec_ref(v_inst_220_);
v___x_230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_230_, 0, v_v_224_);
return v___x_230_;
}
case 2:
{
lean_dec(v_l_225_);
lean_dec(v_v_224_);
v_t_221_ = v_r_226_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_232_; 
lean_dec(v_k_222_);
lean_dec_ref(v_inst_220_);
v___x_232_ = lean_box(0);
return v___x_232_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x3f(lean_object* v_00_u03b1_233_, lean_object* v_00_u03b2_234_, lean_object* v_inst_235_, lean_object* v_inst_236_, lean_object* v_t_237_, lean_object* v_k_238_){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = l_Std_DTreeMap_Internal_Impl_get_x3f___redArg(v_inst_235_, v_t_237_, v_k_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get___redArg(lean_object* v_inst_240_, lean_object* v_t_241_, lean_object* v_k_242_){
_start:
{
lean_object* v_k_243_; lean_object* v_v_244_; lean_object* v_l_245_; lean_object* v_r_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v_k_243_ = lean_ctor_get(v_t_241_, 1);
lean_inc(v_k_243_);
v_v_244_ = lean_ctor_get(v_t_241_, 2);
lean_inc(v_v_244_);
v_l_245_ = lean_ctor_get(v_t_241_, 3);
lean_inc(v_l_245_);
v_r_246_ = lean_ctor_get(v_t_241_, 4);
lean_inc(v_r_246_);
lean_dec(v_t_241_);
lean_inc_ref(v_inst_240_);
lean_inc(v_k_242_);
v___x_247_ = lean_apply_2(v_inst_240_, v_k_242_, v_k_243_);
v___x_248_ = lean_unbox(v___x_247_);
switch(v___x_248_)
{
case 0:
{
lean_dec(v_r_246_);
lean_dec(v_v_244_);
v_t_241_ = v_l_245_;
goto _start;
}
case 1:
{
lean_dec(v_r_246_);
lean_dec(v_l_245_);
lean_dec(v_k_242_);
lean_dec_ref(v_inst_240_);
return v_v_244_;
}
case 2:
{
lean_dec(v_l_245_);
lean_dec(v_v_244_);
v_t_241_ = v_r_246_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get(lean_object* v_00_u03b1_251_, lean_object* v_00_u03b2_252_, lean_object* v_inst_253_, lean_object* v_inst_254_, lean_object* v_t_255_, lean_object* v_k_256_, lean_object* v_hlk_257_){
_start:
{
lean_object* v___x_258_; 
v___x_258_ = l_Std_DTreeMap_Internal_Impl_get___redArg(v_inst_253_, v_t_255_, v_k_256_);
return v___x_258_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_262_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__2));
v___x_263_ = lean_unsigned_to_nat(13u);
v___x_264_ = lean_unsigned_to_nat(108u);
v___x_265_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__1));
v___x_266_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_267_ = l_mkPanicMessageWithDecl(v___x_266_, v___x_265_, v___x_264_, v___x_263_, v___x_262_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21___redArg(lean_object* v_inst_268_, lean_object* v_t_269_, lean_object* v_k_270_, lean_object* v_inst_271_){
_start:
{
if (!lean_is_scalar(v_t_269_))
{
lean_object* v_k_272_; lean_object* v_v_273_; lean_object* v_l_274_; lean_object* v_r_275_; lean_object* v___x_276_; uint8_t v___x_277_; 
v_k_272_ = lean_ctor_get(v_t_269_, 1);
lean_inc(v_k_272_);
v_v_273_ = lean_ctor_get(v_t_269_, 2);
lean_inc(v_v_273_);
v_l_274_ = lean_ctor_get(v_t_269_, 3);
lean_inc(v_l_274_);
v_r_275_ = lean_ctor_get(v_t_269_, 4);
lean_inc(v_r_275_);
lean_dec_ref_known(v_t_269_, 5);
lean_inc_ref(v_inst_268_);
lean_inc(v_k_270_);
v___x_276_ = lean_apply_2(v_inst_268_, v_k_270_, v_k_272_);
v___x_277_ = lean_unbox(v___x_276_);
switch(v___x_277_)
{
case 0:
{
lean_dec(v_r_275_);
lean_dec(v_v_273_);
v_t_269_ = v_l_274_;
goto _start;
}
case 1:
{
lean_dec(v_r_275_);
lean_dec(v_l_274_);
lean_dec(v_k_270_);
lean_dec_ref(v_inst_268_);
return v_v_273_;
}
case 2:
{
lean_dec(v_l_274_);
lean_dec(v_v_273_);
v_t_269_ = v_r_275_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_280_; lean_object* v___x_281_; 
lean_dec(v_k_270_);
lean_dec_ref(v_inst_268_);
v___x_280_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__3);
v___x_281_ = l_panic___redArg(v_inst_271_, v___x_280_);
return v___x_281_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21___redArg___boxed(lean_object* v_inst_282_, lean_object* v_t_283_, lean_object* v_k_284_, lean_object* v_inst_285_){
_start:
{
lean_object* v_res_286_; 
v_res_286_ = l_Std_DTreeMap_Internal_Impl_get_x21___redArg(v_inst_282_, v_t_283_, v_k_284_, v_inst_285_);
lean_dec(v_inst_285_);
return v_res_286_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21(lean_object* v_00_u03b1_287_, lean_object* v_00_u03b2_288_, lean_object* v_inst_289_, lean_object* v_inst_290_, lean_object* v_t_291_, lean_object* v_k_292_, lean_object* v_inst_293_){
_start:
{
lean_object* v___x_294_; 
v___x_294_ = l_Std_DTreeMap_Internal_Impl_get_x21___redArg(v_inst_289_, v_t_291_, v_k_292_, v_inst_293_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_get_x21___boxed(lean_object* v_00_u03b1_295_, lean_object* v_00_u03b2_296_, lean_object* v_inst_297_, lean_object* v_inst_298_, lean_object* v_t_299_, lean_object* v_k_300_, lean_object* v_inst_301_){
_start:
{
lean_object* v_res_302_; 
v_res_302_ = l_Std_DTreeMap_Internal_Impl_get_x21(v_00_u03b1_295_, v_00_u03b2_296_, v_inst_297_, v_inst_298_, v_t_299_, v_k_300_, v_inst_301_);
lean_dec(v_inst_301_);
return v_res_302_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD___redArg(lean_object* v_inst_303_, lean_object* v_t_304_, lean_object* v_k_305_, lean_object* v_fallback_306_){
_start:
{
if (!lean_is_scalar(v_t_304_))
{
lean_object* v_k_307_; lean_object* v_v_308_; lean_object* v_l_309_; lean_object* v_r_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v_k_307_ = lean_ctor_get(v_t_304_, 1);
lean_inc(v_k_307_);
v_v_308_ = lean_ctor_get(v_t_304_, 2);
lean_inc(v_v_308_);
v_l_309_ = lean_ctor_get(v_t_304_, 3);
lean_inc(v_l_309_);
v_r_310_ = lean_ctor_get(v_t_304_, 4);
lean_inc(v_r_310_);
lean_dec_ref_known(v_t_304_, 5);
lean_inc_ref(v_inst_303_);
lean_inc(v_k_305_);
v___x_311_ = lean_apply_2(v_inst_303_, v_k_305_, v_k_307_);
v___x_312_ = lean_unbox(v___x_311_);
switch(v___x_312_)
{
case 0:
{
lean_dec(v_r_310_);
lean_dec(v_v_308_);
v_t_304_ = v_l_309_;
goto _start;
}
case 1:
{
lean_dec(v_r_310_);
lean_dec(v_l_309_);
lean_dec(v_k_305_);
lean_dec_ref(v_inst_303_);
return v_v_308_;
}
case 2:
{
lean_dec(v_l_309_);
lean_dec(v_v_308_);
v_t_304_ = v_r_310_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_k_305_);
lean_dec_ref(v_inst_303_);
lean_inc(v_fallback_306_);
return v_fallback_306_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD___redArg___boxed(lean_object* v_inst_315_, lean_object* v_t_316_, lean_object* v_k_317_, lean_object* v_fallback_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_Std_DTreeMap_Internal_Impl_getD___redArg(v_inst_315_, v_t_316_, v_k_317_, v_fallback_318_);
lean_dec(v_fallback_318_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD(lean_object* v_00_u03b1_320_, lean_object* v_00_u03b2_321_, lean_object* v_inst_322_, lean_object* v_inst_323_, lean_object* v_t_324_, lean_object* v_k_325_, lean_object* v_fallback_326_){
_start:
{
lean_object* v___x_327_; 
v___x_327_ = l_Std_DTreeMap_Internal_Impl_getD___redArg(v_inst_322_, v_t_324_, v_k_325_, v_fallback_326_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getD___boxed(lean_object* v_00_u03b1_328_, lean_object* v_00_u03b2_329_, lean_object* v_inst_330_, lean_object* v_inst_331_, lean_object* v_t_332_, lean_object* v_k_333_, lean_object* v_fallback_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l_Std_DTreeMap_Internal_Impl_getD(v_00_u03b1_328_, v_00_u03b2_329_, v_inst_330_, v_inst_331_, v_t_332_, v_k_333_, v_fallback_334_);
lean_dec(v_fallback_334_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f___redArg(lean_object* v_inst_336_, lean_object* v_t_337_, lean_object* v_k_338_){
_start:
{
if (!lean_is_scalar(v_t_337_))
{
lean_object* v_k_339_; lean_object* v_v_340_; lean_object* v_l_341_; lean_object* v_r_342_; lean_object* v___x_343_; uint8_t v___x_344_; 
v_k_339_ = lean_ctor_get(v_t_337_, 1);
lean_inc_n(v_k_339_, 2);
v_v_340_ = lean_ctor_get(v_t_337_, 2);
lean_inc(v_v_340_);
v_l_341_ = lean_ctor_get(v_t_337_, 3);
lean_inc(v_l_341_);
v_r_342_ = lean_ctor_get(v_t_337_, 4);
lean_inc(v_r_342_);
lean_dec_ref_known(v_t_337_, 5);
lean_inc_ref(v_inst_336_);
lean_inc(v_k_338_);
v___x_343_ = lean_apply_2(v_inst_336_, v_k_338_, v_k_339_);
v___x_344_ = lean_unbox(v___x_343_);
switch(v___x_344_)
{
case 0:
{
lean_dec(v_r_342_);
lean_dec(v_v_340_);
lean_dec(v_k_339_);
v_t_337_ = v_l_341_;
goto _start;
}
case 1:
{
lean_object* v___x_346_; lean_object* v___x_347_; 
lean_dec(v_r_342_);
lean_dec(v_l_341_);
lean_dec(v_k_338_);
lean_dec_ref(v_inst_336_);
v___x_346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_346_, 0, v_k_339_);
lean_ctor_set(v___x_346_, 1, v_v_340_);
v___x_347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_347_, 0, v___x_346_);
return v___x_347_;
}
case 2:
{
lean_dec(v_l_341_);
lean_dec(v_v_340_);
lean_dec(v_k_339_);
v_t_337_ = v_r_342_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_349_; 
lean_dec(v_k_338_);
lean_dec_ref(v_inst_336_);
v___x_349_ = lean_box(0);
return v___x_349_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x3f(lean_object* v_00_u03b1_350_, lean_object* v_00_u03b2_351_, lean_object* v_inst_352_, lean_object* v_t_353_, lean_object* v_k_354_){
_start:
{
lean_object* v___x_355_; 
v___x_355_ = l_Std_DTreeMap_Internal_Impl_getEntry_x3f___redArg(v_inst_352_, v_t_353_, v_k_354_);
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry___redArg(lean_object* v_inst_356_, lean_object* v_t_357_, lean_object* v_k_358_){
_start:
{
lean_object* v_k_359_; lean_object* v_v_360_; lean_object* v_l_361_; lean_object* v_r_362_; lean_object* v___x_363_; uint8_t v___x_364_; 
v_k_359_ = lean_ctor_get(v_t_357_, 1);
lean_inc_n(v_k_359_, 2);
v_v_360_ = lean_ctor_get(v_t_357_, 2);
lean_inc(v_v_360_);
v_l_361_ = lean_ctor_get(v_t_357_, 3);
lean_inc(v_l_361_);
v_r_362_ = lean_ctor_get(v_t_357_, 4);
lean_inc(v_r_362_);
lean_dec(v_t_357_);
lean_inc_ref(v_inst_356_);
lean_inc(v_k_358_);
v___x_363_ = lean_apply_2(v_inst_356_, v_k_358_, v_k_359_);
v___x_364_ = lean_unbox(v___x_363_);
switch(v___x_364_)
{
case 0:
{
lean_dec(v_r_362_);
lean_dec(v_v_360_);
lean_dec(v_k_359_);
v_t_357_ = v_l_361_;
goto _start;
}
case 1:
{
lean_object* v___x_366_; 
lean_dec(v_r_362_);
lean_dec(v_l_361_);
lean_dec(v_k_358_);
lean_dec_ref(v_inst_356_);
v___x_366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_366_, 0, v_k_359_);
lean_ctor_set(v___x_366_, 1, v_v_360_);
return v___x_366_;
}
case 2:
{
lean_dec(v_l_361_);
lean_dec(v_v_360_);
lean_dec(v_k_359_);
v_t_357_ = v_r_362_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry(lean_object* v_00_u03b1_368_, lean_object* v_00_u03b2_369_, lean_object* v_inst_370_, lean_object* v_t_371_, lean_object* v_k_372_, lean_object* v_hlk_373_){
_start:
{
lean_object* v___x_374_; 
v___x_374_ = l_Std_DTreeMap_Internal_Impl_getEntry___redArg(v_inst_370_, v_t_371_, v_k_372_);
return v___x_374_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_376_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__2));
v___x_377_ = lean_unsigned_to_nat(13u);
v___x_378_ = lean_unsigned_to_nat(147u);
v___x_379_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___closed__0));
v___x_380_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_381_ = l_mkPanicMessageWithDecl(v___x_380_, v___x_379_, v___x_378_, v___x_377_, v___x_376_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg(lean_object* v_inst_382_, lean_object* v_inst_383_, lean_object* v_t_384_, lean_object* v_k_385_){
_start:
{
if (!lean_is_scalar(v_t_384_))
{
lean_object* v_k_386_; lean_object* v_v_387_; lean_object* v_l_388_; lean_object* v_r_389_; lean_object* v___x_390_; uint8_t v___x_391_; 
v_k_386_ = lean_ctor_get(v_t_384_, 1);
lean_inc_n(v_k_386_, 2);
v_v_387_ = lean_ctor_get(v_t_384_, 2);
lean_inc(v_v_387_);
v_l_388_ = lean_ctor_get(v_t_384_, 3);
lean_inc(v_l_388_);
v_r_389_ = lean_ctor_get(v_t_384_, 4);
lean_inc(v_r_389_);
lean_dec_ref_known(v_t_384_, 5);
lean_inc_ref(v_inst_382_);
lean_inc(v_k_385_);
v___x_390_ = lean_apply_2(v_inst_382_, v_k_385_, v_k_386_);
v___x_391_ = lean_unbox(v___x_390_);
switch(v___x_391_)
{
case 0:
{
lean_dec(v_r_389_);
lean_dec(v_v_387_);
lean_dec(v_k_386_);
v_t_384_ = v_l_388_;
goto _start;
}
case 1:
{
lean_object* v___x_393_; 
lean_dec(v_r_389_);
lean_dec(v_l_388_);
lean_dec(v_k_385_);
lean_dec_ref(v_inst_382_);
v___x_393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_393_, 0, v_k_386_);
lean_ctor_set(v___x_393_, 1, v_v_387_);
return v___x_393_;
}
case 2:
{
lean_dec(v_l_388_);
lean_dec(v_v_387_);
lean_dec(v_k_386_);
v_t_384_ = v_r_389_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_395_; lean_object* v___x_396_; 
lean_dec(v_k_385_);
lean_dec_ref(v_inst_382_);
v___x_395_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___closed__1, &l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___closed__1);
v___x_396_ = l_panic___redArg(v_inst_383_, v___x_395_);
return v___x_396_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg___boxed(lean_object* v_inst_397_, lean_object* v_inst_398_, lean_object* v_t_399_, lean_object* v_k_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg(v_inst_397_, v_inst_398_, v_t_399_, v_k_400_);
lean_dec_ref(v_inst_398_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21(lean_object* v_00_u03b1_402_, lean_object* v_00_u03b2_403_, lean_object* v_inst_404_, lean_object* v_inst_405_, lean_object* v_t_406_, lean_object* v_k_407_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21___redArg(v_inst_404_, v_inst_405_, v_t_406_, v_k_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntry_x21___boxed(lean_object* v_00_u03b1_409_, lean_object* v_00_u03b2_410_, lean_object* v_inst_411_, lean_object* v_inst_412_, lean_object* v_t_413_, lean_object* v_k_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l_Std_DTreeMap_Internal_Impl_getEntry_x21(v_00_u03b1_409_, v_00_u03b2_410_, v_inst_411_, v_inst_412_, v_t_413_, v_k_414_);
lean_dec_ref(v_inst_412_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD___redArg(lean_object* v_inst_416_, lean_object* v_t_417_, lean_object* v_k_418_, lean_object* v_fallback_419_){
_start:
{
if (!lean_is_scalar(v_t_417_))
{
lean_object* v_k_420_; lean_object* v_v_421_; lean_object* v_l_422_; lean_object* v_r_423_; lean_object* v___x_424_; uint8_t v___x_425_; 
v_k_420_ = lean_ctor_get(v_t_417_, 1);
lean_inc_n(v_k_420_, 2);
v_v_421_ = lean_ctor_get(v_t_417_, 2);
lean_inc(v_v_421_);
v_l_422_ = lean_ctor_get(v_t_417_, 3);
lean_inc(v_l_422_);
v_r_423_ = lean_ctor_get(v_t_417_, 4);
lean_inc(v_r_423_);
lean_dec_ref_known(v_t_417_, 5);
lean_inc_ref(v_inst_416_);
lean_inc(v_k_418_);
v___x_424_ = lean_apply_2(v_inst_416_, v_k_418_, v_k_420_);
v___x_425_ = lean_unbox(v___x_424_);
switch(v___x_425_)
{
case 0:
{
lean_dec(v_r_423_);
lean_dec(v_v_421_);
lean_dec(v_k_420_);
v_t_417_ = v_l_422_;
goto _start;
}
case 1:
{
lean_object* v___x_427_; 
lean_dec(v_r_423_);
lean_dec(v_l_422_);
lean_dec(v_k_418_);
lean_dec_ref(v_inst_416_);
v___x_427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_427_, 0, v_k_420_);
lean_ctor_set(v___x_427_, 1, v_v_421_);
return v___x_427_;
}
case 2:
{
lean_dec(v_l_422_);
lean_dec(v_v_421_);
lean_dec(v_k_420_);
v_t_417_ = v_r_423_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_k_418_);
lean_dec_ref(v_inst_416_);
lean_inc_ref(v_fallback_419_);
return v_fallback_419_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD___redArg___boxed(lean_object* v_inst_429_, lean_object* v_t_430_, lean_object* v_k_431_, lean_object* v_fallback_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l_Std_DTreeMap_Internal_Impl_getEntryD___redArg(v_inst_429_, v_t_430_, v_k_431_, v_fallback_432_);
lean_dec_ref(v_fallback_432_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD(lean_object* v_00_u03b1_434_, lean_object* v_00_u03b2_435_, lean_object* v_inst_436_, lean_object* v_t_437_, lean_object* v_k_438_, lean_object* v_fallback_439_){
_start:
{
lean_object* v___x_440_; 
v___x_440_ = l_Std_DTreeMap_Internal_Impl_getEntryD___redArg(v_inst_436_, v_t_437_, v_k_438_, v_fallback_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryD___boxed(lean_object* v_00_u03b1_441_, lean_object* v_00_u03b2_442_, lean_object* v_inst_443_, lean_object* v_t_444_, lean_object* v_k_445_, lean_object* v_fallback_446_){
_start:
{
lean_object* v_res_447_; 
v_res_447_ = l_Std_DTreeMap_Internal_Impl_getEntryD(v_00_u03b1_441_, v_00_u03b2_442_, v_inst_443_, v_t_444_, v_k_445_, v_fallback_446_);
lean_dec_ref(v_fallback_446_);
return v_res_447_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f___redArg(lean_object* v_inst_448_, lean_object* v_t_449_, lean_object* v_k_450_){
_start:
{
if (!lean_is_scalar(v_t_449_))
{
lean_object* v_k_451_; lean_object* v_l_452_; lean_object* v_r_453_; lean_object* v___x_454_; uint8_t v___x_455_; 
v_k_451_ = lean_ctor_get(v_t_449_, 1);
lean_inc_n(v_k_451_, 2);
v_l_452_ = lean_ctor_get(v_t_449_, 3);
lean_inc(v_l_452_);
v_r_453_ = lean_ctor_get(v_t_449_, 4);
lean_inc(v_r_453_);
lean_dec_ref_known(v_t_449_, 5);
lean_inc_ref(v_inst_448_);
lean_inc(v_k_450_);
v___x_454_ = lean_apply_2(v_inst_448_, v_k_450_, v_k_451_);
v___x_455_ = lean_unbox(v___x_454_);
switch(v___x_455_)
{
case 0:
{
lean_dec(v_r_453_);
lean_dec(v_k_451_);
v_t_449_ = v_l_452_;
goto _start;
}
case 1:
{
lean_object* v___x_457_; 
lean_dec(v_r_453_);
lean_dec(v_l_452_);
lean_dec(v_k_450_);
lean_dec_ref(v_inst_448_);
v___x_457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_457_, 0, v_k_451_);
return v___x_457_;
}
case 2:
{
lean_dec(v_l_452_);
lean_dec(v_k_451_);
v_t_449_ = v_r_453_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_459_; 
lean_dec(v_k_450_);
lean_dec_ref(v_inst_448_);
v___x_459_ = lean_box(0);
return v___x_459_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x3f(lean_object* v_00_u03b1_460_, lean_object* v_00_u03b2_461_, lean_object* v_inst_462_, lean_object* v_t_463_, lean_object* v_k_464_){
_start:
{
lean_object* v___x_465_; 
v___x_465_ = l_Std_DTreeMap_Internal_Impl_getKey_x3f___redArg(v_inst_462_, v_t_463_, v_k_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey___redArg(lean_object* v_inst_466_, lean_object* v_t_467_, lean_object* v_k_468_){
_start:
{
lean_object* v_k_469_; lean_object* v_l_470_; lean_object* v_r_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
v_k_469_ = lean_ctor_get(v_t_467_, 1);
lean_inc_n(v_k_469_, 2);
v_l_470_ = lean_ctor_get(v_t_467_, 3);
lean_inc(v_l_470_);
v_r_471_ = lean_ctor_get(v_t_467_, 4);
lean_inc(v_r_471_);
lean_dec(v_t_467_);
lean_inc_ref(v_inst_466_);
lean_inc(v_k_468_);
v___x_472_ = lean_apply_2(v_inst_466_, v_k_468_, v_k_469_);
v___x_473_ = lean_unbox(v___x_472_);
switch(v___x_473_)
{
case 0:
{
lean_dec(v_r_471_);
lean_dec(v_k_469_);
v_t_467_ = v_l_470_;
goto _start;
}
case 1:
{
lean_dec(v_r_471_);
lean_dec(v_l_470_);
lean_dec(v_k_468_);
lean_dec_ref(v_inst_466_);
return v_k_469_;
}
case 2:
{
lean_dec(v_l_470_);
lean_dec(v_k_469_);
v_t_467_ = v_r_471_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey(lean_object* v_00_u03b1_476_, lean_object* v_00_u03b2_477_, lean_object* v_inst_478_, lean_object* v_t_479_, lean_object* v_k_480_, lean_object* v_hlk_481_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l_Std_DTreeMap_Internal_Impl_getKey___redArg(v_inst_478_, v_t_479_, v_k_480_);
return v___x_482_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_484_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__2));
v___x_485_ = lean_unsigned_to_nat(13u);
v___x_486_ = lean_unsigned_to_nat(186u);
v___x_487_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___closed__0));
v___x_488_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_489_ = l_mkPanicMessageWithDecl(v___x_488_, v___x_487_, v___x_486_, v___x_485_, v___x_484_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg(lean_object* v_inst_490_, lean_object* v_t_491_, lean_object* v_k_492_, lean_object* v_inst_493_){
_start:
{
if (!lean_is_scalar(v_t_491_))
{
lean_object* v_k_494_; lean_object* v_l_495_; lean_object* v_r_496_; lean_object* v___x_497_; uint8_t v___x_498_; 
v_k_494_ = lean_ctor_get(v_t_491_, 1);
lean_inc_n(v_k_494_, 2);
v_l_495_ = lean_ctor_get(v_t_491_, 3);
lean_inc(v_l_495_);
v_r_496_ = lean_ctor_get(v_t_491_, 4);
lean_inc(v_r_496_);
lean_dec_ref_known(v_t_491_, 5);
lean_inc_ref(v_inst_490_);
lean_inc(v_k_492_);
v___x_497_ = lean_apply_2(v_inst_490_, v_k_492_, v_k_494_);
v___x_498_ = lean_unbox(v___x_497_);
switch(v___x_498_)
{
case 0:
{
lean_dec(v_r_496_);
lean_dec(v_k_494_);
v_t_491_ = v_l_495_;
goto _start;
}
case 1:
{
lean_dec(v_r_496_);
lean_dec(v_l_495_);
lean_dec(v_k_492_);
lean_dec_ref(v_inst_490_);
return v_k_494_;
}
case 2:
{
lean_dec(v_l_495_);
lean_dec(v_k_494_);
v_t_491_ = v_r_496_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_501_; lean_object* v___x_502_; 
lean_dec(v_k_492_);
lean_dec_ref(v_inst_490_);
v___x_501_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___closed__1, &l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___closed__1);
v___x_502_ = l_panic___redArg(v_inst_493_, v___x_501_);
return v___x_502_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg___boxed(lean_object* v_inst_503_, lean_object* v_t_504_, lean_object* v_k_505_, lean_object* v_inst_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg(v_inst_503_, v_t_504_, v_k_505_, v_inst_506_);
lean_dec(v_inst_506_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21(lean_object* v_00_u03b1_508_, lean_object* v_00_u03b2_509_, lean_object* v_inst_510_, lean_object* v_t_511_, lean_object* v_k_512_, lean_object* v_inst_513_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_Std_DTreeMap_Internal_Impl_getKey_x21___redArg(v_inst_510_, v_t_511_, v_k_512_, v_inst_513_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKey_x21___boxed(lean_object* v_00_u03b1_515_, lean_object* v_00_u03b2_516_, lean_object* v_inst_517_, lean_object* v_t_518_, lean_object* v_k_519_, lean_object* v_inst_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l_Std_DTreeMap_Internal_Impl_getKey_x21(v_00_u03b1_515_, v_00_u03b2_516_, v_inst_517_, v_t_518_, v_k_519_, v_inst_520_);
lean_dec(v_inst_520_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD___redArg(lean_object* v_inst_522_, lean_object* v_t_523_, lean_object* v_k_524_, lean_object* v_fallback_525_){
_start:
{
if (!lean_is_scalar(v_t_523_))
{
lean_object* v_k_526_; lean_object* v_l_527_; lean_object* v_r_528_; lean_object* v___x_529_; uint8_t v___x_530_; 
v_k_526_ = lean_ctor_get(v_t_523_, 1);
lean_inc_n(v_k_526_, 2);
v_l_527_ = lean_ctor_get(v_t_523_, 3);
lean_inc(v_l_527_);
v_r_528_ = lean_ctor_get(v_t_523_, 4);
lean_inc(v_r_528_);
lean_dec_ref_known(v_t_523_, 5);
lean_inc_ref(v_inst_522_);
lean_inc(v_k_524_);
v___x_529_ = lean_apply_2(v_inst_522_, v_k_524_, v_k_526_);
v___x_530_ = lean_unbox(v___x_529_);
switch(v___x_530_)
{
case 0:
{
lean_dec(v_r_528_);
lean_dec(v_k_526_);
v_t_523_ = v_l_527_;
goto _start;
}
case 1:
{
lean_dec(v_r_528_);
lean_dec(v_l_527_);
lean_dec(v_k_524_);
lean_dec_ref(v_inst_522_);
return v_k_526_;
}
case 2:
{
lean_dec(v_l_527_);
lean_dec(v_k_526_);
v_t_523_ = v_r_528_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_k_524_);
lean_dec_ref(v_inst_522_);
lean_inc(v_fallback_525_);
return v_fallback_525_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD___redArg___boxed(lean_object* v_inst_533_, lean_object* v_t_534_, lean_object* v_k_535_, lean_object* v_fallback_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l_Std_DTreeMap_Internal_Impl_getKeyD___redArg(v_inst_533_, v_t_534_, v_k_535_, v_fallback_536_);
lean_dec(v_fallback_536_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD(lean_object* v_00_u03b1_538_, lean_object* v_00_u03b2_539_, lean_object* v_inst_540_, lean_object* v_t_541_, lean_object* v_k_542_, lean_object* v_fallback_543_){
_start:
{
lean_object* v___x_544_; 
v___x_544_ = l_Std_DTreeMap_Internal_Impl_getKeyD___redArg(v_inst_540_, v_t_541_, v_k_542_, v_fallback_543_);
return v___x_544_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyD___boxed(lean_object* v_00_u03b1_545_, lean_object* v_00_u03b2_546_, lean_object* v_inst_547_, lean_object* v_t_548_, lean_object* v_k_549_, lean_object* v_fallback_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_Std_DTreeMap_Internal_Impl_getKeyD(v_00_u03b1_545_, v_00_u03b2_546_, v_inst_547_, v_t_548_, v_k_549_, v_fallback_550_);
lean_dec(v_fallback_550_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(lean_object* v_inst_552_, lean_object* v_t_553_, lean_object* v_k_554_){
_start:
{
if (!lean_is_scalar(v_t_553_))
{
lean_object* v_k_555_; lean_object* v_v_556_; lean_object* v_l_557_; lean_object* v_r_558_; lean_object* v___x_559_; uint8_t v___x_560_; 
v_k_555_ = lean_ctor_get(v_t_553_, 1);
lean_inc(v_k_555_);
v_v_556_ = lean_ctor_get(v_t_553_, 2);
lean_inc(v_v_556_);
v_l_557_ = lean_ctor_get(v_t_553_, 3);
lean_inc(v_l_557_);
v_r_558_ = lean_ctor_get(v_t_553_, 4);
lean_inc(v_r_558_);
lean_dec_ref_known(v_t_553_, 5);
lean_inc_ref(v_inst_552_);
lean_inc(v_k_554_);
v___x_559_ = lean_apply_2(v_inst_552_, v_k_554_, v_k_555_);
v___x_560_ = lean_unbox(v___x_559_);
switch(v___x_560_)
{
case 0:
{
lean_dec(v_r_558_);
lean_dec(v_v_556_);
v_t_553_ = v_l_557_;
goto _start;
}
case 1:
{
lean_object* v___x_562_; 
lean_dec(v_r_558_);
lean_dec(v_l_557_);
lean_dec(v_k_554_);
lean_dec_ref(v_inst_552_);
v___x_562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_562_, 0, v_v_556_);
return v___x_562_;
}
case 2:
{
lean_dec(v_l_557_);
lean_dec(v_v_556_);
v_t_553_ = v_r_558_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_564_; 
lean_dec(v_k_554_);
lean_dec_ref(v_inst_552_);
v___x_564_ = lean_box(0);
return v___x_564_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f(lean_object* v_00_u03b1_565_, lean_object* v_00_u03b4_566_, lean_object* v_inst_567_, lean_object* v_t_568_, lean_object* v_k_569_){
_start:
{
lean_object* v___x_570_; 
v___x_570_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v_inst_567_, v_t_568_, v_k_569_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get___redArg(lean_object* v_inst_571_, lean_object* v_t_572_, lean_object* v_k_573_){
_start:
{
lean_object* v_k_574_; lean_object* v_v_575_; lean_object* v_l_576_; lean_object* v_r_577_; lean_object* v___x_578_; uint8_t v___x_579_; 
v_k_574_ = lean_ctor_get(v_t_572_, 1);
lean_inc(v_k_574_);
v_v_575_ = lean_ctor_get(v_t_572_, 2);
lean_inc(v_v_575_);
v_l_576_ = lean_ctor_get(v_t_572_, 3);
lean_inc(v_l_576_);
v_r_577_ = lean_ctor_get(v_t_572_, 4);
lean_inc(v_r_577_);
lean_dec(v_t_572_);
lean_inc_ref(v_inst_571_);
lean_inc(v_k_573_);
v___x_578_ = lean_apply_2(v_inst_571_, v_k_573_, v_k_574_);
v___x_579_ = lean_unbox(v___x_578_);
switch(v___x_579_)
{
case 0:
{
lean_dec(v_r_577_);
lean_dec(v_v_575_);
v_t_572_ = v_l_576_;
goto _start;
}
case 1:
{
lean_dec(v_r_577_);
lean_dec(v_l_576_);
lean_dec(v_k_573_);
lean_dec_ref(v_inst_571_);
return v_v_575_;
}
case 2:
{
lean_dec(v_l_576_);
lean_dec(v_v_575_);
v_t_572_ = v_r_577_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get(lean_object* v_00_u03b1_582_, lean_object* v_00_u03b4_583_, lean_object* v_inst_584_, lean_object* v_t_585_, lean_object* v_k_586_, lean_object* v_hlk_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l_Std_DTreeMap_Internal_Impl_Const_get___redArg(v_inst_584_, v_t_585_, v_k_586_);
return v___x_588_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_590_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__2));
v___x_591_ = lean_unsigned_to_nat(13u);
v___x_592_ = lean_unsigned_to_nat(227u);
v___x_593_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___closed__0));
v___x_594_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_595_ = l_mkPanicMessageWithDecl(v___x_594_, v___x_593_, v___x_592_, v___x_591_, v___x_590_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(lean_object* v_inst_596_, lean_object* v_inst_597_, lean_object* v_t_598_, lean_object* v_k_599_){
_start:
{
if (!lean_is_scalar(v_t_598_))
{
lean_object* v_k_600_; lean_object* v_v_601_; lean_object* v_l_602_; lean_object* v_r_603_; lean_object* v___x_604_; uint8_t v___x_605_; 
v_k_600_ = lean_ctor_get(v_t_598_, 1);
lean_inc(v_k_600_);
v_v_601_ = lean_ctor_get(v_t_598_, 2);
lean_inc(v_v_601_);
v_l_602_ = lean_ctor_get(v_t_598_, 3);
lean_inc(v_l_602_);
v_r_603_ = lean_ctor_get(v_t_598_, 4);
lean_inc(v_r_603_);
lean_dec_ref_known(v_t_598_, 5);
lean_inc_ref(v_inst_596_);
lean_inc(v_k_599_);
v___x_604_ = lean_apply_2(v_inst_596_, v_k_599_, v_k_600_);
v___x_605_ = lean_unbox(v___x_604_);
switch(v___x_605_)
{
case 0:
{
lean_dec(v_r_603_);
lean_dec(v_v_601_);
v_t_598_ = v_l_602_;
goto _start;
}
case 1:
{
lean_dec(v_r_603_);
lean_dec(v_l_602_);
lean_dec(v_k_599_);
lean_dec_ref(v_inst_596_);
return v_v_601_;
}
case 2:
{
lean_dec(v_l_602_);
lean_dec(v_v_601_);
v_t_598_ = v_r_603_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_608_; lean_object* v___x_609_; 
lean_dec(v_k_599_);
lean_dec_ref(v_inst_596_);
v___x_608_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___closed__1, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___closed__1);
v___x_609_ = l_panic___redArg(v_inst_597_, v___x_608_);
return v___x_609_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg___boxed(lean_object* v_inst_610_, lean_object* v_inst_611_, lean_object* v_t_612_, lean_object* v_k_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v_inst_610_, v_inst_611_, v_t_612_, v_k_613_);
lean_dec(v_inst_611_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21(lean_object* v_00_u03b1_615_, lean_object* v_00_u03b4_616_, lean_object* v_inst_617_, lean_object* v_inst_618_, lean_object* v_t_619_, lean_object* v_k_620_){
_start:
{
lean_object* v___x_621_; 
v___x_621_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v_inst_617_, v_inst_618_, v_t_619_, v_k_620_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___boxed(lean_object* v_00_u03b1_622_, lean_object* v_00_u03b4_623_, lean_object* v_inst_624_, lean_object* v_inst_625_, lean_object* v_t_626_, lean_object* v_k_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21(v_00_u03b1_622_, v_00_u03b4_623_, v_inst_624_, v_inst_625_, v_t_626_, v_k_627_);
lean_dec(v_inst_625_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___redArg(lean_object* v_inst_629_, lean_object* v_t_630_, lean_object* v_k_631_, lean_object* v_fallback_632_){
_start:
{
if (!lean_is_scalar(v_t_630_))
{
lean_object* v_k_633_; lean_object* v_v_634_; lean_object* v_l_635_; lean_object* v_r_636_; lean_object* v___x_637_; uint8_t v___x_638_; 
v_k_633_ = lean_ctor_get(v_t_630_, 1);
lean_inc(v_k_633_);
v_v_634_ = lean_ctor_get(v_t_630_, 2);
lean_inc(v_v_634_);
v_l_635_ = lean_ctor_get(v_t_630_, 3);
lean_inc(v_l_635_);
v_r_636_ = lean_ctor_get(v_t_630_, 4);
lean_inc(v_r_636_);
lean_dec_ref_known(v_t_630_, 5);
lean_inc_ref(v_inst_629_);
lean_inc(v_k_631_);
v___x_637_ = lean_apply_2(v_inst_629_, v_k_631_, v_k_633_);
v___x_638_ = lean_unbox(v___x_637_);
switch(v___x_638_)
{
case 0:
{
lean_dec(v_r_636_);
lean_dec(v_v_634_);
v_t_630_ = v_l_635_;
goto _start;
}
case 1:
{
lean_dec(v_r_636_);
lean_dec(v_l_635_);
lean_dec(v_k_631_);
lean_dec_ref(v_inst_629_);
return v_v_634_;
}
case 2:
{
lean_dec(v_l_635_);
lean_dec(v_v_634_);
v_t_630_ = v_r_636_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_k_631_);
lean_dec_ref(v_inst_629_);
lean_inc(v_fallback_632_);
return v_fallback_632_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___redArg___boxed(lean_object* v_inst_641_, lean_object* v_t_642_, lean_object* v_k_643_, lean_object* v_fallback_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l_Std_DTreeMap_Internal_Impl_Const_getD___redArg(v_inst_641_, v_t_642_, v_k_643_, v_fallback_644_);
lean_dec(v_fallback_644_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD(lean_object* v_00_u03b1_646_, lean_object* v_00_u03b4_647_, lean_object* v_inst_648_, lean_object* v_t_649_, lean_object* v_k_650_, lean_object* v_fallback_651_){
_start:
{
lean_object* v___x_652_; 
v___x_652_ = l_Std_DTreeMap_Internal_Impl_Const_getD___redArg(v_inst_648_, v_t_649_, v_k_650_, v_fallback_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___boxed(lean_object* v_00_u03b1_653_, lean_object* v_00_u03b4_654_, lean_object* v_inst_655_, lean_object* v_t_656_, lean_object* v_k_657_, lean_object* v_fallback_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = l_Std_DTreeMap_Internal_Impl_Const_getD(v_00_u03b1_653_, v_00_u03b4_654_, v_inst_655_, v_t_656_, v_k_657_, v_fallback_658_);
lean_dec(v_fallback_658_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___redArg___lam__1(lean_object* v_f_660_, lean_object* v_k_661_, lean_object* v_v_662_, lean_object* v_toBind_663_, lean_object* v___f_664_, lean_object* v_left_665_){
_start:
{
lean_object* v___x_666_; lean_object* v___x_667_; 
v___x_666_ = lean_apply_3(v_f_660_, v_left_665_, v_k_661_, v_v_662_);
v___x_667_ = lean_apply_4(v_toBind_663_, lean_box(0), lean_box(0), v___x_666_, v___f_664_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___redArg(lean_object* v_inst_668_, lean_object* v_f_669_, lean_object* v_init_670_, lean_object* v_x_671_){
_start:
{
if (!lean_is_scalar(v_x_671_))
{
lean_object* v_toBind_672_; lean_object* v_k_673_; lean_object* v_v_674_; lean_object* v_l_675_; lean_object* v_r_676_; lean_object* v___f_677_; lean_object* v___f_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v_toBind_672_ = lean_ctor_get(v_inst_668_, 1);
lean_inc_n(v_toBind_672_, 2);
v_k_673_ = lean_ctor_get(v_x_671_, 1);
lean_inc(v_k_673_);
v_v_674_ = lean_ctor_get(v_x_671_, 2);
lean_inc(v_v_674_);
v_l_675_ = lean_ctor_get(v_x_671_, 3);
lean_inc(v_l_675_);
v_r_676_ = lean_ctor_get(v_x_671_, 4);
lean_inc(v_r_676_);
lean_dec_ref_known(v_x_671_, 5);
lean_inc_n(v_f_669_, 2);
lean_inc_ref(v_inst_668_);
v___f_677_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_foldlM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_677_, 0, v_inst_668_);
lean_closure_set(v___f_677_, 1, v_f_669_);
lean_closure_set(v___f_677_, 2, v_r_676_);
v___f_678_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_foldlM___redArg___lam__1), 6, 5);
lean_closure_set(v___f_678_, 0, v_f_669_);
lean_closure_set(v___f_678_, 1, v_k_673_);
lean_closure_set(v___f_678_, 2, v_v_674_);
lean_closure_set(v___f_678_, 3, v_toBind_672_);
lean_closure_set(v___f_678_, 4, v___f_677_);
v___x_679_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_668_, v_f_669_, v_init_670_, v_l_675_);
v___x_680_ = lean_apply_4(v_toBind_672_, lean_box(0), lean_box(0), v___x_679_, v___f_678_);
return v___x_680_;
}
else
{
lean_object* v_toApplicative_681_; lean_object* v_toPure_682_; lean_object* v___x_683_; 
v_toApplicative_681_ = lean_ctor_get(v_inst_668_, 0);
lean_inc_ref(v_toApplicative_681_);
lean_dec(v_f_669_);
lean_dec_ref(v_inst_668_);
v_toPure_682_ = lean_ctor_get(v_toApplicative_681_, 1);
lean_inc(v_toPure_682_);
lean_dec_ref(v_toApplicative_681_);
v___x_683_ = lean_apply_2(v_toPure_682_, lean_box(0), v_init_670_);
return v___x_683_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___redArg___lam__0(lean_object* v_inst_684_, lean_object* v_f_685_, lean_object* v_r_686_, lean_object* v_middle_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_684_, v_f_685_, v_middle_687_, v_r_686_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM(lean_object* v_00_u03b1_689_, lean_object* v_00_u03b2_690_, lean_object* v_00_u03b4_691_, lean_object* v_m_692_, lean_object* v_inst_693_, lean_object* v_f_694_, lean_object* v_init_695_, lean_object* v_x_696_){
_start:
{
lean_object* v___x_697_; 
v___x_697_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_693_, v_f_694_, v_init_695_, v_x_696_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg___lam__0(lean_object* v_f_698_, lean_object* v_x1_699_, lean_object* v_x2_700_, lean_object* v_x3_701_){
_start:
{
lean_object* v___x_702_; 
v___x_702_ = lean_apply_3(v_f_698_, v_x1_699_, v_x2_700_, v_x3_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg(lean_object* v_f_722_, lean_object* v_init_723_, lean_object* v_t_724_){
_start:
{
lean_object* v___f_725_; lean_object* v___x_726_; lean_object* v___x_727_; 
v___f_725_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___lam__0), 4, 1);
lean_closure_set(v___f_725_, 0, v_f_722_);
v___x_726_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_727_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v___x_726_, v___f_725_, v_init_723_, v_t_724_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl(lean_object* v_00_u03b1_728_, lean_object* v_00_u03b2_729_, lean_object* v_00_u03b4_730_, lean_object* v_f_731_, lean_object* v_init_732_, lean_object* v_t_733_){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v_f_731_, v_init_732_, v_t_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg___lam__1(lean_object* v_f_735_, lean_object* v_k_736_, lean_object* v_v_737_, lean_object* v_toBind_738_, lean_object* v___f_739_, lean_object* v_right_740_){
_start:
{
lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_741_ = lean_apply_3(v_f_735_, v_k_736_, v_v_737_, v_right_740_);
v___x_742_ = lean_apply_4(v_toBind_738_, lean_box(0), lean_box(0), v___x_741_, v___f_739_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg(lean_object* v_inst_743_, lean_object* v_f_744_, lean_object* v_init_745_, lean_object* v_x_746_){
_start:
{
if (!lean_is_scalar(v_x_746_))
{
lean_object* v_toBind_747_; lean_object* v_k_748_; lean_object* v_v_749_; lean_object* v_l_750_; lean_object* v_r_751_; lean_object* v___f_752_; lean_object* v___f_753_; lean_object* v___x_754_; lean_object* v___x_755_; 
v_toBind_747_ = lean_ctor_get(v_inst_743_, 1);
lean_inc_n(v_toBind_747_, 2);
v_k_748_ = lean_ctor_get(v_x_746_, 1);
lean_inc(v_k_748_);
v_v_749_ = lean_ctor_get(v_x_746_, 2);
lean_inc(v_v_749_);
v_l_750_ = lean_ctor_get(v_x_746_, 3);
lean_inc(v_l_750_);
v_r_751_ = lean_ctor_get(v_x_746_, 4);
lean_inc(v_r_751_);
lean_dec_ref_known(v_x_746_, 5);
lean_inc_n(v_f_744_, 2);
lean_inc_ref(v_inst_743_);
v___f_752_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_foldrM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_752_, 0, v_inst_743_);
lean_closure_set(v___f_752_, 1, v_f_744_);
lean_closure_set(v___f_752_, 2, v_l_750_);
v___f_753_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_foldrM___redArg___lam__1), 6, 5);
lean_closure_set(v___f_753_, 0, v_f_744_);
lean_closure_set(v___f_753_, 1, v_k_748_);
lean_closure_set(v___f_753_, 2, v_v_749_);
lean_closure_set(v___f_753_, 3, v_toBind_747_);
lean_closure_set(v___f_753_, 4, v___f_752_);
v___x_754_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v_inst_743_, v_f_744_, v_init_745_, v_r_751_);
v___x_755_ = lean_apply_4(v_toBind_747_, lean_box(0), lean_box(0), v___x_754_, v___f_753_);
return v___x_755_;
}
else
{
lean_object* v_toApplicative_756_; lean_object* v_toPure_757_; lean_object* v___x_758_; 
v_toApplicative_756_ = lean_ctor_get(v_inst_743_, 0);
lean_inc_ref(v_toApplicative_756_);
lean_dec(v_f_744_);
lean_dec_ref(v_inst_743_);
v_toPure_757_ = lean_ctor_get(v_toApplicative_756_, 1);
lean_inc(v_toPure_757_);
lean_dec_ref(v_toApplicative_756_);
v___x_758_ = lean_apply_2(v_toPure_757_, lean_box(0), v_init_745_);
return v___x_758_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg___lam__0(lean_object* v_inst_759_, lean_object* v_f_760_, lean_object* v_l_761_, lean_object* v_middle_762_){
_start:
{
lean_object* v___x_763_; 
v___x_763_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v_inst_759_, v_f_760_, v_middle_762_, v_l_761_);
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM(lean_object* v_00_u03b1_764_, lean_object* v_00_u03b2_765_, lean_object* v_00_u03b4_766_, lean_object* v_m_767_, lean_object* v_inst_768_, lean_object* v_f_769_, lean_object* v_init_770_, lean_object* v_x_771_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v_inst_768_, v_f_769_, v_init_770_, v_x_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldr___redArg(lean_object* v_f_773_, lean_object* v_init_774_, lean_object* v_t_775_){
_start:
{
lean_object* v___f_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v___f_776_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___lam__0), 4, 1);
lean_closure_set(v___f_776_, 0, v_f_773_);
v___x_777_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_778_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_777_, v___f_776_, v_init_774_, v_t_775_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldr(lean_object* v_00_u03b1_779_, lean_object* v_00_u03b2_780_, lean_object* v_00_u03b4_781_, lean_object* v_f_782_, lean_object* v_init_783_, lean_object* v_t_784_){
_start:
{
lean_object* v___f_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___f_785_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___lam__0), 4, 1);
lean_closure_set(v___f_785_, 0, v_f_782_);
v___x_786_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_787_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_786_, v___f_785_, v_init_783_, v_t_784_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forM___redArg___lam__0(lean_object* v_f_788_, lean_object* v_x_789_, lean_object* v_k_790_, lean_object* v_v_791_){
_start:
{
lean_object* v___x_792_; 
v___x_792_ = lean_apply_2(v_f_788_, v_k_790_, v_v_791_);
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forM___redArg(lean_object* v_inst_793_, lean_object* v_f_794_, lean_object* v_t_795_){
_start:
{
lean_object* v___f_796_; lean_object* v___x_797_; lean_object* v___x_798_; 
v___f_796_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_796_, 0, v_f_794_);
v___x_797_ = lean_box(0);
v___x_798_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_793_, v___f_796_, v___x_797_, v_t_795_);
return v___x_798_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forM(lean_object* v_00_u03b1_799_, lean_object* v_00_u03b2_800_, lean_object* v_m_801_, lean_object* v_inst_802_, lean_object* v_f_803_, lean_object* v_t_804_){
_start:
{
lean_object* v___f_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
v___f_805_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_805_, 0, v_f_803_);
v___x_806_ = lean_box(0);
v___x_807_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_802_, v___f_805_, v___x_806_, v_t_804_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg___lam__0(lean_object* v_toPure_808_, lean_object* v_d_809_){
_start:
{
lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_810_, 0, v_d_809_);
v___x_811_ = lean_apply_2(v_toPure_808_, lean_box(0), v___x_810_);
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg___lam__2(lean_object* v___f_812_, lean_object* v_f_813_, lean_object* v_k_814_, lean_object* v_v_815_, lean_object* v_toBind_816_, lean_object* v___f_817_, lean_object* v_____do__lift_818_){
_start:
{
if (lean_ptr_tag(v_____do__lift_818_) == 0)
{
lean_object* v_a_819_; lean_object* v___x_820_; 
lean_dec(v___f_817_);
lean_dec(v_toBind_816_);
lean_dec(v_v_815_);
lean_dec(v_k_814_);
lean_dec(v_f_813_);
v_a_819_ = lean_ctor_get(v_____do__lift_818_, 0);
lean_inc(v_a_819_);
lean_dec_ref_known(v_____do__lift_818_, 1);
v___x_820_ = lean_apply_1(v___f_812_, v_a_819_);
return v___x_820_;
}
else
{
lean_object* v_a_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
lean_dec(v___f_812_);
v_a_821_ = lean_ctor_get(v_____do__lift_818_, 0);
lean_inc(v_a_821_);
lean_dec_ref_known(v_____do__lift_818_, 1);
v___x_822_ = lean_apply_3(v_f_813_, v_k_814_, v_v_815_, v_a_821_);
v___x_823_ = lean_apply_4(v_toBind_816_, lean_box(0), lean_box(0), v___x_822_, v___f_817_);
return v___x_823_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object* v_inst_824_, lean_object* v_f_825_, lean_object* v_init_826_, lean_object* v_x_827_){
_start:
{
if (!lean_is_scalar(v_x_827_))
{
lean_object* v_toApplicative_828_; lean_object* v_toBind_829_; lean_object* v_toPure_830_; lean_object* v_k_831_; lean_object* v_v_832_; lean_object* v_l_833_; lean_object* v_r_834_; lean_object* v___f_835_; lean_object* v___f_836_; lean_object* v___f_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
v_toApplicative_828_ = lean_ctor_get(v_inst_824_, 0);
v_toBind_829_ = lean_ctor_get(v_inst_824_, 1);
lean_inc_n(v_toBind_829_, 2);
v_toPure_830_ = lean_ctor_get(v_toApplicative_828_, 1);
v_k_831_ = lean_ctor_get(v_x_827_, 1);
lean_inc(v_k_831_);
v_v_832_ = lean_ctor_get(v_x_827_, 2);
lean_inc(v_v_832_);
v_l_833_ = lean_ctor_get(v_x_827_, 3);
lean_inc(v_l_833_);
v_r_834_ = lean_ctor_get(v_x_827_, 4);
lean_inc(v_r_834_);
lean_dec_ref_known(v_x_827_, 5);
lean_inc(v_toPure_830_);
v___f_835_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forInStep___redArg___lam__0), 2, 1);
lean_closure_set(v___f_835_, 0, v_toPure_830_);
lean_inc_n(v_f_825_, 2);
lean_inc_ref(v_inst_824_);
lean_inc_ref(v___f_835_);
v___f_836_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forInStep___redArg___lam__1), 5, 4);
lean_closure_set(v___f_836_, 0, v___f_835_);
lean_closure_set(v___f_836_, 1, v_inst_824_);
lean_closure_set(v___f_836_, 2, v_f_825_);
lean_closure_set(v___f_836_, 3, v_r_834_);
v___f_837_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forInStep___redArg___lam__2), 7, 6);
lean_closure_set(v___f_837_, 0, v___f_835_);
lean_closure_set(v___f_837_, 1, v_f_825_);
lean_closure_set(v___f_837_, 2, v_k_831_);
lean_closure_set(v___f_837_, 3, v_v_832_);
lean_closure_set(v___f_837_, 4, v_toBind_829_);
lean_closure_set(v___f_837_, 5, v___f_836_);
v___x_838_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_824_, v_f_825_, v_init_826_, v_l_833_);
v___x_839_ = lean_apply_4(v_toBind_829_, lean_box(0), lean_box(0), v___x_838_, v___f_837_);
return v___x_839_;
}
else
{
lean_object* v_toApplicative_840_; lean_object* v_toPure_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
v_toApplicative_840_ = lean_ctor_get(v_inst_824_, 0);
lean_inc_ref(v_toApplicative_840_);
lean_dec(v_f_825_);
lean_dec_ref(v_inst_824_);
v_toPure_841_ = lean_ctor_get(v_toApplicative_840_, 1);
lean_inc(v_toPure_841_);
lean_dec_ref(v_toApplicative_840_);
v___x_842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_842_, 0, v_init_826_);
v___x_843_ = lean_apply_2(v_toPure_841_, lean_box(0), v___x_842_);
return v___x_843_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg___lam__1(lean_object* v___f_844_, lean_object* v_inst_845_, lean_object* v_f_846_, lean_object* v_r_847_, lean_object* v_____do__lift_848_){
_start:
{
if (lean_ptr_tag(v_____do__lift_848_) == 0)
{
lean_object* v_a_849_; lean_object* v___x_850_; 
lean_dec(v_r_847_);
lean_dec(v_f_846_);
lean_dec_ref(v_inst_845_);
v_a_849_ = lean_ctor_get(v_____do__lift_848_, 0);
lean_inc(v_a_849_);
lean_dec_ref_known(v_____do__lift_848_, 1);
v___x_850_ = lean_apply_1(v___f_844_, v_a_849_);
return v___x_850_;
}
else
{
lean_object* v_a_851_; lean_object* v___x_852_; 
lean_dec(v___f_844_);
v_a_851_ = lean_ctor_get(v_____do__lift_848_, 0);
lean_inc(v_a_851_);
lean_dec_ref_known(v_____do__lift_848_, 1);
v___x_852_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_845_, v_f_846_, v_a_851_, v_r_847_);
return v___x_852_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep(lean_object* v_00_u03b1_853_, lean_object* v_00_u03b2_854_, lean_object* v_00_u03b4_855_, lean_object* v_m_856_, lean_object* v_inst_857_, lean_object* v_f_858_, lean_object* v_init_859_, lean_object* v_x_860_){
_start:
{
lean_object* v___x_861_; 
v___x_861_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_857_, v_f_858_, v_init_859_, v_x_860_);
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forIn___redArg___lam__0(lean_object* v_toPure_862_, lean_object* v_____do__lift_863_){
_start:
{
lean_object* v_a_864_; lean_object* v___x_865_; 
v_a_864_ = lean_ctor_get(v_____do__lift_863_, 0);
lean_inc(v_a_864_);
lean_dec_ref(v_____do__lift_863_);
v___x_865_ = lean_apply_2(v_toPure_862_, lean_box(0), v_a_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forIn___redArg(lean_object* v_inst_866_, lean_object* v_f_867_, lean_object* v_init_868_, lean_object* v_t_869_){
_start:
{
lean_object* v_toApplicative_870_; lean_object* v_toBind_871_; lean_object* v_toPure_872_; lean_object* v___x_873_; lean_object* v___f_874_; lean_object* v___x_875_; 
v_toApplicative_870_ = lean_ctor_get(v_inst_866_, 0);
v_toBind_871_ = lean_ctor_get(v_inst_866_, 1);
lean_inc(v_toBind_871_);
v_toPure_872_ = lean_ctor_get(v_toApplicative_870_, 1);
lean_inc(v_toPure_872_);
v___x_873_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_866_, v_f_867_, v_init_868_, v_t_869_);
v___f_874_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_874_, 0, v_toPure_872_);
v___x_875_ = lean_apply_4(v_toBind_871_, lean_box(0), lean_box(0), v___x_873_, v___f_874_);
return v___x_875_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forIn(lean_object* v_00_u03b1_876_, lean_object* v_00_u03b2_877_, lean_object* v_00_u03b4_878_, lean_object* v_m_879_, lean_object* v_inst_880_, lean_object* v_f_881_, lean_object* v_init_882_, lean_object* v_t_883_){
_start:
{
lean_object* v_toApplicative_884_; lean_object* v_toBind_885_; lean_object* v_toPure_886_; lean_object* v___x_887_; lean_object* v___f_888_; lean_object* v___x_889_; 
v_toApplicative_884_ = lean_ctor_get(v_inst_880_, 0);
v_toBind_885_ = lean_ctor_get(v_inst_880_, 1);
lean_inc(v_toBind_885_);
v_toPure_886_ = lean_ctor_get(v_toApplicative_884_, 1);
lean_inc(v_toPure_886_);
v___x_887_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_880_, v_f_881_, v_init_882_, v_t_883_);
v___f_888_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_888_, 0, v_toPure_886_);
v___x_889_ = lean_apply_4(v_toBind_885_, lean_box(0), lean_box(0), v___x_887_, v___f_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instForInSigmaOfMonad___redArg___lam__0(lean_object* v_f_890_, lean_object* v_a_891_, lean_object* v_b_892_, lean_object* v_acc_893_){
_start:
{
lean_object* v___x_894_; lean_object* v___x_895_; 
v___x_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_894_, 0, v_a_891_);
lean_ctor_set(v___x_894_, 1, v_b_892_);
v___x_895_ = lean_apply_2(v_f_890_, v___x_894_, v_acc_893_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instForInSigmaOfMonad___redArg___lam__2(lean_object* v_inst_896_, lean_object* v_00_u03b2_897_, lean_object* v_m_898_, lean_object* v_init_899_, lean_object* v_f_900_){
_start:
{
lean_object* v_toApplicative_901_; lean_object* v_toBind_902_; lean_object* v_toPure_903_; lean_object* v___f_904_; lean_object* v___x_905_; lean_object* v___f_906_; lean_object* v___x_907_; 
v_toApplicative_901_ = lean_ctor_get(v_inst_896_, 0);
v_toBind_902_ = lean_ctor_get(v_inst_896_, 1);
lean_inc(v_toBind_902_);
v_toPure_903_ = lean_ctor_get(v_toApplicative_901_, 1);
lean_inc(v_toPure_903_);
v___f_904_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_instForInSigmaOfMonad___redArg___lam__0), 4, 1);
lean_closure_set(v___f_904_, 0, v_f_900_);
v___x_905_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_896_, v___f_904_, v_init_899_, v_m_898_);
v___f_906_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_906_, 0, v_toPure_903_);
v___x_907_ = lean_apply_4(v_toBind_902_, lean_box(0), lean_box(0), v___x_905_, v___f_906_);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instForInSigmaOfMonad___redArg(lean_object* v_inst_908_){
_start:
{
lean_object* v___f_909_; 
v___f_909_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_instForInSigmaOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_909_, 0, v_inst_908_);
return v___f_909_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_instForInSigmaOfMonad(lean_object* v_00_u03b1_910_, lean_object* v_00_u03b2_911_, lean_object* v_m_912_, lean_object* v_inst_913_){
_start:
{
lean_object* v___f_914_; 
v___f_914_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_instForInSigmaOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_914_, 0, v_inst_913_);
return v___f_914_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_any___redArg___lam__0(lean_object* v_p_915_, lean_object* v___x_916_, lean_object* v___x_917_, lean_object* v_a_918_, lean_object* v_b_919_, lean_object* v_acc_920_){
_start:
{
lean_object* v___x_921_; uint8_t v___x_922_; 
v___x_921_ = lean_apply_2(v_p_915_, v_a_918_, v_b_919_);
v___x_922_ = lean_unbox(v___x_921_);
if (v___x_922_ == 0)
{
lean_object* v___x_923_; 
v___x_923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_923_, 0, v___x_916_);
return v___x_923_;
}
else
{
lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; 
lean_dec_ref(v___x_916_);
v___x_924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_924_, 0, v___x_921_);
v___x_925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_925_, 0, v___x_924_);
lean_ctor_set(v___x_925_, 1, v___x_917_);
v___x_926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_926_, 0, v___x_925_);
return v___x_926_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_any___redArg___lam__0___boxed(lean_object* v_p_927_, lean_object* v___x_928_, lean_object* v___x_929_, lean_object* v_a_930_, lean_object* v_b_931_, lean_object* v_acc_932_){
_start:
{
lean_object* v_res_933_; 
v_res_933_ = l_Std_DTreeMap_Internal_Impl_any___redArg___lam__0(v_p_927_, v___x_928_, v___x_929_, v_a_930_, v_b_931_, v_acc_932_);
lean_dec_ref(v_acc_932_);
return v_res_933_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_any___redArg(lean_object* v_t_937_, lean_object* v_p_938_){
_start:
{
lean_object* v___y_940_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___f_948_; lean_object* v___x_949_; lean_object* v_a_950_; 
v___x_945_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_946_ = lean_box(0);
v___x_947_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_any___redArg___closed__0));
v___f_948_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_any___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_948_, 0, v_p_938_);
lean_closure_set(v___f_948_, 1, v___x_947_);
lean_closure_set(v___f_948_, 2, v___x_946_);
v___x_949_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_945_, v___f_948_, v___x_947_, v_t_937_);
v_a_950_ = lean_ctor_get(v___x_949_, 0);
lean_inc(v_a_950_);
lean_dec(v___x_949_);
v___y_940_ = v_a_950_;
goto v___jp_939_;
v___jp_939_:
{
lean_object* v_fst_941_; 
v_fst_941_ = lean_ctor_get(v___y_940_, 0);
lean_inc(v_fst_941_);
lean_dec_ref(v___y_940_);
if (!lean_is_scalar(v_fst_941_))
{
lean_object* v_val_943_; uint8_t v___x_944_; 
v_val_943_ = lean_ctor_get(v_fst_941_, 0);
lean_inc(v_val_943_);
lean_dec_ref_known(v_fst_941_, 1);
v___x_944_ = lean_unbox(v_val_943_);
lean_dec(v_val_943_);
return v___x_944_;
}
else
{
uint8_t v___x_942_; 
v___x_942_ = 0;
return v___x_942_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_any___redArg___boxed(lean_object* v_t_951_, lean_object* v_p_952_){
_start:
{
uint8_t v_res_953_; lean_object* v_r_954_; 
v_res_953_ = l_Std_DTreeMap_Internal_Impl_any___redArg(v_t_951_, v_p_952_);
v_r_954_ = lean_box(v_res_953_);
return v_r_954_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_any(lean_object* v_00_u03b1_955_, lean_object* v_00_u03b2_956_, lean_object* v_t_957_, lean_object* v_p_958_){
_start:
{
lean_object* v___y_960_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___f_968_; lean_object* v___x_969_; lean_object* v_a_970_; 
v___x_965_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_966_ = lean_box(0);
v___x_967_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_any___redArg___closed__0));
v___f_968_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_any___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_968_, 0, v_p_958_);
lean_closure_set(v___f_968_, 1, v___x_967_);
lean_closure_set(v___f_968_, 2, v___x_966_);
v___x_969_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_965_, v___f_968_, v___x_967_, v_t_957_);
v_a_970_ = lean_ctor_get(v___x_969_, 0);
lean_inc(v_a_970_);
lean_dec(v___x_969_);
v___y_960_ = v_a_970_;
goto v___jp_959_;
v___jp_959_:
{
lean_object* v_fst_961_; 
v_fst_961_ = lean_ctor_get(v___y_960_, 0);
lean_inc(v_fst_961_);
lean_dec_ref(v___y_960_);
if (!lean_is_scalar(v_fst_961_))
{
lean_object* v_val_963_; uint8_t v___x_964_; 
v_val_963_ = lean_ctor_get(v_fst_961_, 0);
lean_inc(v_val_963_);
lean_dec_ref_known(v_fst_961_, 1);
v___x_964_ = lean_unbox(v_val_963_);
lean_dec(v_val_963_);
return v___x_964_;
}
else
{
uint8_t v___x_962_; 
v___x_962_ = 0;
return v___x_962_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_any___boxed(lean_object* v_00_u03b1_971_, lean_object* v_00_u03b2_972_, lean_object* v_t_973_, lean_object* v_p_974_){
_start:
{
uint8_t v_res_975_; lean_object* v_r_976_; 
v_res_975_ = l_Std_DTreeMap_Internal_Impl_any(v_00_u03b1_971_, v_00_u03b2_972_, v_t_973_, v_p_974_);
v_r_976_ = lean_box(v_res_975_);
return v_r_976_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_all___redArg___lam__0(lean_object* v_p_977_, lean_object* v___x_978_, lean_object* v___x_979_, lean_object* v_a_980_, lean_object* v_b_981_, lean_object* v_acc_982_){
_start:
{
lean_object* v___x_983_; uint8_t v___x_984_; 
v___x_983_ = lean_apply_2(v_p_977_, v_a_980_, v_b_981_);
v___x_984_ = lean_unbox(v___x_983_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; 
lean_dec_ref(v___x_979_);
v___x_985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_985_, 0, v___x_983_);
v___x_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_986_, 0, v___x_985_);
lean_ctor_set(v___x_986_, 1, v___x_978_);
v___x_987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_987_, 0, v___x_986_);
return v___x_987_;
}
else
{
lean_object* v___x_988_; 
v___x_988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_988_, 0, v___x_979_);
return v___x_988_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_all___redArg___lam__0___boxed(lean_object* v_p_989_, lean_object* v___x_990_, lean_object* v___x_991_, lean_object* v_a_992_, lean_object* v_b_993_, lean_object* v_acc_994_){
_start:
{
lean_object* v_res_995_; 
v_res_995_ = l_Std_DTreeMap_Internal_Impl_all___redArg___lam__0(v_p_989_, v___x_990_, v___x_991_, v_a_992_, v_b_993_, v_acc_994_);
lean_dec_ref(v_acc_994_);
return v_res_995_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_all___redArg(lean_object* v_t_996_, lean_object* v_p_997_){
_start:
{
lean_object* v___y_999_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___f_1007_; lean_object* v___x_1008_; lean_object* v_a_1009_; 
v___x_1004_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_1005_ = lean_box(0);
v___x_1006_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_any___redArg___closed__0));
v___f_1007_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_all___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1007_, 0, v_p_997_);
lean_closure_set(v___f_1007_, 1, v___x_1005_);
lean_closure_set(v___f_1007_, 2, v___x_1006_);
v___x_1008_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1004_, v___f_1007_, v___x_1006_, v_t_996_);
v_a_1009_ = lean_ctor_get(v___x_1008_, 0);
lean_inc(v_a_1009_);
lean_dec(v___x_1008_);
v___y_999_ = v_a_1009_;
goto v___jp_998_;
v___jp_998_:
{
lean_object* v_fst_1000_; 
v_fst_1000_ = lean_ctor_get(v___y_999_, 0);
lean_inc(v_fst_1000_);
lean_dec_ref(v___y_999_);
if (!lean_is_scalar(v_fst_1000_))
{
lean_object* v_val_1002_; uint8_t v___x_1003_; 
v_val_1002_ = lean_ctor_get(v_fst_1000_, 0);
lean_inc(v_val_1002_);
lean_dec_ref_known(v_fst_1000_, 1);
v___x_1003_ = lean_unbox(v_val_1002_);
lean_dec(v_val_1002_);
return v___x_1003_;
}
else
{
uint8_t v___x_1001_; 
v___x_1001_ = 1;
return v___x_1001_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_all___redArg___boxed(lean_object* v_t_1010_, lean_object* v_p_1011_){
_start:
{
uint8_t v_res_1012_; lean_object* v_r_1013_; 
v_res_1012_ = l_Std_DTreeMap_Internal_Impl_all___redArg(v_t_1010_, v_p_1011_);
v_r_1013_ = lean_box(v_res_1012_);
return v_r_1013_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_all(lean_object* v_00_u03b1_1014_, lean_object* v_00_u03b2_1015_, lean_object* v_t_1016_, lean_object* v_p_1017_){
_start:
{
lean_object* v___y_1019_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___f_1027_; lean_object* v___x_1028_; lean_object* v_a_1029_; 
v___x_1024_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_1025_ = lean_box(0);
v___x_1026_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_any___redArg___closed__0));
v___f_1027_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_all___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1027_, 0, v_p_1017_);
lean_closure_set(v___f_1027_, 1, v___x_1025_);
lean_closure_set(v___f_1027_, 2, v___x_1026_);
v___x_1028_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v___x_1024_, v___f_1027_, v___x_1026_, v_t_1016_);
v_a_1029_ = lean_ctor_get(v___x_1028_, 0);
lean_inc(v_a_1029_);
lean_dec(v___x_1028_);
v___y_1019_ = v_a_1029_;
goto v___jp_1018_;
v___jp_1018_:
{
lean_object* v_fst_1020_; 
v_fst_1020_ = lean_ctor_get(v___y_1019_, 0);
lean_inc(v_fst_1020_);
lean_dec_ref(v___y_1019_);
if (!lean_is_scalar(v_fst_1020_))
{
lean_object* v_val_1022_; uint8_t v___x_1023_; 
v_val_1022_ = lean_ctor_get(v_fst_1020_, 0);
lean_inc(v_val_1022_);
lean_dec_ref_known(v_fst_1020_, 1);
v___x_1023_ = lean_unbox(v_val_1022_);
lean_dec(v_val_1022_);
return v___x_1023_;
}
else
{
uint8_t v___x_1021_; 
v___x_1021_ = 1;
return v___x_1021_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_all___boxed(lean_object* v_00_u03b1_1030_, lean_object* v_00_u03b2_1031_, lean_object* v_t_1032_, lean_object* v_p_1033_){
_start:
{
uint8_t v_res_1034_; lean_object* v_r_1035_; 
v_res_1034_ = l_Std_DTreeMap_Internal_Impl_all(v_00_u03b1_1030_, v_00_u03b2_1031_, v_t_1032_, v_p_1033_);
v_r_1035_ = lean_box(v_res_1034_);
return v_r_1035_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keys___redArg___lam__0(lean_object* v_x1_1036_, lean_object* v_x2_1037_, lean_object* v_x3_1038_){
_start:
{
lean_object* v___x_1039_; 
v___x_1039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1039_, 0, v_x1_1036_);
lean_ctor_set(v___x_1039_, 1, v_x3_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keys___redArg___lam__0___boxed(lean_object* v_x1_1040_, lean_object* v_x2_1041_, lean_object* v_x3_1042_){
_start:
{
lean_object* v_res_1043_; 
v_res_1043_ = l_Std_DTreeMap_Internal_Impl_keys___redArg___lam__0(v_x1_1040_, v_x2_1041_, v_x3_1042_);
lean_dec(v_x2_1041_);
return v_res_1043_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keys___redArg(lean_object* v_t_1045_){
_start:
{
lean_object* v___f_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___f_1046_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_keys___redArg___closed__0));
v___x_1047_ = lean_box(0);
v___x_1048_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_1049_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_1048_, v___f_1046_, v___x_1047_, v_t_1045_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keys(lean_object* v_00_u03b1_1050_, lean_object* v_00_u03b2_1051_, lean_object* v_t_1052_){
_start:
{
lean_object* v___f_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___f_1053_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_keys___redArg___closed__0));
v___x_1054_ = lean_box(0);
v___x_1055_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_1056_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_1055_, v___f_1053_, v___x_1054_, v_t_1052_);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keysArray___redArg___lam__0(lean_object* v_l_1057_, lean_object* v_k_1058_, lean_object* v_x_1059_){
_start:
{
lean_object* v___x_1060_; 
v___x_1060_ = lean_array_push(v_l_1057_, v_k_1058_);
return v___x_1060_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keysArray___redArg___lam__0___boxed(lean_object* v_l_1061_, lean_object* v_k_1062_, lean_object* v_x_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l_Std_DTreeMap_Internal_Impl_keysArray___redArg___lam__0(v_l_1061_, v_k_1062_, v_x_1063_);
lean_dec(v_x_1063_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keysArray___redArg(lean_object* v_t_1066_){
_start:
{
lean_object* v___f_1067_; lean_object* v___y_1069_; 
v___f_1067_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_keysArray___redArg___closed__0));
if (!lean_is_scalar(v_t_1066_))
{
lean_object* v_size_1072_; 
v_size_1072_ = lean_ctor_get(v_t_1066_, 0);
lean_inc(v_size_1072_);
v___y_1069_ = v_size_1072_;
goto v___jp_1068_;
}
else
{
lean_object* v___x_1073_; 
v___x_1073_ = lean_unsigned_to_nat(0u);
v___y_1069_ = v___x_1073_;
goto v___jp_1068_;
}
v___jp_1068_:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1070_ = lean_mk_empty_array_with_capacity(v___y_1069_);
lean_dec(v___y_1069_);
v___x_1071_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_1067_, v___x_1070_, v_t_1066_);
return v___x_1071_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keysArray(lean_object* v_00_u03b1_1074_, lean_object* v_00_u03b2_1075_, lean_object* v_t_1076_){
_start:
{
lean_object* v___f_1077_; lean_object* v___y_1079_; 
v___f_1077_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_keysArray___redArg___closed__0));
if (!lean_is_scalar(v_t_1076_))
{
lean_object* v_size_1082_; 
v_size_1082_ = lean_ctor_get(v_t_1076_, 0);
lean_inc(v_size_1082_);
v___y_1079_ = v_size_1082_;
goto v___jp_1078_;
}
else
{
lean_object* v___x_1083_; 
v___x_1083_ = lean_unsigned_to_nat(0u);
v___y_1079_ = v___x_1083_;
goto v___jp_1078_;
}
v___jp_1078_:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; 
v___x_1080_ = lean_mk_empty_array_with_capacity(v___y_1079_);
lean_dec(v___y_1079_);
v___x_1081_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_1077_, v___x_1080_, v_t_1076_);
return v___x_1081_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_values___redArg___lam__0(lean_object* v_x1_1084_, lean_object* v_x2_1085_, lean_object* v_x3_1086_){
_start:
{
lean_object* v___x_1087_; 
v___x_1087_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1087_, 0, v_x2_1085_);
lean_ctor_set(v___x_1087_, 1, v_x3_1086_);
return v___x_1087_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_values___redArg___lam__0___boxed(lean_object* v_x1_1088_, lean_object* v_x2_1089_, lean_object* v_x3_1090_){
_start:
{
lean_object* v_res_1091_; 
v_res_1091_ = l_Std_DTreeMap_Internal_Impl_values___redArg___lam__0(v_x1_1088_, v_x2_1089_, v_x3_1090_);
lean_dec(v_x1_1088_);
return v_res_1091_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_values___redArg(lean_object* v_t_1093_){
_start:
{
lean_object* v___f_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___f_1094_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_values___redArg___closed__0));
v___x_1095_ = lean_box(0);
v___x_1096_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_1097_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_1096_, v___f_1094_, v___x_1095_, v_t_1093_);
return v___x_1097_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_values(lean_object* v_00_u03b1_1098_, lean_object* v_00_u03b2_1099_, lean_object* v_t_1100_){
_start:
{
lean_object* v___f_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; 
v___f_1101_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_values___redArg___closed__0));
v___x_1102_ = lean_box(0);
v___x_1103_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_1104_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_1103_, v___f_1101_, v___x_1102_, v_t_1100_);
return v___x_1104_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_valuesArray___redArg___lam__0(lean_object* v_l_1105_, lean_object* v_x_1106_, lean_object* v_v_1107_){
_start:
{
lean_object* v___x_1108_; 
v___x_1108_ = lean_array_push(v_l_1105_, v_v_1107_);
return v___x_1108_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_valuesArray___redArg___lam__0___boxed(lean_object* v_l_1109_, lean_object* v_x_1110_, lean_object* v_v_1111_){
_start:
{
lean_object* v_res_1112_; 
v_res_1112_ = l_Std_DTreeMap_Internal_Impl_valuesArray___redArg___lam__0(v_l_1109_, v_x_1110_, v_v_1111_);
lean_dec(v_x_1110_);
return v_res_1112_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_valuesArray___redArg(lean_object* v_t_1114_){
_start:
{
lean_object* v___f_1115_; lean_object* v___y_1117_; 
v___f_1115_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_valuesArray___redArg___closed__0));
if (!lean_is_scalar(v_t_1114_))
{
lean_object* v_size_1120_; 
v_size_1120_ = lean_ctor_get(v_t_1114_, 0);
lean_inc(v_size_1120_);
v___y_1117_ = v_size_1120_;
goto v___jp_1116_;
}
else
{
lean_object* v___x_1121_; 
v___x_1121_ = lean_unsigned_to_nat(0u);
v___y_1117_ = v___x_1121_;
goto v___jp_1116_;
}
v___jp_1116_:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1118_ = lean_mk_empty_array_with_capacity(v___y_1117_);
lean_dec(v___y_1117_);
v___x_1119_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_1115_, v___x_1118_, v_t_1114_);
return v___x_1119_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_valuesArray(lean_object* v_00_u03b1_1122_, lean_object* v_00_u03b2_1123_, lean_object* v_t_1124_){
_start:
{
lean_object* v___f_1125_; lean_object* v___y_1127_; 
v___f_1125_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_valuesArray___redArg___closed__0));
if (!lean_is_scalar(v_t_1124_))
{
lean_object* v_size_1130_; 
v_size_1130_ = lean_ctor_get(v_t_1124_, 0);
lean_inc(v_size_1130_);
v___y_1127_ = v_size_1130_;
goto v___jp_1126_;
}
else
{
lean_object* v___x_1131_; 
v___x_1131_ = lean_unsigned_to_nat(0u);
v___y_1127_ = v___x_1131_;
goto v___jp_1126_;
}
v___jp_1126_:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1128_ = lean_mk_empty_array_with_capacity(v___y_1127_);
lean_dec(v___y_1127_);
v___x_1129_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_1125_, v___x_1128_, v_t_1124_);
return v___x_1129_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toList___redArg___lam__0(lean_object* v_x1_1132_, lean_object* v_x2_1133_, lean_object* v_x3_1134_){
_start:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1135_, 0, v_x1_1132_);
lean_ctor_set(v___x_1135_, 1, v_x2_1133_);
v___x_1136_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1136_, 0, v___x_1135_);
lean_ctor_set(v___x_1136_, 1, v_x3_1134_);
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toList___redArg(lean_object* v_t_1138_){
_start:
{
lean_object* v___f_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; 
v___f_1139_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_toList___redArg___closed__0));
v___x_1140_ = lean_box(0);
v___x_1141_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_1142_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_1141_, v___f_1139_, v___x_1140_, v_t_1138_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toList(lean_object* v_00_u03b1_1143_, lean_object* v_00_u03b2_1144_, lean_object* v_t_1145_){
_start:
{
lean_object* v___f_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___f_1146_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_toList___redArg___closed__0));
v___x_1147_ = lean_box(0);
v___x_1148_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_1149_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_1148_, v___f_1146_, v___x_1147_, v_t_1145_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toArray___redArg___lam__0(lean_object* v_l_1150_, lean_object* v_k_1151_, lean_object* v_v_1152_){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1153_, 0, v_k_1151_);
lean_ctor_set(v___x_1153_, 1, v_v_1152_);
v___x_1154_ = lean_array_push(v_l_1150_, v___x_1153_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toArray___redArg(lean_object* v_t_1156_){
_start:
{
lean_object* v___f_1157_; lean_object* v___y_1159_; 
v___f_1157_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_toArray___redArg___closed__0));
if (!lean_is_scalar(v_t_1156_))
{
lean_object* v_size_1162_; 
v_size_1162_ = lean_ctor_get(v_t_1156_, 0);
lean_inc(v_size_1162_);
v___y_1159_ = v_size_1162_;
goto v___jp_1158_;
}
else
{
lean_object* v___x_1163_; 
v___x_1163_ = lean_unsigned_to_nat(0u);
v___y_1159_ = v___x_1163_;
goto v___jp_1158_;
}
v___jp_1158_:
{
lean_object* v___x_1160_; lean_object* v___x_1161_; 
v___x_1160_ = lean_mk_empty_array_with_capacity(v___y_1159_);
lean_dec(v___y_1159_);
v___x_1161_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_1157_, v___x_1160_, v_t_1156_);
return v___x_1161_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_toArray(lean_object* v_00_u03b1_1164_, lean_object* v_00_u03b2_1165_, lean_object* v_t_1166_){
_start:
{
lean_object* v___f_1167_; lean_object* v___y_1169_; 
v___f_1167_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_toArray___redArg___closed__0));
if (!lean_is_scalar(v_t_1166_))
{
lean_object* v_size_1172_; 
v_size_1172_ = lean_ctor_get(v_t_1166_, 0);
lean_inc(v_size_1172_);
v___y_1169_ = v_size_1172_;
goto v___jp_1168_;
}
else
{
lean_object* v___x_1173_; 
v___x_1173_ = lean_unsigned_to_nat(0u);
v___y_1169_ = v___x_1173_;
goto v___jp_1168_;
}
v___jp_1168_:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1170_ = lean_mk_empty_array_with_capacity(v___y_1169_);
lean_dec(v___y_1169_);
v___x_1171_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_1167_, v___x_1170_, v_t_1166_);
return v___x_1171_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toList___redArg___lam__0(lean_object* v_x1_1174_, lean_object* v_x2_1175_, lean_object* v_x3_1176_){
_start:
{
lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1177_, 0, v_x1_1174_);
lean_ctor_set(v___x_1177_, 1, v_x2_1175_);
v___x_1178_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1178_, 0, v___x_1177_);
lean_ctor_set(v___x_1178_, 1, v_x3_1176_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toList___redArg(lean_object* v_t_1180_){
_start:
{
lean_object* v___f_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
v___f_1181_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_toList___redArg___closed__0));
v___x_1182_ = lean_box(0);
v___x_1183_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_1184_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_1183_, v___f_1181_, v___x_1182_, v_t_1180_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toList(lean_object* v_00_u03b1_1185_, lean_object* v_00_u03b2_1186_, lean_object* v_t_1187_){
_start:
{
lean_object* v___f_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___f_1188_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_toList___redArg___closed__0));
v___x_1189_ = lean_box(0);
v___x_1190_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_foldl___redArg___closed__9));
v___x_1191_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_1190_, v___f_1188_, v___x_1189_, v_t_1187_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toArray___redArg___lam__0(lean_object* v_l_1192_, lean_object* v_k_1193_, lean_object* v_v_1194_){
_start:
{
lean_object* v___x_1195_; lean_object* v___x_1196_; 
v___x_1195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1195_, 0, v_k_1193_);
lean_ctor_set(v___x_1195_, 1, v_v_1194_);
v___x_1196_ = lean_array_push(v_l_1192_, v___x_1195_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toArray___redArg(lean_object* v_t_1198_){
_start:
{
lean_object* v___f_1199_; lean_object* v___y_1201_; 
v___f_1199_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_toArray___redArg___closed__0));
if (!lean_is_scalar(v_t_1198_))
{
lean_object* v_size_1204_; 
v_size_1204_ = lean_ctor_get(v_t_1198_, 0);
lean_inc(v_size_1204_);
v___y_1201_ = v_size_1204_;
goto v___jp_1200_;
}
else
{
lean_object* v___x_1205_; 
v___x_1205_ = lean_unsigned_to_nat(0u);
v___y_1201_ = v___x_1205_;
goto v___jp_1200_;
}
v___jp_1200_:
{
lean_object* v___x_1202_; lean_object* v___x_1203_; 
v___x_1202_ = lean_mk_empty_array_with_capacity(v___y_1201_);
lean_dec(v___y_1201_);
v___x_1203_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_1199_, v___x_1202_, v_t_1198_);
return v___x_1203_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_toArray(lean_object* v_00_u03b1_1206_, lean_object* v_00_u03b2_1207_, lean_object* v_t_1208_){
_start:
{
lean_object* v___f_1209_; lean_object* v___y_1211_; 
v___f_1209_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_toArray___redArg___closed__0));
if (!lean_is_scalar(v_t_1208_))
{
lean_object* v_size_1214_; 
v_size_1214_ = lean_ctor_get(v_t_1208_, 0);
lean_inc(v_size_1214_);
v___y_1211_ = v_size_1214_;
goto v___jp_1210_;
}
else
{
lean_object* v___x_1215_; 
v___x_1215_ = lean_unsigned_to_nat(0u);
v___y_1211_ = v___x_1215_;
goto v___jp_1210_;
}
v___jp_1210_:
{
lean_object* v___x_1212_; lean_object* v___x_1213_; 
v___x_1212_ = lean_mk_empty_array_with_capacity(v___y_1211_);
lean_dec(v___y_1211_);
v___x_1213_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_1209_, v___x_1212_, v_t_1208_);
return v___x_1213_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f___redArg(lean_object* v_x_1216_){
_start:
{
if (!lean_is_scalar(v_x_1216_))
{
lean_object* v_l_1217_; 
v_l_1217_ = lean_ctor_get(v_x_1216_, 3);
if (!lean_is_scalar(v_l_1217_))
{
v_x_1216_ = v_l_1217_;
goto _start;
}
else
{
lean_object* v_k_1219_; lean_object* v_v_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; 
v_k_1219_ = lean_ctor_get(v_x_1216_, 1);
v_v_1220_ = lean_ctor_get(v_x_1216_, 2);
lean_inc(v_v_1220_);
lean_inc(v_k_1219_);
v___x_1221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1221_, 0, v_k_1219_);
lean_ctor_set(v___x_1221_, 1, v_v_1220_);
v___x_1222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1222_, 0, v___x_1221_);
return v___x_1222_;
}
}
else
{
lean_object* v___x_1223_; 
v___x_1223_ = lean_box(0);
return v___x_1223_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f___redArg___boxed(lean_object* v_x_1224_){
_start:
{
lean_object* v_res_1225_; 
v_res_1225_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f___redArg(v_x_1224_);
lean_dec(v_x_1224_);
return v_res_1225_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f(lean_object* v_00_u03b1_1226_, lean_object* v_00_u03b2_1227_, lean_object* v_x_1228_){
_start:
{
lean_object* v___x_1229_; 
v___x_1229_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f___redArg(v_x_1228_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x3f___boxed(lean_object* v_00_u03b1_1230_, lean_object* v_00_u03b2_1231_, lean_object* v_x_1232_){
_start:
{
lean_object* v_res_1233_; 
v_res_1233_ = l_Std_DTreeMap_Internal_Impl_minEntry_x3f(v_00_u03b1_1230_, v_00_u03b2_1231_, v_x_1232_);
lean_dec(v_x_1232_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry___redArg(lean_object* v_x_1234_){
_start:
{
lean_object* v_l_1235_; 
v_l_1235_ = lean_ctor_get(v_x_1234_, 3);
if (!lean_is_scalar(v_l_1235_))
{
v_x_1234_ = v_l_1235_;
goto _start;
}
else
{
lean_object* v_k_1237_; lean_object* v_v_1238_; lean_object* v___x_1239_; 
v_k_1237_ = lean_ctor_get(v_x_1234_, 1);
v_v_1238_ = lean_ctor_get(v_x_1234_, 2);
lean_inc(v_v_1238_);
lean_inc(v_k_1237_);
v___x_1239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1239_, 0, v_k_1237_);
lean_ctor_set(v___x_1239_, 1, v_v_1238_);
return v___x_1239_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry___redArg___boxed(lean_object* v_x_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Std_DTreeMap_Internal_Impl_minEntry___redArg(v_x_1240_);
lean_dec(v_x_1240_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry(lean_object* v_00_u03b1_1242_, lean_object* v_00_u03b2_1243_, lean_object* v_x_1244_, lean_object* v_x_1245_){
_start:
{
lean_object* v___x_1246_; 
v___x_1246_ = l_Std_DTreeMap_Internal_Impl_minEntry___redArg(v_x_1244_);
return v___x_1246_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry___boxed(lean_object* v_00_u03b1_1247_, lean_object* v_00_u03b2_1248_, lean_object* v_x_1249_, lean_object* v_x_1250_){
_start:
{
lean_object* v_res_1251_; 
v_res_1251_ = l_Std_DTreeMap_Internal_Impl_minEntry(v_00_u03b1_1247_, v_00_u03b2_1248_, v_x_1249_, v_x_1250_);
lean_dec(v_x_1249_);
return v_res_1251_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1254_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__1));
v___x_1255_ = lean_unsigned_to_nat(13u);
v___x_1256_ = lean_unsigned_to_nat(367u);
v___x_1257_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__0));
v___x_1258_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_1259_ = l_mkPanicMessageWithDecl(v___x_1258_, v___x_1257_, v___x_1256_, v___x_1255_, v___x_1254_);
return v___x_1259_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg(lean_object* v_inst_1260_, lean_object* v_x_1261_){
_start:
{
if (!lean_is_scalar(v_x_1261_))
{
lean_object* v_l_1262_; 
v_l_1262_ = lean_ctor_get(v_x_1261_, 3);
if (!lean_is_scalar(v_l_1262_))
{
v_x_1261_ = v_l_1262_;
goto _start;
}
else
{
lean_object* v_k_1264_; lean_object* v_v_1265_; lean_object* v___x_1266_; 
v_k_1264_ = lean_ctor_get(v_x_1261_, 1);
v_v_1265_ = lean_ctor_get(v_x_1261_, 2);
lean_inc(v_v_1265_);
lean_inc(v_k_1264_);
v___x_1266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1266_, 0, v_k_1264_);
lean_ctor_set(v___x_1266_, 1, v_v_1265_);
return v___x_1266_;
}
}
else
{
lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1267_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__2, &l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__2_once, _init_l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__2);
v___x_1268_ = l_panic___redArg(v_inst_1260_, v___x_1267_);
return v___x_1268_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___boxed(lean_object* v_inst_1269_, lean_object* v_x_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg(v_inst_1269_, v_x_1270_);
lean_dec(v_x_1270_);
lean_dec_ref(v_inst_1269_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21(lean_object* v_00_u03b1_1272_, lean_object* v_00_u03b2_1273_, lean_object* v_inst_1274_, lean_object* v_x_1275_){
_start:
{
lean_object* v___x_1276_; 
v___x_1276_ = l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg(v_inst_1274_, v_x_1275_);
return v___x_1276_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntry_x21___boxed(lean_object* v_00_u03b1_1277_, lean_object* v_00_u03b2_1278_, lean_object* v_inst_1279_, lean_object* v_x_1280_){
_start:
{
lean_object* v_res_1281_; 
v_res_1281_ = l_Std_DTreeMap_Internal_Impl_minEntry_x21(v_00_u03b1_1277_, v_00_u03b2_1278_, v_inst_1279_, v_x_1280_);
lean_dec(v_x_1280_);
lean_dec_ref(v_inst_1279_);
return v_res_1281_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntryD___redArg(lean_object* v_x_1282_, lean_object* v_x_1283_){
_start:
{
if (!lean_is_scalar(v_x_1282_))
{
lean_object* v_l_1284_; 
v_l_1284_ = lean_ctor_get(v_x_1282_, 3);
if (!lean_is_scalar(v_l_1284_))
{
v_x_1282_ = v_l_1284_;
goto _start;
}
else
{
lean_object* v_k_1286_; lean_object* v_v_1287_; lean_object* v___x_1288_; 
v_k_1286_ = lean_ctor_get(v_x_1282_, 1);
v_v_1287_ = lean_ctor_get(v_x_1282_, 2);
lean_inc(v_v_1287_);
lean_inc(v_k_1286_);
v___x_1288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1288_, 0, v_k_1286_);
lean_ctor_set(v___x_1288_, 1, v_v_1287_);
return v___x_1288_;
}
}
else
{
lean_inc_ref(v_x_1283_);
return v_x_1283_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntryD___redArg___boxed(lean_object* v_x_1289_, lean_object* v_x_1290_){
_start:
{
lean_object* v_res_1291_; 
v_res_1291_ = l_Std_DTreeMap_Internal_Impl_minEntryD___redArg(v_x_1289_, v_x_1290_);
lean_dec_ref(v_x_1290_);
lean_dec(v_x_1289_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntryD(lean_object* v_00_u03b1_1292_, lean_object* v_00_u03b2_1293_, lean_object* v_x_1294_, lean_object* v_x_1295_){
_start:
{
lean_object* v___x_1296_; 
v___x_1296_ = l_Std_DTreeMap_Internal_Impl_minEntryD___redArg(v_x_1294_, v_x_1295_);
return v___x_1296_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minEntryD___boxed(lean_object* v_00_u03b1_1297_, lean_object* v_00_u03b2_1298_, lean_object* v_x_1299_, lean_object* v_x_1300_){
_start:
{
lean_object* v_res_1301_; 
v_res_1301_ = l_Std_DTreeMap_Internal_Impl_minEntryD(v_00_u03b1_1297_, v_00_u03b2_1298_, v_x_1299_, v_x_1300_);
lean_dec_ref(v_x_1300_);
lean_dec(v_x_1299_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x3f___redArg(lean_object* v_x_1302_){
_start:
{
if (!lean_is_scalar(v_x_1302_))
{
lean_object* v_r_1303_; 
v_r_1303_ = lean_ctor_get(v_x_1302_, 4);
if (!lean_is_scalar(v_r_1303_))
{
v_x_1302_ = v_r_1303_;
goto _start;
}
else
{
lean_object* v_k_1305_; lean_object* v_v_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; 
v_k_1305_ = lean_ctor_get(v_x_1302_, 1);
v_v_1306_ = lean_ctor_get(v_x_1302_, 2);
lean_inc(v_v_1306_);
lean_inc(v_k_1305_);
v___x_1307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1307_, 0, v_k_1305_);
lean_ctor_set(v___x_1307_, 1, v_v_1306_);
v___x_1308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1308_, 0, v___x_1307_);
return v___x_1308_;
}
}
else
{
lean_object* v___x_1309_; 
v___x_1309_ = lean_box(0);
return v___x_1309_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x3f___redArg___boxed(lean_object* v_x_1310_){
_start:
{
lean_object* v_res_1311_; 
v_res_1311_ = l_Std_DTreeMap_Internal_Impl_maxEntry_x3f___redArg(v_x_1310_);
lean_dec(v_x_1310_);
return v_res_1311_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x3f(lean_object* v_00_u03b1_1312_, lean_object* v_00_u03b2_1313_, lean_object* v_x_1314_){
_start:
{
lean_object* v___x_1315_; 
v___x_1315_ = l_Std_DTreeMap_Internal_Impl_maxEntry_x3f___redArg(v_x_1314_);
return v___x_1315_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x3f___boxed(lean_object* v_00_u03b1_1316_, lean_object* v_00_u03b2_1317_, lean_object* v_x_1318_){
_start:
{
lean_object* v_res_1319_; 
v_res_1319_ = l_Std_DTreeMap_Internal_Impl_maxEntry_x3f(v_00_u03b1_1316_, v_00_u03b2_1317_, v_x_1318_);
lean_dec(v_x_1318_);
return v_res_1319_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry___redArg(lean_object* v_x_1320_){
_start:
{
lean_object* v_r_1321_; 
v_r_1321_ = lean_ctor_get(v_x_1320_, 4);
if (!lean_is_scalar(v_r_1321_))
{
v_x_1320_ = v_r_1321_;
goto _start;
}
else
{
lean_object* v_k_1323_; lean_object* v_v_1324_; lean_object* v___x_1325_; 
v_k_1323_ = lean_ctor_get(v_x_1320_, 1);
v_v_1324_ = lean_ctor_get(v_x_1320_, 2);
lean_inc(v_v_1324_);
lean_inc(v_k_1323_);
v___x_1325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1325_, 0, v_k_1323_);
lean_ctor_set(v___x_1325_, 1, v_v_1324_);
return v___x_1325_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry___redArg___boxed(lean_object* v_x_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l_Std_DTreeMap_Internal_Impl_maxEntry___redArg(v_x_1326_);
lean_dec(v_x_1326_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry(lean_object* v_00_u03b1_1328_, lean_object* v_00_u03b2_1329_, lean_object* v_x_1330_, lean_object* v_x_1331_){
_start:
{
lean_object* v___x_1332_; 
v___x_1332_ = l_Std_DTreeMap_Internal_Impl_maxEntry___redArg(v_x_1330_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry___boxed(lean_object* v_00_u03b1_1333_, lean_object* v_00_u03b2_1334_, lean_object* v_x_1335_, lean_object* v_x_1336_){
_start:
{
lean_object* v_res_1337_; 
v_res_1337_ = l_Std_DTreeMap_Internal_Impl_maxEntry(v_00_u03b1_1333_, v_00_u03b2_1334_, v_x_1335_, v_x_1336_);
lean_dec(v_x_1335_);
return v_res_1337_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; 
v___x_1339_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__1));
v___x_1340_ = lean_unsigned_to_nat(13u);
v___x_1341_ = lean_unsigned_to_nat(390u);
v___x_1342_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___closed__0));
v___x_1343_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_1344_ = l_mkPanicMessageWithDecl(v___x_1343_, v___x_1342_, v___x_1341_, v___x_1340_, v___x_1339_);
return v___x_1344_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg(lean_object* v_inst_1345_, lean_object* v_x_1346_){
_start:
{
if (!lean_is_scalar(v_x_1346_))
{
lean_object* v_r_1347_; 
v_r_1347_ = lean_ctor_get(v_x_1346_, 4);
if (!lean_is_scalar(v_r_1347_))
{
v_x_1346_ = v_r_1347_;
goto _start;
}
else
{
lean_object* v_k_1349_; lean_object* v_v_1350_; lean_object* v___x_1351_; 
v_k_1349_ = lean_ctor_get(v_x_1346_, 1);
v_v_1350_ = lean_ctor_get(v_x_1346_, 2);
lean_inc(v_v_1350_);
lean_inc(v_k_1349_);
v___x_1351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1351_, 0, v_k_1349_);
lean_ctor_set(v___x_1351_, 1, v_v_1350_);
return v___x_1351_;
}
}
else
{
lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___x_1352_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___closed__1, &l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___closed__1);
v___x_1353_ = l_panic___redArg(v_inst_1345_, v___x_1352_);
return v___x_1353_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg___boxed(lean_object* v_inst_1354_, lean_object* v_x_1355_){
_start:
{
lean_object* v_res_1356_; 
v_res_1356_ = l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg(v_inst_1354_, v_x_1355_);
lean_dec(v_x_1355_);
lean_dec_ref(v_inst_1354_);
return v_res_1356_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x21(lean_object* v_00_u03b1_1357_, lean_object* v_00_u03b2_1358_, lean_object* v_inst_1359_, lean_object* v_x_1360_){
_start:
{
lean_object* v___x_1361_; 
v___x_1361_ = l_Std_DTreeMap_Internal_Impl_maxEntry_x21___redArg(v_inst_1359_, v_x_1360_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntry_x21___boxed(lean_object* v_00_u03b1_1362_, lean_object* v_00_u03b2_1363_, lean_object* v_inst_1364_, lean_object* v_x_1365_){
_start:
{
lean_object* v_res_1366_; 
v_res_1366_ = l_Std_DTreeMap_Internal_Impl_maxEntry_x21(v_00_u03b1_1362_, v_00_u03b2_1363_, v_inst_1364_, v_x_1365_);
lean_dec(v_x_1365_);
lean_dec_ref(v_inst_1364_);
return v_res_1366_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntryD___redArg(lean_object* v_x_1367_, lean_object* v_x_1368_){
_start:
{
if (!lean_is_scalar(v_x_1367_))
{
lean_object* v_r_1369_; 
v_r_1369_ = lean_ctor_get(v_x_1367_, 4);
if (!lean_is_scalar(v_r_1369_))
{
v_x_1367_ = v_r_1369_;
goto _start;
}
else
{
lean_object* v_k_1371_; lean_object* v_v_1372_; lean_object* v___x_1373_; 
v_k_1371_ = lean_ctor_get(v_x_1367_, 1);
v_v_1372_ = lean_ctor_get(v_x_1367_, 2);
lean_inc(v_v_1372_);
lean_inc(v_k_1371_);
v___x_1373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1373_, 0, v_k_1371_);
lean_ctor_set(v___x_1373_, 1, v_v_1372_);
return v___x_1373_;
}
}
else
{
lean_inc_ref(v_x_1368_);
return v_x_1368_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntryD___redArg___boxed(lean_object* v_x_1374_, lean_object* v_x_1375_){
_start:
{
lean_object* v_res_1376_; 
v_res_1376_ = l_Std_DTreeMap_Internal_Impl_maxEntryD___redArg(v_x_1374_, v_x_1375_);
lean_dec_ref(v_x_1375_);
lean_dec(v_x_1374_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntryD(lean_object* v_00_u03b1_1377_, lean_object* v_00_u03b2_1378_, lean_object* v_x_1379_, lean_object* v_x_1380_){
_start:
{
lean_object* v___x_1381_; 
v___x_1381_ = l_Std_DTreeMap_Internal_Impl_maxEntryD___redArg(v_x_1379_, v_x_1380_);
return v___x_1381_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxEntryD___boxed(lean_object* v_00_u03b1_1382_, lean_object* v_00_u03b2_1383_, lean_object* v_x_1384_, lean_object* v_x_1385_){
_start:
{
lean_object* v_res_1386_; 
v_res_1386_ = l_Std_DTreeMap_Internal_Impl_maxEntryD(v_00_u03b1_1382_, v_00_u03b2_1383_, v_x_1384_, v_x_1385_);
lean_dec_ref(v_x_1385_);
lean_dec(v_x_1384_);
return v_res_1386_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(lean_object* v_x_1387_){
_start:
{
if (!lean_is_scalar(v_x_1387_))
{
lean_object* v_l_1388_; 
v_l_1388_ = lean_ctor_get(v_x_1387_, 3);
if (!lean_is_scalar(v_l_1388_))
{
v_x_1387_ = v_l_1388_;
goto _start;
}
else
{
lean_object* v_k_1390_; lean_object* v___x_1391_; 
v_k_1390_ = lean_ctor_get(v_x_1387_, 1);
lean_inc(v_k_1390_);
v___x_1391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1391_, 0, v_k_1390_);
return v___x_1391_;
}
}
else
{
lean_object* v___x_1392_; 
v___x_1392_ = lean_box(0);
return v___x_1392_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg___boxed(lean_object* v_x_1393_){
_start:
{
lean_object* v_res_1394_; 
v_res_1394_ = l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(v_x_1393_);
lean_dec(v_x_1393_);
return v_res_1394_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x3f(lean_object* v_00_u03b1_1395_, lean_object* v_00_u03b2_1396_, lean_object* v_x_1397_){
_start:
{
lean_object* v___x_1398_; 
v___x_1398_ = l_Std_DTreeMap_Internal_Impl_minKey_x3f___redArg(v_x_1397_);
return v___x_1398_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x3f___boxed(lean_object* v_00_u03b1_1399_, lean_object* v_00_u03b2_1400_, lean_object* v_x_1401_){
_start:
{
lean_object* v_res_1402_; 
v_res_1402_ = l_Std_DTreeMap_Internal_Impl_minKey_x3f(v_00_u03b1_1399_, v_00_u03b2_1400_, v_x_1401_);
lean_dec(v_x_1401_);
return v_res_1402_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey___redArg(lean_object* v_x_1403_){
_start:
{
lean_object* v_l_1404_; 
v_l_1404_ = lean_ctor_get(v_x_1403_, 3);
if (!lean_is_scalar(v_l_1404_))
{
v_x_1403_ = v_l_1404_;
goto _start;
}
else
{
lean_object* v_k_1406_; 
v_k_1406_ = lean_ctor_get(v_x_1403_, 1);
lean_inc(v_k_1406_);
return v_k_1406_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey___redArg___boxed(lean_object* v_x_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l_Std_DTreeMap_Internal_Impl_minKey___redArg(v_x_1407_);
lean_dec(v_x_1407_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey(lean_object* v_00_u03b1_1409_, lean_object* v_00_u03b2_1410_, lean_object* v_x_1411_, lean_object* v_x_1412_){
_start:
{
lean_object* v___x_1413_; 
v___x_1413_ = l_Std_DTreeMap_Internal_Impl_minKey___redArg(v_x_1411_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey___boxed(lean_object* v_00_u03b1_1414_, lean_object* v_00_u03b2_1415_, lean_object* v_x_1416_, lean_object* v_x_1417_){
_start:
{
lean_object* v_res_1418_; 
v_res_1418_ = l_Std_DTreeMap_Internal_Impl_minKey(v_00_u03b1_1414_, v_00_u03b2_1415_, v_x_1416_, v_x_1417_);
lean_dec(v_x_1416_);
return v_res_1418_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
v___x_1420_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__1));
v___x_1421_ = lean_unsigned_to_nat(13u);
v___x_1422_ = lean_unsigned_to_nat(413u);
v___x_1423_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___closed__0));
v___x_1424_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_1425_ = l_mkPanicMessageWithDecl(v___x_1424_, v___x_1423_, v___x_1422_, v___x_1421_, v___x_1420_);
return v___x_1425_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg(lean_object* v_inst_1426_, lean_object* v_x_1427_){
_start:
{
if (!lean_is_scalar(v_x_1427_))
{
lean_object* v_l_1428_; 
v_l_1428_ = lean_ctor_get(v_x_1427_, 3);
if (!lean_is_scalar(v_l_1428_))
{
v_x_1427_ = v_l_1428_;
goto _start;
}
else
{
lean_object* v_k_1430_; 
v_k_1430_ = lean_ctor_get(v_x_1427_, 1);
lean_inc(v_k_1430_);
return v_k_1430_;
}
}
else
{
lean_object* v___x_1431_; lean_object* v___x_1432_; 
v___x_1431_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___closed__1, &l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___closed__1);
v___x_1432_ = l_panic___redArg(v_inst_1426_, v___x_1431_);
return v___x_1432_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg___boxed(lean_object* v_inst_1433_, lean_object* v_x_1434_){
_start:
{
lean_object* v_res_1435_; 
v_res_1435_ = l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg(v_inst_1433_, v_x_1434_);
lean_dec(v_x_1434_);
lean_dec(v_inst_1433_);
return v_res_1435_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x21(lean_object* v_00_u03b1_1436_, lean_object* v_00_u03b2_1437_, lean_object* v_inst_1438_, lean_object* v_x_1439_){
_start:
{
lean_object* v___x_1440_; 
v___x_1440_ = l_Std_DTreeMap_Internal_Impl_minKey_x21___redArg(v_inst_1438_, v_x_1439_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKey_x21___boxed(lean_object* v_00_u03b1_1441_, lean_object* v_00_u03b2_1442_, lean_object* v_inst_1443_, lean_object* v_x_1444_){
_start:
{
lean_object* v_res_1445_; 
v_res_1445_ = l_Std_DTreeMap_Internal_Impl_minKey_x21(v_00_u03b1_1441_, v_00_u03b2_1442_, v_inst_1443_, v_x_1444_);
lean_dec(v_x_1444_);
lean_dec(v_inst_1443_);
return v_res_1445_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(lean_object* v_x_1446_, lean_object* v_x_1447_){
_start:
{
if (!lean_is_scalar(v_x_1446_))
{
lean_object* v_l_1448_; 
v_l_1448_ = lean_ctor_get(v_x_1446_, 3);
if (!lean_is_scalar(v_l_1448_))
{
v_x_1446_ = v_l_1448_;
goto _start;
}
else
{
lean_object* v_k_1450_; 
v_k_1450_ = lean_ctor_get(v_x_1446_, 1);
lean_inc(v_k_1450_);
return v_k_1450_;
}
}
else
{
lean_inc(v_x_1447_);
return v_x_1447_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKeyD___redArg___boxed(lean_object* v_x_1451_, lean_object* v_x_1452_){
_start:
{
lean_object* v_res_1453_; 
v_res_1453_ = l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(v_x_1451_, v_x_1452_);
lean_dec(v_x_1452_);
lean_dec(v_x_1451_);
return v_res_1453_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKeyD(lean_object* v_00_u03b1_1454_, lean_object* v_00_u03b2_1455_, lean_object* v_x_1456_, lean_object* v_x_1457_){
_start:
{
lean_object* v___x_1458_; 
v___x_1458_ = l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(v_x_1456_, v_x_1457_);
return v___x_1458_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_minKeyD___boxed(lean_object* v_00_u03b1_1459_, lean_object* v_00_u03b2_1460_, lean_object* v_x_1461_, lean_object* v_x_1462_){
_start:
{
lean_object* v_res_1463_; 
v_res_1463_ = l_Std_DTreeMap_Internal_Impl_minKeyD(v_00_u03b1_1459_, v_00_u03b2_1460_, v_x_1461_, v_x_1462_);
lean_dec(v_x_1462_);
lean_dec(v_x_1461_);
return v_res_1463_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x3f___redArg(lean_object* v_x_1464_){
_start:
{
if (!lean_is_scalar(v_x_1464_))
{
lean_object* v_r_1465_; 
v_r_1465_ = lean_ctor_get(v_x_1464_, 4);
if (!lean_is_scalar(v_r_1465_))
{
v_x_1464_ = v_r_1465_;
goto _start;
}
else
{
lean_object* v_k_1467_; lean_object* v___x_1468_; 
v_k_1467_ = lean_ctor_get(v_x_1464_, 1);
lean_inc(v_k_1467_);
v___x_1468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1468_, 0, v_k_1467_);
return v___x_1468_;
}
}
else
{
lean_object* v___x_1469_; 
v___x_1469_ = lean_box(0);
return v___x_1469_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x3f___redArg___boxed(lean_object* v_x_1470_){
_start:
{
lean_object* v_res_1471_; 
v_res_1471_ = l_Std_DTreeMap_Internal_Impl_maxKey_x3f___redArg(v_x_1470_);
lean_dec(v_x_1470_);
return v_res_1471_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x3f(lean_object* v_00_u03b1_1472_, lean_object* v_00_u03b2_1473_, lean_object* v_x_1474_){
_start:
{
lean_object* v___x_1475_; 
v___x_1475_ = l_Std_DTreeMap_Internal_Impl_maxKey_x3f___redArg(v_x_1474_);
return v___x_1475_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x3f___boxed(lean_object* v_00_u03b1_1476_, lean_object* v_00_u03b2_1477_, lean_object* v_x_1478_){
_start:
{
lean_object* v_res_1479_; 
v_res_1479_ = l_Std_DTreeMap_Internal_Impl_maxKey_x3f(v_00_u03b1_1476_, v_00_u03b2_1477_, v_x_1478_);
lean_dec(v_x_1478_);
return v_res_1479_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey___redArg(lean_object* v_x_1480_){
_start:
{
lean_object* v_r_1481_; 
v_r_1481_ = lean_ctor_get(v_x_1480_, 4);
if (!lean_is_scalar(v_r_1481_))
{
v_x_1480_ = v_r_1481_;
goto _start;
}
else
{
lean_object* v_k_1483_; 
v_k_1483_ = lean_ctor_get(v_x_1480_, 1);
lean_inc(v_k_1483_);
return v_k_1483_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey___redArg___boxed(lean_object* v_x_1484_){
_start:
{
lean_object* v_res_1485_; 
v_res_1485_ = l_Std_DTreeMap_Internal_Impl_maxKey___redArg(v_x_1484_);
lean_dec(v_x_1484_);
return v_res_1485_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey(lean_object* v_00_u03b1_1486_, lean_object* v_00_u03b2_1487_, lean_object* v_x_1488_, lean_object* v_x_1489_){
_start:
{
lean_object* v___x_1490_; 
v___x_1490_ = l_Std_DTreeMap_Internal_Impl_maxKey___redArg(v_x_1488_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey___boxed(lean_object* v_00_u03b1_1491_, lean_object* v_00_u03b2_1492_, lean_object* v_x_1493_, lean_object* v_x_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l_Std_DTreeMap_Internal_Impl_maxKey(v_00_u03b1_1491_, v_00_u03b2_1492_, v_x_1493_, v_x_1494_);
lean_dec(v_x_1493_);
return v_res_1495_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1497_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__1));
v___x_1498_ = lean_unsigned_to_nat(13u);
v___x_1499_ = lean_unsigned_to_nat(436u);
v___x_1500_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___closed__0));
v___x_1501_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_1502_ = l_mkPanicMessageWithDecl(v___x_1501_, v___x_1500_, v___x_1499_, v___x_1498_, v___x_1497_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg(lean_object* v_inst_1503_, lean_object* v_x_1504_){
_start:
{
if (!lean_is_scalar(v_x_1504_))
{
lean_object* v_r_1505_; 
v_r_1505_ = lean_ctor_get(v_x_1504_, 4);
if (!lean_is_scalar(v_r_1505_))
{
v_x_1504_ = v_r_1505_;
goto _start;
}
else
{
lean_object* v_k_1507_; 
v_k_1507_ = lean_ctor_get(v_x_1504_, 1);
lean_inc(v_k_1507_);
return v_k_1507_;
}
}
else
{
lean_object* v___x_1508_; lean_object* v___x_1509_; 
v___x_1508_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___closed__1, &l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___closed__1);
v___x_1509_ = l_panic___redArg(v_inst_1503_, v___x_1508_);
return v___x_1509_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg___boxed(lean_object* v_inst_1510_, lean_object* v_x_1511_){
_start:
{
lean_object* v_res_1512_; 
v_res_1512_ = l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg(v_inst_1510_, v_x_1511_);
lean_dec(v_x_1511_);
lean_dec(v_inst_1510_);
return v_res_1512_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21(lean_object* v_00_u03b1_1513_, lean_object* v_00_u03b2_1514_, lean_object* v_inst_1515_, lean_object* v_x_1516_){
_start:
{
lean_object* v___x_1517_; 
v___x_1517_ = l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg(v_inst_1515_, v_x_1516_);
return v___x_1517_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21___boxed(lean_object* v_00_u03b1_1518_, lean_object* v_00_u03b2_1519_, lean_object* v_inst_1520_, lean_object* v_x_1521_){
_start:
{
lean_object* v_res_1522_; 
v_res_1522_ = l_Std_DTreeMap_Internal_Impl_maxKey_x21(v_00_u03b1_1518_, v_00_u03b2_1519_, v_inst_1520_, v_x_1521_);
lean_dec(v_x_1521_);
lean_dec(v_inst_1520_);
return v_res_1522_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(lean_object* v_x_1523_, lean_object* v_x_1524_){
_start:
{
if (!lean_is_scalar(v_x_1523_))
{
lean_object* v_r_1525_; 
v_r_1525_ = lean_ctor_get(v_x_1523_, 4);
if (!lean_is_scalar(v_r_1525_))
{
v_x_1523_ = v_r_1525_;
goto _start;
}
else
{
lean_object* v_k_1527_; 
v_k_1527_ = lean_ctor_get(v_x_1523_, 1);
lean_inc(v_k_1527_);
return v_k_1527_;
}
}
else
{
lean_inc(v_x_1524_);
return v_x_1524_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg___boxed(lean_object* v_x_1528_, lean_object* v_x_1529_){
_start:
{
lean_object* v_res_1530_; 
v_res_1530_ = l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(v_x_1528_, v_x_1529_);
lean_dec(v_x_1529_);
lean_dec(v_x_1528_);
return v_res_1530_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKeyD(lean_object* v_00_u03b1_1531_, lean_object* v_00_u03b2_1532_, lean_object* v_x_1533_, lean_object* v_x_1534_){
_start:
{
lean_object* v___x_1535_; 
v___x_1535_ = l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(v_x_1533_, v_x_1534_);
return v___x_1535_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_maxKeyD___boxed(lean_object* v_00_u03b1_1536_, lean_object* v_00_u03b2_1537_, lean_object* v_x_1538_, lean_object* v_x_1539_){
_start:
{
lean_object* v_res_1540_; 
v_res_1540_ = l_Std_DTreeMap_Internal_Impl_maxKeyD(v_00_u03b1_1536_, v_00_u03b2_1537_, v_x_1538_, v_x_1539_);
lean_dec(v_x_1539_);
lean_dec(v_x_1538_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx___redArg(lean_object* v_x_1541_, lean_object* v_x_1542_){
_start:
{
lean_object* v_k_1543_; lean_object* v_v_1544_; lean_object* v_l_1545_; lean_object* v_r_1546_; lean_object* v___y_1548_; lean_object* v___y_1554_; 
v_k_1543_ = lean_ctor_get(v_x_1541_, 1);
v_v_1544_ = lean_ctor_get(v_x_1541_, 2);
v_l_1545_ = lean_ctor_get(v_x_1541_, 3);
v_r_1546_ = lean_ctor_get(v_x_1541_, 4);
if (!lean_is_scalar(v_l_1545_))
{
lean_object* v_size_1561_; 
v_size_1561_ = lean_ctor_get(v_l_1545_, 0);
v___y_1554_ = v_size_1561_;
goto v___jp_1553_;
}
else
{
lean_object* v___x_1562_; 
v___x_1562_ = lean_unsigned_to_nat(0u);
v___y_1554_ = v___x_1562_;
goto v___jp_1553_;
}
v___jp_1547_:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; 
v___x_1549_ = lean_nat_sub(v_x_1542_, v___y_1548_);
lean_dec(v_x_1542_);
v___x_1550_ = lean_unsigned_to_nat(1u);
v___x_1551_ = lean_nat_sub(v___x_1549_, v___x_1550_);
lean_dec(v___x_1549_);
v_x_1541_ = v_r_1546_;
v_x_1542_ = v___x_1551_;
goto _start;
}
v___jp_1553_:
{
uint8_t v___x_1555_; 
v___x_1555_ = lean_nat_dec_lt(v_x_1542_, v___y_1554_);
if (v___x_1555_ == 0)
{
uint8_t v___x_1556_; 
v___x_1556_ = lean_nat_dec_eq(v_x_1542_, v___y_1554_);
if (v___x_1556_ == 0)
{
if (!lean_is_scalar(v_l_1545_))
{
lean_object* v_size_1557_; 
v_size_1557_ = lean_ctor_get(v_l_1545_, 0);
v___y_1548_ = v_size_1557_;
goto v___jp_1547_;
}
else
{
lean_object* v___x_1558_; 
v___x_1558_ = lean_unsigned_to_nat(0u);
v___y_1548_ = v___x_1558_;
goto v___jp_1547_;
}
}
else
{
lean_object* v___x_1559_; 
lean_dec(v_x_1542_);
lean_inc(v_v_1544_);
lean_inc(v_k_1543_);
v___x_1559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1559_, 0, v_k_1543_);
lean_ctor_set(v___x_1559_, 1, v_v_1544_);
return v___x_1559_;
}
}
else
{
v_x_1541_ = v_l_1545_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx___redArg___boxed(lean_object* v_x_1563_, lean_object* v_x_1564_){
_start:
{
lean_object* v_res_1565_; 
v_res_1565_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx___redArg(v_x_1563_, v_x_1564_);
lean_dec(v_x_1563_);
return v_res_1565_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx(lean_object* v_00_u03b1_1566_, lean_object* v_00_u03b2_1567_, lean_object* v_x_1568_, lean_object* v_x_1569_, lean_object* v_x_1570_, lean_object* v_x_1571_){
_start:
{
lean_object* v___x_1572_; 
v___x_1572_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx___redArg(v_x_1568_, v_x_1570_);
return v___x_1572_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx___boxed(lean_object* v_00_u03b1_1573_, lean_object* v_00_u03b2_1574_, lean_object* v_x_1575_, lean_object* v_x_1576_, lean_object* v_x_1577_, lean_object* v_x_1578_){
_start:
{
lean_object* v_res_1579_; 
v_res_1579_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx(v_00_u03b1_1573_, v_00_u03b2_1574_, v_x_1575_, v_x_1576_, v_x_1577_, v_x_1578_);
lean_dec(v_x_1575_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f___redArg(lean_object* v_x_1580_, lean_object* v_x_1581_){
_start:
{
if (!lean_is_scalar(v_x_1580_))
{
lean_object* v_k_1582_; lean_object* v_v_1583_; lean_object* v_l_1584_; lean_object* v_r_1585_; lean_object* v___y_1587_; lean_object* v___y_1593_; 
v_k_1582_ = lean_ctor_get(v_x_1580_, 1);
v_v_1583_ = lean_ctor_get(v_x_1580_, 2);
v_l_1584_ = lean_ctor_get(v_x_1580_, 3);
v_r_1585_ = lean_ctor_get(v_x_1580_, 4);
if (!lean_is_scalar(v_l_1584_))
{
lean_object* v_size_1601_; 
v_size_1601_ = lean_ctor_get(v_l_1584_, 0);
v___y_1593_ = v_size_1601_;
goto v___jp_1592_;
}
else
{
lean_object* v___x_1602_; 
v___x_1602_ = lean_unsigned_to_nat(0u);
v___y_1593_ = v___x_1602_;
goto v___jp_1592_;
}
v___jp_1586_:
{
lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1588_ = lean_nat_sub(v_x_1581_, v___y_1587_);
lean_dec(v_x_1581_);
v___x_1589_ = lean_unsigned_to_nat(1u);
v___x_1590_ = lean_nat_sub(v___x_1588_, v___x_1589_);
lean_dec(v___x_1588_);
v_x_1580_ = v_r_1585_;
v_x_1581_ = v___x_1590_;
goto _start;
}
v___jp_1592_:
{
uint8_t v___x_1594_; 
v___x_1594_ = lean_nat_dec_lt(v_x_1581_, v___y_1593_);
if (v___x_1594_ == 0)
{
uint8_t v___x_1595_; 
v___x_1595_ = lean_nat_dec_eq(v_x_1581_, v___y_1593_);
if (v___x_1595_ == 0)
{
if (!lean_is_scalar(v_l_1584_))
{
lean_object* v_size_1596_; 
v_size_1596_ = lean_ctor_get(v_l_1584_, 0);
v___y_1587_ = v_size_1596_;
goto v___jp_1586_;
}
else
{
lean_object* v___x_1597_; 
v___x_1597_ = lean_unsigned_to_nat(0u);
v___y_1587_ = v___x_1597_;
goto v___jp_1586_;
}
}
else
{
lean_object* v___x_1598_; lean_object* v___x_1599_; 
lean_dec(v_x_1581_);
lean_inc(v_v_1583_);
lean_inc(v_k_1582_);
v___x_1598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1598_, 0, v_k_1582_);
lean_ctor_set(v___x_1598_, 1, v_v_1583_);
v___x_1599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1599_, 0, v___x_1598_);
return v___x_1599_;
}
}
else
{
v_x_1580_ = v_l_1584_;
goto _start;
}
}
}
else
{
lean_object* v___x_1603_; 
lean_dec(v_x_1581_);
v___x_1603_ = lean_box(0);
return v___x_1603_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f___redArg___boxed(lean_object* v_x_1604_, lean_object* v_x_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f___redArg(v_x_1604_, v_x_1605_);
lean_dec(v_x_1604_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f(lean_object* v_00_u03b1_1607_, lean_object* v_00_u03b2_1608_, lean_object* v_x_1609_, lean_object* v_x_1610_){
_start:
{
lean_object* v___x_1611_; 
v___x_1611_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f___redArg(v_x_1609_, v_x_1610_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f___boxed(lean_object* v_00_u03b1_1612_, lean_object* v_00_u03b2_1613_, lean_object* v_x_1614_, lean_object* v_x_1615_){
_start:
{
lean_object* v_res_1616_; 
v_res_1616_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx_x3f(v_00_u03b1_1612_, v_00_u03b2_1613_, v_x_1614_, v_x_1615_);
lean_dec(v_x_1614_);
return v_res_1616_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; 
v___x_1619_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__1));
v___x_1620_ = lean_unsigned_to_nat(16u);
v___x_1621_ = lean_unsigned_to_nat(467u);
v___x_1622_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__0));
v___x_1623_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_1624_ = l_mkPanicMessageWithDecl(v___x_1623_, v___x_1622_, v___x_1621_, v___x_1620_, v___x_1619_);
return v___x_1624_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg(lean_object* v_inst_1625_, lean_object* v_x_1626_, lean_object* v_x_1627_){
_start:
{
if (!lean_is_scalar(v_x_1626_))
{
lean_object* v_k_1628_; lean_object* v_v_1629_; lean_object* v_l_1630_; lean_object* v_r_1631_; lean_object* v___y_1633_; lean_object* v___y_1639_; 
v_k_1628_ = lean_ctor_get(v_x_1626_, 1);
v_v_1629_ = lean_ctor_get(v_x_1626_, 2);
v_l_1630_ = lean_ctor_get(v_x_1626_, 3);
v_r_1631_ = lean_ctor_get(v_x_1626_, 4);
if (!lean_is_scalar(v_l_1630_))
{
lean_object* v_size_1646_; 
v_size_1646_ = lean_ctor_get(v_l_1630_, 0);
v___y_1639_ = v_size_1646_;
goto v___jp_1638_;
}
else
{
lean_object* v___x_1647_; 
v___x_1647_ = lean_unsigned_to_nat(0u);
v___y_1639_ = v___x_1647_;
goto v___jp_1638_;
}
v___jp_1632_:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; 
v___x_1634_ = lean_nat_sub(v_x_1627_, v___y_1633_);
lean_dec(v_x_1627_);
v___x_1635_ = lean_unsigned_to_nat(1u);
v___x_1636_ = lean_nat_sub(v___x_1634_, v___x_1635_);
lean_dec(v___x_1634_);
v_x_1626_ = v_r_1631_;
v_x_1627_ = v___x_1636_;
goto _start;
}
v___jp_1638_:
{
uint8_t v___x_1640_; 
v___x_1640_ = lean_nat_dec_lt(v_x_1627_, v___y_1639_);
if (v___x_1640_ == 0)
{
uint8_t v___x_1641_; 
v___x_1641_ = lean_nat_dec_eq(v_x_1627_, v___y_1639_);
if (v___x_1641_ == 0)
{
if (!lean_is_scalar(v_l_1630_))
{
lean_object* v_size_1642_; 
v_size_1642_ = lean_ctor_get(v_l_1630_, 0);
v___y_1633_ = v_size_1642_;
goto v___jp_1632_;
}
else
{
lean_object* v___x_1643_; 
v___x_1643_ = lean_unsigned_to_nat(0u);
v___y_1633_ = v___x_1643_;
goto v___jp_1632_;
}
}
else
{
lean_object* v___x_1644_; 
lean_dec(v_x_1627_);
lean_inc(v_v_1629_);
lean_inc(v_k_1628_);
v___x_1644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1644_, 0, v_k_1628_);
lean_ctor_set(v___x_1644_, 1, v_v_1629_);
return v___x_1644_;
}
}
else
{
v_x_1626_ = v_l_1630_;
goto _start;
}
}
}
else
{
lean_object* v___x_1648_; lean_object* v___x_1649_; 
lean_dec(v_x_1627_);
v___x_1648_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__2, &l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__2_once, _init_l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__2);
v___x_1649_ = l_panic___redArg(v_inst_1625_, v___x_1648_);
return v___x_1649_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___boxed(lean_object* v_inst_1650_, lean_object* v_x_1651_, lean_object* v_x_1652_){
_start:
{
lean_object* v_res_1653_; 
v_res_1653_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg(v_inst_1650_, v_x_1651_, v_x_1652_);
lean_dec(v_x_1651_);
lean_dec_ref(v_inst_1650_);
return v_res_1653_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21(lean_object* v_00_u03b1_1654_, lean_object* v_00_u03b2_1655_, lean_object* v_inst_1656_, lean_object* v_x_1657_, lean_object* v_x_1658_){
_start:
{
lean_object* v___x_1659_; 
v___x_1659_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg(v_inst_1656_, v_x_1657_, v_x_1658_);
return v___x_1659_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___boxed(lean_object* v_00_u03b1_1660_, lean_object* v_00_u03b2_1661_, lean_object* v_inst_1662_, lean_object* v_x_1663_, lean_object* v_x_1664_){
_start:
{
lean_object* v_res_1665_; 
v_res_1665_ = l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21(v_00_u03b1_1660_, v_00_u03b2_1661_, v_inst_1662_, v_x_1663_, v_x_1664_);
lean_dec(v_x_1663_);
lean_dec_ref(v_inst_1662_);
return v_res_1665_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdxD___redArg(lean_object* v_x_1666_, lean_object* v_x_1667_, lean_object* v_x_1668_){
_start:
{
if (!lean_is_scalar(v_x_1666_))
{
lean_object* v_k_1669_; lean_object* v_v_1670_; lean_object* v_l_1671_; lean_object* v_r_1672_; lean_object* v___y_1674_; lean_object* v___y_1680_; 
v_k_1669_ = lean_ctor_get(v_x_1666_, 1);
v_v_1670_ = lean_ctor_get(v_x_1666_, 2);
v_l_1671_ = lean_ctor_get(v_x_1666_, 3);
v_r_1672_ = lean_ctor_get(v_x_1666_, 4);
if (!lean_is_scalar(v_l_1671_))
{
lean_object* v_size_1687_; 
v_size_1687_ = lean_ctor_get(v_l_1671_, 0);
v___y_1680_ = v_size_1687_;
goto v___jp_1679_;
}
else
{
lean_object* v___x_1688_; 
v___x_1688_ = lean_unsigned_to_nat(0u);
v___y_1680_ = v___x_1688_;
goto v___jp_1679_;
}
v___jp_1673_:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1675_ = lean_nat_sub(v_x_1667_, v___y_1674_);
lean_dec(v_x_1667_);
v___x_1676_ = lean_unsigned_to_nat(1u);
v___x_1677_ = lean_nat_sub(v___x_1675_, v___x_1676_);
lean_dec(v___x_1675_);
v_x_1666_ = v_r_1672_;
v_x_1667_ = v___x_1677_;
goto _start;
}
v___jp_1679_:
{
uint8_t v___x_1681_; 
v___x_1681_ = lean_nat_dec_lt(v_x_1667_, v___y_1680_);
if (v___x_1681_ == 0)
{
uint8_t v___x_1682_; 
v___x_1682_ = lean_nat_dec_eq(v_x_1667_, v___y_1680_);
if (v___x_1682_ == 0)
{
if (!lean_is_scalar(v_l_1671_))
{
lean_object* v_size_1683_; 
v_size_1683_ = lean_ctor_get(v_l_1671_, 0);
v___y_1674_ = v_size_1683_;
goto v___jp_1673_;
}
else
{
lean_object* v___x_1684_; 
v___x_1684_ = lean_unsigned_to_nat(0u);
v___y_1674_ = v___x_1684_;
goto v___jp_1673_;
}
}
else
{
lean_object* v___x_1685_; 
lean_dec(v_x_1667_);
lean_inc(v_v_1670_);
lean_inc(v_k_1669_);
v___x_1685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1685_, 0, v_k_1669_);
lean_ctor_set(v___x_1685_, 1, v_v_1670_);
return v___x_1685_;
}
}
else
{
v_x_1666_ = v_l_1671_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1667_);
lean_inc_ref(v_x_1668_);
return v_x_1668_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdxD___redArg___boxed(lean_object* v_x_1689_, lean_object* v_x_1690_, lean_object* v_x_1691_){
_start:
{
lean_object* v_res_1692_; 
v_res_1692_ = l_Std_DTreeMap_Internal_Impl_entryAtIdxD___redArg(v_x_1689_, v_x_1690_, v_x_1691_);
lean_dec_ref(v_x_1691_);
lean_dec(v_x_1689_);
return v_res_1692_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdxD(lean_object* v_00_u03b1_1693_, lean_object* v_00_u03b2_1694_, lean_object* v_x_1695_, lean_object* v_x_1696_, lean_object* v_x_1697_){
_start:
{
lean_object* v___x_1698_; 
v___x_1698_ = l_Std_DTreeMap_Internal_Impl_entryAtIdxD___redArg(v_x_1695_, v_x_1696_, v_x_1697_);
return v___x_1698_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_entryAtIdxD___boxed(lean_object* v_00_u03b1_1699_, lean_object* v_00_u03b2_1700_, lean_object* v_x_1701_, lean_object* v_x_1702_, lean_object* v_x_1703_){
_start:
{
lean_object* v_res_1704_; 
v_res_1704_ = l_Std_DTreeMap_Internal_Impl_entryAtIdxD(v_00_u03b1_1699_, v_00_u03b2_1700_, v_x_1701_, v_x_1702_, v_x_1703_);
lean_dec_ref(v_x_1703_);
lean_dec(v_x_1701_);
return v_res_1704_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx___redArg(lean_object* v_x_1705_, lean_object* v_x_1706_){
_start:
{
lean_object* v_k_1707_; lean_object* v_l_1708_; lean_object* v_r_1709_; lean_object* v___y_1711_; lean_object* v___y_1717_; 
v_k_1707_ = lean_ctor_get(v_x_1705_, 1);
v_l_1708_ = lean_ctor_get(v_x_1705_, 3);
v_r_1709_ = lean_ctor_get(v_x_1705_, 4);
if (!lean_is_scalar(v_l_1708_))
{
lean_object* v_size_1723_; 
v_size_1723_ = lean_ctor_get(v_l_1708_, 0);
v___y_1717_ = v_size_1723_;
goto v___jp_1716_;
}
else
{
lean_object* v___x_1724_; 
v___x_1724_ = lean_unsigned_to_nat(0u);
v___y_1717_ = v___x_1724_;
goto v___jp_1716_;
}
v___jp_1710_:
{
lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
v___x_1712_ = lean_nat_sub(v_x_1706_, v___y_1711_);
lean_dec(v_x_1706_);
v___x_1713_ = lean_unsigned_to_nat(1u);
v___x_1714_ = lean_nat_sub(v___x_1712_, v___x_1713_);
lean_dec(v___x_1712_);
v_x_1705_ = v_r_1709_;
v_x_1706_ = v___x_1714_;
goto _start;
}
v___jp_1716_:
{
uint8_t v___x_1718_; 
v___x_1718_ = lean_nat_dec_lt(v_x_1706_, v___y_1717_);
if (v___x_1718_ == 0)
{
uint8_t v___x_1719_; 
v___x_1719_ = lean_nat_dec_eq(v_x_1706_, v___y_1717_);
if (v___x_1719_ == 0)
{
if (!lean_is_scalar(v_l_1708_))
{
lean_object* v_size_1720_; 
v_size_1720_ = lean_ctor_get(v_l_1708_, 0);
v___y_1711_ = v_size_1720_;
goto v___jp_1710_;
}
else
{
lean_object* v___x_1721_; 
v___x_1721_ = lean_unsigned_to_nat(0u);
v___y_1711_ = v___x_1721_;
goto v___jp_1710_;
}
}
else
{
lean_dec(v_x_1706_);
lean_inc(v_k_1707_);
return v_k_1707_;
}
}
else
{
v_x_1705_ = v_l_1708_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx___redArg___boxed(lean_object* v_x_1725_, lean_object* v_x_1726_){
_start:
{
lean_object* v_res_1727_; 
v_res_1727_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx___redArg(v_x_1725_, v_x_1726_);
lean_dec(v_x_1725_);
return v_res_1727_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx(lean_object* v_00_u03b1_1728_, lean_object* v_00_u03b2_1729_, lean_object* v_x_1730_, lean_object* v_x_1731_, lean_object* v_x_1732_, lean_object* v_x_1733_){
_start:
{
lean_object* v___x_1734_; 
v___x_1734_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx___redArg(v_x_1730_, v_x_1732_);
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx___boxed(lean_object* v_00_u03b1_1735_, lean_object* v_00_u03b2_1736_, lean_object* v_x_1737_, lean_object* v_x_1738_, lean_object* v_x_1739_, lean_object* v_x_1740_){
_start:
{
lean_object* v_res_1741_; 
v_res_1741_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx(v_00_u03b1_1735_, v_00_u03b2_1736_, v_x_1737_, v_x_1738_, v_x_1739_, v_x_1740_);
lean_dec(v_x_1737_);
return v_res_1741_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f___redArg(lean_object* v_x_1742_, lean_object* v_x_1743_){
_start:
{
if (!lean_is_scalar(v_x_1742_))
{
lean_object* v_k_1744_; lean_object* v_l_1745_; lean_object* v_r_1746_; lean_object* v___y_1748_; lean_object* v___y_1754_; 
v_k_1744_ = lean_ctor_get(v_x_1742_, 1);
v_l_1745_ = lean_ctor_get(v_x_1742_, 3);
v_r_1746_ = lean_ctor_get(v_x_1742_, 4);
if (!lean_is_scalar(v_l_1745_))
{
lean_object* v_size_1761_; 
v_size_1761_ = lean_ctor_get(v_l_1745_, 0);
v___y_1754_ = v_size_1761_;
goto v___jp_1753_;
}
else
{
lean_object* v___x_1762_; 
v___x_1762_ = lean_unsigned_to_nat(0u);
v___y_1754_ = v___x_1762_;
goto v___jp_1753_;
}
v___jp_1747_:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; 
v___x_1749_ = lean_nat_sub(v_x_1743_, v___y_1748_);
lean_dec(v_x_1743_);
v___x_1750_ = lean_unsigned_to_nat(1u);
v___x_1751_ = lean_nat_sub(v___x_1749_, v___x_1750_);
lean_dec(v___x_1749_);
v_x_1742_ = v_r_1746_;
v_x_1743_ = v___x_1751_;
goto _start;
}
v___jp_1753_:
{
uint8_t v___x_1755_; 
v___x_1755_ = lean_nat_dec_lt(v_x_1743_, v___y_1754_);
if (v___x_1755_ == 0)
{
uint8_t v___x_1756_; 
v___x_1756_ = lean_nat_dec_eq(v_x_1743_, v___y_1754_);
if (v___x_1756_ == 0)
{
if (!lean_is_scalar(v_l_1745_))
{
lean_object* v_size_1757_; 
v_size_1757_ = lean_ctor_get(v_l_1745_, 0);
v___y_1748_ = v_size_1757_;
goto v___jp_1747_;
}
else
{
lean_object* v___x_1758_; 
v___x_1758_ = lean_unsigned_to_nat(0u);
v___y_1748_ = v___x_1758_;
goto v___jp_1747_;
}
}
else
{
lean_object* v___x_1759_; 
lean_dec(v_x_1743_);
lean_inc(v_k_1744_);
v___x_1759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1759_, 0, v_k_1744_);
return v___x_1759_;
}
}
else
{
v_x_1742_ = v_l_1745_;
goto _start;
}
}
}
else
{
lean_object* v___x_1763_; 
lean_dec(v_x_1743_);
v___x_1763_ = lean_box(0);
return v___x_1763_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f___redArg___boxed(lean_object* v_x_1764_, lean_object* v_x_1765_){
_start:
{
lean_object* v_res_1766_; 
v_res_1766_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f___redArg(v_x_1764_, v_x_1765_);
lean_dec(v_x_1764_);
return v_res_1766_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f(lean_object* v_00_u03b1_1767_, lean_object* v_00_u03b2_1768_, lean_object* v_x_1769_, lean_object* v_x_1770_){
_start:
{
lean_object* v___x_1771_; 
v___x_1771_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f___redArg(v_x_1769_, v_x_1770_);
return v___x_1771_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f___boxed(lean_object* v_00_u03b1_1772_, lean_object* v_00_u03b2_1773_, lean_object* v_x_1774_, lean_object* v_x_1775_){
_start:
{
lean_object* v_res_1776_; 
v_res_1776_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx_x3f(v_00_u03b1_1772_, v_00_u03b2_1773_, v_x_1774_, v_x_1775_);
lean_dec(v_x_1774_);
return v_res_1776_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; 
v___x_1778_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__1));
v___x_1779_ = lean_unsigned_to_nat(16u);
v___x_1780_ = lean_unsigned_to_nat(503u);
v___x_1781_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___closed__0));
v___x_1782_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_1783_ = l_mkPanicMessageWithDecl(v___x_1782_, v___x_1781_, v___x_1780_, v___x_1779_, v___x_1778_);
return v___x_1783_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg(lean_object* v_inst_1784_, lean_object* v_x_1785_, lean_object* v_x_1786_){
_start:
{
if (!lean_is_scalar(v_x_1785_))
{
lean_object* v_k_1787_; lean_object* v_l_1788_; lean_object* v_r_1789_; lean_object* v___y_1791_; lean_object* v___y_1797_; 
v_k_1787_ = lean_ctor_get(v_x_1785_, 1);
v_l_1788_ = lean_ctor_get(v_x_1785_, 3);
v_r_1789_ = lean_ctor_get(v_x_1785_, 4);
if (!lean_is_scalar(v_l_1788_))
{
lean_object* v_size_1803_; 
v_size_1803_ = lean_ctor_get(v_l_1788_, 0);
v___y_1797_ = v_size_1803_;
goto v___jp_1796_;
}
else
{
lean_object* v___x_1804_; 
v___x_1804_ = lean_unsigned_to_nat(0u);
v___y_1797_ = v___x_1804_;
goto v___jp_1796_;
}
v___jp_1790_:
{
lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; 
v___x_1792_ = lean_nat_sub(v_x_1786_, v___y_1791_);
lean_dec(v_x_1786_);
v___x_1793_ = lean_unsigned_to_nat(1u);
v___x_1794_ = lean_nat_sub(v___x_1792_, v___x_1793_);
lean_dec(v___x_1792_);
v_x_1785_ = v_r_1789_;
v_x_1786_ = v___x_1794_;
goto _start;
}
v___jp_1796_:
{
uint8_t v___x_1798_; 
v___x_1798_ = lean_nat_dec_lt(v_x_1786_, v___y_1797_);
if (v___x_1798_ == 0)
{
uint8_t v___x_1799_; 
v___x_1799_ = lean_nat_dec_eq(v_x_1786_, v___y_1797_);
if (v___x_1799_ == 0)
{
if (!lean_is_scalar(v_l_1788_))
{
lean_object* v_size_1800_; 
v_size_1800_ = lean_ctor_get(v_l_1788_, 0);
v___y_1791_ = v_size_1800_;
goto v___jp_1790_;
}
else
{
lean_object* v___x_1801_; 
v___x_1801_ = lean_unsigned_to_nat(0u);
v___y_1791_ = v___x_1801_;
goto v___jp_1790_;
}
}
else
{
lean_dec(v_x_1786_);
lean_inc(v_k_1787_);
return v_k_1787_;
}
}
else
{
v_x_1785_ = v_l_1788_;
goto _start;
}
}
}
else
{
lean_object* v___x_1805_; lean_object* v___x_1806_; 
lean_dec(v_x_1786_);
v___x_1805_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___closed__1, &l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___closed__1);
v___x_1806_ = l_panic___redArg(v_inst_1784_, v___x_1805_);
return v___x_1806_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg___boxed(lean_object* v_inst_1807_, lean_object* v_x_1808_, lean_object* v_x_1809_){
_start:
{
lean_object* v_res_1810_; 
v_res_1810_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg(v_inst_1807_, v_x_1808_, v_x_1809_);
lean_dec(v_x_1808_);
lean_dec(v_inst_1807_);
return v_res_1810_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21(lean_object* v_00_u03b1_1811_, lean_object* v_00_u03b2_1812_, lean_object* v_inst_1813_, lean_object* v_x_1814_, lean_object* v_x_1815_){
_start:
{
lean_object* v___x_1816_; 
v___x_1816_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___redArg(v_inst_1813_, v_x_1814_, v_x_1815_);
return v___x_1816_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21___boxed(lean_object* v_00_u03b1_1817_, lean_object* v_00_u03b2_1818_, lean_object* v_inst_1819_, lean_object* v_x_1820_, lean_object* v_x_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = l_Std_DTreeMap_Internal_Impl_keyAtIdx_x21(v_00_u03b1_1817_, v_00_u03b2_1818_, v_inst_1819_, v_x_1820_, v_x_1821_);
lean_dec(v_x_1820_);
lean_dec(v_inst_1819_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdxD___redArg(lean_object* v_x_1823_, lean_object* v_x_1824_, lean_object* v_x_1825_){
_start:
{
if (!lean_is_scalar(v_x_1823_))
{
lean_object* v_k_1826_; lean_object* v_l_1827_; lean_object* v_r_1828_; lean_object* v___y_1830_; lean_object* v___y_1836_; 
v_k_1826_ = lean_ctor_get(v_x_1823_, 1);
v_l_1827_ = lean_ctor_get(v_x_1823_, 3);
v_r_1828_ = lean_ctor_get(v_x_1823_, 4);
if (!lean_is_scalar(v_l_1827_))
{
lean_object* v_size_1842_; 
v_size_1842_ = lean_ctor_get(v_l_1827_, 0);
v___y_1836_ = v_size_1842_;
goto v___jp_1835_;
}
else
{
lean_object* v___x_1843_; 
v___x_1843_ = lean_unsigned_to_nat(0u);
v___y_1836_ = v___x_1843_;
goto v___jp_1835_;
}
v___jp_1829_:
{
lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; 
v___x_1831_ = lean_nat_sub(v_x_1824_, v___y_1830_);
lean_dec(v_x_1824_);
v___x_1832_ = lean_unsigned_to_nat(1u);
v___x_1833_ = lean_nat_sub(v___x_1831_, v___x_1832_);
lean_dec(v___x_1831_);
v_x_1823_ = v_r_1828_;
v_x_1824_ = v___x_1833_;
goto _start;
}
v___jp_1835_:
{
uint8_t v___x_1837_; 
v___x_1837_ = lean_nat_dec_lt(v_x_1824_, v___y_1836_);
if (v___x_1837_ == 0)
{
uint8_t v___x_1838_; 
v___x_1838_ = lean_nat_dec_eq(v_x_1824_, v___y_1836_);
if (v___x_1838_ == 0)
{
if (!lean_is_scalar(v_l_1827_))
{
lean_object* v_size_1839_; 
v_size_1839_ = lean_ctor_get(v_l_1827_, 0);
v___y_1830_ = v_size_1839_;
goto v___jp_1829_;
}
else
{
lean_object* v___x_1840_; 
v___x_1840_ = lean_unsigned_to_nat(0u);
v___y_1830_ = v___x_1840_;
goto v___jp_1829_;
}
}
else
{
lean_dec(v_x_1824_);
lean_inc(v_k_1826_);
return v_k_1826_;
}
}
else
{
v_x_1823_ = v_l_1827_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1824_);
lean_inc(v_x_1825_);
return v_x_1825_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdxD___redArg___boxed(lean_object* v_x_1844_, lean_object* v_x_1845_, lean_object* v_x_1846_){
_start:
{
lean_object* v_res_1847_; 
v_res_1847_ = l_Std_DTreeMap_Internal_Impl_keyAtIdxD___redArg(v_x_1844_, v_x_1845_, v_x_1846_);
lean_dec(v_x_1846_);
lean_dec(v_x_1844_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdxD(lean_object* v_00_u03b1_1848_, lean_object* v_00_u03b2_1849_, lean_object* v_x_1850_, lean_object* v_x_1851_, lean_object* v_x_1852_){
_start:
{
lean_object* v___x_1853_; 
v___x_1853_ = l_Std_DTreeMap_Internal_Impl_keyAtIdxD___redArg(v_x_1850_, v_x_1851_, v_x_1852_);
return v___x_1853_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_keyAtIdxD___boxed(lean_object* v_00_u03b1_1854_, lean_object* v_00_u03b2_1855_, lean_object* v_x_1856_, lean_object* v_x_1857_, lean_object* v_x_1858_){
_start:
{
lean_object* v_res_1859_; 
v_res_1859_ = l_Std_DTreeMap_Internal_Impl_keyAtIdxD(v_00_u03b1_1854_, v_00_u03b2_1855_, v_x_1856_, v_x_1857_, v_x_1858_);
lean_dec(v_x_1858_);
lean_dec(v_x_1856_);
return v_res_1859_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(lean_object* v_inst_1860_, lean_object* v_k_1861_, lean_object* v_best_1862_, lean_object* v_a_1863_){
_start:
{
if (!lean_is_scalar(v_a_1863_))
{
lean_object* v_k_1864_; lean_object* v_v_1865_; lean_object* v_l_1866_; lean_object* v_r_1867_; lean_object* v___x_1868_; uint8_t v___x_1869_; 
v_k_1864_ = lean_ctor_get(v_a_1863_, 1);
lean_inc_n(v_k_1864_, 2);
v_v_1865_ = lean_ctor_get(v_a_1863_, 2);
lean_inc(v_v_1865_);
v_l_1866_ = lean_ctor_get(v_a_1863_, 3);
lean_inc(v_l_1866_);
v_r_1867_ = lean_ctor_get(v_a_1863_, 4);
lean_inc(v_r_1867_);
lean_dec_ref_known(v_a_1863_, 5);
lean_inc_ref(v_inst_1860_);
lean_inc(v_k_1861_);
v___x_1868_ = lean_apply_2(v_inst_1860_, v_k_1861_, v_k_1864_);
v___x_1869_ = lean_unbox(v___x_1868_);
switch(v___x_1869_)
{
case 0:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; 
lean_dec(v_r_1867_);
lean_dec(v_best_1862_);
v___x_1870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1870_, 0, v_k_1864_);
lean_ctor_set(v___x_1870_, 1, v_v_1865_);
v___x_1871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1870_);
v_best_1862_ = v___x_1871_;
v_a_1863_ = v_l_1866_;
goto _start;
}
case 1:
{
lean_object* v___x_1873_; lean_object* v___x_1874_; 
lean_dec(v_r_1867_);
lean_dec(v_l_1866_);
lean_dec(v_best_1862_);
lean_dec(v_k_1861_);
lean_dec_ref(v_inst_1860_);
v___x_1873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1873_, 0, v_k_1864_);
lean_ctor_set(v___x_1873_, 1, v_v_1865_);
v___x_1874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1873_);
return v___x_1874_;
}
case 2:
{
lean_dec(v_l_1866_);
lean_dec(v_v_1865_);
lean_dec(v_k_1864_);
v_a_1863_ = v_r_1867_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_k_1861_);
lean_dec_ref(v_inst_1860_);
return v_best_1862_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go(lean_object* v_00_u03b1_1876_, lean_object* v_00_u03b2_1877_, lean_object* v_inst_1878_, lean_object* v_k_1879_, lean_object* v_best_1880_, lean_object* v_a_1881_){
_start:
{
lean_object* v___x_1882_; 
v___x_1882_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_inst_1878_, v_k_1879_, v_best_1880_, v_a_1881_);
return v___x_1882_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f___redArg(lean_object* v_inst_1883_, lean_object* v_k_1884_, lean_object* v_a_1885_){
_start:
{
lean_object* v___x_1886_; lean_object* v___x_1887_; 
v___x_1886_ = lean_box(0);
v___x_1887_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_inst_1883_, v_k_1884_, v___x_1886_, v_a_1885_);
return v___x_1887_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f(lean_object* v_00_u03b1_1888_, lean_object* v_00_u03b2_1889_, lean_object* v_inst_1890_, lean_object* v_k_1891_, lean_object* v_a_1892_){
_start:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
v___x_1893_ = lean_box(0);
v___x_1894_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_inst_1890_, v_k_1891_, v___x_1893_, v_a_1892_);
return v___x_1894_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(lean_object* v_inst_1895_, lean_object* v_k_1896_, lean_object* v_best_1897_, lean_object* v_a_1898_){
_start:
{
if (!lean_is_scalar(v_a_1898_))
{
lean_object* v_k_1899_; lean_object* v_v_1900_; lean_object* v_l_1901_; lean_object* v_r_1902_; lean_object* v___x_1903_; uint8_t v___x_1904_; 
v_k_1899_ = lean_ctor_get(v_a_1898_, 1);
lean_inc_n(v_k_1899_, 2);
v_v_1900_ = lean_ctor_get(v_a_1898_, 2);
lean_inc(v_v_1900_);
v_l_1901_ = lean_ctor_get(v_a_1898_, 3);
lean_inc(v_l_1901_);
v_r_1902_ = lean_ctor_get(v_a_1898_, 4);
lean_inc(v_r_1902_);
lean_dec_ref_known(v_a_1898_, 5);
lean_inc_ref(v_inst_1895_);
lean_inc(v_k_1896_);
v___x_1903_ = lean_apply_2(v_inst_1895_, v_k_1896_, v_k_1899_);
v___x_1904_ = lean_unbox(v___x_1903_);
if (v___x_1904_ == 0)
{
lean_object* v___x_1905_; lean_object* v___x_1906_; 
lean_dec(v_r_1902_);
lean_dec(v_best_1897_);
v___x_1905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1905_, 0, v_k_1899_);
lean_ctor_set(v___x_1905_, 1, v_v_1900_);
v___x_1906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1905_);
v_best_1897_ = v___x_1906_;
v_a_1898_ = v_l_1901_;
goto _start;
}
else
{
lean_dec(v_l_1901_);
lean_dec(v_v_1900_);
lean_dec(v_k_1899_);
v_a_1898_ = v_r_1902_;
goto _start;
}
}
else
{
lean_dec(v_k_1896_);
lean_dec_ref(v_inst_1895_);
return v_best_1897_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go(lean_object* v_00_u03b1_1909_, lean_object* v_00_u03b2_1910_, lean_object* v_inst_1911_, lean_object* v_k_1912_, lean_object* v_best_1913_, lean_object* v_a_1914_){
_start:
{
lean_object* v___x_1915_; 
v___x_1915_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_inst_1911_, v_k_1912_, v_best_1913_, v_a_1914_);
return v___x_1915_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f___redArg(lean_object* v_inst_1916_, lean_object* v_k_1917_, lean_object* v_a_1918_){
_start:
{
lean_object* v___x_1919_; lean_object* v___x_1920_; 
v___x_1919_ = lean_box(0);
v___x_1920_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_inst_1916_, v_k_1917_, v___x_1919_, v_a_1918_);
return v___x_1920_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f(lean_object* v_00_u03b1_1921_, lean_object* v_00_u03b2_1922_, lean_object* v_inst_1923_, lean_object* v_k_1924_, lean_object* v_a_1925_){
_start:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; 
v___x_1926_ = lean_box(0);
v___x_1927_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_inst_1923_, v_k_1924_, v___x_1926_, v_a_1925_);
return v___x_1927_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(lean_object* v_inst_1928_, lean_object* v_k_1929_, lean_object* v_best_1930_, lean_object* v_a_1931_){
_start:
{
if (!lean_is_scalar(v_a_1931_))
{
lean_object* v_k_1932_; lean_object* v_v_1933_; lean_object* v_l_1934_; lean_object* v_r_1935_; lean_object* v___x_1936_; uint8_t v___x_1937_; 
v_k_1932_ = lean_ctor_get(v_a_1931_, 1);
lean_inc_n(v_k_1932_, 2);
v_v_1933_ = lean_ctor_get(v_a_1931_, 2);
lean_inc(v_v_1933_);
v_l_1934_ = lean_ctor_get(v_a_1931_, 3);
lean_inc(v_l_1934_);
v_r_1935_ = lean_ctor_get(v_a_1931_, 4);
lean_inc(v_r_1935_);
lean_dec_ref_known(v_a_1931_, 5);
lean_inc_ref(v_inst_1928_);
lean_inc(v_k_1929_);
v___x_1936_ = lean_apply_2(v_inst_1928_, v_k_1929_, v_k_1932_);
v___x_1937_ = lean_unbox(v___x_1936_);
switch(v___x_1937_)
{
case 0:
{
lean_dec(v_r_1935_);
lean_dec(v_v_1933_);
lean_dec(v_k_1932_);
v_a_1931_ = v_l_1934_;
goto _start;
}
case 1:
{
lean_object* v___x_1939_; lean_object* v___x_1940_; 
lean_dec(v_r_1935_);
lean_dec(v_l_1934_);
lean_dec(v_best_1930_);
lean_dec(v_k_1929_);
lean_dec_ref(v_inst_1928_);
v___x_1939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1939_, 0, v_k_1932_);
lean_ctor_set(v___x_1939_, 1, v_v_1933_);
v___x_1940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1940_, 0, v___x_1939_);
return v___x_1940_;
}
case 2:
{
lean_object* v___x_1941_; lean_object* v___x_1942_; 
lean_dec(v_l_1934_);
lean_dec(v_best_1930_);
v___x_1941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1941_, 0, v_k_1932_);
lean_ctor_set(v___x_1941_, 1, v_v_1933_);
v___x_1942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1942_, 0, v___x_1941_);
v_best_1930_ = v___x_1942_;
v_a_1931_ = v_r_1935_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_k_1929_);
lean_dec_ref(v_inst_1928_);
return v_best_1930_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go(lean_object* v_00_u03b1_1944_, lean_object* v_00_u03b2_1945_, lean_object* v_inst_1946_, lean_object* v_k_1947_, lean_object* v_best_1948_, lean_object* v_a_1949_){
_start:
{
lean_object* v___x_1950_; 
v___x_1950_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_inst_1946_, v_k_1947_, v_best_1948_, v_a_1949_);
return v___x_1950_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f___redArg(lean_object* v_inst_1951_, lean_object* v_k_1952_, lean_object* v_a_1953_){
_start:
{
lean_object* v___x_1954_; lean_object* v___x_1955_; 
v___x_1954_ = lean_box(0);
v___x_1955_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_inst_1951_, v_k_1952_, v___x_1954_, v_a_1953_);
return v___x_1955_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f(lean_object* v_00_u03b1_1956_, lean_object* v_00_u03b2_1957_, lean_object* v_inst_1958_, lean_object* v_k_1959_, lean_object* v_a_1960_){
_start:
{
lean_object* v___x_1961_; lean_object* v___x_1962_; 
v___x_1961_ = lean_box(0);
v___x_1962_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_inst_1958_, v_k_1959_, v___x_1961_, v_a_1960_);
return v___x_1962_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(lean_object* v_inst_1963_, lean_object* v_k_1964_, lean_object* v_best_1965_, lean_object* v_a_1966_){
_start:
{
if (!lean_is_scalar(v_a_1966_))
{
lean_object* v_k_1967_; lean_object* v_v_1968_; lean_object* v_l_1969_; lean_object* v_r_1970_; lean_object* v___x_1971_; uint8_t v___x_1972_; 
v_k_1967_ = lean_ctor_get(v_a_1966_, 1);
lean_inc_n(v_k_1967_, 2);
v_v_1968_ = lean_ctor_get(v_a_1966_, 2);
lean_inc(v_v_1968_);
v_l_1969_ = lean_ctor_get(v_a_1966_, 3);
lean_inc(v_l_1969_);
v_r_1970_ = lean_ctor_get(v_a_1966_, 4);
lean_inc(v_r_1970_);
lean_dec_ref_known(v_a_1966_, 5);
lean_inc_ref(v_inst_1963_);
lean_inc(v_k_1964_);
v___x_1971_ = lean_apply_2(v_inst_1963_, v_k_1964_, v_k_1967_);
v___x_1972_ = lean_unbox(v___x_1971_);
if (v___x_1972_ == 2)
{
lean_object* v___x_1973_; lean_object* v___x_1974_; 
lean_dec(v_l_1969_);
lean_dec(v_best_1965_);
v___x_1973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1973_, 0, v_k_1967_);
lean_ctor_set(v___x_1973_, 1, v_v_1968_);
v___x_1974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1974_, 0, v___x_1973_);
v_best_1965_ = v___x_1974_;
v_a_1966_ = v_r_1970_;
goto _start;
}
else
{
lean_dec(v_r_1970_);
lean_dec(v_v_1968_);
lean_dec(v_k_1967_);
v_a_1966_ = v_l_1969_;
goto _start;
}
}
else
{
lean_dec(v_k_1964_);
lean_dec_ref(v_inst_1963_);
return v_best_1965_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go(lean_object* v_00_u03b1_1977_, lean_object* v_00_u03b2_1978_, lean_object* v_inst_1979_, lean_object* v_k_1980_, lean_object* v_best_1981_, lean_object* v_a_1982_){
_start:
{
lean_object* v___x_1983_; 
v___x_1983_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_inst_1979_, v_k_1980_, v_best_1981_, v_a_1982_);
return v___x_1983_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f___redArg(lean_object* v_inst_1984_, lean_object* v_k_1985_, lean_object* v_a_1986_){
_start:
{
lean_object* v___x_1987_; lean_object* v___x_1988_; 
v___x_1987_ = lean_box(0);
v___x_1988_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_inst_1984_, v_k_1985_, v___x_1987_, v_a_1986_);
return v___x_1988_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f(lean_object* v_00_u03b1_1989_, lean_object* v_00_u03b2_1990_, lean_object* v_inst_1991_, lean_object* v_k_1992_, lean_object* v_a_1993_){
_start:
{
lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1994_ = lean_box(0);
v___x_1995_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_inst_1991_, v_k_1992_, v___x_1994_, v_a_1993_);
return v___x_1995_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_1999_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__2));
v___x_2000_ = lean_unsigned_to_nat(14u);
v___x_2001_ = lean_unsigned_to_nat(22u);
v___x_2002_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__1));
v___x_2003_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__0));
v___x_2004_ = l_mkPanicMessageWithDecl(v___x_2003_, v___x_2002_, v___x_2001_, v___x_2000_, v___x_1999_);
return v___x_2004_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg(lean_object* v_inst_2005_, lean_object* v_inst_2006_, lean_object* v_k_2007_, lean_object* v_t_2008_){
_start:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; 
v___x_2009_ = lean_box(0);
v___x_2010_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_inst_2005_, v_k_2007_, v___x_2009_, v_t_2008_);
if (!lean_is_scalar(v___x_2010_))
{
lean_object* v_val_2013_; 
v_val_2013_ = lean_ctor_get(v___x_2010_, 0);
lean_inc(v_val_2013_);
lean_dec_ref_known(v___x_2010_, 1);
return v_val_2013_;
}
else
{
lean_object* v___x_2011_; lean_object* v___x_2012_; 
v___x_2011_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2012_ = l_panic___redArg(v_inst_2006_, v___x_2011_);
return v___x_2012_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___boxed(lean_object* v_inst_2014_, lean_object* v_inst_2015_, lean_object* v_k_2016_, lean_object* v_t_2017_){
_start:
{
lean_object* v_res_2018_; 
v_res_2018_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg(v_inst_2014_, v_inst_2015_, v_k_2016_, v_t_2017_);
lean_dec_ref(v_inst_2015_);
return v_res_2018_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21(lean_object* v_00_u03b1_2019_, lean_object* v_00_u03b2_2020_, lean_object* v_inst_2021_, lean_object* v_inst_2022_, lean_object* v_k_2023_, lean_object* v_t_2024_){
_start:
{
lean_object* v___x_2025_; lean_object* v___x_2026_; 
v___x_2025_ = lean_box(0);
v___x_2026_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_inst_2021_, v_k_2023_, v___x_2025_, v_t_2024_);
if (!lean_is_scalar(v___x_2026_))
{
lean_object* v_val_2029_; 
v_val_2029_ = lean_ctor_get(v___x_2026_, 0);
lean_inc(v_val_2029_);
lean_dec_ref_known(v___x_2026_, 1);
return v_val_2029_;
}
else
{
lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2027_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2028_ = l_panic___redArg(v_inst_2022_, v___x_2027_);
return v___x_2028_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___boxed(lean_object* v_00_u03b1_2030_, lean_object* v_00_u03b2_2031_, lean_object* v_inst_2032_, lean_object* v_inst_2033_, lean_object* v_k_2034_, lean_object* v_t_2035_){
_start:
{
lean_object* v_res_2036_; 
v_res_2036_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x21(v_00_u03b1_2030_, v_00_u03b2_2031_, v_inst_2032_, v_inst_2033_, v_k_2034_, v_t_2035_);
lean_dec_ref(v_inst_2033_);
return v_res_2036_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x21___redArg(lean_object* v_inst_2037_, lean_object* v_inst_2038_, lean_object* v_k_2039_, lean_object* v_t_2040_){
_start:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; 
v___x_2041_ = lean_box(0);
v___x_2042_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_inst_2037_, v_k_2039_, v___x_2041_, v_t_2040_);
if (!lean_is_scalar(v___x_2042_))
{
lean_object* v_val_2045_; 
v_val_2045_ = lean_ctor_get(v___x_2042_, 0);
lean_inc(v_val_2045_);
lean_dec_ref_known(v___x_2042_, 1);
return v_val_2045_;
}
else
{
lean_object* v___x_2043_; lean_object* v___x_2044_; 
v___x_2043_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2044_ = l_panic___redArg(v_inst_2038_, v___x_2043_);
return v___x_2044_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x21___redArg___boxed(lean_object* v_inst_2046_, lean_object* v_inst_2047_, lean_object* v_k_2048_, lean_object* v_t_2049_){
_start:
{
lean_object* v_res_2050_; 
v_res_2050_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x21___redArg(v_inst_2046_, v_inst_2047_, v_k_2048_, v_t_2049_);
lean_dec_ref(v_inst_2047_);
return v_res_2050_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x21(lean_object* v_00_u03b1_2051_, lean_object* v_00_u03b2_2052_, lean_object* v_inst_2053_, lean_object* v_inst_2054_, lean_object* v_k_2055_, lean_object* v_t_2056_){
_start:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; 
v___x_2057_ = lean_box(0);
v___x_2058_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_inst_2053_, v_k_2055_, v___x_2057_, v_t_2056_);
if (!lean_is_scalar(v___x_2058_))
{
lean_object* v_val_2061_; 
v_val_2061_ = lean_ctor_get(v___x_2058_, 0);
lean_inc(v_val_2061_);
lean_dec_ref_known(v___x_2058_, 1);
return v_val_2061_;
}
else
{
lean_object* v___x_2059_; lean_object* v___x_2060_; 
v___x_2059_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2060_ = l_panic___redArg(v_inst_2054_, v___x_2059_);
return v___x_2060_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT_x21___boxed(lean_object* v_00_u03b1_2062_, lean_object* v_00_u03b2_2063_, lean_object* v_inst_2064_, lean_object* v_inst_2065_, lean_object* v_k_2066_, lean_object* v_t_2067_){
_start:
{
lean_object* v_res_2068_; 
v_res_2068_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x21(v_00_u03b1_2062_, v_00_u03b2_2063_, v_inst_2064_, v_inst_2065_, v_k_2066_, v_t_2067_);
lean_dec_ref(v_inst_2065_);
return v_res_2068_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x21___redArg(lean_object* v_inst_2069_, lean_object* v_inst_2070_, lean_object* v_k_2071_, lean_object* v_t_2072_){
_start:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; 
v___x_2073_ = lean_box(0);
v___x_2074_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_inst_2069_, v_k_2071_, v___x_2073_, v_t_2072_);
if (!lean_is_scalar(v___x_2074_))
{
lean_object* v_val_2077_; 
v_val_2077_ = lean_ctor_get(v___x_2074_, 0);
lean_inc(v_val_2077_);
lean_dec_ref_known(v___x_2074_, 1);
return v_val_2077_;
}
else
{
lean_object* v___x_2075_; lean_object* v___x_2076_; 
v___x_2075_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2076_ = l_panic___redArg(v_inst_2070_, v___x_2075_);
return v___x_2076_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x21___redArg___boxed(lean_object* v_inst_2078_, lean_object* v_inst_2079_, lean_object* v_k_2080_, lean_object* v_t_2081_){
_start:
{
lean_object* v_res_2082_; 
v_res_2082_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x21___redArg(v_inst_2078_, v_inst_2079_, v_k_2080_, v_t_2081_);
lean_dec_ref(v_inst_2079_);
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x21(lean_object* v_00_u03b1_2083_, lean_object* v_00_u03b2_2084_, lean_object* v_inst_2085_, lean_object* v_inst_2086_, lean_object* v_k_2087_, lean_object* v_t_2088_){
_start:
{
lean_object* v___x_2089_; lean_object* v___x_2090_; 
v___x_2089_ = lean_box(0);
v___x_2090_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_inst_2085_, v_k_2087_, v___x_2089_, v_t_2088_);
if (!lean_is_scalar(v___x_2090_))
{
lean_object* v_val_2093_; 
v_val_2093_ = lean_ctor_get(v___x_2090_, 0);
lean_inc(v_val_2093_);
lean_dec_ref_known(v___x_2090_, 1);
return v_val_2093_;
}
else
{
lean_object* v___x_2091_; lean_object* v___x_2092_; 
v___x_2091_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2092_ = l_panic___redArg(v_inst_2086_, v___x_2091_);
return v___x_2092_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE_x21___boxed(lean_object* v_00_u03b1_2094_, lean_object* v_00_u03b2_2095_, lean_object* v_inst_2096_, lean_object* v_inst_2097_, lean_object* v_k_2098_, lean_object* v_t_2099_){
_start:
{
lean_object* v_res_2100_; 
v_res_2100_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x21(v_00_u03b1_2094_, v_00_u03b2_2095_, v_inst_2096_, v_inst_2097_, v_k_2098_, v_t_2099_);
lean_dec_ref(v_inst_2097_);
return v_res_2100_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x21___redArg(lean_object* v_inst_2101_, lean_object* v_inst_2102_, lean_object* v_k_2103_, lean_object* v_t_2104_){
_start:
{
lean_object* v___x_2105_; lean_object* v___x_2106_; 
v___x_2105_ = lean_box(0);
v___x_2106_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_inst_2101_, v_k_2103_, v___x_2105_, v_t_2104_);
if (!lean_is_scalar(v___x_2106_))
{
lean_object* v_val_2109_; 
v_val_2109_ = lean_ctor_get(v___x_2106_, 0);
lean_inc(v_val_2109_);
lean_dec_ref_known(v___x_2106_, 1);
return v_val_2109_;
}
else
{
lean_object* v___x_2107_; lean_object* v___x_2108_; 
v___x_2107_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2108_ = l_panic___redArg(v_inst_2102_, v___x_2107_);
return v___x_2108_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x21___redArg___boxed(lean_object* v_inst_2110_, lean_object* v_inst_2111_, lean_object* v_k_2112_, lean_object* v_t_2113_){
_start:
{
lean_object* v_res_2114_; 
v_res_2114_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x21___redArg(v_inst_2110_, v_inst_2111_, v_k_2112_, v_t_2113_);
lean_dec_ref(v_inst_2111_);
return v_res_2114_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x21(lean_object* v_00_u03b1_2115_, lean_object* v_00_u03b2_2116_, lean_object* v_inst_2117_, lean_object* v_inst_2118_, lean_object* v_k_2119_, lean_object* v_t_2120_){
_start:
{
lean_object* v___x_2121_; lean_object* v___x_2122_; 
v___x_2121_ = lean_box(0);
v___x_2122_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_inst_2117_, v_k_2119_, v___x_2121_, v_t_2120_);
if (!lean_is_scalar(v___x_2122_))
{
lean_object* v_val_2125_; 
v_val_2125_ = lean_ctor_get(v___x_2122_, 0);
lean_inc(v_val_2125_);
lean_dec_ref_known(v___x_2122_, 1);
return v_val_2125_;
}
else
{
lean_object* v___x_2123_; lean_object* v___x_2124_; 
v___x_2123_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2124_ = l_panic___redArg(v_inst_2118_, v___x_2123_);
return v___x_2124_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT_x21___boxed(lean_object* v_00_u03b1_2126_, lean_object* v_00_u03b2_2127_, lean_object* v_inst_2128_, lean_object* v_inst_2129_, lean_object* v_k_2130_, lean_object* v_t_2131_){
_start:
{
lean_object* v_res_2132_; 
v_res_2132_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x21(v_00_u03b1_2126_, v_00_u03b2_2127_, v_inst_2128_, v_inst_2129_, v_k_2130_, v_t_2131_);
lean_dec_ref(v_inst_2129_);
return v_res_2132_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGED___redArg(lean_object* v_inst_2133_, lean_object* v_k_2134_, lean_object* v_t_2135_, lean_object* v_fallback_2136_){
_start:
{
lean_object* v___x_2137_; lean_object* v___x_2138_; 
v___x_2137_ = lean_box(0);
v___x_2138_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_inst_2133_, v_k_2134_, v___x_2137_, v_t_2135_);
if (!lean_is_scalar(v___x_2138_))
{
lean_object* v_val_2139_; 
v_val_2139_ = lean_ctor_get(v___x_2138_, 0);
lean_inc(v_val_2139_);
lean_dec_ref_known(v___x_2138_, 1);
return v_val_2139_;
}
else
{
lean_inc_ref(v_fallback_2136_);
return v_fallback_2136_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGED___redArg___boxed(lean_object* v_inst_2140_, lean_object* v_k_2141_, lean_object* v_t_2142_, lean_object* v_fallback_2143_){
_start:
{
lean_object* v_res_2144_; 
v_res_2144_ = l_Std_DTreeMap_Internal_Impl_getEntryGED___redArg(v_inst_2140_, v_k_2141_, v_t_2142_, v_fallback_2143_);
lean_dec_ref(v_fallback_2143_);
return v_res_2144_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGED(lean_object* v_00_u03b1_2145_, lean_object* v_00_u03b2_2146_, lean_object* v_inst_2147_, lean_object* v_k_2148_, lean_object* v_t_2149_, lean_object* v_fallback_2150_){
_start:
{
lean_object* v___x_2151_; lean_object* v___x_2152_; 
v___x_2151_ = lean_box(0);
v___x_2152_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_inst_2147_, v_k_2148_, v___x_2151_, v_t_2149_);
if (!lean_is_scalar(v___x_2152_))
{
lean_object* v_val_2153_; 
v_val_2153_ = lean_ctor_get(v___x_2152_, 0);
lean_inc(v_val_2153_);
lean_dec_ref_known(v___x_2152_, 1);
return v_val_2153_;
}
else
{
lean_inc_ref(v_fallback_2150_);
return v_fallback_2150_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGED___boxed(lean_object* v_00_u03b1_2154_, lean_object* v_00_u03b2_2155_, lean_object* v_inst_2156_, lean_object* v_k_2157_, lean_object* v_t_2158_, lean_object* v_fallback_2159_){
_start:
{
lean_object* v_res_2160_; 
v_res_2160_ = l_Std_DTreeMap_Internal_Impl_getEntryGED(v_00_u03b1_2154_, v_00_u03b2_2155_, v_inst_2156_, v_k_2157_, v_t_2158_, v_fallback_2159_);
lean_dec_ref(v_fallback_2159_);
return v_res_2160_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGTD___redArg(lean_object* v_inst_2161_, lean_object* v_k_2162_, lean_object* v_t_2163_, lean_object* v_fallback_2164_){
_start:
{
lean_object* v___x_2165_; lean_object* v___x_2166_; 
v___x_2165_ = lean_box(0);
v___x_2166_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_inst_2161_, v_k_2162_, v___x_2165_, v_t_2163_);
if (!lean_is_scalar(v___x_2166_))
{
lean_object* v_val_2167_; 
v_val_2167_ = lean_ctor_get(v___x_2166_, 0);
lean_inc(v_val_2167_);
lean_dec_ref_known(v___x_2166_, 1);
return v_val_2167_;
}
else
{
lean_inc_ref(v_fallback_2164_);
return v_fallback_2164_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGTD___redArg___boxed(lean_object* v_inst_2168_, lean_object* v_k_2169_, lean_object* v_t_2170_, lean_object* v_fallback_2171_){
_start:
{
lean_object* v_res_2172_; 
v_res_2172_ = l_Std_DTreeMap_Internal_Impl_getEntryGTD___redArg(v_inst_2168_, v_k_2169_, v_t_2170_, v_fallback_2171_);
lean_dec_ref(v_fallback_2171_);
return v_res_2172_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGTD(lean_object* v_00_u03b1_2173_, lean_object* v_00_u03b2_2174_, lean_object* v_inst_2175_, lean_object* v_k_2176_, lean_object* v_t_2177_, lean_object* v_fallback_2178_){
_start:
{
lean_object* v___x_2179_; lean_object* v___x_2180_; 
v___x_2179_ = lean_box(0);
v___x_2180_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_inst_2175_, v_k_2176_, v___x_2179_, v_t_2177_);
if (!lean_is_scalar(v___x_2180_))
{
lean_object* v_val_2181_; 
v_val_2181_ = lean_ctor_get(v___x_2180_, 0);
lean_inc(v_val_2181_);
lean_dec_ref_known(v___x_2180_, 1);
return v_val_2181_;
}
else
{
lean_inc_ref(v_fallback_2178_);
return v_fallback_2178_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGTD___boxed(lean_object* v_00_u03b1_2182_, lean_object* v_00_u03b2_2183_, lean_object* v_inst_2184_, lean_object* v_k_2185_, lean_object* v_t_2186_, lean_object* v_fallback_2187_){
_start:
{
lean_object* v_res_2188_; 
v_res_2188_ = l_Std_DTreeMap_Internal_Impl_getEntryGTD(v_00_u03b1_2182_, v_00_u03b2_2183_, v_inst_2184_, v_k_2185_, v_t_2186_, v_fallback_2187_);
lean_dec_ref(v_fallback_2187_);
return v_res_2188_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLED___redArg(lean_object* v_inst_2189_, lean_object* v_k_2190_, lean_object* v_t_2191_, lean_object* v_fallback_2192_){
_start:
{
lean_object* v___x_2193_; lean_object* v___x_2194_; 
v___x_2193_ = lean_box(0);
v___x_2194_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_inst_2189_, v_k_2190_, v___x_2193_, v_t_2191_);
if (!lean_is_scalar(v___x_2194_))
{
lean_object* v_val_2195_; 
v_val_2195_ = lean_ctor_get(v___x_2194_, 0);
lean_inc(v_val_2195_);
lean_dec_ref_known(v___x_2194_, 1);
return v_val_2195_;
}
else
{
lean_inc_ref(v_fallback_2192_);
return v_fallback_2192_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLED___redArg___boxed(lean_object* v_inst_2196_, lean_object* v_k_2197_, lean_object* v_t_2198_, lean_object* v_fallback_2199_){
_start:
{
lean_object* v_res_2200_; 
v_res_2200_ = l_Std_DTreeMap_Internal_Impl_getEntryLED___redArg(v_inst_2196_, v_k_2197_, v_t_2198_, v_fallback_2199_);
lean_dec_ref(v_fallback_2199_);
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLED(lean_object* v_00_u03b1_2201_, lean_object* v_00_u03b2_2202_, lean_object* v_inst_2203_, lean_object* v_k_2204_, lean_object* v_t_2205_, lean_object* v_fallback_2206_){
_start:
{
lean_object* v___x_2207_; lean_object* v___x_2208_; 
v___x_2207_ = lean_box(0);
v___x_2208_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_inst_2203_, v_k_2204_, v___x_2207_, v_t_2205_);
if (!lean_is_scalar(v___x_2208_))
{
lean_object* v_val_2209_; 
v_val_2209_ = lean_ctor_get(v___x_2208_, 0);
lean_inc(v_val_2209_);
lean_dec_ref_known(v___x_2208_, 1);
return v_val_2209_;
}
else
{
lean_inc_ref(v_fallback_2206_);
return v_fallback_2206_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLED___boxed(lean_object* v_00_u03b1_2210_, lean_object* v_00_u03b2_2211_, lean_object* v_inst_2212_, lean_object* v_k_2213_, lean_object* v_t_2214_, lean_object* v_fallback_2215_){
_start:
{
lean_object* v_res_2216_; 
v_res_2216_ = l_Std_DTreeMap_Internal_Impl_getEntryLED(v_00_u03b1_2210_, v_00_u03b2_2211_, v_inst_2212_, v_k_2213_, v_t_2214_, v_fallback_2215_);
lean_dec_ref(v_fallback_2215_);
return v_res_2216_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLTD___redArg(lean_object* v_inst_2217_, lean_object* v_k_2218_, lean_object* v_t_2219_, lean_object* v_fallback_2220_){
_start:
{
lean_object* v___x_2221_; lean_object* v___x_2222_; 
v___x_2221_ = lean_box(0);
v___x_2222_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_inst_2217_, v_k_2218_, v___x_2221_, v_t_2219_);
if (!lean_is_scalar(v___x_2222_))
{
lean_object* v_val_2223_; 
v_val_2223_ = lean_ctor_get(v___x_2222_, 0);
lean_inc(v_val_2223_);
lean_dec_ref_known(v___x_2222_, 1);
return v_val_2223_;
}
else
{
lean_inc_ref(v_fallback_2220_);
return v_fallback_2220_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLTD___redArg___boxed(lean_object* v_inst_2224_, lean_object* v_k_2225_, lean_object* v_t_2226_, lean_object* v_fallback_2227_){
_start:
{
lean_object* v_res_2228_; 
v_res_2228_ = l_Std_DTreeMap_Internal_Impl_getEntryLTD___redArg(v_inst_2224_, v_k_2225_, v_t_2226_, v_fallback_2227_);
lean_dec_ref(v_fallback_2227_);
return v_res_2228_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLTD(lean_object* v_00_u03b1_2229_, lean_object* v_00_u03b2_2230_, lean_object* v_inst_2231_, lean_object* v_k_2232_, lean_object* v_t_2233_, lean_object* v_fallback_2234_){
_start:
{
lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2235_ = lean_box(0);
v___x_2236_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_inst_2231_, v_k_2232_, v___x_2235_, v_t_2233_);
if (!lean_is_scalar(v___x_2236_))
{
lean_object* v_val_2237_; 
v_val_2237_ = lean_ctor_get(v___x_2236_, 0);
lean_inc(v_val_2237_);
lean_dec_ref_known(v___x_2236_, 1);
return v_val_2237_;
}
else
{
lean_inc_ref(v_fallback_2234_);
return v_fallback_2234_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLTD___boxed(lean_object* v_00_u03b1_2238_, lean_object* v_00_u03b2_2239_, lean_object* v_inst_2240_, lean_object* v_k_2241_, lean_object* v_t_2242_, lean_object* v_fallback_2243_){
_start:
{
lean_object* v_res_2244_; 
v_res_2244_ = l_Std_DTreeMap_Internal_Impl_getEntryLTD(v_00_u03b1_2238_, v_00_u03b2_2239_, v_inst_2240_, v_k_2241_, v_t_2242_, v_fallback_2243_);
lean_dec_ref(v_fallback_2243_);
return v_res_2244_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE___redArg(lean_object* v_inst_2245_, lean_object* v_k_2246_, lean_object* v_x_2247_){
_start:
{
lean_object* v_k_2248_; lean_object* v_v_2249_; lean_object* v_l_2250_; lean_object* v_r_2251_; lean_object* v___x_2252_; uint8_t v___x_2253_; 
v_k_2248_ = lean_ctor_get(v_x_2247_, 1);
lean_inc_n(v_k_2248_, 2);
v_v_2249_ = lean_ctor_get(v_x_2247_, 2);
lean_inc(v_v_2249_);
v_l_2250_ = lean_ctor_get(v_x_2247_, 3);
lean_inc(v_l_2250_);
v_r_2251_ = lean_ctor_get(v_x_2247_, 4);
lean_inc(v_r_2251_);
lean_dec(v_x_2247_);
lean_inc_ref(v_inst_2245_);
lean_inc(v_k_2246_);
v___x_2252_ = lean_apply_2(v_inst_2245_, v_k_2246_, v_k_2248_);
v___x_2253_ = lean_unbox(v___x_2252_);
switch(v___x_2253_)
{
case 0:
{
lean_object* v___x_2254_; lean_object* v___x_2255_; 
lean_dec(v_r_2251_);
v___x_2254_ = lean_box(0);
v___x_2255_ = l_Std_DTreeMap_Internal_Impl_getEntryGE_x3f_go___redArg(v_inst_2245_, v_k_2246_, v___x_2254_, v_l_2250_);
if (!lean_is_scalar(v___x_2255_))
{
lean_object* v_val_2257_; 
lean_dec(v_v_2249_);
lean_dec(v_k_2248_);
v_val_2257_ = lean_ctor_get(v___x_2255_, 0);
lean_inc(v_val_2257_);
lean_dec_ref_known(v___x_2255_, 1);
return v_val_2257_;
}
else
{
lean_object* v___x_2256_; 
v___x_2256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2256_, 0, v_k_2248_);
lean_ctor_set(v___x_2256_, 1, v_v_2249_);
return v___x_2256_;
}
}
case 1:
{
lean_object* v___x_2258_; 
lean_dec(v_r_2251_);
lean_dec(v_l_2250_);
lean_dec(v_k_2246_);
lean_dec_ref(v_inst_2245_);
v___x_2258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2258_, 0, v_k_2248_);
lean_ctor_set(v___x_2258_, 1, v_v_2249_);
return v___x_2258_;
}
case 2:
{
lean_dec(v_l_2250_);
lean_dec(v_v_2249_);
lean_dec(v_k_2248_);
v_x_2247_ = v_r_2251_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGE(lean_object* v_00_u03b1_2260_, lean_object* v_00_u03b2_2261_, lean_object* v_inst_2262_, lean_object* v_inst_2263_, lean_object* v_k_2264_, lean_object* v_x_2265_, lean_object* v_x_2266_, lean_object* v_x_2267_){
_start:
{
lean_object* v___x_2268_; 
v___x_2268_ = l_Std_DTreeMap_Internal_Impl_getEntryGE___redArg(v_inst_2262_, v_k_2264_, v_x_2265_);
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT___redArg(lean_object* v_inst_2269_, lean_object* v_k_2270_, lean_object* v_x_2271_){
_start:
{
lean_object* v_k_2272_; lean_object* v_v_2273_; lean_object* v_l_2274_; lean_object* v_r_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; uint8_t v___x_2279_; 
v_k_2272_ = lean_ctor_get(v_x_2271_, 1);
lean_inc_n(v_k_2272_, 2);
v_v_2273_ = lean_ctor_get(v_x_2271_, 2);
lean_inc(v_v_2273_);
v_l_2274_ = lean_ctor_get(v_x_2271_, 3);
lean_inc(v_l_2274_);
v_r_2275_ = lean_ctor_get(v_x_2271_, 4);
lean_inc(v_r_2275_);
lean_dec(v_x_2271_);
lean_inc_ref(v_inst_2269_);
lean_inc(v_k_2270_);
v___x_2276_ = lean_apply_2(v_inst_2269_, v_k_2270_, v_k_2272_);
v___x_2277_ = lean_obj_tag_nat(v___x_2276_);
v___x_2278_ = lean_unsigned_to_nat(0u);
v___x_2279_ = lean_nat_dec_eq(v___x_2277_, v___x_2278_);
if (v___x_2279_ == 0)
{
lean_dec(v_l_2274_);
lean_dec(v_v_2273_);
lean_dec(v_k_2272_);
v_x_2271_ = v_r_2275_;
goto _start;
}
else
{
lean_object* v___x_2281_; lean_object* v___x_2282_; 
lean_dec(v_r_2275_);
v___x_2281_ = lean_box(0);
v___x_2282_ = l_Std_DTreeMap_Internal_Impl_getEntryGT_x3f_go___redArg(v_inst_2269_, v_k_2270_, v___x_2281_, v_l_2274_);
if (!lean_is_scalar(v___x_2282_))
{
lean_object* v_val_2284_; 
lean_dec(v_v_2273_);
lean_dec(v_k_2272_);
v_val_2284_ = lean_ctor_get(v___x_2282_, 0);
lean_inc(v_val_2284_);
lean_dec_ref_known(v___x_2282_, 1);
return v_val_2284_;
}
else
{
lean_object* v___x_2283_; 
v___x_2283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2283_, 0, v_k_2272_);
lean_ctor_set(v___x_2283_, 1, v_v_2273_);
return v___x_2283_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryGT(lean_object* v_00_u03b1_2285_, lean_object* v_00_u03b2_2286_, lean_object* v_inst_2287_, lean_object* v_inst_2288_, lean_object* v_k_2289_, lean_object* v_x_2290_, lean_object* v_x_2291_, lean_object* v_x_2292_){
_start:
{
lean_object* v___x_2293_; 
v___x_2293_ = l_Std_DTreeMap_Internal_Impl_getEntryGT___redArg(v_inst_2287_, v_k_2289_, v_x_2290_);
return v___x_2293_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE___redArg(lean_object* v_inst_2294_, lean_object* v_k_2295_, lean_object* v_x_2296_){
_start:
{
lean_object* v_k_2297_; lean_object* v_v_2298_; lean_object* v_l_2299_; lean_object* v_r_2300_; lean_object* v___x_2301_; uint8_t v___x_2302_; 
v_k_2297_ = lean_ctor_get(v_x_2296_, 1);
lean_inc_n(v_k_2297_, 2);
v_v_2298_ = lean_ctor_get(v_x_2296_, 2);
lean_inc(v_v_2298_);
v_l_2299_ = lean_ctor_get(v_x_2296_, 3);
lean_inc(v_l_2299_);
v_r_2300_ = lean_ctor_get(v_x_2296_, 4);
lean_inc(v_r_2300_);
lean_dec(v_x_2296_);
lean_inc_ref(v_inst_2294_);
lean_inc(v_k_2295_);
v___x_2301_ = lean_apply_2(v_inst_2294_, v_k_2295_, v_k_2297_);
v___x_2302_ = lean_unbox(v___x_2301_);
switch(v___x_2302_)
{
case 0:
{
lean_dec(v_r_2300_);
lean_dec(v_v_2298_);
lean_dec(v_k_2297_);
v_x_2296_ = v_l_2299_;
goto _start;
}
case 1:
{
lean_object* v___x_2304_; 
lean_dec(v_r_2300_);
lean_dec(v_l_2299_);
lean_dec(v_k_2295_);
lean_dec_ref(v_inst_2294_);
v___x_2304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2304_, 0, v_k_2297_);
lean_ctor_set(v___x_2304_, 1, v_v_2298_);
return v___x_2304_;
}
case 2:
{
lean_object* v___x_2305_; lean_object* v___x_2306_; 
lean_dec(v_l_2299_);
v___x_2305_ = lean_box(0);
v___x_2306_ = l_Std_DTreeMap_Internal_Impl_getEntryLE_x3f_go___redArg(v_inst_2294_, v_k_2295_, v___x_2305_, v_r_2300_);
if (!lean_is_scalar(v___x_2306_))
{
lean_object* v_val_2308_; 
lean_dec(v_v_2298_);
lean_dec(v_k_2297_);
v_val_2308_ = lean_ctor_get(v___x_2306_, 0);
lean_inc(v_val_2308_);
lean_dec_ref_known(v___x_2306_, 1);
return v_val_2308_;
}
else
{
lean_object* v___x_2307_; 
v___x_2307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2307_, 0, v_k_2297_);
lean_ctor_set(v___x_2307_, 1, v_v_2298_);
return v___x_2307_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLE(lean_object* v_00_u03b1_2309_, lean_object* v_00_u03b2_2310_, lean_object* v_inst_2311_, lean_object* v_inst_2312_, lean_object* v_k_2313_, lean_object* v_x_2314_, lean_object* v_x_2315_, lean_object* v_x_2316_){
_start:
{
lean_object* v___x_2317_; 
v___x_2317_ = l_Std_DTreeMap_Internal_Impl_getEntryLE___redArg(v_inst_2311_, v_k_2313_, v_x_2314_);
return v___x_2317_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT___redArg(lean_object* v_inst_2318_, lean_object* v_k_2319_, lean_object* v_x_2320_){
_start:
{
lean_object* v_k_2321_; lean_object* v_v_2322_; lean_object* v_l_2323_; lean_object* v_r_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; uint8_t v___x_2328_; 
v_k_2321_ = lean_ctor_get(v_x_2320_, 1);
lean_inc_n(v_k_2321_, 2);
v_v_2322_ = lean_ctor_get(v_x_2320_, 2);
lean_inc(v_v_2322_);
v_l_2323_ = lean_ctor_get(v_x_2320_, 3);
lean_inc(v_l_2323_);
v_r_2324_ = lean_ctor_get(v_x_2320_, 4);
lean_inc(v_r_2324_);
lean_dec(v_x_2320_);
lean_inc_ref(v_inst_2318_);
lean_inc(v_k_2319_);
v___x_2325_ = lean_apply_2(v_inst_2318_, v_k_2319_, v_k_2321_);
v___x_2326_ = lean_obj_tag_nat(v___x_2325_);
v___x_2327_ = lean_unsigned_to_nat(2u);
v___x_2328_ = lean_nat_dec_eq(v___x_2326_, v___x_2327_);
if (v___x_2328_ == 0)
{
lean_dec(v_r_2324_);
lean_dec(v_v_2322_);
lean_dec(v_k_2321_);
v_x_2320_ = v_l_2323_;
goto _start;
}
else
{
lean_object* v___x_2330_; lean_object* v___x_2331_; 
lean_dec(v_l_2323_);
v___x_2330_ = lean_box(0);
v___x_2331_ = l_Std_DTreeMap_Internal_Impl_getEntryLT_x3f_go___redArg(v_inst_2318_, v_k_2319_, v___x_2330_, v_r_2324_);
if (!lean_is_scalar(v___x_2331_))
{
lean_object* v_val_2333_; 
lean_dec(v_v_2322_);
lean_dec(v_k_2321_);
v_val_2333_ = lean_ctor_get(v___x_2331_, 0);
lean_inc(v_val_2333_);
lean_dec_ref_known(v___x_2331_, 1);
return v_val_2333_;
}
else
{
lean_object* v___x_2332_; 
v___x_2332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2332_, 0, v_k_2321_);
lean_ctor_set(v___x_2332_, 1, v_v_2322_);
return v___x_2332_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getEntryLT(lean_object* v_00_u03b1_2334_, lean_object* v_00_u03b2_2335_, lean_object* v_inst_2336_, lean_object* v_inst_2337_, lean_object* v_k_2338_, lean_object* v_x_2339_, lean_object* v_x_2340_, lean_object* v_x_2341_){
_start:
{
lean_object* v___x_2342_; 
v___x_2342_ = l_Std_DTreeMap_Internal_Impl_getEntryLT___redArg(v_inst_2336_, v_k_2338_, v_x_2339_);
return v___x_2342_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(lean_object* v_inst_2343_, lean_object* v_k_2344_, lean_object* v_best_2345_, lean_object* v_a_2346_){
_start:
{
if (!lean_is_scalar(v_a_2346_))
{
lean_object* v_k_2347_; lean_object* v_l_2348_; lean_object* v_r_2349_; lean_object* v___x_2350_; uint8_t v___x_2351_; 
v_k_2347_ = lean_ctor_get(v_a_2346_, 1);
lean_inc_n(v_k_2347_, 2);
v_l_2348_ = lean_ctor_get(v_a_2346_, 3);
lean_inc(v_l_2348_);
v_r_2349_ = lean_ctor_get(v_a_2346_, 4);
lean_inc(v_r_2349_);
lean_dec_ref_known(v_a_2346_, 5);
lean_inc_ref(v_inst_2343_);
lean_inc(v_k_2344_);
v___x_2350_ = lean_apply_2(v_inst_2343_, v_k_2344_, v_k_2347_);
v___x_2351_ = lean_unbox(v___x_2350_);
switch(v___x_2351_)
{
case 0:
{
lean_object* v___x_2352_; 
lean_dec(v_r_2349_);
lean_dec(v_best_2345_);
v___x_2352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2352_, 0, v_k_2347_);
v_best_2345_ = v___x_2352_;
v_a_2346_ = v_l_2348_;
goto _start;
}
case 1:
{
lean_object* v___x_2354_; 
lean_dec(v_r_2349_);
lean_dec(v_l_2348_);
lean_dec(v_best_2345_);
lean_dec(v_k_2344_);
lean_dec_ref(v_inst_2343_);
v___x_2354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2354_, 0, v_k_2347_);
return v___x_2354_;
}
case 2:
{
lean_dec(v_l_2348_);
lean_dec(v_k_2347_);
v_a_2346_ = v_r_2349_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_k_2344_);
lean_dec_ref(v_inst_2343_);
return v_best_2345_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go(lean_object* v_00_u03b1_2356_, lean_object* v_00_u03b2_2357_, lean_object* v_inst_2358_, lean_object* v_k_2359_, lean_object* v_best_2360_, lean_object* v_a_2361_){
_start:
{
lean_object* v___x_2362_; 
v___x_2362_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_inst_2358_, v_k_2359_, v_best_2360_, v_a_2361_);
return v___x_2362_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f___redArg(lean_object* v_inst_2363_, lean_object* v_k_2364_, lean_object* v_a_2365_){
_start:
{
lean_object* v___x_2366_; lean_object* v___x_2367_; 
v___x_2366_ = lean_box(0);
v___x_2367_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_inst_2363_, v_k_2364_, v___x_2366_, v_a_2365_);
return v___x_2367_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f(lean_object* v_00_u03b1_2368_, lean_object* v_00_u03b2_2369_, lean_object* v_inst_2370_, lean_object* v_k_2371_, lean_object* v_a_2372_){
_start:
{
lean_object* v___x_2373_; lean_object* v___x_2374_; 
v___x_2373_ = lean_box(0);
v___x_2374_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_inst_2370_, v_k_2371_, v___x_2373_, v_a_2372_);
return v___x_2374_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(lean_object* v_inst_2375_, lean_object* v_k_2376_, lean_object* v_best_2377_, lean_object* v_a_2378_){
_start:
{
if (!lean_is_scalar(v_a_2378_))
{
lean_object* v_k_2379_; lean_object* v_l_2380_; lean_object* v_r_2381_; lean_object* v___x_2382_; uint8_t v___x_2383_; 
v_k_2379_ = lean_ctor_get(v_a_2378_, 1);
lean_inc_n(v_k_2379_, 2);
v_l_2380_ = lean_ctor_get(v_a_2378_, 3);
lean_inc(v_l_2380_);
v_r_2381_ = lean_ctor_get(v_a_2378_, 4);
lean_inc(v_r_2381_);
lean_dec_ref_known(v_a_2378_, 5);
lean_inc_ref(v_inst_2375_);
lean_inc(v_k_2376_);
v___x_2382_ = lean_apply_2(v_inst_2375_, v_k_2376_, v_k_2379_);
v___x_2383_ = lean_unbox(v___x_2382_);
if (v___x_2383_ == 0)
{
lean_object* v___x_2384_; 
lean_dec(v_r_2381_);
lean_dec(v_best_2377_);
v___x_2384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2384_, 0, v_k_2379_);
v_best_2377_ = v___x_2384_;
v_a_2378_ = v_l_2380_;
goto _start;
}
else
{
lean_dec(v_l_2380_);
lean_dec(v_k_2379_);
v_a_2378_ = v_r_2381_;
goto _start;
}
}
else
{
lean_dec(v_k_2376_);
lean_dec_ref(v_inst_2375_);
return v_best_2377_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go(lean_object* v_00_u03b1_2387_, lean_object* v_00_u03b2_2388_, lean_object* v_inst_2389_, lean_object* v_k_2390_, lean_object* v_best_2391_, lean_object* v_a_2392_){
_start:
{
lean_object* v___x_2393_; 
v___x_2393_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_inst_2389_, v_k_2390_, v_best_2391_, v_a_2392_);
return v___x_2393_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f___redArg(lean_object* v_inst_2394_, lean_object* v_k_2395_, lean_object* v_a_2396_){
_start:
{
lean_object* v___x_2397_; lean_object* v___x_2398_; 
v___x_2397_ = lean_box(0);
v___x_2398_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_inst_2394_, v_k_2395_, v___x_2397_, v_a_2396_);
return v___x_2398_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f(lean_object* v_00_u03b1_2399_, lean_object* v_00_u03b2_2400_, lean_object* v_inst_2401_, lean_object* v_k_2402_, lean_object* v_a_2403_){
_start:
{
lean_object* v___x_2404_; lean_object* v___x_2405_; 
v___x_2404_ = lean_box(0);
v___x_2405_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_inst_2401_, v_k_2402_, v___x_2404_, v_a_2403_);
return v___x_2405_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(lean_object* v_inst_2406_, lean_object* v_k_2407_, lean_object* v_best_2408_, lean_object* v_a_2409_){
_start:
{
if (!lean_is_scalar(v_a_2409_))
{
lean_object* v_k_2410_; lean_object* v_l_2411_; lean_object* v_r_2412_; lean_object* v___x_2413_; uint8_t v___x_2414_; 
v_k_2410_ = lean_ctor_get(v_a_2409_, 1);
lean_inc_n(v_k_2410_, 2);
v_l_2411_ = lean_ctor_get(v_a_2409_, 3);
lean_inc(v_l_2411_);
v_r_2412_ = lean_ctor_get(v_a_2409_, 4);
lean_inc(v_r_2412_);
lean_dec_ref_known(v_a_2409_, 5);
lean_inc_ref(v_inst_2406_);
lean_inc(v_k_2407_);
v___x_2413_ = lean_apply_2(v_inst_2406_, v_k_2407_, v_k_2410_);
v___x_2414_ = lean_unbox(v___x_2413_);
switch(v___x_2414_)
{
case 0:
{
lean_dec(v_r_2412_);
lean_dec(v_k_2410_);
v_a_2409_ = v_l_2411_;
goto _start;
}
case 1:
{
lean_object* v___x_2416_; 
lean_dec(v_r_2412_);
lean_dec(v_l_2411_);
lean_dec(v_best_2408_);
lean_dec(v_k_2407_);
lean_dec_ref(v_inst_2406_);
v___x_2416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2416_, 0, v_k_2410_);
return v___x_2416_;
}
case 2:
{
lean_object* v___x_2417_; 
lean_dec(v_l_2411_);
lean_dec(v_best_2408_);
v___x_2417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2417_, 0, v_k_2410_);
v_best_2408_ = v___x_2417_;
v_a_2409_ = v_r_2412_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_k_2407_);
lean_dec_ref(v_inst_2406_);
return v_best_2408_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go(lean_object* v_00_u03b1_2419_, lean_object* v_00_u03b2_2420_, lean_object* v_inst_2421_, lean_object* v_k_2422_, lean_object* v_best_2423_, lean_object* v_a_2424_){
_start:
{
lean_object* v___x_2425_; 
v___x_2425_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_inst_2421_, v_k_2422_, v_best_2423_, v_a_2424_);
return v___x_2425_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f___redArg(lean_object* v_inst_2426_, lean_object* v_k_2427_, lean_object* v_a_2428_){
_start:
{
lean_object* v___x_2429_; lean_object* v___x_2430_; 
v___x_2429_ = lean_box(0);
v___x_2430_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_inst_2426_, v_k_2427_, v___x_2429_, v_a_2428_);
return v___x_2430_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f(lean_object* v_00_u03b1_2431_, lean_object* v_00_u03b2_2432_, lean_object* v_inst_2433_, lean_object* v_k_2434_, lean_object* v_a_2435_){
_start:
{
lean_object* v___x_2436_; lean_object* v___x_2437_; 
v___x_2436_ = lean_box(0);
v___x_2437_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_inst_2433_, v_k_2434_, v___x_2436_, v_a_2435_);
return v___x_2437_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(lean_object* v_inst_2438_, lean_object* v_k_2439_, lean_object* v_best_2440_, lean_object* v_a_2441_){
_start:
{
if (!lean_is_scalar(v_a_2441_))
{
lean_object* v_k_2442_; lean_object* v_l_2443_; lean_object* v_r_2444_; lean_object* v___x_2445_; uint8_t v___x_2446_; 
v_k_2442_ = lean_ctor_get(v_a_2441_, 1);
lean_inc_n(v_k_2442_, 2);
v_l_2443_ = lean_ctor_get(v_a_2441_, 3);
lean_inc(v_l_2443_);
v_r_2444_ = lean_ctor_get(v_a_2441_, 4);
lean_inc(v_r_2444_);
lean_dec_ref_known(v_a_2441_, 5);
lean_inc_ref(v_inst_2438_);
lean_inc(v_k_2439_);
v___x_2445_ = lean_apply_2(v_inst_2438_, v_k_2439_, v_k_2442_);
v___x_2446_ = lean_unbox(v___x_2445_);
if (v___x_2446_ == 2)
{
lean_object* v___x_2447_; 
lean_dec(v_l_2443_);
lean_dec(v_best_2440_);
v___x_2447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2447_, 0, v_k_2442_);
v_best_2440_ = v___x_2447_;
v_a_2441_ = v_r_2444_;
goto _start;
}
else
{
lean_dec(v_r_2444_);
lean_dec(v_k_2442_);
v_a_2441_ = v_l_2443_;
goto _start;
}
}
else
{
lean_dec(v_k_2439_);
lean_dec_ref(v_inst_2438_);
return v_best_2440_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go(lean_object* v_00_u03b1_2450_, lean_object* v_00_u03b2_2451_, lean_object* v_inst_2452_, lean_object* v_k_2453_, lean_object* v_best_2454_, lean_object* v_a_2455_){
_start:
{
lean_object* v___x_2456_; 
v___x_2456_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_inst_2452_, v_k_2453_, v_best_2454_, v_a_2455_);
return v___x_2456_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f___redArg(lean_object* v_inst_2457_, lean_object* v_k_2458_, lean_object* v_a_2459_){
_start:
{
lean_object* v___x_2460_; lean_object* v___x_2461_; 
v___x_2460_ = lean_box(0);
v___x_2461_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_inst_2457_, v_k_2458_, v___x_2460_, v_a_2459_);
return v___x_2461_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f(lean_object* v_00_u03b1_2462_, lean_object* v_00_u03b2_2463_, lean_object* v_inst_2464_, lean_object* v_k_2465_, lean_object* v_a_2466_){
_start:
{
lean_object* v___x_2467_; lean_object* v___x_2468_; 
v___x_2467_ = lean_box(0);
v___x_2468_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_inst_2464_, v_k_2465_, v___x_2467_, v_a_2466_);
return v___x_2468_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x21___redArg(lean_object* v_inst_2469_, lean_object* v_inst_2470_, lean_object* v_k_2471_, lean_object* v_t_2472_){
_start:
{
lean_object* v___x_2473_; lean_object* v___x_2474_; 
v___x_2473_ = lean_box(0);
v___x_2474_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_inst_2469_, v_k_2471_, v___x_2473_, v_t_2472_);
if (!lean_is_scalar(v___x_2474_))
{
lean_object* v_val_2477_; 
v_val_2477_ = lean_ctor_get(v___x_2474_, 0);
lean_inc(v_val_2477_);
lean_dec_ref_known(v___x_2474_, 1);
return v_val_2477_;
}
else
{
lean_object* v___x_2475_; lean_object* v___x_2476_; 
v___x_2475_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2476_ = l_panic___redArg(v_inst_2470_, v___x_2475_);
return v___x_2476_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x21___redArg___boxed(lean_object* v_inst_2478_, lean_object* v_inst_2479_, lean_object* v_k_2480_, lean_object* v_t_2481_){
_start:
{
lean_object* v_res_2482_; 
v_res_2482_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x21___redArg(v_inst_2478_, v_inst_2479_, v_k_2480_, v_t_2481_);
lean_dec(v_inst_2479_);
return v_res_2482_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x21(lean_object* v_00_u03b1_2483_, lean_object* v_00_u03b2_2484_, lean_object* v_inst_2485_, lean_object* v_inst_2486_, lean_object* v_k_2487_, lean_object* v_t_2488_){
_start:
{
lean_object* v___x_2489_; lean_object* v___x_2490_; 
v___x_2489_ = lean_box(0);
v___x_2490_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_inst_2485_, v_k_2487_, v___x_2489_, v_t_2488_);
if (!lean_is_scalar(v___x_2490_))
{
lean_object* v_val_2493_; 
v_val_2493_ = lean_ctor_get(v___x_2490_, 0);
lean_inc(v_val_2493_);
lean_dec_ref_known(v___x_2490_, 1);
return v_val_2493_;
}
else
{
lean_object* v___x_2491_; lean_object* v___x_2492_; 
v___x_2491_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2492_ = l_panic___redArg(v_inst_2486_, v___x_2491_);
return v___x_2492_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE_x21___boxed(lean_object* v_00_u03b1_2494_, lean_object* v_00_u03b2_2495_, lean_object* v_inst_2496_, lean_object* v_inst_2497_, lean_object* v_k_2498_, lean_object* v_t_2499_){
_start:
{
lean_object* v_res_2500_; 
v_res_2500_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x21(v_00_u03b1_2494_, v_00_u03b2_2495_, v_inst_2496_, v_inst_2497_, v_k_2498_, v_t_2499_);
lean_dec(v_inst_2497_);
return v_res_2500_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x21___redArg(lean_object* v_inst_2501_, lean_object* v_inst_2502_, lean_object* v_k_2503_, lean_object* v_t_2504_){
_start:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; 
v___x_2505_ = lean_box(0);
v___x_2506_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_inst_2501_, v_k_2503_, v___x_2505_, v_t_2504_);
if (!lean_is_scalar(v___x_2506_))
{
lean_object* v_val_2509_; 
v_val_2509_ = lean_ctor_get(v___x_2506_, 0);
lean_inc(v_val_2509_);
lean_dec_ref_known(v___x_2506_, 1);
return v_val_2509_;
}
else
{
lean_object* v___x_2507_; lean_object* v___x_2508_; 
v___x_2507_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2508_ = l_panic___redArg(v_inst_2502_, v___x_2507_);
return v___x_2508_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x21___redArg___boxed(lean_object* v_inst_2510_, lean_object* v_inst_2511_, lean_object* v_k_2512_, lean_object* v_t_2513_){
_start:
{
lean_object* v_res_2514_; 
v_res_2514_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x21___redArg(v_inst_2510_, v_inst_2511_, v_k_2512_, v_t_2513_);
lean_dec(v_inst_2511_);
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x21(lean_object* v_00_u03b1_2515_, lean_object* v_00_u03b2_2516_, lean_object* v_inst_2517_, lean_object* v_inst_2518_, lean_object* v_k_2519_, lean_object* v_t_2520_){
_start:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; 
v___x_2521_ = lean_box(0);
v___x_2522_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_inst_2517_, v_k_2519_, v___x_2521_, v_t_2520_);
if (!lean_is_scalar(v___x_2522_))
{
lean_object* v_val_2525_; 
v_val_2525_ = lean_ctor_get(v___x_2522_, 0);
lean_inc(v_val_2525_);
lean_dec_ref_known(v___x_2522_, 1);
return v_val_2525_;
}
else
{
lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2523_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2524_ = l_panic___redArg(v_inst_2518_, v___x_2523_);
return v___x_2524_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT_x21___boxed(lean_object* v_00_u03b1_2526_, lean_object* v_00_u03b2_2527_, lean_object* v_inst_2528_, lean_object* v_inst_2529_, lean_object* v_k_2530_, lean_object* v_t_2531_){
_start:
{
lean_object* v_res_2532_; 
v_res_2532_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x21(v_00_u03b1_2526_, v_00_u03b2_2527_, v_inst_2528_, v_inst_2529_, v_k_2530_, v_t_2531_);
lean_dec(v_inst_2529_);
return v_res_2532_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x21___redArg(lean_object* v_inst_2533_, lean_object* v_inst_2534_, lean_object* v_k_2535_, lean_object* v_t_2536_){
_start:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; 
v___x_2537_ = lean_box(0);
v___x_2538_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_inst_2533_, v_k_2535_, v___x_2537_, v_t_2536_);
if (!lean_is_scalar(v___x_2538_))
{
lean_object* v_val_2541_; 
v_val_2541_ = lean_ctor_get(v___x_2538_, 0);
lean_inc(v_val_2541_);
lean_dec_ref_known(v___x_2538_, 1);
return v_val_2541_;
}
else
{
lean_object* v___x_2539_; lean_object* v___x_2540_; 
v___x_2539_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2540_ = l_panic___redArg(v_inst_2534_, v___x_2539_);
return v___x_2540_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x21___redArg___boxed(lean_object* v_inst_2542_, lean_object* v_inst_2543_, lean_object* v_k_2544_, lean_object* v_t_2545_){
_start:
{
lean_object* v_res_2546_; 
v_res_2546_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x21___redArg(v_inst_2542_, v_inst_2543_, v_k_2544_, v_t_2545_);
lean_dec(v_inst_2543_);
return v_res_2546_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x21(lean_object* v_00_u03b1_2547_, lean_object* v_00_u03b2_2548_, lean_object* v_inst_2549_, lean_object* v_inst_2550_, lean_object* v_k_2551_, lean_object* v_t_2552_){
_start:
{
lean_object* v___x_2553_; lean_object* v___x_2554_; 
v___x_2553_ = lean_box(0);
v___x_2554_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_inst_2549_, v_k_2551_, v___x_2553_, v_t_2552_);
if (!lean_is_scalar(v___x_2554_))
{
lean_object* v_val_2557_; 
v_val_2557_ = lean_ctor_get(v___x_2554_, 0);
lean_inc(v_val_2557_);
lean_dec_ref_known(v___x_2554_, 1);
return v_val_2557_;
}
else
{
lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2555_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2556_ = l_panic___redArg(v_inst_2550_, v___x_2555_);
return v___x_2556_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE_x21___boxed(lean_object* v_00_u03b1_2558_, lean_object* v_00_u03b2_2559_, lean_object* v_inst_2560_, lean_object* v_inst_2561_, lean_object* v_k_2562_, lean_object* v_t_2563_){
_start:
{
lean_object* v_res_2564_; 
v_res_2564_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x21(v_00_u03b1_2558_, v_00_u03b2_2559_, v_inst_2560_, v_inst_2561_, v_k_2562_, v_t_2563_);
lean_dec(v_inst_2561_);
return v_res_2564_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x21___redArg(lean_object* v_inst_2565_, lean_object* v_inst_2566_, lean_object* v_k_2567_, lean_object* v_t_2568_){
_start:
{
lean_object* v___x_2569_; lean_object* v___x_2570_; 
v___x_2569_ = lean_box(0);
v___x_2570_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_inst_2565_, v_k_2567_, v___x_2569_, v_t_2568_);
if (!lean_is_scalar(v___x_2570_))
{
lean_object* v_val_2573_; 
v_val_2573_ = lean_ctor_get(v___x_2570_, 0);
lean_inc(v_val_2573_);
lean_dec_ref_known(v___x_2570_, 1);
return v_val_2573_;
}
else
{
lean_object* v___x_2571_; lean_object* v___x_2572_; 
v___x_2571_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2572_ = l_panic___redArg(v_inst_2566_, v___x_2571_);
return v___x_2572_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x21___redArg___boxed(lean_object* v_inst_2574_, lean_object* v_inst_2575_, lean_object* v_k_2576_, lean_object* v_t_2577_){
_start:
{
lean_object* v_res_2578_; 
v_res_2578_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x21___redArg(v_inst_2574_, v_inst_2575_, v_k_2576_, v_t_2577_);
lean_dec(v_inst_2575_);
return v_res_2578_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x21(lean_object* v_00_u03b1_2579_, lean_object* v_00_u03b2_2580_, lean_object* v_inst_2581_, lean_object* v_inst_2582_, lean_object* v_k_2583_, lean_object* v_t_2584_){
_start:
{
lean_object* v___x_2585_; lean_object* v___x_2586_; 
v___x_2585_ = lean_box(0);
v___x_2586_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_inst_2581_, v_k_2583_, v___x_2585_, v_t_2584_);
if (!lean_is_scalar(v___x_2586_))
{
lean_object* v_val_2589_; 
v_val_2589_ = lean_ctor_get(v___x_2586_, 0);
lean_inc(v_val_2589_);
lean_dec_ref_known(v___x_2586_, 1);
return v_val_2589_;
}
else
{
lean_object* v___x_2587_; lean_object* v___x_2588_; 
v___x_2587_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_2588_ = l_panic___redArg(v_inst_2582_, v___x_2587_);
return v___x_2588_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT_x21___boxed(lean_object* v_00_u03b1_2590_, lean_object* v_00_u03b2_2591_, lean_object* v_inst_2592_, lean_object* v_inst_2593_, lean_object* v_k_2594_, lean_object* v_t_2595_){
_start:
{
lean_object* v_res_2596_; 
v_res_2596_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x21(v_00_u03b1_2590_, v_00_u03b2_2591_, v_inst_2592_, v_inst_2593_, v_k_2594_, v_t_2595_);
lean_dec(v_inst_2593_);
return v_res_2596_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGED___redArg(lean_object* v_inst_2597_, lean_object* v_k_2598_, lean_object* v_t_2599_, lean_object* v_fallback_2600_){
_start:
{
lean_object* v___x_2601_; lean_object* v___x_2602_; 
v___x_2601_ = lean_box(0);
v___x_2602_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_inst_2597_, v_k_2598_, v___x_2601_, v_t_2599_);
if (!lean_is_scalar(v___x_2602_))
{
lean_object* v_val_2603_; 
v_val_2603_ = lean_ctor_get(v___x_2602_, 0);
lean_inc(v_val_2603_);
lean_dec_ref_known(v___x_2602_, 1);
return v_val_2603_;
}
else
{
lean_inc(v_fallback_2600_);
return v_fallback_2600_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGED___redArg___boxed(lean_object* v_inst_2604_, lean_object* v_k_2605_, lean_object* v_t_2606_, lean_object* v_fallback_2607_){
_start:
{
lean_object* v_res_2608_; 
v_res_2608_ = l_Std_DTreeMap_Internal_Impl_getKeyGED___redArg(v_inst_2604_, v_k_2605_, v_t_2606_, v_fallback_2607_);
lean_dec(v_fallback_2607_);
return v_res_2608_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGED(lean_object* v_00_u03b1_2609_, lean_object* v_00_u03b2_2610_, lean_object* v_inst_2611_, lean_object* v_k_2612_, lean_object* v_t_2613_, lean_object* v_fallback_2614_){
_start:
{
lean_object* v___x_2615_; lean_object* v___x_2616_; 
v___x_2615_ = lean_box(0);
v___x_2616_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_inst_2611_, v_k_2612_, v___x_2615_, v_t_2613_);
if (!lean_is_scalar(v___x_2616_))
{
lean_object* v_val_2617_; 
v_val_2617_ = lean_ctor_get(v___x_2616_, 0);
lean_inc(v_val_2617_);
lean_dec_ref_known(v___x_2616_, 1);
return v_val_2617_;
}
else
{
lean_inc(v_fallback_2614_);
return v_fallback_2614_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGED___boxed(lean_object* v_00_u03b1_2618_, lean_object* v_00_u03b2_2619_, lean_object* v_inst_2620_, lean_object* v_k_2621_, lean_object* v_t_2622_, lean_object* v_fallback_2623_){
_start:
{
lean_object* v_res_2624_; 
v_res_2624_ = l_Std_DTreeMap_Internal_Impl_getKeyGED(v_00_u03b1_2618_, v_00_u03b2_2619_, v_inst_2620_, v_k_2621_, v_t_2622_, v_fallback_2623_);
lean_dec(v_fallback_2623_);
return v_res_2624_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGTD___redArg(lean_object* v_inst_2625_, lean_object* v_k_2626_, lean_object* v_t_2627_, lean_object* v_fallback_2628_){
_start:
{
lean_object* v___x_2629_; lean_object* v___x_2630_; 
v___x_2629_ = lean_box(0);
v___x_2630_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_inst_2625_, v_k_2626_, v___x_2629_, v_t_2627_);
if (!lean_is_scalar(v___x_2630_))
{
lean_object* v_val_2631_; 
v_val_2631_ = lean_ctor_get(v___x_2630_, 0);
lean_inc(v_val_2631_);
lean_dec_ref_known(v___x_2630_, 1);
return v_val_2631_;
}
else
{
lean_inc(v_fallback_2628_);
return v_fallback_2628_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGTD___redArg___boxed(lean_object* v_inst_2632_, lean_object* v_k_2633_, lean_object* v_t_2634_, lean_object* v_fallback_2635_){
_start:
{
lean_object* v_res_2636_; 
v_res_2636_ = l_Std_DTreeMap_Internal_Impl_getKeyGTD___redArg(v_inst_2632_, v_k_2633_, v_t_2634_, v_fallback_2635_);
lean_dec(v_fallback_2635_);
return v_res_2636_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGTD(lean_object* v_00_u03b1_2637_, lean_object* v_00_u03b2_2638_, lean_object* v_inst_2639_, lean_object* v_k_2640_, lean_object* v_t_2641_, lean_object* v_fallback_2642_){
_start:
{
lean_object* v___x_2643_; lean_object* v___x_2644_; 
v___x_2643_ = lean_box(0);
v___x_2644_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_inst_2639_, v_k_2640_, v___x_2643_, v_t_2641_);
if (!lean_is_scalar(v___x_2644_))
{
lean_object* v_val_2645_; 
v_val_2645_ = lean_ctor_get(v___x_2644_, 0);
lean_inc(v_val_2645_);
lean_dec_ref_known(v___x_2644_, 1);
return v_val_2645_;
}
else
{
lean_inc(v_fallback_2642_);
return v_fallback_2642_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGTD___boxed(lean_object* v_00_u03b1_2646_, lean_object* v_00_u03b2_2647_, lean_object* v_inst_2648_, lean_object* v_k_2649_, lean_object* v_t_2650_, lean_object* v_fallback_2651_){
_start:
{
lean_object* v_res_2652_; 
v_res_2652_ = l_Std_DTreeMap_Internal_Impl_getKeyGTD(v_00_u03b1_2646_, v_00_u03b2_2647_, v_inst_2648_, v_k_2649_, v_t_2650_, v_fallback_2651_);
lean_dec(v_fallback_2651_);
return v_res_2652_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLED___redArg(lean_object* v_inst_2653_, lean_object* v_k_2654_, lean_object* v_t_2655_, lean_object* v_fallback_2656_){
_start:
{
lean_object* v___x_2657_; lean_object* v___x_2658_; 
v___x_2657_ = lean_box(0);
v___x_2658_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_inst_2653_, v_k_2654_, v___x_2657_, v_t_2655_);
if (!lean_is_scalar(v___x_2658_))
{
lean_object* v_val_2659_; 
v_val_2659_ = lean_ctor_get(v___x_2658_, 0);
lean_inc(v_val_2659_);
lean_dec_ref_known(v___x_2658_, 1);
return v_val_2659_;
}
else
{
lean_inc(v_fallback_2656_);
return v_fallback_2656_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLED___redArg___boxed(lean_object* v_inst_2660_, lean_object* v_k_2661_, lean_object* v_t_2662_, lean_object* v_fallback_2663_){
_start:
{
lean_object* v_res_2664_; 
v_res_2664_ = l_Std_DTreeMap_Internal_Impl_getKeyLED___redArg(v_inst_2660_, v_k_2661_, v_t_2662_, v_fallback_2663_);
lean_dec(v_fallback_2663_);
return v_res_2664_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLED(lean_object* v_00_u03b1_2665_, lean_object* v_00_u03b2_2666_, lean_object* v_inst_2667_, lean_object* v_k_2668_, lean_object* v_t_2669_, lean_object* v_fallback_2670_){
_start:
{
lean_object* v___x_2671_; lean_object* v___x_2672_; 
v___x_2671_ = lean_box(0);
v___x_2672_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_inst_2667_, v_k_2668_, v___x_2671_, v_t_2669_);
if (!lean_is_scalar(v___x_2672_))
{
lean_object* v_val_2673_; 
v_val_2673_ = lean_ctor_get(v___x_2672_, 0);
lean_inc(v_val_2673_);
lean_dec_ref_known(v___x_2672_, 1);
return v_val_2673_;
}
else
{
lean_inc(v_fallback_2670_);
return v_fallback_2670_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLED___boxed(lean_object* v_00_u03b1_2674_, lean_object* v_00_u03b2_2675_, lean_object* v_inst_2676_, lean_object* v_k_2677_, lean_object* v_t_2678_, lean_object* v_fallback_2679_){
_start:
{
lean_object* v_res_2680_; 
v_res_2680_ = l_Std_DTreeMap_Internal_Impl_getKeyLED(v_00_u03b1_2674_, v_00_u03b2_2675_, v_inst_2676_, v_k_2677_, v_t_2678_, v_fallback_2679_);
lean_dec(v_fallback_2679_);
return v_res_2680_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLTD___redArg(lean_object* v_inst_2681_, lean_object* v_k_2682_, lean_object* v_t_2683_, lean_object* v_fallback_2684_){
_start:
{
lean_object* v___x_2685_; lean_object* v___x_2686_; 
v___x_2685_ = lean_box(0);
v___x_2686_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_inst_2681_, v_k_2682_, v___x_2685_, v_t_2683_);
if (!lean_is_scalar(v___x_2686_))
{
lean_object* v_val_2687_; 
v_val_2687_ = lean_ctor_get(v___x_2686_, 0);
lean_inc(v_val_2687_);
lean_dec_ref_known(v___x_2686_, 1);
return v_val_2687_;
}
else
{
lean_inc(v_fallback_2684_);
return v_fallback_2684_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLTD___redArg___boxed(lean_object* v_inst_2688_, lean_object* v_k_2689_, lean_object* v_t_2690_, lean_object* v_fallback_2691_){
_start:
{
lean_object* v_res_2692_; 
v_res_2692_ = l_Std_DTreeMap_Internal_Impl_getKeyLTD___redArg(v_inst_2688_, v_k_2689_, v_t_2690_, v_fallback_2691_);
lean_dec(v_fallback_2691_);
return v_res_2692_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLTD(lean_object* v_00_u03b1_2693_, lean_object* v_00_u03b2_2694_, lean_object* v_inst_2695_, lean_object* v_k_2696_, lean_object* v_t_2697_, lean_object* v_fallback_2698_){
_start:
{
lean_object* v___x_2699_; lean_object* v___x_2700_; 
v___x_2699_ = lean_box(0);
v___x_2700_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_inst_2695_, v_k_2696_, v___x_2699_, v_t_2697_);
if (!lean_is_scalar(v___x_2700_))
{
lean_object* v_val_2701_; 
v_val_2701_ = lean_ctor_get(v___x_2700_, 0);
lean_inc(v_val_2701_);
lean_dec_ref_known(v___x_2700_, 1);
return v_val_2701_;
}
else
{
lean_inc(v_fallback_2698_);
return v_fallback_2698_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLTD___boxed(lean_object* v_00_u03b1_2702_, lean_object* v_00_u03b2_2703_, lean_object* v_inst_2704_, lean_object* v_k_2705_, lean_object* v_t_2706_, lean_object* v_fallback_2707_){
_start:
{
lean_object* v_res_2708_; 
v_res_2708_ = l_Std_DTreeMap_Internal_Impl_getKeyLTD(v_00_u03b1_2702_, v_00_u03b2_2703_, v_inst_2704_, v_k_2705_, v_t_2706_, v_fallback_2707_);
lean_dec(v_fallback_2707_);
return v_res_2708_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE___redArg(lean_object* v_inst_2709_, lean_object* v_k_2710_, lean_object* v_x_2711_){
_start:
{
lean_object* v_k_2712_; lean_object* v_l_2713_; lean_object* v_r_2714_; lean_object* v___x_2715_; uint8_t v___x_2716_; 
v_k_2712_ = lean_ctor_get(v_x_2711_, 1);
lean_inc_n(v_k_2712_, 2);
v_l_2713_ = lean_ctor_get(v_x_2711_, 3);
lean_inc(v_l_2713_);
v_r_2714_ = lean_ctor_get(v_x_2711_, 4);
lean_inc(v_r_2714_);
lean_dec(v_x_2711_);
lean_inc_ref(v_inst_2709_);
lean_inc(v_k_2710_);
v___x_2715_ = lean_apply_2(v_inst_2709_, v_k_2710_, v_k_2712_);
v___x_2716_ = lean_unbox(v___x_2715_);
switch(v___x_2716_)
{
case 0:
{
lean_object* v___x_2717_; lean_object* v___x_2718_; 
lean_dec(v_r_2714_);
v___x_2717_ = lean_box(0);
v___x_2718_ = l_Std_DTreeMap_Internal_Impl_getKeyGE_x3f_go___redArg(v_inst_2709_, v_k_2710_, v___x_2717_, v_l_2713_);
if (!lean_is_scalar(v___x_2718_))
{
lean_object* v_val_2719_; 
lean_dec(v_k_2712_);
v_val_2719_ = lean_ctor_get(v___x_2718_, 0);
lean_inc(v_val_2719_);
lean_dec_ref_known(v___x_2718_, 1);
return v_val_2719_;
}
else
{
return v_k_2712_;
}
}
case 1:
{
lean_dec(v_r_2714_);
lean_dec(v_l_2713_);
lean_dec(v_k_2710_);
lean_dec_ref(v_inst_2709_);
return v_k_2712_;
}
case 2:
{
lean_dec(v_l_2713_);
lean_dec(v_k_2712_);
v_x_2711_ = v_r_2714_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGE(lean_object* v_00_u03b1_2721_, lean_object* v_00_u03b2_2722_, lean_object* v_inst_2723_, lean_object* v_inst_2724_, lean_object* v_k_2725_, lean_object* v_x_2726_, lean_object* v_x_2727_, lean_object* v_x_2728_){
_start:
{
lean_object* v___x_2729_; 
v___x_2729_ = l_Std_DTreeMap_Internal_Impl_getKeyGE___redArg(v_inst_2723_, v_k_2725_, v_x_2726_);
return v___x_2729_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT___redArg(lean_object* v_inst_2730_, lean_object* v_k_2731_, lean_object* v_x_2732_){
_start:
{
lean_object* v_k_2733_; lean_object* v_l_2734_; lean_object* v_r_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; uint8_t v___x_2739_; 
v_k_2733_ = lean_ctor_get(v_x_2732_, 1);
lean_inc_n(v_k_2733_, 2);
v_l_2734_ = lean_ctor_get(v_x_2732_, 3);
lean_inc(v_l_2734_);
v_r_2735_ = lean_ctor_get(v_x_2732_, 4);
lean_inc(v_r_2735_);
lean_dec(v_x_2732_);
lean_inc_ref(v_inst_2730_);
lean_inc(v_k_2731_);
v___x_2736_ = lean_apply_2(v_inst_2730_, v_k_2731_, v_k_2733_);
v___x_2737_ = lean_obj_tag_nat(v___x_2736_);
v___x_2738_ = lean_unsigned_to_nat(0u);
v___x_2739_ = lean_nat_dec_eq(v___x_2737_, v___x_2738_);
if (v___x_2739_ == 0)
{
lean_dec(v_l_2734_);
lean_dec(v_k_2733_);
v_x_2732_ = v_r_2735_;
goto _start;
}
else
{
lean_object* v___x_2741_; lean_object* v___x_2742_; 
lean_dec(v_r_2735_);
v___x_2741_ = lean_box(0);
v___x_2742_ = l_Std_DTreeMap_Internal_Impl_getKeyGT_x3f_go___redArg(v_inst_2730_, v_k_2731_, v___x_2741_, v_l_2734_);
if (!lean_is_scalar(v___x_2742_))
{
lean_object* v_val_2743_; 
lean_dec(v_k_2733_);
v_val_2743_ = lean_ctor_get(v___x_2742_, 0);
lean_inc(v_val_2743_);
lean_dec_ref_known(v___x_2742_, 1);
return v_val_2743_;
}
else
{
return v_k_2733_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyGT(lean_object* v_00_u03b1_2744_, lean_object* v_00_u03b2_2745_, lean_object* v_inst_2746_, lean_object* v_inst_2747_, lean_object* v_k_2748_, lean_object* v_x_2749_, lean_object* v_x_2750_, lean_object* v_x_2751_){
_start:
{
lean_object* v___x_2752_; 
v___x_2752_ = l_Std_DTreeMap_Internal_Impl_getKeyGT___redArg(v_inst_2746_, v_k_2748_, v_x_2749_);
return v___x_2752_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE___redArg(lean_object* v_inst_2753_, lean_object* v_k_2754_, lean_object* v_x_2755_){
_start:
{
lean_object* v_k_2756_; lean_object* v_l_2757_; lean_object* v_r_2758_; lean_object* v___x_2759_; uint8_t v___x_2760_; 
v_k_2756_ = lean_ctor_get(v_x_2755_, 1);
lean_inc_n(v_k_2756_, 2);
v_l_2757_ = lean_ctor_get(v_x_2755_, 3);
lean_inc(v_l_2757_);
v_r_2758_ = lean_ctor_get(v_x_2755_, 4);
lean_inc(v_r_2758_);
lean_dec(v_x_2755_);
lean_inc_ref(v_inst_2753_);
lean_inc(v_k_2754_);
v___x_2759_ = lean_apply_2(v_inst_2753_, v_k_2754_, v_k_2756_);
v___x_2760_ = lean_unbox(v___x_2759_);
switch(v___x_2760_)
{
case 0:
{
lean_dec(v_r_2758_);
lean_dec(v_k_2756_);
v_x_2755_ = v_l_2757_;
goto _start;
}
case 1:
{
lean_dec(v_r_2758_);
lean_dec(v_l_2757_);
lean_dec(v_k_2754_);
lean_dec_ref(v_inst_2753_);
return v_k_2756_;
}
case 2:
{
lean_object* v___x_2762_; lean_object* v___x_2763_; 
lean_dec(v_l_2757_);
v___x_2762_ = lean_box(0);
v___x_2763_ = l_Std_DTreeMap_Internal_Impl_getKeyLE_x3f_go___redArg(v_inst_2753_, v_k_2754_, v___x_2762_, v_r_2758_);
if (!lean_is_scalar(v___x_2763_))
{
lean_object* v_val_2764_; 
lean_dec(v_k_2756_);
v_val_2764_ = lean_ctor_get(v___x_2763_, 0);
lean_inc(v_val_2764_);
lean_dec_ref_known(v___x_2763_, 1);
return v_val_2764_;
}
else
{
return v_k_2756_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLE(lean_object* v_00_u03b1_2765_, lean_object* v_00_u03b2_2766_, lean_object* v_inst_2767_, lean_object* v_inst_2768_, lean_object* v_k_2769_, lean_object* v_x_2770_, lean_object* v_x_2771_, lean_object* v_x_2772_){
_start:
{
lean_object* v___x_2773_; 
v___x_2773_ = l_Std_DTreeMap_Internal_Impl_getKeyLE___redArg(v_inst_2767_, v_k_2769_, v_x_2770_);
return v___x_2773_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT___redArg(lean_object* v_inst_2774_, lean_object* v_k_2775_, lean_object* v_x_2776_){
_start:
{
lean_object* v_k_2777_; lean_object* v_l_2778_; lean_object* v_r_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; uint8_t v___x_2783_; 
v_k_2777_ = lean_ctor_get(v_x_2776_, 1);
lean_inc_n(v_k_2777_, 2);
v_l_2778_ = lean_ctor_get(v_x_2776_, 3);
lean_inc(v_l_2778_);
v_r_2779_ = lean_ctor_get(v_x_2776_, 4);
lean_inc(v_r_2779_);
lean_dec(v_x_2776_);
lean_inc_ref(v_inst_2774_);
lean_inc(v_k_2775_);
v___x_2780_ = lean_apply_2(v_inst_2774_, v_k_2775_, v_k_2777_);
v___x_2781_ = lean_obj_tag_nat(v___x_2780_);
v___x_2782_ = lean_unsigned_to_nat(2u);
v___x_2783_ = lean_nat_dec_eq(v___x_2781_, v___x_2782_);
if (v___x_2783_ == 0)
{
lean_dec(v_r_2779_);
lean_dec(v_k_2777_);
v_x_2776_ = v_l_2778_;
goto _start;
}
else
{
lean_object* v___x_2785_; lean_object* v___x_2786_; 
lean_dec(v_l_2778_);
v___x_2785_ = lean_box(0);
v___x_2786_ = l_Std_DTreeMap_Internal_Impl_getKeyLT_x3f_go___redArg(v_inst_2774_, v_k_2775_, v___x_2785_, v_r_2779_);
if (!lean_is_scalar(v___x_2786_))
{
lean_object* v_val_2787_; 
lean_dec(v_k_2777_);
v_val_2787_ = lean_ctor_get(v___x_2786_, 0);
lean_inc(v_val_2787_);
lean_dec_ref_known(v___x_2786_, 1);
return v_val_2787_;
}
else
{
return v_k_2777_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_getKeyLT(lean_object* v_00_u03b1_2788_, lean_object* v_00_u03b2_2789_, lean_object* v_inst_2790_, lean_object* v_inst_2791_, lean_object* v_k_2792_, lean_object* v_x_2793_, lean_object* v_x_2794_, lean_object* v_x_2795_){
_start:
{
lean_object* v___x_2796_; 
v___x_2796_ = l_Std_DTreeMap_Internal_Impl_getKeyLT___redArg(v_inst_2790_, v_k_2792_, v_x_2793_);
return v___x_2796_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f___redArg(lean_object* v_x_2797_){
_start:
{
if (!lean_is_scalar(v_x_2797_))
{
lean_object* v_l_2798_; 
v_l_2798_ = lean_ctor_get(v_x_2797_, 3);
if (!lean_is_scalar(v_l_2798_))
{
v_x_2797_ = v_l_2798_;
goto _start;
}
else
{
lean_object* v_k_2800_; lean_object* v_v_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; 
v_k_2800_ = lean_ctor_get(v_x_2797_, 1);
v_v_2801_ = lean_ctor_get(v_x_2797_, 2);
lean_inc(v_v_2801_);
lean_inc(v_k_2800_);
v___x_2802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2802_, 0, v_k_2800_);
lean_ctor_set(v___x_2802_, 1, v_v_2801_);
v___x_2803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2803_, 0, v___x_2802_);
return v___x_2803_;
}
}
else
{
lean_object* v___x_2804_; 
v___x_2804_ = lean_box(0);
return v___x_2804_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f___redArg___boxed(lean_object* v_x_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f___redArg(v_x_2805_);
lean_dec(v_x_2805_);
return v_res_2806_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f(lean_object* v_00_u03b1_2807_, lean_object* v_00_u03b2_2808_, lean_object* v_x_2809_){
_start:
{
lean_object* v___x_2810_; 
v___x_2810_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f___redArg(v_x_2809_);
return v___x_2810_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f___boxed(lean_object* v_00_u03b1_2811_, lean_object* v_00_u03b2_2812_, lean_object* v_x_2813_){
_start:
{
lean_object* v_res_2814_; 
v_res_2814_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry_x3f(v_00_u03b1_2811_, v_00_u03b2_2812_, v_x_2813_);
lean_dec(v_x_2813_);
return v_res_2814_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry___redArg(lean_object* v_x_2815_){
_start:
{
lean_object* v_l_2816_; 
v_l_2816_ = lean_ctor_get(v_x_2815_, 3);
if (!lean_is_scalar(v_l_2816_))
{
v_x_2815_ = v_l_2816_;
goto _start;
}
else
{
lean_object* v_k_2818_; lean_object* v_v_2819_; lean_object* v___x_2820_; 
v_k_2818_ = lean_ctor_get(v_x_2815_, 1);
v_v_2819_ = lean_ctor_get(v_x_2815_, 2);
lean_inc(v_v_2819_);
lean_inc(v_k_2818_);
v___x_2820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2820_, 0, v_k_2818_);
lean_ctor_set(v___x_2820_, 1, v_v_2819_);
return v___x_2820_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry___redArg___boxed(lean_object* v_x_2821_){
_start:
{
lean_object* v_res_2822_; 
v_res_2822_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry___redArg(v_x_2821_);
lean_dec(v_x_2821_);
return v_res_2822_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry(lean_object* v_00_u03b1_2823_, lean_object* v_00_u03b2_2824_, lean_object* v_x_2825_, lean_object* v_x_2826_){
_start:
{
lean_object* v___x_2827_; 
v___x_2827_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry___redArg(v_x_2825_);
return v___x_2827_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry___boxed(lean_object* v_00_u03b1_2828_, lean_object* v_00_u03b2_2829_, lean_object* v_x_2830_, lean_object* v_x_2831_){
_start:
{
lean_object* v_res_2832_; 
v_res_2832_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry(v_00_u03b1_2828_, v_00_u03b2_2829_, v_x_2830_, v_x_2831_);
lean_dec(v_x_2830_);
return v_res_2832_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; 
v___x_2834_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__1));
v___x_2835_ = lean_unsigned_to_nat(13u);
v___x_2836_ = lean_unsigned_to_nat(816u);
v___x_2837_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___closed__0));
v___x_2838_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_2839_ = l_mkPanicMessageWithDecl(v___x_2838_, v___x_2837_, v___x_2836_, v___x_2835_, v___x_2834_);
return v___x_2839_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg(lean_object* v_inst_2840_, lean_object* v_x_2841_){
_start:
{
if (!lean_is_scalar(v_x_2841_))
{
lean_object* v_l_2842_; 
v_l_2842_ = lean_ctor_get(v_x_2841_, 3);
if (!lean_is_scalar(v_l_2842_))
{
v_x_2841_ = v_l_2842_;
goto _start;
}
else
{
lean_object* v_k_2844_; lean_object* v_v_2845_; lean_object* v___x_2846_; 
v_k_2844_ = lean_ctor_get(v_x_2841_, 1);
v_v_2845_ = lean_ctor_get(v_x_2841_, 2);
lean_inc(v_v_2845_);
lean_inc(v_k_2844_);
v___x_2846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2846_, 0, v_k_2844_);
lean_ctor_set(v___x_2846_, 1, v_v_2845_);
return v___x_2846_;
}
}
else
{
lean_object* v___x_2847_; lean_object* v___x_2848_; 
v___x_2847_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___closed__1, &l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___closed__1);
v___x_2848_ = l_panic___redArg(v_inst_2840_, v___x_2847_);
return v___x_2848_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg___boxed(lean_object* v_inst_2849_, lean_object* v_x_2850_){
_start:
{
lean_object* v_res_2851_; 
v_res_2851_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg(v_inst_2849_, v_x_2850_);
lean_dec(v_x_2850_);
lean_dec_ref(v_inst_2849_);
return v_res_2851_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21(lean_object* v_00_u03b1_2852_, lean_object* v_00_u03b2_2853_, lean_object* v_inst_2854_, lean_object* v_x_2855_){
_start:
{
lean_object* v___x_2856_; 
v___x_2856_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___redArg(v_inst_2854_, v_x_2855_);
return v___x_2856_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21___boxed(lean_object* v_00_u03b1_2857_, lean_object* v_00_u03b2_2858_, lean_object* v_inst_2859_, lean_object* v_x_2860_){
_start:
{
lean_object* v_res_2861_; 
v_res_2861_ = l_Std_DTreeMap_Internal_Impl_Const_minEntry_x21(v_00_u03b1_2857_, v_00_u03b2_2858_, v_inst_2859_, v_x_2860_);
lean_dec(v_x_2860_);
lean_dec_ref(v_inst_2859_);
return v_res_2861_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntryD___redArg(lean_object* v_x_2862_, lean_object* v_x_2863_){
_start:
{
if (!lean_is_scalar(v_x_2862_))
{
lean_object* v_l_2864_; 
v_l_2864_ = lean_ctor_get(v_x_2862_, 3);
if (!lean_is_scalar(v_l_2864_))
{
v_x_2862_ = v_l_2864_;
goto _start;
}
else
{
lean_object* v_k_2866_; lean_object* v_v_2867_; lean_object* v___x_2868_; 
v_k_2866_ = lean_ctor_get(v_x_2862_, 1);
v_v_2867_ = lean_ctor_get(v_x_2862_, 2);
lean_inc(v_v_2867_);
lean_inc(v_k_2866_);
v___x_2868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2868_, 0, v_k_2866_);
lean_ctor_set(v___x_2868_, 1, v_v_2867_);
return v___x_2868_;
}
}
else
{
lean_inc_ref(v_x_2863_);
return v_x_2863_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntryD___redArg___boxed(lean_object* v_x_2869_, lean_object* v_x_2870_){
_start:
{
lean_object* v_res_2871_; 
v_res_2871_ = l_Std_DTreeMap_Internal_Impl_Const_minEntryD___redArg(v_x_2869_, v_x_2870_);
lean_dec_ref(v_x_2870_);
lean_dec(v_x_2869_);
return v_res_2871_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntryD(lean_object* v_00_u03b1_2872_, lean_object* v_00_u03b2_2873_, lean_object* v_x_2874_, lean_object* v_x_2875_){
_start:
{
lean_object* v___x_2876_; 
v___x_2876_ = l_Std_DTreeMap_Internal_Impl_Const_minEntryD___redArg(v_x_2874_, v_x_2875_);
return v___x_2876_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_minEntryD___boxed(lean_object* v_00_u03b1_2877_, lean_object* v_00_u03b2_2878_, lean_object* v_x_2879_, lean_object* v_x_2880_){
_start:
{
lean_object* v_res_2881_; 
v_res_2881_ = l_Std_DTreeMap_Internal_Impl_Const_minEntryD(v_00_u03b1_2877_, v_00_u03b2_2878_, v_x_2879_, v_x_2880_);
lean_dec_ref(v_x_2880_);
lean_dec(v_x_2879_);
return v_res_2881_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f___redArg(lean_object* v_x_2882_){
_start:
{
if (!lean_is_scalar(v_x_2882_))
{
lean_object* v_r_2883_; 
v_r_2883_ = lean_ctor_get(v_x_2882_, 4);
if (!lean_is_scalar(v_r_2883_))
{
v_x_2882_ = v_r_2883_;
goto _start;
}
else
{
lean_object* v_k_2885_; lean_object* v_v_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; 
v_k_2885_ = lean_ctor_get(v_x_2882_, 1);
v_v_2886_ = lean_ctor_get(v_x_2882_, 2);
lean_inc(v_v_2886_);
lean_inc(v_k_2885_);
v___x_2887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2887_, 0, v_k_2885_);
lean_ctor_set(v___x_2887_, 1, v_v_2886_);
v___x_2888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2888_, 0, v___x_2887_);
return v___x_2888_;
}
}
else
{
lean_object* v___x_2889_; 
v___x_2889_ = lean_box(0);
return v___x_2889_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f___redArg___boxed(lean_object* v_x_2890_){
_start:
{
lean_object* v_res_2891_; 
v_res_2891_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f___redArg(v_x_2890_);
lean_dec(v_x_2890_);
return v_res_2891_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f(lean_object* v_00_u03b1_2892_, lean_object* v_00_u03b2_2893_, lean_object* v_x_2894_){
_start:
{
lean_object* v___x_2895_; 
v___x_2895_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f___redArg(v_x_2894_);
return v___x_2895_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f___boxed(lean_object* v_00_u03b1_2896_, lean_object* v_00_u03b2_2897_, lean_object* v_x_2898_){
_start:
{
lean_object* v_res_2899_; 
v_res_2899_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x3f(v_00_u03b1_2896_, v_00_u03b2_2897_, v_x_2898_);
lean_dec(v_x_2898_);
return v_res_2899_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry___redArg(lean_object* v_x_2900_){
_start:
{
lean_object* v_r_2901_; 
v_r_2901_ = lean_ctor_get(v_x_2900_, 4);
if (!lean_is_scalar(v_r_2901_))
{
v_x_2900_ = v_r_2901_;
goto _start;
}
else
{
lean_object* v_k_2903_; lean_object* v_v_2904_; lean_object* v___x_2905_; 
v_k_2903_ = lean_ctor_get(v_x_2900_, 1);
v_v_2904_ = lean_ctor_get(v_x_2900_, 2);
lean_inc(v_v_2904_);
lean_inc(v_k_2903_);
v___x_2905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2905_, 0, v_k_2903_);
lean_ctor_set(v___x_2905_, 1, v_v_2904_);
return v___x_2905_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry___redArg___boxed(lean_object* v_x_2906_){
_start:
{
lean_object* v_res_2907_; 
v_res_2907_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry___redArg(v_x_2906_);
lean_dec(v_x_2906_);
return v_res_2907_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry(lean_object* v_00_u03b1_2908_, lean_object* v_00_u03b2_2909_, lean_object* v_x_2910_, lean_object* v_x_2911_){
_start:
{
lean_object* v___x_2912_; 
v___x_2912_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry___redArg(v_x_2910_);
return v___x_2912_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry___boxed(lean_object* v_00_u03b1_2913_, lean_object* v_00_u03b2_2914_, lean_object* v_x_2915_, lean_object* v_x_2916_){
_start:
{
lean_object* v_res_2917_; 
v_res_2917_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry(v_00_u03b1_2913_, v_00_u03b2_2914_, v_x_2915_, v_x_2916_);
lean_dec(v_x_2915_);
return v_res_2917_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; 
v___x_2919_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_minEntry_x21___redArg___closed__1));
v___x_2920_ = lean_unsigned_to_nat(13u);
v___x_2921_ = lean_unsigned_to_nat(839u);
v___x_2922_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___closed__0));
v___x_2923_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_2924_ = l_mkPanicMessageWithDecl(v___x_2923_, v___x_2922_, v___x_2921_, v___x_2920_, v___x_2919_);
return v___x_2924_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg(lean_object* v_inst_2925_, lean_object* v_x_2926_){
_start:
{
if (!lean_is_scalar(v_x_2926_))
{
lean_object* v_r_2927_; 
v_r_2927_ = lean_ctor_get(v_x_2926_, 4);
if (!lean_is_scalar(v_r_2927_))
{
v_x_2926_ = v_r_2927_;
goto _start;
}
else
{
lean_object* v_k_2929_; lean_object* v_v_2930_; lean_object* v___x_2931_; 
v_k_2929_ = lean_ctor_get(v_x_2926_, 1);
v_v_2930_ = lean_ctor_get(v_x_2926_, 2);
lean_inc(v_v_2930_);
lean_inc(v_k_2929_);
v___x_2931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2931_, 0, v_k_2929_);
lean_ctor_set(v___x_2931_, 1, v_v_2930_);
return v___x_2931_;
}
}
else
{
lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___x_2932_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___closed__1, &l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___closed__1);
v___x_2933_ = l_panic___redArg(v_inst_2925_, v___x_2932_);
return v___x_2933_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg___boxed(lean_object* v_inst_2934_, lean_object* v_x_2935_){
_start:
{
lean_object* v_res_2936_; 
v_res_2936_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg(v_inst_2934_, v_x_2935_);
lean_dec(v_x_2935_);
lean_dec_ref(v_inst_2934_);
return v_res_2936_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21(lean_object* v_00_u03b1_2937_, lean_object* v_00_u03b2_2938_, lean_object* v_inst_2939_, lean_object* v_x_2940_){
_start:
{
lean_object* v___x_2941_; 
v___x_2941_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___redArg(v_inst_2939_, v_x_2940_);
return v___x_2941_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21___boxed(lean_object* v_00_u03b1_2942_, lean_object* v_00_u03b2_2943_, lean_object* v_inst_2944_, lean_object* v_x_2945_){
_start:
{
lean_object* v_res_2946_; 
v_res_2946_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntry_x21(v_00_u03b1_2942_, v_00_u03b2_2943_, v_inst_2944_, v_x_2945_);
lean_dec(v_x_2945_);
lean_dec_ref(v_inst_2944_);
return v_res_2946_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntryD___redArg(lean_object* v_x_2947_, lean_object* v_x_2948_){
_start:
{
if (!lean_is_scalar(v_x_2947_))
{
lean_object* v_r_2949_; 
v_r_2949_ = lean_ctor_get(v_x_2947_, 4);
if (!lean_is_scalar(v_r_2949_))
{
v_x_2947_ = v_r_2949_;
goto _start;
}
else
{
lean_object* v_k_2951_; lean_object* v_v_2952_; lean_object* v___x_2953_; 
v_k_2951_ = lean_ctor_get(v_x_2947_, 1);
v_v_2952_ = lean_ctor_get(v_x_2947_, 2);
lean_inc(v_v_2952_);
lean_inc(v_k_2951_);
v___x_2953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2953_, 0, v_k_2951_);
lean_ctor_set(v___x_2953_, 1, v_v_2952_);
return v___x_2953_;
}
}
else
{
lean_inc_ref(v_x_2948_);
return v_x_2948_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntryD___redArg___boxed(lean_object* v_x_2954_, lean_object* v_x_2955_){
_start:
{
lean_object* v_res_2956_; 
v_res_2956_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntryD___redArg(v_x_2954_, v_x_2955_);
lean_dec_ref(v_x_2955_);
lean_dec(v_x_2954_);
return v_res_2956_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntryD(lean_object* v_00_u03b1_2957_, lean_object* v_00_u03b2_2958_, lean_object* v_x_2959_, lean_object* v_x_2960_){
_start:
{
lean_object* v___x_2961_; 
v___x_2961_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntryD___redArg(v_x_2959_, v_x_2960_);
return v___x_2961_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_maxEntryD___boxed(lean_object* v_00_u03b1_2962_, lean_object* v_00_u03b2_2963_, lean_object* v_x_2964_, lean_object* v_x_2965_){
_start:
{
lean_object* v_res_2966_; 
v_res_2966_ = l_Std_DTreeMap_Internal_Impl_Const_maxEntryD(v_00_u03b1_2962_, v_00_u03b2_2963_, v_x_2964_, v_x_2965_);
lean_dec_ref(v_x_2965_);
lean_dec(v_x_2964_);
return v_res_2966_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx___redArg(lean_object* v_x_2967_, lean_object* v_x_2968_){
_start:
{
lean_object* v_k_2969_; lean_object* v_v_2970_; lean_object* v_l_2971_; lean_object* v_r_2972_; lean_object* v___y_2974_; lean_object* v___y_2980_; 
v_k_2969_ = lean_ctor_get(v_x_2967_, 1);
v_v_2970_ = lean_ctor_get(v_x_2967_, 2);
v_l_2971_ = lean_ctor_get(v_x_2967_, 3);
v_r_2972_ = lean_ctor_get(v_x_2967_, 4);
if (!lean_is_scalar(v_l_2971_))
{
lean_object* v_size_2987_; 
v_size_2987_ = lean_ctor_get(v_l_2971_, 0);
v___y_2980_ = v_size_2987_;
goto v___jp_2979_;
}
else
{
lean_object* v___x_2988_; 
v___x_2988_ = lean_unsigned_to_nat(0u);
v___y_2980_ = v___x_2988_;
goto v___jp_2979_;
}
v___jp_2973_:
{
lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; 
v___x_2975_ = lean_nat_sub(v_x_2968_, v___y_2974_);
lean_dec(v_x_2968_);
v___x_2976_ = lean_unsigned_to_nat(1u);
v___x_2977_ = lean_nat_sub(v___x_2975_, v___x_2976_);
lean_dec(v___x_2975_);
v_x_2967_ = v_r_2972_;
v_x_2968_ = v___x_2977_;
goto _start;
}
v___jp_2979_:
{
uint8_t v___x_2981_; 
v___x_2981_ = lean_nat_dec_lt(v_x_2968_, v___y_2980_);
if (v___x_2981_ == 0)
{
uint8_t v___x_2982_; 
v___x_2982_ = lean_nat_dec_eq(v_x_2968_, v___y_2980_);
if (v___x_2982_ == 0)
{
if (!lean_is_scalar(v_l_2971_))
{
lean_object* v_size_2983_; 
v_size_2983_ = lean_ctor_get(v_l_2971_, 0);
v___y_2974_ = v_size_2983_;
goto v___jp_2973_;
}
else
{
lean_object* v___x_2984_; 
v___x_2984_ = lean_unsigned_to_nat(0u);
v___y_2974_ = v___x_2984_;
goto v___jp_2973_;
}
}
else
{
lean_object* v___x_2985_; 
lean_dec(v_x_2968_);
lean_inc(v_v_2970_);
lean_inc(v_k_2969_);
v___x_2985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2985_, 0, v_k_2969_);
lean_ctor_set(v___x_2985_, 1, v_v_2970_);
return v___x_2985_;
}
}
else
{
v_x_2967_ = v_l_2971_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx___redArg___boxed(lean_object* v_x_2989_, lean_object* v_x_2990_){
_start:
{
lean_object* v_res_2991_; 
v_res_2991_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx___redArg(v_x_2989_, v_x_2990_);
lean_dec(v_x_2989_);
return v_res_2991_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx(lean_object* v_00_u03b1_2992_, lean_object* v_00_u03b2_2993_, lean_object* v_x_2994_, lean_object* v_x_2995_, lean_object* v_x_2996_, lean_object* v_x_2997_){
_start:
{
lean_object* v___x_2998_; 
v___x_2998_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx___redArg(v_x_2994_, v_x_2996_);
return v___x_2998_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx___boxed(lean_object* v_00_u03b1_2999_, lean_object* v_00_u03b2_3000_, lean_object* v_x_3001_, lean_object* v_x_3002_, lean_object* v_x_3003_, lean_object* v_x_3004_){
_start:
{
lean_object* v_res_3005_; 
v_res_3005_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx(v_00_u03b1_2999_, v_00_u03b2_3000_, v_x_3001_, v_x_3002_, v_x_3003_, v_x_3004_);
lean_dec(v_x_3001_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f___redArg(lean_object* v_x_3006_, lean_object* v_x_3007_){
_start:
{
if (!lean_is_scalar(v_x_3006_))
{
lean_object* v_k_3008_; lean_object* v_v_3009_; lean_object* v_l_3010_; lean_object* v_r_3011_; lean_object* v___y_3013_; lean_object* v___y_3019_; 
v_k_3008_ = lean_ctor_get(v_x_3006_, 1);
v_v_3009_ = lean_ctor_get(v_x_3006_, 2);
v_l_3010_ = lean_ctor_get(v_x_3006_, 3);
v_r_3011_ = lean_ctor_get(v_x_3006_, 4);
if (!lean_is_scalar(v_l_3010_))
{
lean_object* v_size_3027_; 
v_size_3027_ = lean_ctor_get(v_l_3010_, 0);
v___y_3019_ = v_size_3027_;
goto v___jp_3018_;
}
else
{
lean_object* v___x_3028_; 
v___x_3028_ = lean_unsigned_to_nat(0u);
v___y_3019_ = v___x_3028_;
goto v___jp_3018_;
}
v___jp_3012_:
{
lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; 
v___x_3014_ = lean_nat_sub(v_x_3007_, v___y_3013_);
lean_dec(v_x_3007_);
v___x_3015_ = lean_unsigned_to_nat(1u);
v___x_3016_ = lean_nat_sub(v___x_3014_, v___x_3015_);
lean_dec(v___x_3014_);
v_x_3006_ = v_r_3011_;
v_x_3007_ = v___x_3016_;
goto _start;
}
v___jp_3018_:
{
uint8_t v___x_3020_; 
v___x_3020_ = lean_nat_dec_lt(v_x_3007_, v___y_3019_);
if (v___x_3020_ == 0)
{
uint8_t v___x_3021_; 
v___x_3021_ = lean_nat_dec_eq(v_x_3007_, v___y_3019_);
if (v___x_3021_ == 0)
{
if (!lean_is_scalar(v_l_3010_))
{
lean_object* v_size_3022_; 
v_size_3022_ = lean_ctor_get(v_l_3010_, 0);
v___y_3013_ = v_size_3022_;
goto v___jp_3012_;
}
else
{
lean_object* v___x_3023_; 
v___x_3023_ = lean_unsigned_to_nat(0u);
v___y_3013_ = v___x_3023_;
goto v___jp_3012_;
}
}
else
{
lean_object* v___x_3024_; lean_object* v___x_3025_; 
lean_dec(v_x_3007_);
lean_inc(v_v_3009_);
lean_inc(v_k_3008_);
v___x_3024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3024_, 0, v_k_3008_);
lean_ctor_set(v___x_3024_, 1, v_v_3009_);
v___x_3025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3025_, 0, v___x_3024_);
return v___x_3025_;
}
}
else
{
v_x_3006_ = v_l_3010_;
goto _start;
}
}
}
else
{
lean_object* v___x_3029_; 
lean_dec(v_x_3007_);
v___x_3029_ = lean_box(0);
return v___x_3029_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f___redArg___boxed(lean_object* v_x_3030_, lean_object* v_x_3031_){
_start:
{
lean_object* v_res_3032_; 
v_res_3032_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f___redArg(v_x_3030_, v_x_3031_);
lean_dec(v_x_3030_);
return v_res_3032_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f(lean_object* v_00_u03b1_3033_, lean_object* v_00_u03b2_3034_, lean_object* v_x_3035_, lean_object* v_x_3036_){
_start:
{
lean_object* v___x_3037_; 
v___x_3037_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f___redArg(v_x_3035_, v_x_3036_);
return v___x_3037_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f___boxed(lean_object* v_00_u03b1_3038_, lean_object* v_00_u03b2_3039_, lean_object* v_x_3040_, lean_object* v_x_3041_){
_start:
{
lean_object* v_res_3042_; 
v_res_3042_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x3f(v_00_u03b1_3038_, v_00_u03b2_3039_, v_x_3040_, v_x_3041_);
lean_dec(v_x_3040_);
return v_res_3042_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; 
v___x_3044_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_entryAtIdx_x21___redArg___closed__1));
v___x_3045_ = lean_unsigned_to_nat(16u);
v___x_3046_ = lean_unsigned_to_nat(870u);
v___x_3047_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___closed__0));
v___x_3048_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_get_x21___redArg___closed__0));
v___x_3049_ = l_mkPanicMessageWithDecl(v___x_3048_, v___x_3047_, v___x_3046_, v___x_3045_, v___x_3044_);
return v___x_3049_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg(lean_object* v_inst_3050_, lean_object* v_x_3051_, lean_object* v_x_3052_){
_start:
{
if (!lean_is_scalar(v_x_3051_))
{
lean_object* v_k_3053_; lean_object* v_v_3054_; lean_object* v_l_3055_; lean_object* v_r_3056_; lean_object* v___y_3058_; lean_object* v___y_3064_; 
v_k_3053_ = lean_ctor_get(v_x_3051_, 1);
v_v_3054_ = lean_ctor_get(v_x_3051_, 2);
v_l_3055_ = lean_ctor_get(v_x_3051_, 3);
v_r_3056_ = lean_ctor_get(v_x_3051_, 4);
if (!lean_is_scalar(v_l_3055_))
{
lean_object* v_size_3071_; 
v_size_3071_ = lean_ctor_get(v_l_3055_, 0);
v___y_3064_ = v_size_3071_;
goto v___jp_3063_;
}
else
{
lean_object* v___x_3072_; 
v___x_3072_ = lean_unsigned_to_nat(0u);
v___y_3064_ = v___x_3072_;
goto v___jp_3063_;
}
v___jp_3057_:
{
lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3059_ = lean_nat_sub(v_x_3052_, v___y_3058_);
lean_dec(v_x_3052_);
v___x_3060_ = lean_unsigned_to_nat(1u);
v___x_3061_ = lean_nat_sub(v___x_3059_, v___x_3060_);
lean_dec(v___x_3059_);
v_x_3051_ = v_r_3056_;
v_x_3052_ = v___x_3061_;
goto _start;
}
v___jp_3063_:
{
uint8_t v___x_3065_; 
v___x_3065_ = lean_nat_dec_lt(v_x_3052_, v___y_3064_);
if (v___x_3065_ == 0)
{
uint8_t v___x_3066_; 
v___x_3066_ = lean_nat_dec_eq(v_x_3052_, v___y_3064_);
if (v___x_3066_ == 0)
{
if (!lean_is_scalar(v_l_3055_))
{
lean_object* v_size_3067_; 
v_size_3067_ = lean_ctor_get(v_l_3055_, 0);
v___y_3058_ = v_size_3067_;
goto v___jp_3057_;
}
else
{
lean_object* v___x_3068_; 
v___x_3068_ = lean_unsigned_to_nat(0u);
v___y_3058_ = v___x_3068_;
goto v___jp_3057_;
}
}
else
{
lean_object* v___x_3069_; 
lean_dec(v_x_3052_);
lean_inc(v_v_3054_);
lean_inc(v_k_3053_);
v___x_3069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3069_, 0, v_k_3053_);
lean_ctor_set(v___x_3069_, 1, v_v_3054_);
return v___x_3069_;
}
}
else
{
v_x_3051_ = v_l_3055_;
goto _start;
}
}
}
else
{
lean_object* v___x_3073_; lean_object* v___x_3074_; 
lean_dec(v_x_3052_);
v___x_3073_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___closed__1, &l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___closed__1);
v___x_3074_ = l_panic___redArg(v_inst_3050_, v___x_3073_);
return v___x_3074_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg___boxed(lean_object* v_inst_3075_, lean_object* v_x_3076_, lean_object* v_x_3077_){
_start:
{
lean_object* v_res_3078_; 
v_res_3078_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg(v_inst_3075_, v_x_3076_, v_x_3077_);
lean_dec(v_x_3076_);
lean_dec_ref(v_inst_3075_);
return v_res_3078_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21(lean_object* v_00_u03b1_3079_, lean_object* v_00_u03b2_3080_, lean_object* v_inst_3081_, lean_object* v_x_3082_, lean_object* v_x_3083_){
_start:
{
lean_object* v___x_3084_; 
v___x_3084_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___redArg(v_inst_3081_, v_x_3082_, v_x_3083_);
return v___x_3084_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21___boxed(lean_object* v_00_u03b1_3085_, lean_object* v_00_u03b2_3086_, lean_object* v_inst_3087_, lean_object* v_x_3088_, lean_object* v_x_3089_){
_start:
{
lean_object* v_res_3090_; 
v_res_3090_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdx_x21(v_00_u03b1_3085_, v_00_u03b2_3086_, v_inst_3087_, v_x_3088_, v_x_3089_);
lean_dec(v_x_3088_);
lean_dec_ref(v_inst_3087_);
return v_res_3090_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD___redArg(lean_object* v_x_3091_, lean_object* v_x_3092_, lean_object* v_x_3093_){
_start:
{
if (!lean_is_scalar(v_x_3091_))
{
lean_object* v_k_3094_; lean_object* v_v_3095_; lean_object* v_l_3096_; lean_object* v_r_3097_; lean_object* v___y_3099_; lean_object* v___y_3105_; 
v_k_3094_ = lean_ctor_get(v_x_3091_, 1);
v_v_3095_ = lean_ctor_get(v_x_3091_, 2);
v_l_3096_ = lean_ctor_get(v_x_3091_, 3);
v_r_3097_ = lean_ctor_get(v_x_3091_, 4);
if (!lean_is_scalar(v_l_3096_))
{
lean_object* v_size_3112_; 
v_size_3112_ = lean_ctor_get(v_l_3096_, 0);
v___y_3105_ = v_size_3112_;
goto v___jp_3104_;
}
else
{
lean_object* v___x_3113_; 
v___x_3113_ = lean_unsigned_to_nat(0u);
v___y_3105_ = v___x_3113_;
goto v___jp_3104_;
}
v___jp_3098_:
{
lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; 
v___x_3100_ = lean_nat_sub(v_x_3092_, v___y_3099_);
lean_dec(v_x_3092_);
v___x_3101_ = lean_unsigned_to_nat(1u);
v___x_3102_ = lean_nat_sub(v___x_3100_, v___x_3101_);
lean_dec(v___x_3100_);
v_x_3091_ = v_r_3097_;
v_x_3092_ = v___x_3102_;
goto _start;
}
v___jp_3104_:
{
uint8_t v___x_3106_; 
v___x_3106_ = lean_nat_dec_lt(v_x_3092_, v___y_3105_);
if (v___x_3106_ == 0)
{
uint8_t v___x_3107_; 
v___x_3107_ = lean_nat_dec_eq(v_x_3092_, v___y_3105_);
if (v___x_3107_ == 0)
{
if (!lean_is_scalar(v_l_3096_))
{
lean_object* v_size_3108_; 
v_size_3108_ = lean_ctor_get(v_l_3096_, 0);
v___y_3099_ = v_size_3108_;
goto v___jp_3098_;
}
else
{
lean_object* v___x_3109_; 
v___x_3109_ = lean_unsigned_to_nat(0u);
v___y_3099_ = v___x_3109_;
goto v___jp_3098_;
}
}
else
{
lean_object* v___x_3110_; 
lean_dec(v_x_3092_);
lean_inc(v_v_3095_);
lean_inc(v_k_3094_);
v___x_3110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3110_, 0, v_k_3094_);
lean_ctor_set(v___x_3110_, 1, v_v_3095_);
return v___x_3110_;
}
}
else
{
v_x_3091_ = v_l_3096_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3092_);
lean_inc_ref(v_x_3093_);
return v_x_3093_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD___redArg___boxed(lean_object* v_x_3114_, lean_object* v_x_3115_, lean_object* v_x_3116_){
_start:
{
lean_object* v_res_3117_; 
v_res_3117_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD___redArg(v_x_3114_, v_x_3115_, v_x_3116_);
lean_dec_ref(v_x_3116_);
lean_dec(v_x_3114_);
return v_res_3117_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD(lean_object* v_00_u03b1_3118_, lean_object* v_00_u03b2_3119_, lean_object* v_x_3120_, lean_object* v_x_3121_, lean_object* v_x_3122_){
_start:
{
lean_object* v___x_3123_; 
v___x_3123_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD___redArg(v_x_3120_, v_x_3121_, v_x_3122_);
return v___x_3123_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD___boxed(lean_object* v_00_u03b1_3124_, lean_object* v_00_u03b2_3125_, lean_object* v_x_3126_, lean_object* v_x_3127_, lean_object* v_x_3128_){
_start:
{
lean_object* v_res_3129_; 
v_res_3129_ = l_Std_DTreeMap_Internal_Impl_Const_entryAtIdxD(v_00_u03b1_3124_, v_00_u03b2_3125_, v_x_3126_, v_x_3127_, v_x_3128_);
lean_dec_ref(v_x_3128_);
lean_dec(v_x_3126_);
return v_res_3129_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(lean_object* v_inst_3130_, lean_object* v_k_3131_, lean_object* v_best_3132_, lean_object* v_a_3133_){
_start:
{
if (!lean_is_scalar(v_a_3133_))
{
lean_object* v_k_3134_; lean_object* v_v_3135_; lean_object* v_l_3136_; lean_object* v_r_3137_; lean_object* v___x_3138_; uint8_t v___x_3139_; 
v_k_3134_ = lean_ctor_get(v_a_3133_, 1);
lean_inc_n(v_k_3134_, 2);
v_v_3135_ = lean_ctor_get(v_a_3133_, 2);
lean_inc(v_v_3135_);
v_l_3136_ = lean_ctor_get(v_a_3133_, 3);
lean_inc(v_l_3136_);
v_r_3137_ = lean_ctor_get(v_a_3133_, 4);
lean_inc(v_r_3137_);
lean_dec_ref_known(v_a_3133_, 5);
lean_inc_ref(v_inst_3130_);
lean_inc(v_k_3131_);
v___x_3138_ = lean_apply_2(v_inst_3130_, v_k_3131_, v_k_3134_);
v___x_3139_ = lean_unbox(v___x_3138_);
switch(v___x_3139_)
{
case 0:
{
lean_object* v___x_3140_; lean_object* v___x_3141_; 
lean_dec(v_r_3137_);
lean_dec(v_best_3132_);
v___x_3140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3140_, 0, v_k_3134_);
lean_ctor_set(v___x_3140_, 1, v_v_3135_);
v___x_3141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3141_, 0, v___x_3140_);
v_best_3132_ = v___x_3141_;
v_a_3133_ = v_l_3136_;
goto _start;
}
case 1:
{
lean_object* v___x_3143_; lean_object* v___x_3144_; 
lean_dec(v_r_3137_);
lean_dec(v_l_3136_);
lean_dec(v_best_3132_);
lean_dec(v_k_3131_);
lean_dec_ref(v_inst_3130_);
v___x_3143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3143_, 0, v_k_3134_);
lean_ctor_set(v___x_3143_, 1, v_v_3135_);
v___x_3144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3144_, 0, v___x_3143_);
return v___x_3144_;
}
case 2:
{
lean_dec(v_l_3136_);
lean_dec(v_v_3135_);
lean_dec(v_k_3134_);
v_a_3133_ = v_r_3137_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_k_3131_);
lean_dec_ref(v_inst_3130_);
return v_best_3132_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go(lean_object* v_00_u03b1_3146_, lean_object* v_00_u03b2_3147_, lean_object* v_inst_3148_, lean_object* v_k_3149_, lean_object* v_best_3150_, lean_object* v_a_3151_){
_start:
{
lean_object* v___x_3152_; 
v___x_3152_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_inst_3148_, v_k_3149_, v_best_3150_, v_a_3151_);
return v___x_3152_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f___redArg(lean_object* v_inst_3153_, lean_object* v_k_3154_, lean_object* v_a_3155_){
_start:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___x_3156_ = lean_box(0);
v___x_3157_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_inst_3153_, v_k_3154_, v___x_3156_, v_a_3155_);
return v___x_3157_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f(lean_object* v_00_u03b1_3158_, lean_object* v_00_u03b2_3159_, lean_object* v_inst_3160_, lean_object* v_k_3161_, lean_object* v_a_3162_){
_start:
{
lean_object* v___x_3163_; lean_object* v___x_3164_; 
v___x_3163_ = lean_box(0);
v___x_3164_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_inst_3160_, v_k_3161_, v___x_3163_, v_a_3162_);
return v___x_3164_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(lean_object* v_inst_3165_, lean_object* v_k_3166_, lean_object* v_best_3167_, lean_object* v_a_3168_){
_start:
{
if (!lean_is_scalar(v_a_3168_))
{
lean_object* v_k_3169_; lean_object* v_v_3170_; lean_object* v_l_3171_; lean_object* v_r_3172_; lean_object* v___x_3173_; uint8_t v___x_3174_; 
v_k_3169_ = lean_ctor_get(v_a_3168_, 1);
lean_inc_n(v_k_3169_, 2);
v_v_3170_ = lean_ctor_get(v_a_3168_, 2);
lean_inc(v_v_3170_);
v_l_3171_ = lean_ctor_get(v_a_3168_, 3);
lean_inc(v_l_3171_);
v_r_3172_ = lean_ctor_get(v_a_3168_, 4);
lean_inc(v_r_3172_);
lean_dec_ref_known(v_a_3168_, 5);
lean_inc_ref(v_inst_3165_);
lean_inc(v_k_3166_);
v___x_3173_ = lean_apply_2(v_inst_3165_, v_k_3166_, v_k_3169_);
v___x_3174_ = lean_unbox(v___x_3173_);
if (v___x_3174_ == 0)
{
lean_object* v___x_3175_; lean_object* v___x_3176_; 
lean_dec(v_r_3172_);
lean_dec(v_best_3167_);
v___x_3175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3175_, 0, v_k_3169_);
lean_ctor_set(v___x_3175_, 1, v_v_3170_);
v___x_3176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3176_, 0, v___x_3175_);
v_best_3167_ = v___x_3176_;
v_a_3168_ = v_l_3171_;
goto _start;
}
else
{
lean_dec(v_l_3171_);
lean_dec(v_v_3170_);
lean_dec(v_k_3169_);
v_a_3168_ = v_r_3172_;
goto _start;
}
}
else
{
lean_dec(v_k_3166_);
lean_dec_ref(v_inst_3165_);
return v_best_3167_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go(lean_object* v_00_u03b1_3179_, lean_object* v_00_u03b2_3180_, lean_object* v_inst_3181_, lean_object* v_k_3182_, lean_object* v_best_3183_, lean_object* v_a_3184_){
_start:
{
lean_object* v___x_3185_; 
v___x_3185_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_inst_3181_, v_k_3182_, v_best_3183_, v_a_3184_);
return v___x_3185_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f___redArg(lean_object* v_inst_3186_, lean_object* v_k_3187_, lean_object* v_a_3188_){
_start:
{
lean_object* v___x_3189_; lean_object* v___x_3190_; 
v___x_3189_ = lean_box(0);
v___x_3190_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_inst_3186_, v_k_3187_, v___x_3189_, v_a_3188_);
return v___x_3190_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f(lean_object* v_00_u03b1_3191_, lean_object* v_00_u03b2_3192_, lean_object* v_inst_3193_, lean_object* v_k_3194_, lean_object* v_a_3195_){
_start:
{
lean_object* v___x_3196_; lean_object* v___x_3197_; 
v___x_3196_ = lean_box(0);
v___x_3197_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_inst_3193_, v_k_3194_, v___x_3196_, v_a_3195_);
return v___x_3197_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(lean_object* v_inst_3198_, lean_object* v_k_3199_, lean_object* v_best_3200_, lean_object* v_a_3201_){
_start:
{
if (!lean_is_scalar(v_a_3201_))
{
lean_object* v_k_3202_; lean_object* v_v_3203_; lean_object* v_l_3204_; lean_object* v_r_3205_; lean_object* v___x_3206_; uint8_t v___x_3207_; 
v_k_3202_ = lean_ctor_get(v_a_3201_, 1);
lean_inc_n(v_k_3202_, 2);
v_v_3203_ = lean_ctor_get(v_a_3201_, 2);
lean_inc(v_v_3203_);
v_l_3204_ = lean_ctor_get(v_a_3201_, 3);
lean_inc(v_l_3204_);
v_r_3205_ = lean_ctor_get(v_a_3201_, 4);
lean_inc(v_r_3205_);
lean_dec_ref_known(v_a_3201_, 5);
lean_inc_ref(v_inst_3198_);
lean_inc(v_k_3199_);
v___x_3206_ = lean_apply_2(v_inst_3198_, v_k_3199_, v_k_3202_);
v___x_3207_ = lean_unbox(v___x_3206_);
switch(v___x_3207_)
{
case 0:
{
lean_dec(v_r_3205_);
lean_dec(v_v_3203_);
lean_dec(v_k_3202_);
v_a_3201_ = v_l_3204_;
goto _start;
}
case 1:
{
lean_object* v___x_3209_; lean_object* v___x_3210_; 
lean_dec(v_r_3205_);
lean_dec(v_l_3204_);
lean_dec(v_best_3200_);
lean_dec(v_k_3199_);
lean_dec_ref(v_inst_3198_);
v___x_3209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3209_, 0, v_k_3202_);
lean_ctor_set(v___x_3209_, 1, v_v_3203_);
v___x_3210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3210_, 0, v___x_3209_);
return v___x_3210_;
}
case 2:
{
lean_object* v___x_3211_; lean_object* v___x_3212_; 
lean_dec(v_l_3204_);
lean_dec(v_best_3200_);
v___x_3211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3211_, 0, v_k_3202_);
lean_ctor_set(v___x_3211_, 1, v_v_3203_);
v___x_3212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3212_, 0, v___x_3211_);
v_best_3200_ = v___x_3212_;
v_a_3201_ = v_r_3205_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_k_3199_);
lean_dec_ref(v_inst_3198_);
return v_best_3200_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go(lean_object* v_00_u03b1_3214_, lean_object* v_00_u03b2_3215_, lean_object* v_inst_3216_, lean_object* v_k_3217_, lean_object* v_best_3218_, lean_object* v_a_3219_){
_start:
{
lean_object* v___x_3220_; 
v___x_3220_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_inst_3216_, v_k_3217_, v_best_3218_, v_a_3219_);
return v___x_3220_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f___redArg(lean_object* v_inst_3221_, lean_object* v_k_3222_, lean_object* v_a_3223_){
_start:
{
lean_object* v___x_3224_; lean_object* v___x_3225_; 
v___x_3224_ = lean_box(0);
v___x_3225_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_inst_3221_, v_k_3222_, v___x_3224_, v_a_3223_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f(lean_object* v_00_u03b1_3226_, lean_object* v_00_u03b2_3227_, lean_object* v_inst_3228_, lean_object* v_k_3229_, lean_object* v_a_3230_){
_start:
{
lean_object* v___x_3231_; lean_object* v___x_3232_; 
v___x_3231_ = lean_box(0);
v___x_3232_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_inst_3228_, v_k_3229_, v___x_3231_, v_a_3230_);
return v___x_3232_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(lean_object* v_inst_3233_, lean_object* v_k_3234_, lean_object* v_best_3235_, lean_object* v_a_3236_){
_start:
{
if (!lean_is_scalar(v_a_3236_))
{
lean_object* v_k_3237_; lean_object* v_v_3238_; lean_object* v_l_3239_; lean_object* v_r_3240_; lean_object* v___x_3241_; uint8_t v___x_3242_; 
v_k_3237_ = lean_ctor_get(v_a_3236_, 1);
lean_inc_n(v_k_3237_, 2);
v_v_3238_ = lean_ctor_get(v_a_3236_, 2);
lean_inc(v_v_3238_);
v_l_3239_ = lean_ctor_get(v_a_3236_, 3);
lean_inc(v_l_3239_);
v_r_3240_ = lean_ctor_get(v_a_3236_, 4);
lean_inc(v_r_3240_);
lean_dec_ref_known(v_a_3236_, 5);
lean_inc_ref(v_inst_3233_);
lean_inc(v_k_3234_);
v___x_3241_ = lean_apply_2(v_inst_3233_, v_k_3234_, v_k_3237_);
v___x_3242_ = lean_unbox(v___x_3241_);
if (v___x_3242_ == 2)
{
lean_object* v___x_3243_; lean_object* v___x_3244_; 
lean_dec(v_l_3239_);
lean_dec(v_best_3235_);
v___x_3243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3243_, 0, v_k_3237_);
lean_ctor_set(v___x_3243_, 1, v_v_3238_);
v___x_3244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3244_, 0, v___x_3243_);
v_best_3235_ = v___x_3244_;
v_a_3236_ = v_r_3240_;
goto _start;
}
else
{
lean_dec(v_r_3240_);
lean_dec(v_v_3238_);
lean_dec(v_k_3237_);
v_a_3236_ = v_l_3239_;
goto _start;
}
}
else
{
lean_dec(v_k_3234_);
lean_dec_ref(v_inst_3233_);
return v_best_3235_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go(lean_object* v_00_u03b1_3247_, lean_object* v_00_u03b2_3248_, lean_object* v_inst_3249_, lean_object* v_k_3250_, lean_object* v_best_3251_, lean_object* v_a_3252_){
_start:
{
lean_object* v___x_3253_; 
v___x_3253_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_inst_3249_, v_k_3250_, v_best_3251_, v_a_3252_);
return v___x_3253_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f___redArg(lean_object* v_inst_3254_, lean_object* v_k_3255_, lean_object* v_a_3256_){
_start:
{
lean_object* v___x_3257_; lean_object* v___x_3258_; 
v___x_3257_ = lean_box(0);
v___x_3258_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_inst_3254_, v_k_3255_, v___x_3257_, v_a_3256_);
return v___x_3258_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f(lean_object* v_00_u03b1_3259_, lean_object* v_00_u03b2_3260_, lean_object* v_inst_3261_, lean_object* v_k_3262_, lean_object* v_a_3263_){
_start:
{
lean_object* v___x_3264_; lean_object* v___x_3265_; 
v___x_3264_ = lean_box(0);
v___x_3265_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_inst_3261_, v_k_3262_, v___x_3264_, v_a_3263_);
return v___x_3265_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x21___redArg(lean_object* v_inst_3266_, lean_object* v_inst_3267_, lean_object* v_k_3268_, lean_object* v_t_3269_){
_start:
{
lean_object* v___x_3270_; lean_object* v___x_3271_; 
v___x_3270_ = lean_box(0);
v___x_3271_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_inst_3266_, v_k_3268_, v___x_3270_, v_t_3269_);
if (!lean_is_scalar(v___x_3271_))
{
lean_object* v_val_3274_; 
v_val_3274_ = lean_ctor_get(v___x_3271_, 0);
lean_inc(v_val_3274_);
lean_dec_ref_known(v___x_3271_, 1);
return v_val_3274_;
}
else
{
lean_object* v___x_3272_; lean_object* v___x_3273_; 
v___x_3272_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_3273_ = l_panic___redArg(v_inst_3267_, v___x_3272_);
return v___x_3273_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x21___redArg___boxed(lean_object* v_inst_3275_, lean_object* v_inst_3276_, lean_object* v_k_3277_, lean_object* v_t_3278_){
_start:
{
lean_object* v_res_3279_; 
v_res_3279_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x21___redArg(v_inst_3275_, v_inst_3276_, v_k_3277_, v_t_3278_);
lean_dec_ref(v_inst_3276_);
return v_res_3279_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x21(lean_object* v_00_u03b1_3280_, lean_object* v_00_u03b2_3281_, lean_object* v_inst_3282_, lean_object* v_inst_3283_, lean_object* v_k_3284_, lean_object* v_t_3285_){
_start:
{
lean_object* v___x_3286_; lean_object* v___x_3287_; 
v___x_3286_ = lean_box(0);
v___x_3287_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_inst_3282_, v_k_3284_, v___x_3286_, v_t_3285_);
if (!lean_is_scalar(v___x_3287_))
{
lean_object* v_val_3290_; 
v_val_3290_ = lean_ctor_get(v___x_3287_, 0);
lean_inc(v_val_3290_);
lean_dec_ref_known(v___x_3287_, 1);
return v_val_3290_;
}
else
{
lean_object* v___x_3288_; lean_object* v___x_3289_; 
v___x_3288_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_3289_ = l_panic___redArg(v_inst_3283_, v___x_3288_);
return v___x_3289_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x21___boxed(lean_object* v_00_u03b1_3291_, lean_object* v_00_u03b2_3292_, lean_object* v_inst_3293_, lean_object* v_inst_3294_, lean_object* v_k_3295_, lean_object* v_t_3296_){
_start:
{
lean_object* v_res_3297_; 
v_res_3297_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x21(v_00_u03b1_3291_, v_00_u03b2_3292_, v_inst_3293_, v_inst_3294_, v_k_3295_, v_t_3296_);
lean_dec_ref(v_inst_3294_);
return v_res_3297_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x21___redArg(lean_object* v_inst_3298_, lean_object* v_inst_3299_, lean_object* v_k_3300_, lean_object* v_t_3301_){
_start:
{
lean_object* v___x_3302_; lean_object* v___x_3303_; 
v___x_3302_ = lean_box(0);
v___x_3303_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_inst_3298_, v_k_3300_, v___x_3302_, v_t_3301_);
if (!lean_is_scalar(v___x_3303_))
{
lean_object* v_val_3306_; 
v_val_3306_ = lean_ctor_get(v___x_3303_, 0);
lean_inc(v_val_3306_);
lean_dec_ref_known(v___x_3303_, 1);
return v_val_3306_;
}
else
{
lean_object* v___x_3304_; lean_object* v___x_3305_; 
v___x_3304_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_3305_ = l_panic___redArg(v_inst_3299_, v___x_3304_);
return v___x_3305_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x21___redArg___boxed(lean_object* v_inst_3307_, lean_object* v_inst_3308_, lean_object* v_k_3309_, lean_object* v_t_3310_){
_start:
{
lean_object* v_res_3311_; 
v_res_3311_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x21___redArg(v_inst_3307_, v_inst_3308_, v_k_3309_, v_t_3310_);
lean_dec_ref(v_inst_3308_);
return v_res_3311_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x21(lean_object* v_00_u03b1_3312_, lean_object* v_00_u03b2_3313_, lean_object* v_inst_3314_, lean_object* v_inst_3315_, lean_object* v_k_3316_, lean_object* v_t_3317_){
_start:
{
lean_object* v___x_3318_; lean_object* v___x_3319_; 
v___x_3318_ = lean_box(0);
v___x_3319_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_inst_3314_, v_k_3316_, v___x_3318_, v_t_3317_);
if (!lean_is_scalar(v___x_3319_))
{
lean_object* v_val_3322_; 
v_val_3322_ = lean_ctor_get(v___x_3319_, 0);
lean_inc(v_val_3322_);
lean_dec_ref_known(v___x_3319_, 1);
return v_val_3322_;
}
else
{
lean_object* v___x_3320_; lean_object* v___x_3321_; 
v___x_3320_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_3321_ = l_panic___redArg(v_inst_3315_, v___x_3320_);
return v___x_3321_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x21___boxed(lean_object* v_00_u03b1_3323_, lean_object* v_00_u03b2_3324_, lean_object* v_inst_3325_, lean_object* v_inst_3326_, lean_object* v_k_3327_, lean_object* v_t_3328_){
_start:
{
lean_object* v_res_3329_; 
v_res_3329_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x21(v_00_u03b1_3323_, v_00_u03b2_3324_, v_inst_3325_, v_inst_3326_, v_k_3327_, v_t_3328_);
lean_dec_ref(v_inst_3326_);
return v_res_3329_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x21___redArg(lean_object* v_inst_3330_, lean_object* v_inst_3331_, lean_object* v_k_3332_, lean_object* v_t_3333_){
_start:
{
lean_object* v___x_3334_; lean_object* v___x_3335_; 
v___x_3334_ = lean_box(0);
v___x_3335_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_inst_3330_, v_k_3332_, v___x_3334_, v_t_3333_);
if (!lean_is_scalar(v___x_3335_))
{
lean_object* v_val_3338_; 
v_val_3338_ = lean_ctor_get(v___x_3335_, 0);
lean_inc(v_val_3338_);
lean_dec_ref_known(v___x_3335_, 1);
return v_val_3338_;
}
else
{
lean_object* v___x_3336_; lean_object* v___x_3337_; 
v___x_3336_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_3337_ = l_panic___redArg(v_inst_3331_, v___x_3336_);
return v___x_3337_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x21___redArg___boxed(lean_object* v_inst_3339_, lean_object* v_inst_3340_, lean_object* v_k_3341_, lean_object* v_t_3342_){
_start:
{
lean_object* v_res_3343_; 
v_res_3343_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x21___redArg(v_inst_3339_, v_inst_3340_, v_k_3341_, v_t_3342_);
lean_dec_ref(v_inst_3340_);
return v_res_3343_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x21(lean_object* v_00_u03b1_3344_, lean_object* v_00_u03b2_3345_, lean_object* v_inst_3346_, lean_object* v_inst_3347_, lean_object* v_k_3348_, lean_object* v_t_3349_){
_start:
{
lean_object* v___x_3350_; lean_object* v___x_3351_; 
v___x_3350_ = lean_box(0);
v___x_3351_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_inst_3346_, v_k_3348_, v___x_3350_, v_t_3349_);
if (!lean_is_scalar(v___x_3351_))
{
lean_object* v_val_3354_; 
v_val_3354_ = lean_ctor_get(v___x_3351_, 0);
lean_inc(v_val_3354_);
lean_dec_ref_known(v___x_3351_, 1);
return v_val_3354_;
}
else
{
lean_object* v___x_3352_; lean_object* v___x_3353_; 
v___x_3352_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_3353_ = l_panic___redArg(v_inst_3347_, v___x_3352_);
return v___x_3353_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x21___boxed(lean_object* v_00_u03b1_3355_, lean_object* v_00_u03b2_3356_, lean_object* v_inst_3357_, lean_object* v_inst_3358_, lean_object* v_k_3359_, lean_object* v_t_3360_){
_start:
{
lean_object* v_res_3361_; 
v_res_3361_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x21(v_00_u03b1_3355_, v_00_u03b2_3356_, v_inst_3357_, v_inst_3358_, v_k_3359_, v_t_3360_);
lean_dec_ref(v_inst_3358_);
return v_res_3361_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x21___redArg(lean_object* v_inst_3362_, lean_object* v_inst_3363_, lean_object* v_k_3364_, lean_object* v_t_3365_){
_start:
{
lean_object* v___x_3366_; lean_object* v___x_3367_; 
v___x_3366_ = lean_box(0);
v___x_3367_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_inst_3362_, v_k_3364_, v___x_3366_, v_t_3365_);
if (!lean_is_scalar(v___x_3367_))
{
lean_object* v_val_3370_; 
v_val_3370_ = lean_ctor_get(v___x_3367_, 0);
lean_inc(v_val_3370_);
lean_dec_ref_known(v___x_3367_, 1);
return v_val_3370_;
}
else
{
lean_object* v___x_3368_; lean_object* v___x_3369_; 
v___x_3368_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_3369_ = l_panic___redArg(v_inst_3363_, v___x_3368_);
return v___x_3369_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x21___redArg___boxed(lean_object* v_inst_3371_, lean_object* v_inst_3372_, lean_object* v_k_3373_, lean_object* v_t_3374_){
_start:
{
lean_object* v_res_3375_; 
v_res_3375_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x21___redArg(v_inst_3371_, v_inst_3372_, v_k_3373_, v_t_3374_);
lean_dec_ref(v_inst_3372_);
return v_res_3375_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x21(lean_object* v_00_u03b1_3376_, lean_object* v_00_u03b2_3377_, lean_object* v_inst_3378_, lean_object* v_inst_3379_, lean_object* v_k_3380_, lean_object* v_t_3381_){
_start:
{
lean_object* v___x_3382_; lean_object* v___x_3383_; 
v___x_3382_ = lean_box(0);
v___x_3383_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_inst_3378_, v_k_3380_, v___x_3382_, v_t_3381_);
if (!lean_is_scalar(v___x_3383_))
{
lean_object* v_val_3386_; 
v_val_3386_ = lean_ctor_get(v___x_3383_, 0);
lean_inc(v_val_3386_);
lean_dec_ref_known(v___x_3383_, 1);
return v_val_3386_;
}
else
{
lean_object* v___x_3384_; lean_object* v___x_3385_; 
v___x_3384_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_getEntryGE_x21___redArg___closed__3);
v___x_3385_ = l_panic___redArg(v_inst_3379_, v___x_3384_);
return v___x_3385_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x21___boxed(lean_object* v_00_u03b1_3387_, lean_object* v_00_u03b2_3388_, lean_object* v_inst_3389_, lean_object* v_inst_3390_, lean_object* v_k_3391_, lean_object* v_t_3392_){
_start:
{
lean_object* v_res_3393_; 
v_res_3393_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x21(v_00_u03b1_3387_, v_00_u03b2_3388_, v_inst_3389_, v_inst_3390_, v_k_3391_, v_t_3392_);
lean_dec_ref(v_inst_3390_);
return v_res_3393_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGED___redArg(lean_object* v_inst_3394_, lean_object* v_k_3395_, lean_object* v_t_3396_, lean_object* v_fallback_3397_){
_start:
{
lean_object* v___x_3398_; lean_object* v___x_3399_; 
v___x_3398_ = lean_box(0);
v___x_3399_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_inst_3394_, v_k_3395_, v___x_3398_, v_t_3396_);
if (!lean_is_scalar(v___x_3399_))
{
lean_object* v_val_3400_; 
v_val_3400_ = lean_ctor_get(v___x_3399_, 0);
lean_inc(v_val_3400_);
lean_dec_ref_known(v___x_3399_, 1);
return v_val_3400_;
}
else
{
lean_inc_ref(v_fallback_3397_);
return v_fallback_3397_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGED___redArg___boxed(lean_object* v_inst_3401_, lean_object* v_k_3402_, lean_object* v_t_3403_, lean_object* v_fallback_3404_){
_start:
{
lean_object* v_res_3405_; 
v_res_3405_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGED___redArg(v_inst_3401_, v_k_3402_, v_t_3403_, v_fallback_3404_);
lean_dec_ref(v_fallback_3404_);
return v_res_3405_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGED(lean_object* v_00_u03b1_3406_, lean_object* v_00_u03b2_3407_, lean_object* v_inst_3408_, lean_object* v_k_3409_, lean_object* v_t_3410_, lean_object* v_fallback_3411_){
_start:
{
lean_object* v___x_3412_; lean_object* v___x_3413_; 
v___x_3412_ = lean_box(0);
v___x_3413_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_inst_3408_, v_k_3409_, v___x_3412_, v_t_3410_);
if (!lean_is_scalar(v___x_3413_))
{
lean_object* v_val_3414_; 
v_val_3414_ = lean_ctor_get(v___x_3413_, 0);
lean_inc(v_val_3414_);
lean_dec_ref_known(v___x_3413_, 1);
return v_val_3414_;
}
else
{
lean_inc_ref(v_fallback_3411_);
return v_fallback_3411_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGED___boxed(lean_object* v_00_u03b1_3415_, lean_object* v_00_u03b2_3416_, lean_object* v_inst_3417_, lean_object* v_k_3418_, lean_object* v_t_3419_, lean_object* v_fallback_3420_){
_start:
{
lean_object* v_res_3421_; 
v_res_3421_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGED(v_00_u03b1_3415_, v_00_u03b2_3416_, v_inst_3417_, v_k_3418_, v_t_3419_, v_fallback_3420_);
lean_dec_ref(v_fallback_3420_);
return v_res_3421_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGTD___redArg(lean_object* v_inst_3422_, lean_object* v_k_3423_, lean_object* v_t_3424_, lean_object* v_fallback_3425_){
_start:
{
lean_object* v___x_3426_; lean_object* v___x_3427_; 
v___x_3426_ = lean_box(0);
v___x_3427_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_inst_3422_, v_k_3423_, v___x_3426_, v_t_3424_);
if (!lean_is_scalar(v___x_3427_))
{
lean_object* v_val_3428_; 
v_val_3428_ = lean_ctor_get(v___x_3427_, 0);
lean_inc(v_val_3428_);
lean_dec_ref_known(v___x_3427_, 1);
return v_val_3428_;
}
else
{
lean_inc_ref(v_fallback_3425_);
return v_fallback_3425_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGTD___redArg___boxed(lean_object* v_inst_3429_, lean_object* v_k_3430_, lean_object* v_t_3431_, lean_object* v_fallback_3432_){
_start:
{
lean_object* v_res_3433_; 
v_res_3433_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGTD___redArg(v_inst_3429_, v_k_3430_, v_t_3431_, v_fallback_3432_);
lean_dec_ref(v_fallback_3432_);
return v_res_3433_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGTD(lean_object* v_00_u03b1_3434_, lean_object* v_00_u03b2_3435_, lean_object* v_inst_3436_, lean_object* v_k_3437_, lean_object* v_t_3438_, lean_object* v_fallback_3439_){
_start:
{
lean_object* v___x_3440_; lean_object* v___x_3441_; 
v___x_3440_ = lean_box(0);
v___x_3441_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_inst_3436_, v_k_3437_, v___x_3440_, v_t_3438_);
if (!lean_is_scalar(v___x_3441_))
{
lean_object* v_val_3442_; 
v_val_3442_ = lean_ctor_get(v___x_3441_, 0);
lean_inc(v_val_3442_);
lean_dec_ref_known(v___x_3441_, 1);
return v_val_3442_;
}
else
{
lean_inc_ref(v_fallback_3439_);
return v_fallback_3439_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGTD___boxed(lean_object* v_00_u03b1_3443_, lean_object* v_00_u03b2_3444_, lean_object* v_inst_3445_, lean_object* v_k_3446_, lean_object* v_t_3447_, lean_object* v_fallback_3448_){
_start:
{
lean_object* v_res_3449_; 
v_res_3449_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGTD(v_00_u03b1_3443_, v_00_u03b2_3444_, v_inst_3445_, v_k_3446_, v_t_3447_, v_fallback_3448_);
lean_dec_ref(v_fallback_3448_);
return v_res_3449_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLED___redArg(lean_object* v_inst_3450_, lean_object* v_k_3451_, lean_object* v_t_3452_, lean_object* v_fallback_3453_){
_start:
{
lean_object* v___x_3454_; lean_object* v___x_3455_; 
v___x_3454_ = lean_box(0);
v___x_3455_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_inst_3450_, v_k_3451_, v___x_3454_, v_t_3452_);
if (!lean_is_scalar(v___x_3455_))
{
lean_object* v_val_3456_; 
v_val_3456_ = lean_ctor_get(v___x_3455_, 0);
lean_inc(v_val_3456_);
lean_dec_ref_known(v___x_3455_, 1);
return v_val_3456_;
}
else
{
lean_inc_ref(v_fallback_3453_);
return v_fallback_3453_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLED___redArg___boxed(lean_object* v_inst_3457_, lean_object* v_k_3458_, lean_object* v_t_3459_, lean_object* v_fallback_3460_){
_start:
{
lean_object* v_res_3461_; 
v_res_3461_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLED___redArg(v_inst_3457_, v_k_3458_, v_t_3459_, v_fallback_3460_);
lean_dec_ref(v_fallback_3460_);
return v_res_3461_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLED(lean_object* v_00_u03b1_3462_, lean_object* v_00_u03b2_3463_, lean_object* v_inst_3464_, lean_object* v_k_3465_, lean_object* v_t_3466_, lean_object* v_fallback_3467_){
_start:
{
lean_object* v___x_3468_; lean_object* v___x_3469_; 
v___x_3468_ = lean_box(0);
v___x_3469_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_inst_3464_, v_k_3465_, v___x_3468_, v_t_3466_);
if (!lean_is_scalar(v___x_3469_))
{
lean_object* v_val_3470_; 
v_val_3470_ = lean_ctor_get(v___x_3469_, 0);
lean_inc(v_val_3470_);
lean_dec_ref_known(v___x_3469_, 1);
return v_val_3470_;
}
else
{
lean_inc_ref(v_fallback_3467_);
return v_fallback_3467_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLED___boxed(lean_object* v_00_u03b1_3471_, lean_object* v_00_u03b2_3472_, lean_object* v_inst_3473_, lean_object* v_k_3474_, lean_object* v_t_3475_, lean_object* v_fallback_3476_){
_start:
{
lean_object* v_res_3477_; 
v_res_3477_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLED(v_00_u03b1_3471_, v_00_u03b2_3472_, v_inst_3473_, v_k_3474_, v_t_3475_, v_fallback_3476_);
lean_dec_ref(v_fallback_3476_);
return v_res_3477_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLTD___redArg(lean_object* v_inst_3478_, lean_object* v_k_3479_, lean_object* v_t_3480_, lean_object* v_fallback_3481_){
_start:
{
lean_object* v___x_3482_; lean_object* v___x_3483_; 
v___x_3482_ = lean_box(0);
v___x_3483_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_inst_3478_, v_k_3479_, v___x_3482_, v_t_3480_);
if (!lean_is_scalar(v___x_3483_))
{
lean_object* v_val_3484_; 
v_val_3484_ = lean_ctor_get(v___x_3483_, 0);
lean_inc(v_val_3484_);
lean_dec_ref_known(v___x_3483_, 1);
return v_val_3484_;
}
else
{
lean_inc_ref(v_fallback_3481_);
return v_fallback_3481_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLTD___redArg___boxed(lean_object* v_inst_3485_, lean_object* v_k_3486_, lean_object* v_t_3487_, lean_object* v_fallback_3488_){
_start:
{
lean_object* v_res_3489_; 
v_res_3489_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLTD___redArg(v_inst_3485_, v_k_3486_, v_t_3487_, v_fallback_3488_);
lean_dec_ref(v_fallback_3488_);
return v_res_3489_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLTD(lean_object* v_00_u03b1_3490_, lean_object* v_00_u03b2_3491_, lean_object* v_inst_3492_, lean_object* v_k_3493_, lean_object* v_t_3494_, lean_object* v_fallback_3495_){
_start:
{
lean_object* v___x_3496_; lean_object* v___x_3497_; 
v___x_3496_ = lean_box(0);
v___x_3497_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_inst_3492_, v_k_3493_, v___x_3496_, v_t_3494_);
if (!lean_is_scalar(v___x_3497_))
{
lean_object* v_val_3498_; 
v_val_3498_ = lean_ctor_get(v___x_3497_, 0);
lean_inc(v_val_3498_);
lean_dec_ref_known(v___x_3497_, 1);
return v_val_3498_;
}
else
{
lean_inc_ref(v_fallback_3495_);
return v_fallback_3495_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLTD___boxed(lean_object* v_00_u03b1_3499_, lean_object* v_00_u03b2_3500_, lean_object* v_inst_3501_, lean_object* v_k_3502_, lean_object* v_t_3503_, lean_object* v_fallback_3504_){
_start:
{
lean_object* v_res_3505_; 
v_res_3505_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLTD(v_00_u03b1_3499_, v_00_u03b2_3500_, v_inst_3501_, v_k_3502_, v_t_3503_, v_fallback_3504_);
lean_dec_ref(v_fallback_3504_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE___redArg(lean_object* v_inst_3506_, lean_object* v_k_3507_, lean_object* v_x_3508_){
_start:
{
lean_object* v_k_3509_; lean_object* v_v_3510_; lean_object* v_l_3511_; lean_object* v_r_3512_; lean_object* v___x_3513_; uint8_t v___x_3514_; 
v_k_3509_ = lean_ctor_get(v_x_3508_, 1);
lean_inc_n(v_k_3509_, 2);
v_v_3510_ = lean_ctor_get(v_x_3508_, 2);
lean_inc(v_v_3510_);
v_l_3511_ = lean_ctor_get(v_x_3508_, 3);
lean_inc(v_l_3511_);
v_r_3512_ = lean_ctor_get(v_x_3508_, 4);
lean_inc(v_r_3512_);
lean_dec(v_x_3508_);
lean_inc_ref(v_inst_3506_);
lean_inc(v_k_3507_);
v___x_3513_ = lean_apply_2(v_inst_3506_, v_k_3507_, v_k_3509_);
v___x_3514_ = lean_unbox(v___x_3513_);
switch(v___x_3514_)
{
case 0:
{
lean_object* v___x_3515_; lean_object* v___x_3516_; 
lean_dec(v_r_3512_);
v___x_3515_ = lean_box(0);
v___x_3516_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE_x3f_go___redArg(v_inst_3506_, v_k_3507_, v___x_3515_, v_l_3511_);
if (!lean_is_scalar(v___x_3516_))
{
lean_object* v_val_3518_; 
lean_dec(v_v_3510_);
lean_dec(v_k_3509_);
v_val_3518_ = lean_ctor_get(v___x_3516_, 0);
lean_inc(v_val_3518_);
lean_dec_ref_known(v___x_3516_, 1);
return v_val_3518_;
}
else
{
lean_object* v___x_3517_; 
v___x_3517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3517_, 0, v_k_3509_);
lean_ctor_set(v___x_3517_, 1, v_v_3510_);
return v___x_3517_;
}
}
case 1:
{
lean_object* v___x_3519_; 
lean_dec(v_r_3512_);
lean_dec(v_l_3511_);
lean_dec(v_k_3507_);
lean_dec_ref(v_inst_3506_);
v___x_3519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3519_, 0, v_k_3509_);
lean_ctor_set(v___x_3519_, 1, v_v_3510_);
return v___x_3519_;
}
case 2:
{
lean_dec(v_l_3511_);
lean_dec(v_v_3510_);
lean_dec(v_k_3509_);
v_x_3508_ = v_r_3512_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGE(lean_object* v_00_u03b1_3521_, lean_object* v_00_u03b2_3522_, lean_object* v_inst_3523_, lean_object* v_inst_3524_, lean_object* v_k_3525_, lean_object* v_x_3526_, lean_object* v_x_3527_, lean_object* v_x_3528_){
_start:
{
lean_object* v___x_3529_; 
v___x_3529_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGE___redArg(v_inst_3523_, v_k_3525_, v_x_3526_);
return v___x_3529_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT___redArg(lean_object* v_inst_3530_, lean_object* v_k_3531_, lean_object* v_x_3532_){
_start:
{
lean_object* v_k_3533_; lean_object* v_v_3534_; lean_object* v_l_3535_; lean_object* v_r_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; uint8_t v___x_3540_; 
v_k_3533_ = lean_ctor_get(v_x_3532_, 1);
lean_inc_n(v_k_3533_, 2);
v_v_3534_ = lean_ctor_get(v_x_3532_, 2);
lean_inc(v_v_3534_);
v_l_3535_ = lean_ctor_get(v_x_3532_, 3);
lean_inc(v_l_3535_);
v_r_3536_ = lean_ctor_get(v_x_3532_, 4);
lean_inc(v_r_3536_);
lean_dec(v_x_3532_);
lean_inc_ref(v_inst_3530_);
lean_inc(v_k_3531_);
v___x_3537_ = lean_apply_2(v_inst_3530_, v_k_3531_, v_k_3533_);
v___x_3538_ = lean_obj_tag_nat(v___x_3537_);
v___x_3539_ = lean_unsigned_to_nat(0u);
v___x_3540_ = lean_nat_dec_eq(v___x_3538_, v___x_3539_);
if (v___x_3540_ == 0)
{
lean_dec(v_l_3535_);
lean_dec(v_v_3534_);
lean_dec(v_k_3533_);
v_x_3532_ = v_r_3536_;
goto _start;
}
else
{
lean_object* v___x_3542_; lean_object* v___x_3543_; 
lean_dec(v_r_3536_);
v___x_3542_ = lean_box(0);
v___x_3543_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT_x3f_go___redArg(v_inst_3530_, v_k_3531_, v___x_3542_, v_l_3535_);
if (!lean_is_scalar(v___x_3543_))
{
lean_object* v_val_3545_; 
lean_dec(v_v_3534_);
lean_dec(v_k_3533_);
v_val_3545_ = lean_ctor_get(v___x_3543_, 0);
lean_inc(v_val_3545_);
lean_dec_ref_known(v___x_3543_, 1);
return v_val_3545_;
}
else
{
lean_object* v___x_3544_; 
v___x_3544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3544_, 0, v_k_3533_);
lean_ctor_set(v___x_3544_, 1, v_v_3534_);
return v___x_3544_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryGT(lean_object* v_00_u03b1_3546_, lean_object* v_00_u03b2_3547_, lean_object* v_inst_3548_, lean_object* v_inst_3549_, lean_object* v_k_3550_, lean_object* v_x_3551_, lean_object* v_x_3552_, lean_object* v_x_3553_){
_start:
{
lean_object* v___x_3554_; 
v___x_3554_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryGT___redArg(v_inst_3548_, v_k_3550_, v_x_3551_);
return v___x_3554_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE___redArg(lean_object* v_inst_3555_, lean_object* v_k_3556_, lean_object* v_x_3557_){
_start:
{
lean_object* v_k_3558_; lean_object* v_v_3559_; lean_object* v_l_3560_; lean_object* v_r_3561_; lean_object* v___x_3562_; uint8_t v___x_3563_; 
v_k_3558_ = lean_ctor_get(v_x_3557_, 1);
lean_inc_n(v_k_3558_, 2);
v_v_3559_ = lean_ctor_get(v_x_3557_, 2);
lean_inc(v_v_3559_);
v_l_3560_ = lean_ctor_get(v_x_3557_, 3);
lean_inc(v_l_3560_);
v_r_3561_ = lean_ctor_get(v_x_3557_, 4);
lean_inc(v_r_3561_);
lean_dec(v_x_3557_);
lean_inc_ref(v_inst_3555_);
lean_inc(v_k_3556_);
v___x_3562_ = lean_apply_2(v_inst_3555_, v_k_3556_, v_k_3558_);
v___x_3563_ = lean_unbox(v___x_3562_);
switch(v___x_3563_)
{
case 0:
{
lean_dec(v_r_3561_);
lean_dec(v_v_3559_);
lean_dec(v_k_3558_);
v_x_3557_ = v_l_3560_;
goto _start;
}
case 1:
{
lean_object* v___x_3565_; 
lean_dec(v_r_3561_);
lean_dec(v_l_3560_);
lean_dec(v_k_3556_);
lean_dec_ref(v_inst_3555_);
v___x_3565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3565_, 0, v_k_3558_);
lean_ctor_set(v___x_3565_, 1, v_v_3559_);
return v___x_3565_;
}
case 2:
{
lean_object* v___x_3566_; lean_object* v___x_3567_; 
lean_dec(v_l_3560_);
v___x_3566_ = lean_box(0);
v___x_3567_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE_x3f_go___redArg(v_inst_3555_, v_k_3556_, v___x_3566_, v_r_3561_);
if (!lean_is_scalar(v___x_3567_))
{
lean_object* v_val_3569_; 
lean_dec(v_v_3559_);
lean_dec(v_k_3558_);
v_val_3569_ = lean_ctor_get(v___x_3567_, 0);
lean_inc(v_val_3569_);
lean_dec_ref_known(v___x_3567_, 1);
return v_val_3569_;
}
else
{
lean_object* v___x_3568_; 
v___x_3568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3568_, 0, v_k_3558_);
lean_ctor_set(v___x_3568_, 1, v_v_3559_);
return v___x_3568_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLE(lean_object* v_00_u03b1_3570_, lean_object* v_00_u03b2_3571_, lean_object* v_inst_3572_, lean_object* v_inst_3573_, lean_object* v_k_3574_, lean_object* v_x_3575_, lean_object* v_x_3576_, lean_object* v_x_3577_){
_start:
{
lean_object* v___x_3578_; 
v___x_3578_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLE___redArg(v_inst_3572_, v_k_3574_, v_x_3575_);
return v___x_3578_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT___redArg(lean_object* v_inst_3579_, lean_object* v_k_3580_, lean_object* v_x_3581_){
_start:
{
lean_object* v_k_3582_; lean_object* v_v_3583_; lean_object* v_l_3584_; lean_object* v_r_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; uint8_t v___x_3589_; 
v_k_3582_ = lean_ctor_get(v_x_3581_, 1);
lean_inc_n(v_k_3582_, 2);
v_v_3583_ = lean_ctor_get(v_x_3581_, 2);
lean_inc(v_v_3583_);
v_l_3584_ = lean_ctor_get(v_x_3581_, 3);
lean_inc(v_l_3584_);
v_r_3585_ = lean_ctor_get(v_x_3581_, 4);
lean_inc(v_r_3585_);
lean_dec(v_x_3581_);
lean_inc_ref(v_inst_3579_);
lean_inc(v_k_3580_);
v___x_3586_ = lean_apply_2(v_inst_3579_, v_k_3580_, v_k_3582_);
v___x_3587_ = lean_obj_tag_nat(v___x_3586_);
v___x_3588_ = lean_unsigned_to_nat(2u);
v___x_3589_ = lean_nat_dec_eq(v___x_3587_, v___x_3588_);
if (v___x_3589_ == 0)
{
lean_dec(v_r_3585_);
lean_dec(v_v_3583_);
lean_dec(v_k_3582_);
v_x_3581_ = v_l_3584_;
goto _start;
}
else
{
lean_object* v___x_3591_; lean_object* v___x_3592_; 
lean_dec(v_l_3584_);
v___x_3591_ = lean_box(0);
v___x_3592_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT_x3f_go___redArg(v_inst_3579_, v_k_3580_, v___x_3591_, v_r_3585_);
if (!lean_is_scalar(v___x_3592_))
{
lean_object* v_val_3594_; 
lean_dec(v_v_3583_);
lean_dec(v_k_3582_);
v_val_3594_ = lean_ctor_get(v___x_3592_, 0);
lean_inc(v_val_3594_);
lean_dec_ref_known(v___x_3592_, 1);
return v_val_3594_;
}
else
{
lean_object* v___x_3593_; 
v___x_3593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3593_, 0, v_k_3582_);
lean_ctor_set(v___x_3593_, 1, v_v_3583_);
return v___x_3593_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getEntryLT(lean_object* v_00_u03b1_3595_, lean_object* v_00_u03b2_3596_, lean_object* v_inst_3597_, lean_object* v_inst_3598_, lean_object* v_k_3599_, lean_object* v_x_3600_, lean_object* v_x_3601_, lean_object* v_x_3602_){
_start:
{
lean_object* v___x_3603_; 
v___x_3603_ = l_Std_DTreeMap_Internal_Impl_Const_getEntryLT___redArg(v_inst_3597_, v_k_3599_, v_x_3600_);
return v___x_3603_;
}
}
lean_object* runtime_initialize_Init_Data_Nat_Compare(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DTreeMap_Internal_Balanced(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DTreeMap_Internal_Ordered(uint8_t builtin);
lean_object* runtime_initialize_Init_BinderPredicates(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_BasicAux(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_RCases(uint8_t builtin);
lean_object* runtime_initialize_Init_WFTactics(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_DTreeMap_Internal_Queries(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Nat_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DTreeMap_Internal_Balanced(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DTreeMap_Internal_Ordered(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_DTreeMap_Internal_Queries(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Nat_Compare(uint8_t builtin);
lean_object* initialize_Std_Data_DTreeMap_Internal_Balanced(uint8_t builtin);
lean_object* initialize_Std_Data_DTreeMap_Internal_Ordered(uint8_t builtin);
lean_object* initialize_Init_BinderPredicates(uint8_t builtin);
lean_object* initialize_Init_Data_Option_BasicAux(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_RCases(uint8_t builtin);
lean_object* initialize_Init_WFTactics(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_DTreeMap_Internal_Queries(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Nat_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DTreeMap_Internal_Balanced(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DTreeMap_Internal_Ordered(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DTreeMap_Internal_Queries(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_DTreeMap_Internal_Queries(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_DTreeMap_Internal_Queries(builtin);
}
#ifdef __cplusplus
}
#endif
