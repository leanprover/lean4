// Lean compiler output
// Module: Std.Data.DTreeMap.Internal.Balancing
// Imports: public import Init.Data.Ord.Basic public import Std.Data.DTreeMap.Internal.Balanced import Init.ByCases import Init.Data.Nat.Lemmas import Init.Data.Nat.Simproc import Init.Omega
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
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "DTreeMap"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Internal"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__2_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Impl"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__3_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "tacticTree_tac"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__4_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 1, 106, 2, 110, 100, 218, 30)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__2_value),LEAN_SCALAR_PTR_LITERAL(27, 108, 102, 221, 169, 83, 94, 148)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__3_value),LEAN_SCALAR_PTR_LITERAL(7, 90, 101, 118, 142, 120, 198, 229)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5_value_aux_3),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__4_value),LEAN_SCALAR_PTR_LITERAL(156, 209, 254, 216, 210, 30, 88, 47)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "tree_tac"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__6_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 6}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__6_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__7 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__7_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__7_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__8 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__8_value;
LEAN_EXPORT const lean_object* l_Std_DTreeMap_Internal_Impl_tacticTree__tac = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__8_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__3_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__4_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__4_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__4_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(117, 253, 122, 28, 77, 248, 149, 120)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__4_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__6_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__7_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__7_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__7_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__7 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__7_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__8 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__8_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__9_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__9_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__9_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__9 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__9_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__10 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__10_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__11 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__11_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "substEqs"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__12 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__12_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__13_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__13_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__13_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__12_value),LEAN_SCALAR_PTR_LITERAL(202, 114, 170, 89, 111, 248, 44, 200)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__13 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__13_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "subst_eqs"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__14 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__14_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__15;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "repeat'"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__16 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__16_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__17_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__17_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__17_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__16_value),LEAN_SCALAR_PTR_LITERAL(199, 67, 182, 138, 186, 187, 207, 59)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__17 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__17_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "split"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__18 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__18_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__19_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__19_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__19_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__18_value),LEAN_SCALAR_PTR_LITERAL(104, 58, 38, 157, 113, 69, 9, 24)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__19 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__19_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "allGoals"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__20 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__20_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__21_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__21_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__21_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__21_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(105, 66, 138, 83, 251, 171, 29, 196)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__21 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__21_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "all_goals"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__22 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__22_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "tacticTry_"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__23 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__23_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__24_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__24_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__24_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__24_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__24_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__23_value),LEAN_SCALAR_PTR_LITERAL(34, 109, 187, 155, 23, 130, 33, 152)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__24 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__24_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "try"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__25 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__25_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__26 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__26_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__27_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__27_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__27_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__27_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__27_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__26_value),LEAN_SCALAR_PTR_LITERAL(50, 13, 241, 145, 67, 153, 105, 177)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__27 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__27_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__28 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__28_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__29_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__29_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__29_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__29_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__29_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__28_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__29 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__29_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "only"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__30 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__30_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__31 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__31_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "simpLemma"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__32 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__32_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__33_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__33_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__33_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__33_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__33_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__33_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__32_value),LEAN_SCALAR_PTR_LITERAL(38, 215, 101, 250, 181, 108, 118, 102)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__33 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__33_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Std.Internal.tree_tac"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__34 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__34_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__35;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__36_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__36_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__2_value),LEAN_SCALAR_PTR_LITERAL(225, 148, 172, 135, 227, 248, 47, 24)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__36_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__6_value),LEAN_SCALAR_PTR_LITERAL(243, 155, 163, 92, 201, 101, 200, 86)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__36 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__36_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__37 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__37_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "location"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__38 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__38_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__39_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__39_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__39_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__39_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__39_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__39_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__38_value),LEAN_SCALAR_PTR_LITERAL(124, 82, 43, 228, 241, 102, 135, 24)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__39 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__39_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "at"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__40 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__40_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "locationWildcard"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__41 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__41_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__42_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__42_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__42_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__42_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__42_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__42_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__41_value),LEAN_SCALAR_PTR_LITERAL(134, 218, 71, 35, 220, 118, 132, 17)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__42 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__42_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__43 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__43_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "tacticRepeat_"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__44 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__44_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__45_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__45_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__45_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__45_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__45_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__45_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__44_value),LEAN_SCALAR_PTR_LITERAL(149, 101, 42, 245, 144, 172, 68, 230)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__45 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__45_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "repeat"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__46 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__46_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "cases"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__47 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__47_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__48_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__48_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__48_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__48_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__48_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__48_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__47_value),LEAN_SCALAR_PTR_LITERAL(197, 49, 98, 208, 150, 151, 163, 74)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__48 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__48_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "elimTarget"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__49 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__49_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__50_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__50_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__50_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__50_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__50_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__50_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__49_value),LEAN_SCALAR_PTR_LITERAL(136, 63, 46, 91, 99, 29, 205, 171)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__50 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__50_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 7, .m_data = "term‹_›"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__51 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__51_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__51_value),LEAN_SCALAR_PTR_LITERAL(149, 139, 117, 210, 91, 226, 103, 115)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__52 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__52_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "‹"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__53 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__53_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 7, .m_data = "term_∧_"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__54 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__54_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__54_value),LEAN_SCALAR_PTR_LITERAL(213, 224, 85, 99, 168, 124, 84, 223)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__55 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__55_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__56 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__56_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__57 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__57_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__58_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__58_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__58_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__58_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__58_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__56_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__58_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__57_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__58 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__58_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__59 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__59_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "∧"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__60 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__60_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "›"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__61 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__61_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "apply"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__62 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__62_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__63_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__63_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__63_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__63_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__63_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__63_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__62_value),LEAN_SCALAR_PTR_LITERAL(202, 125, 237, 78, 179, 140, 218, 80)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__63 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__63_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "And.intro"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__64 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__64_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__65_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__65;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__66 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__66_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__67 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__67_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__68_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__66_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__68_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__67_value),LEAN_SCALAR_PTR_LITERAL(58, 46, 244, 208, 18, 71, 77, 162)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__68 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__68_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__68_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__69 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__69_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__69_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__70 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__70_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "assumption"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__71 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__71_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__72_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__72_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__72_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__72_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__72_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__72_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__71_value),LEAN_SCALAR_PTR_LITERAL(240, 50, 167, 190, 65, 82, 149, 231)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__72 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__72_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "contradiction"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__73 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__73_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__74_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__74_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__74_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__74_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__74_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__74_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__73_value),LEAN_SCALAR_PTR_LITERAL(112, 219, 21, 122, 229, 107, 49, 36)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__74 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__74_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "omega"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__75 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__75_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__76_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__76_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__76_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__76_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__76_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__76_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__75_value),LEAN_SCALAR_PTR_LITERAL(138, 49, 229, 237, 137, 52, 176, 206)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__76 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__76_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__77 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__77_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_term_u2713___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 5, .m_data = "term✓"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term_u2713___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 1, 106, 2, 110, 100, 218, 30)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__2_value),LEAN_SCALAR_PTR_LITERAL(27, 108, 102, 221, 169, 83, 94, 148)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__3_value),LEAN_SCALAR_PTR_LITERAL(7, 90, 101, 118, 142, 120, 198, 229)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1_value_aux_3),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 243, 125, 162, 36, 42, 37, 216)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_term_u2713___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "✓"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term_u2713___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__2_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term_u2713___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__2_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term_u2713___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__3_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_term_u2713___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__3_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_term_u2713___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__4_value;
LEAN_EXPORT const lean_object* l_Std_DTreeMap_Internal_Impl_term_u2713 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_term_u2713___closed__4_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "byTactic"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__1_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__1_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__56_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__1_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 150, 238, 148, 228, 221, 116, 224)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "by"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__2_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "as_aux_lemma"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__3_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__4_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__4_value_aux_1),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__4_value_aux_2),((lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(248, 107, 244, 71, 211, 100, 179, 147)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__4_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "=>"};
static const lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__5_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceL___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceL(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceLErase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceLErase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Data.DTreeMap.Internal.Balancing"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceL!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceL! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__3;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__4;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceL_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceR___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceRErase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceRErase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceR!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceR! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__1_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__2;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__3;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceR_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_balance_x21_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_balance_x21_spec__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Std.DTreeMap.Internal.Impl.balance!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "balance! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__1_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__2;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__3;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__4;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__5;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_bin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_bin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_singleL___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_singleL(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_singleR___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_singleR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_doubleL___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_doubleL(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_doubleR___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_doubleR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_rotateL___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_rotateL(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_rotateR___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_rotateR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance_u2098___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__15(void){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l_Array_mkArray0___redArg();
return v___x_53_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__35(void){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_101_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__34));
v___x_102_ = l_String_toRawSubstring_x27(v___x_101_);
return v___x_102_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__65(void){
_start:
{
lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_165_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__64));
v___x_166_ = l_String_toRawSubstring_x27(v___x_165_);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1(lean_object* v_x_197_, lean_object* v_a_198_, lean_object* v_a_199_){
_start:
{
lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_200_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5));
v___x_201_ = l_Lean_Syntax_isOfKind(v_x_197_, v___x_200_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_202_ = lean_box(1);
v___x_203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_203_, 0, v___x_202_);
lean_ctor_set(v___x_203_, 1, v_a_199_);
return v___x_203_;
}
else
{
lean_object* v_quotContext_204_; lean_object* v_currMacroScope_205_; lean_object* v_ref_206_; uint8_t v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v_quotContext_204_ = lean_ctor_get(v_a_198_, 1);
v_currMacroScope_205_ = lean_ctor_get(v_a_198_, 2);
v_ref_206_ = lean_ctor_get(v_a_198_, 5);
v___x_207_ = 0;
v___x_208_ = l_Lean_SourceInfo_fromRef(v_ref_206_, v___x_207_);
v___x_209_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__4));
v___x_210_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__5));
lean_inc_n(v___x_208_, 90);
v___x_211_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_211_, 0, v___x_208_);
lean_ctor_set(v___x_211_, 1, v___x_210_);
v___x_212_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__7));
v___x_213_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__9));
v___x_214_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__11));
v___x_215_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__13));
v___x_216_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__14));
v___x_217_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_217_, 0, v___x_208_);
lean_ctor_set(v___x_217_, 1, v___x_216_);
v___x_218_ = l_Lean_Syntax_node1(v___x_208_, v___x_215_, v___x_217_);
v___x_219_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__15, &l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__15_once, _init_l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__15);
v___x_220_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_220_, 0, v___x_208_);
lean_ctor_set(v___x_220_, 1, v___x_214_);
lean_ctor_set(v___x_220_, 2, v___x_219_);
v___x_221_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__16));
v___x_222_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__17));
v___x_223_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_208_);
lean_ctor_set(v___x_223_, 1, v___x_221_);
v___x_224_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__18));
v___x_225_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__19));
v___x_226_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_226_, 0, v___x_208_);
lean_ctor_set(v___x_226_, 1, v___x_224_);
lean_inc_ref_n(v___x_220_, 18);
v___x_227_ = l_Lean_Syntax_node3(v___x_208_, v___x_225_, v___x_226_, v___x_220_, v___x_220_);
v___x_228_ = l_Lean_Syntax_node1(v___x_208_, v___x_214_, v___x_227_);
v___x_229_ = l_Lean_Syntax_node1(v___x_208_, v___x_213_, v___x_228_);
v___x_230_ = l_Lean_Syntax_node1(v___x_208_, v___x_212_, v___x_229_);
lean_inc_ref(v___x_223_);
v___x_231_ = l_Lean_Syntax_node2(v___x_208_, v___x_222_, v___x_223_, v___x_230_);
v___x_232_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__21));
v___x_233_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__22));
v___x_234_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_234_, 0, v___x_208_);
lean_ctor_set(v___x_234_, 1, v___x_233_);
v___x_235_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__24));
v___x_236_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__25));
v___x_237_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_208_);
lean_ctor_set(v___x_237_, 1, v___x_236_);
v___x_238_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__26));
v___x_239_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__27));
v___x_240_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_240_, 0, v___x_208_);
lean_ctor_set(v___x_240_, 1, v___x_238_);
v___x_241_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__29));
v___x_242_ = l_Lean_Syntax_node1(v___x_208_, v___x_241_, v___x_220_);
v___x_243_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__30));
v___x_244_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_244_, 0, v___x_208_);
lean_ctor_set(v___x_244_, 1, v___x_243_);
v___x_245_ = l_Lean_Syntax_node1(v___x_208_, v___x_214_, v___x_244_);
v___x_246_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__31));
v___x_247_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_247_, 0, v___x_208_);
lean_ctor_set(v___x_247_, 1, v___x_246_);
v___x_248_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__33));
v___x_249_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__35, &l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__35_once, _init_l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__35);
v___x_250_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__36));
lean_inc_n(v_currMacroScope_205_, 2);
lean_inc_n(v_quotContext_204_, 2);
v___x_251_ = l_Lean_addMacroScope(v_quotContext_204_, v___x_250_, v_currMacroScope_205_);
v___x_252_ = lean_box(0);
v___x_253_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_253_, 0, v___x_208_);
lean_ctor_set(v___x_253_, 1, v___x_249_);
lean_ctor_set(v___x_253_, 2, v___x_251_);
lean_ctor_set(v___x_253_, 3, v___x_252_);
v___x_254_ = l_Lean_Syntax_node3(v___x_208_, v___x_248_, v___x_220_, v___x_220_, v___x_253_);
v___x_255_ = l_Lean_Syntax_node1(v___x_208_, v___x_214_, v___x_254_);
v___x_256_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__37));
v___x_257_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_257_, 0, v___x_208_);
lean_ctor_set(v___x_257_, 1, v___x_256_);
v___x_258_ = l_Lean_Syntax_node3(v___x_208_, v___x_214_, v___x_247_, v___x_255_, v___x_257_);
v___x_259_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__39));
v___x_260_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__40));
v___x_261_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_261_, 0, v___x_208_);
lean_ctor_set(v___x_261_, 1, v___x_260_);
v___x_262_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__42));
v___x_263_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__43));
v___x_264_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_264_, 0, v___x_208_);
lean_ctor_set(v___x_264_, 1, v___x_263_);
v___x_265_ = l_Lean_Syntax_node1(v___x_208_, v___x_262_, v___x_264_);
v___x_266_ = l_Lean_Syntax_node2(v___x_208_, v___x_259_, v___x_261_, v___x_265_);
v___x_267_ = l_Lean_Syntax_node1(v___x_208_, v___x_214_, v___x_266_);
lean_inc(v___x_242_);
v___x_268_ = l_Lean_Syntax_node6(v___x_208_, v___x_239_, v___x_240_, v___x_242_, v___x_220_, v___x_245_, v___x_258_, v___x_267_);
v___x_269_ = l_Lean_Syntax_node1(v___x_208_, v___x_214_, v___x_268_);
v___x_270_ = l_Lean_Syntax_node1(v___x_208_, v___x_213_, v___x_269_);
v___x_271_ = l_Lean_Syntax_node1(v___x_208_, v___x_212_, v___x_270_);
lean_inc_ref_n(v___x_237_, 2);
v___x_272_ = l_Lean_Syntax_node2(v___x_208_, v___x_235_, v___x_237_, v___x_271_);
lean_inc(v___x_272_);
v___x_273_ = l_Lean_Syntax_node1(v___x_208_, v___x_214_, v___x_272_);
v___x_274_ = l_Lean_Syntax_node1(v___x_208_, v___x_213_, v___x_273_);
v___x_275_ = l_Lean_Syntax_node1(v___x_208_, v___x_212_, v___x_274_);
lean_inc_ref_n(v___x_234_, 3);
v___x_276_ = l_Lean_Syntax_node2(v___x_208_, v___x_232_, v___x_234_, v___x_275_);
v___x_277_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__45));
v___x_278_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__46));
v___x_279_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_279_, 0, v___x_208_);
lean_ctor_set(v___x_279_, 1, v___x_278_);
v___x_280_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__47));
v___x_281_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__48));
v___x_282_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_282_, 0, v___x_208_);
lean_ctor_set(v___x_282_, 1, v___x_280_);
v___x_283_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__50));
v___x_284_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__52));
v___x_285_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__53));
v___x_286_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_286_, 0, v___x_208_);
lean_ctor_set(v___x_286_, 1, v___x_285_);
v___x_287_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__55));
v___x_288_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__58));
v___x_289_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__59));
v___x_290_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_290_, 0, v___x_208_);
lean_ctor_set(v___x_290_, 1, v___x_289_);
v___x_291_ = l_Lean_Syntax_node1(v___x_208_, v___x_288_, v___x_290_);
v___x_292_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__60));
v___x_293_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_293_, 0, v___x_208_);
lean_ctor_set(v___x_293_, 1, v___x_292_);
lean_inc(v___x_291_);
v___x_294_ = l_Lean_Syntax_node3(v___x_208_, v___x_287_, v___x_291_, v___x_293_, v___x_291_);
v___x_295_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__61));
v___x_296_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_296_, 0, v___x_208_);
lean_ctor_set(v___x_296_, 1, v___x_295_);
v___x_297_ = l_Lean_Syntax_node3(v___x_208_, v___x_284_, v___x_286_, v___x_294_, v___x_296_);
v___x_298_ = l_Lean_Syntax_node2(v___x_208_, v___x_283_, v___x_220_, v___x_297_);
v___x_299_ = l_Lean_Syntax_node1(v___x_208_, v___x_214_, v___x_298_);
v___x_300_ = l_Lean_Syntax_node4(v___x_208_, v___x_281_, v___x_282_, v___x_299_, v___x_220_, v___x_220_);
v___x_301_ = l_Lean_Syntax_node1(v___x_208_, v___x_214_, v___x_300_);
v___x_302_ = l_Lean_Syntax_node1(v___x_208_, v___x_213_, v___x_301_);
v___x_303_ = l_Lean_Syntax_node1(v___x_208_, v___x_212_, v___x_302_);
v___x_304_ = l_Lean_Syntax_node2(v___x_208_, v___x_277_, v___x_279_, v___x_303_);
v___x_305_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__62));
v___x_306_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__63));
v___x_307_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_307_, 0, v___x_208_);
lean_ctor_set(v___x_307_, 1, v___x_305_);
v___x_308_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__65, &l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__65_once, _init_l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__65);
v___x_309_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__68));
v___x_310_ = l_Lean_addMacroScope(v_quotContext_204_, v___x_309_, v_currMacroScope_205_);
v___x_311_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__70));
v___x_312_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_312_, 0, v___x_208_);
lean_ctor_set(v___x_312_, 1, v___x_308_);
lean_ctor_set(v___x_312_, 2, v___x_310_);
lean_ctor_set(v___x_312_, 3, v___x_311_);
v___x_313_ = l_Lean_Syntax_node2(v___x_208_, v___x_306_, v___x_307_, v___x_312_);
v___x_314_ = l_Lean_Syntax_node1(v___x_208_, v___x_214_, v___x_313_);
v___x_315_ = l_Lean_Syntax_node1(v___x_208_, v___x_213_, v___x_314_);
v___x_316_ = l_Lean_Syntax_node1(v___x_208_, v___x_212_, v___x_315_);
v___x_317_ = l_Lean_Syntax_node2(v___x_208_, v___x_222_, v___x_223_, v___x_316_);
v___x_318_ = l_Lean_Syntax_node5(v___x_208_, v___x_214_, v___x_272_, v___x_220_, v___x_304_, v___x_220_, v___x_317_);
v___x_319_ = l_Lean_Syntax_node1(v___x_208_, v___x_213_, v___x_318_);
v___x_320_ = l_Lean_Syntax_node1(v___x_208_, v___x_212_, v___x_319_);
v___x_321_ = l_Lean_Syntax_node2(v___x_208_, v___x_232_, v___x_234_, v___x_320_);
v___x_322_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__71));
v___x_323_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__72));
v___x_324_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_324_, 0, v___x_208_);
lean_ctor_set(v___x_324_, 1, v___x_322_);
v___x_325_ = l_Lean_Syntax_node1(v___x_208_, v___x_323_, v___x_324_);
v___x_326_ = l_Lean_Syntax_node1(v___x_208_, v___x_214_, v___x_325_);
v___x_327_ = l_Lean_Syntax_node1(v___x_208_, v___x_213_, v___x_326_);
v___x_328_ = l_Lean_Syntax_node1(v___x_208_, v___x_212_, v___x_327_);
v___x_329_ = l_Lean_Syntax_node2(v___x_208_, v___x_235_, v___x_237_, v___x_328_);
v___x_330_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__73));
v___x_331_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__74));
v___x_332_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_332_, 0, v___x_208_);
lean_ctor_set(v___x_332_, 1, v___x_330_);
v___x_333_ = l_Lean_Syntax_node1(v___x_208_, v___x_331_, v___x_332_);
v___x_334_ = l_Lean_Syntax_node1(v___x_208_, v___x_214_, v___x_333_);
v___x_335_ = l_Lean_Syntax_node1(v___x_208_, v___x_213_, v___x_334_);
v___x_336_ = l_Lean_Syntax_node1(v___x_208_, v___x_212_, v___x_335_);
v___x_337_ = l_Lean_Syntax_node2(v___x_208_, v___x_235_, v___x_237_, v___x_336_);
v___x_338_ = l_Lean_Syntax_node3(v___x_208_, v___x_214_, v___x_329_, v___x_220_, v___x_337_);
v___x_339_ = l_Lean_Syntax_node1(v___x_208_, v___x_213_, v___x_338_);
v___x_340_ = l_Lean_Syntax_node1(v___x_208_, v___x_212_, v___x_339_);
v___x_341_ = l_Lean_Syntax_node2(v___x_208_, v___x_232_, v___x_234_, v___x_340_);
v___x_342_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__75));
v___x_343_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__76));
v___x_344_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_344_, 0, v___x_208_);
lean_ctor_set(v___x_344_, 1, v___x_342_);
v___x_345_ = l_Lean_Syntax_node2(v___x_208_, v___x_343_, v___x_344_, v___x_242_);
lean_inc(v___x_218_);
v___x_346_ = l_Lean_Syntax_node3(v___x_208_, v___x_214_, v___x_218_, v___x_220_, v___x_345_);
v___x_347_ = l_Lean_Syntax_node1(v___x_208_, v___x_213_, v___x_346_);
v___x_348_ = l_Lean_Syntax_node1(v___x_208_, v___x_212_, v___x_347_);
v___x_349_ = l_Lean_Syntax_node2(v___x_208_, v___x_232_, v___x_234_, v___x_348_);
v___x_350_ = lean_unsigned_to_nat(12u);
v___x_351_ = lean_mk_empty_array_with_capacity(v___x_350_);
v___x_352_ = lean_array_push(v___x_351_, v___x_218_);
v___x_353_ = lean_array_push(v___x_352_, v___x_220_);
v___x_354_ = lean_array_push(v___x_353_, v___x_231_);
v___x_355_ = lean_array_push(v___x_354_, v___x_220_);
v___x_356_ = lean_array_push(v___x_355_, v___x_276_);
v___x_357_ = lean_array_push(v___x_356_, v___x_220_);
v___x_358_ = lean_array_push(v___x_357_, v___x_321_);
v___x_359_ = lean_array_push(v___x_358_, v___x_220_);
v___x_360_ = lean_array_push(v___x_359_, v___x_341_);
v___x_361_ = lean_array_push(v___x_360_, v___x_220_);
v___x_362_ = lean_array_push(v___x_361_, v___x_349_);
v___x_363_ = lean_array_push(v___x_362_, v___x_220_);
v___x_364_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_364_, 0, v___x_208_);
lean_ctor_set(v___x_364_, 1, v___x_214_);
lean_ctor_set(v___x_364_, 2, v___x_363_);
v___x_365_ = l_Lean_Syntax_node1(v___x_208_, v___x_213_, v___x_364_);
v___x_366_ = l_Lean_Syntax_node1(v___x_208_, v___x_212_, v___x_365_);
v___x_367_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__77));
v___x_368_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_368_, 0, v___x_208_);
lean_ctor_set(v___x_368_, 1, v___x_367_);
v___x_369_ = l_Lean_Syntax_node3(v___x_208_, v___x_209_, v___x_211_, v___x_366_, v___x_368_);
v___x_370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
lean_ctor_set(v___x_370_, 1, v_a_199_);
return v___x_370_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___boxed(lean_object* v_x_371_, lean_object* v_a_372_, lean_object* v_a_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1(v_x_371_, v_a_372_, v_a_373_);
lean_dec_ref(v_a_372_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1(lean_object* v_x_404_, lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
lean_object* v___x_407_; uint8_t v___x_408_; 
v___x_407_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_term_u2713___closed__1));
v___x_408_ = l_Lean_Syntax_isOfKind(v_x_404_, v___x_407_);
if (v___x_408_ == 0)
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = lean_box(1);
v___x_410_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_410_, 0, v___x_409_);
lean_ctor_set(v___x_410_, 1, v_a_406_);
return v___x_410_;
}
else
{
lean_object* v_ref_411_; uint8_t v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v_ref_411_ = lean_ctor_get(v_a_405_, 5);
v___x_412_ = 0;
v___x_413_ = l_Lean_SourceInfo_fromRef(v_ref_411_, v___x_412_);
v___x_414_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__1));
v___x_415_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__2));
lean_inc_n(v___x_413_, 12);
v___x_416_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_413_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
v___x_417_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__7));
v___x_418_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__9));
v___x_419_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__tacticTree__tac__1___closed__11));
v___x_420_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__3));
v___x_421_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__4));
v___x_422_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_413_);
lean_ctor_set(v___x_422_, 1, v___x_420_);
v___x_423_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___closed__5));
v___x_424_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_424_, 0, v___x_413_);
lean_ctor_set(v___x_424_, 1, v___x_423_);
v___x_425_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__5));
v___x_426_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_tacticTree__tac___closed__6));
v___x_427_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_427_, 0, v___x_413_);
lean_ctor_set(v___x_427_, 1, v___x_426_);
v___x_428_ = l_Lean_Syntax_node1(v___x_413_, v___x_425_, v___x_427_);
v___x_429_ = l_Lean_Syntax_node1(v___x_413_, v___x_419_, v___x_428_);
v___x_430_ = l_Lean_Syntax_node1(v___x_413_, v___x_418_, v___x_429_);
v___x_431_ = l_Lean_Syntax_node1(v___x_413_, v___x_417_, v___x_430_);
v___x_432_ = l_Lean_Syntax_node3(v___x_413_, v___x_421_, v___x_422_, v___x_424_, v___x_431_);
v___x_433_ = l_Lean_Syntax_node1(v___x_413_, v___x_419_, v___x_432_);
v___x_434_ = l_Lean_Syntax_node1(v___x_413_, v___x_418_, v___x_433_);
v___x_435_ = l_Lean_Syntax_node1(v___x_413_, v___x_417_, v___x_434_);
v___x_436_ = l_Lean_Syntax_node2(v___x_413_, v___x_414_, v___x_416_, v___x_435_);
v___x_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_437_, 0, v___x_436_);
lean_ctor_set(v___x_437_, 1, v_a_406_);
return v___x_437_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1___boxed(lean_object* v_x_438_, lean_object* v_a_439_, lean_object* v_a_440_){
_start:
{
lean_object* v_res_441_; 
v_res_441_ = l_Std_DTreeMap_Internal_Impl___aux__Std__Data__DTreeMap__Internal__Balancing______macroRules__Std__DTreeMap__Internal__Impl__term_u2713__1(v_x_438_, v_a_439_, v_a_440_);
lean_dec_ref(v_a_439_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceL___redArg(lean_object* v_k_442_, lean_object* v_v_443_, lean_object* v_l_444_, lean_object* v_r_445_){
_start:
{
if (!lean_is_scalar(v_r_445_))
{
if (!lean_is_scalar(v_l_444_))
{
lean_object* v_size_446_; lean_object* v_size_447_; lean_object* v_k_448_; lean_object* v_v_449_; lean_object* v_l_450_; lean_object* v_r_451_; lean_object* v___x_452_; lean_object* v___x_453_; uint8_t v___x_454_; 
v_size_446_ = lean_ctor_get(v_r_445_, 0);
v_size_447_ = lean_ctor_get(v_l_444_, 0);
v_k_448_ = lean_ctor_get(v_l_444_, 1);
v_v_449_ = lean_ctor_get(v_l_444_, 2);
v_l_450_ = lean_ctor_get(v_l_444_, 3);
v_r_451_ = lean_ctor_get(v_l_444_, 4);
lean_inc(v_r_451_);
v___x_452_ = lean_unsigned_to_nat(3u);
v___x_453_ = lean_nat_mul(v___x_452_, v_size_446_);
v___x_454_ = lean_nat_dec_lt(v___x_453_, v_size_447_);
lean_dec(v___x_453_);
if (v___x_454_ == 0)
{
lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
lean_dec(v_r_451_);
v___x_455_ = lean_unsigned_to_nat(1u);
v___x_456_ = lean_nat_add(v___x_455_, v_size_447_);
v___x_457_ = lean_nat_add(v___x_456_, v_size_446_);
lean_dec(v___x_456_);
v___x_458_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_458_, 0, v___x_457_);
lean_ctor_set(v___x_458_, 1, v_k_442_);
lean_ctor_set(v___x_458_, 2, v_v_443_);
lean_ctor_set(v___x_458_, 3, v_l_444_);
lean_ctor_set(v___x_458_, 4, v_r_445_);
return v___x_458_;
}
else
{
lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_513_; 
lean_inc(v_l_450_);
lean_inc(v_v_449_);
lean_inc(v_k_448_);
lean_inc(v_size_447_);
v_isSharedCheck_513_ = !lean_is_exclusive(v_l_444_);
if (v_isSharedCheck_513_ == 0)
{
lean_object* v_unused_514_; lean_object* v_unused_515_; lean_object* v_unused_516_; lean_object* v_unused_517_; lean_object* v_unused_518_; 
v_unused_514_ = lean_ctor_get(v_l_444_, 4);
lean_dec(v_unused_514_);
v_unused_515_ = lean_ctor_get(v_l_444_, 3);
lean_dec(v_unused_515_);
v_unused_516_ = lean_ctor_get(v_l_444_, 2);
lean_dec(v_unused_516_);
v_unused_517_ = lean_ctor_get(v_l_444_, 1);
lean_dec(v_unused_517_);
v_unused_518_ = lean_ctor_get(v_l_444_, 0);
lean_dec(v_unused_518_);
v___x_460_ = v_l_444_;
v_isShared_461_ = v_isSharedCheck_513_;
goto v_resetjp_459_;
}
else
{
lean_dec(v_l_444_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_513_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v_size_462_; lean_object* v_size_463_; lean_object* v_k_464_; lean_object* v_v_465_; lean_object* v_l_466_; lean_object* v_r_467_; lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v___x_470_; 
v_size_462_ = lean_ctor_get(v_l_450_, 0);
v_size_463_ = lean_ctor_get(v_r_451_, 0);
v_k_464_ = lean_ctor_get(v_r_451_, 1);
v_v_465_ = lean_ctor_get(v_r_451_, 2);
v_l_466_ = lean_ctor_get(v_r_451_, 3);
v_r_467_ = lean_ctor_get(v_r_451_, 4);
v___x_468_ = lean_unsigned_to_nat(2u);
v___x_469_ = lean_nat_mul(v___x_468_, v_size_462_);
v___x_470_ = lean_nat_dec_lt(v_size_463_, v___x_469_);
lean_dec(v___x_469_);
if (v___x_470_ == 0)
{
lean_object* v___x_472_; uint8_t v_isShared_473_; uint8_t v_isSharedCheck_498_; 
lean_inc(v_r_467_);
lean_inc(v_l_466_);
lean_inc(v_v_465_);
lean_inc(v_k_464_);
v_isSharedCheck_498_ = !lean_is_exclusive(v_r_451_);
if (v_isSharedCheck_498_ == 0)
{
lean_object* v_unused_499_; lean_object* v_unused_500_; lean_object* v_unused_501_; lean_object* v_unused_502_; lean_object* v_unused_503_; 
v_unused_499_ = lean_ctor_get(v_r_451_, 4);
lean_dec(v_unused_499_);
v_unused_500_ = lean_ctor_get(v_r_451_, 3);
lean_dec(v_unused_500_);
v_unused_501_ = lean_ctor_get(v_r_451_, 2);
lean_dec(v_unused_501_);
v_unused_502_ = lean_ctor_get(v_r_451_, 1);
lean_dec(v_unused_502_);
v_unused_503_ = lean_ctor_get(v_r_451_, 0);
lean_dec(v_unused_503_);
v___x_472_ = v_r_451_;
v_isShared_473_ = v_isSharedCheck_498_;
goto v_resetjp_471_;
}
else
{
lean_dec(v_r_451_);
v___x_472_ = lean_box(0);
v_isShared_473_ = v_isSharedCheck_498_;
goto v_resetjp_471_;
}
v_resetjp_471_:
{
lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___y_478_; lean_object* v___y_479_; lean_object* v___y_480_; lean_object* v___x_488_; lean_object* v___y_490_; 
v___x_474_ = lean_unsigned_to_nat(1u);
v___x_475_ = lean_nat_add(v___x_474_, v_size_447_);
lean_dec(v_size_447_);
v___x_476_ = lean_nat_add(v___x_475_, v_size_446_);
lean_dec(v___x_475_);
v___x_488_ = lean_nat_add(v___x_474_, v_size_462_);
if (!lean_is_scalar(v_l_466_))
{
lean_object* v_size_496_; 
v_size_496_ = lean_ctor_get(v_l_466_, 0);
lean_inc(v_size_496_);
v___y_490_ = v_size_496_;
goto v___jp_489_;
}
else
{
lean_object* v___x_497_; 
v___x_497_ = lean_unsigned_to_nat(0u);
v___y_490_ = v___x_497_;
goto v___jp_489_;
}
v___jp_477_:
{
lean_object* v___x_481_; lean_object* v___x_483_; 
v___x_481_ = lean_nat_add(v___y_478_, v___y_480_);
lean_dec(v___y_480_);
lean_dec(v___y_478_);
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 4, v_r_445_);
lean_ctor_set(v___x_472_, 3, v_r_467_);
lean_ctor_set(v___x_472_, 2, v_v_443_);
lean_ctor_set(v___x_472_, 1, v_k_442_);
lean_ctor_set(v___x_472_, 0, v___x_481_);
v___x_483_ = v___x_472_;
goto v_reusejp_482_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v___x_481_);
lean_ctor_set(v_reuseFailAlloc_487_, 1, v_k_442_);
lean_ctor_set(v_reuseFailAlloc_487_, 2, v_v_443_);
lean_ctor_set(v_reuseFailAlloc_487_, 3, v_r_467_);
lean_ctor_set(v_reuseFailAlloc_487_, 4, v_r_445_);
v___x_483_ = v_reuseFailAlloc_487_;
goto v_reusejp_482_;
}
v_reusejp_482_:
{
lean_object* v___x_485_; 
if (v_isShared_461_ == 0)
{
lean_ctor_set(v___x_460_, 4, v___x_483_);
lean_ctor_set(v___x_460_, 3, v___y_479_);
lean_ctor_set(v___x_460_, 2, v_v_465_);
lean_ctor_set(v___x_460_, 1, v_k_464_);
lean_ctor_set(v___x_460_, 0, v___x_476_);
v___x_485_ = v___x_460_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_476_);
lean_ctor_set(v_reuseFailAlloc_486_, 1, v_k_464_);
lean_ctor_set(v_reuseFailAlloc_486_, 2, v_v_465_);
lean_ctor_set(v_reuseFailAlloc_486_, 3, v___y_479_);
lean_ctor_set(v_reuseFailAlloc_486_, 4, v___x_483_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
return v___x_485_;
}
}
}
v___jp_489_:
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_491_ = lean_nat_add(v___x_488_, v___y_490_);
lean_dec(v___y_490_);
lean_dec(v___x_488_);
v___x_492_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_492_, 0, v___x_491_);
lean_ctor_set(v___x_492_, 1, v_k_448_);
lean_ctor_set(v___x_492_, 2, v_v_449_);
lean_ctor_set(v___x_492_, 3, v_l_450_);
lean_ctor_set(v___x_492_, 4, v_l_466_);
v___x_493_ = lean_nat_add(v___x_474_, v_size_446_);
if (!lean_is_scalar(v_r_467_))
{
lean_object* v_size_494_; 
v_size_494_ = lean_ctor_get(v_r_467_, 0);
lean_inc(v_size_494_);
v___y_478_ = v___x_493_;
v___y_479_ = v___x_492_;
v___y_480_ = v_size_494_;
goto v___jp_477_;
}
else
{
lean_object* v___x_495_; 
v___x_495_ = lean_unsigned_to_nat(0u);
v___y_478_ = v___x_493_;
v___y_479_ = v___x_492_;
v___y_480_ = v___x_495_;
goto v___jp_477_;
}
}
}
}
else
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_510_; 
v___x_504_ = lean_unsigned_to_nat(1u);
v___x_505_ = lean_nat_add(v___x_504_, v_size_447_);
lean_dec(v_size_447_);
v___x_506_ = lean_nat_add(v___x_505_, v_size_446_);
lean_dec(v___x_505_);
v___x_507_ = lean_nat_add(v___x_504_, v_size_446_);
v___x_508_ = lean_nat_add(v___x_507_, v_size_463_);
lean_dec(v___x_507_);
if (v_isShared_461_ == 0)
{
lean_ctor_set(v___x_460_, 4, v_r_445_);
lean_ctor_set(v___x_460_, 3, v_r_451_);
lean_ctor_set(v___x_460_, 2, v_v_443_);
lean_ctor_set(v___x_460_, 1, v_k_442_);
lean_ctor_set(v___x_460_, 0, v___x_508_);
v___x_510_ = v___x_460_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_512_, 1, v_k_442_);
lean_ctor_set(v_reuseFailAlloc_512_, 2, v_v_443_);
lean_ctor_set(v_reuseFailAlloc_512_, 3, v_r_451_);
lean_ctor_set(v_reuseFailAlloc_512_, 4, v_r_445_);
v___x_510_ = v_reuseFailAlloc_512_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_511_; 
v___x_511_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_511_, 0, v___x_506_);
lean_ctor_set(v___x_511_, 1, v_k_448_);
lean_ctor_set(v___x_511_, 2, v_v_449_);
lean_ctor_set(v___x_511_, 3, v_l_450_);
lean_ctor_set(v___x_511_, 4, v___x_510_);
return v___x_511_;
}
}
}
}
}
else
{
lean_object* v_size_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; 
v_size_519_ = lean_ctor_get(v_r_445_, 0);
v___x_520_ = lean_unsigned_to_nat(1u);
v___x_521_ = lean_nat_add(v___x_520_, v_size_519_);
v___x_522_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_522_, 0, v___x_521_);
lean_ctor_set(v___x_522_, 1, v_k_442_);
lean_ctor_set(v___x_522_, 2, v_v_443_);
lean_ctor_set(v___x_522_, 3, v_l_444_);
lean_ctor_set(v___x_522_, 4, v_r_445_);
return v___x_522_;
}
}
else
{
if (!lean_is_scalar(v_l_444_))
{
lean_object* v_l_523_; 
v_l_523_ = lean_ctor_get(v_l_444_, 3);
if (!lean_is_scalar(v_l_523_))
{
lean_object* v_r_524_; lean_object* v_k_525_; lean_object* v_v_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_536_; 
lean_inc_ref(v_l_523_);
v_r_524_ = lean_ctor_get(v_l_444_, 4);
v_k_525_ = lean_ctor_get(v_l_444_, 1);
v_v_526_ = lean_ctor_get(v_l_444_, 2);
v_isSharedCheck_536_ = !lean_is_exclusive(v_l_444_);
if (v_isSharedCheck_536_ == 0)
{
lean_object* v_unused_537_; lean_object* v_unused_538_; 
v_unused_537_ = lean_ctor_get(v_l_444_, 3);
lean_dec(v_unused_537_);
v_unused_538_ = lean_ctor_get(v_l_444_, 0);
lean_dec(v_unused_538_);
v___x_528_ = v_l_444_;
v_isShared_529_ = v_isSharedCheck_536_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_r_524_);
lean_inc(v_v_526_);
lean_inc(v_k_525_);
lean_dec(v_l_444_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_536_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_533_; 
v___x_530_ = lean_unsigned_to_nat(3u);
v___x_531_ = lean_unsigned_to_nat(1u);
lean_inc(v_r_524_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 3, v_r_524_);
lean_ctor_set(v___x_528_, 2, v_v_443_);
lean_ctor_set(v___x_528_, 1, v_k_442_);
lean_ctor_set(v___x_528_, 0, v___x_531_);
v___x_533_ = v___x_528_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v___x_531_);
lean_ctor_set(v_reuseFailAlloc_535_, 1, v_k_442_);
lean_ctor_set(v_reuseFailAlloc_535_, 2, v_v_443_);
lean_ctor_set(v_reuseFailAlloc_535_, 3, v_r_524_);
lean_ctor_set(v_reuseFailAlloc_535_, 4, v_r_524_);
v___x_533_ = v_reuseFailAlloc_535_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
lean_object* v___x_534_; 
v___x_534_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_534_, 0, v___x_530_);
lean_ctor_set(v___x_534_, 1, v_k_525_);
lean_ctor_set(v___x_534_, 2, v_v_526_);
lean_ctor_set(v___x_534_, 3, v_l_523_);
lean_ctor_set(v___x_534_, 4, v___x_533_);
return v___x_534_;
}
}
}
else
{
lean_object* v_r_539_; 
v_r_539_ = lean_ctor_get(v_l_444_, 4);
lean_inc(v_r_539_);
if (!lean_is_scalar(v_r_539_))
{
lean_object* v_k_540_; lean_object* v_v_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_563_; 
lean_inc(v_l_523_);
v_k_540_ = lean_ctor_get(v_l_444_, 1);
v_v_541_ = lean_ctor_get(v_l_444_, 2);
v_isSharedCheck_563_ = !lean_is_exclusive(v_l_444_);
if (v_isSharedCheck_563_ == 0)
{
lean_object* v_unused_564_; lean_object* v_unused_565_; lean_object* v_unused_566_; 
v_unused_564_ = lean_ctor_get(v_l_444_, 4);
lean_dec(v_unused_564_);
v_unused_565_ = lean_ctor_get(v_l_444_, 3);
lean_dec(v_unused_565_);
v_unused_566_ = lean_ctor_get(v_l_444_, 0);
lean_dec(v_unused_566_);
v___x_543_ = v_l_444_;
v_isShared_544_ = v_isSharedCheck_563_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_v_541_);
lean_inc(v_k_540_);
lean_dec(v_l_444_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_563_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v_k_545_; lean_object* v_v_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_559_; 
v_k_545_ = lean_ctor_get(v_r_539_, 1);
v_v_546_ = lean_ctor_get(v_r_539_, 2);
v_isSharedCheck_559_ = !lean_is_exclusive(v_r_539_);
if (v_isSharedCheck_559_ == 0)
{
lean_object* v_unused_560_; lean_object* v_unused_561_; lean_object* v_unused_562_; 
v_unused_560_ = lean_ctor_get(v_r_539_, 4);
lean_dec(v_unused_560_);
v_unused_561_ = lean_ctor_get(v_r_539_, 3);
lean_dec(v_unused_561_);
v_unused_562_ = lean_ctor_get(v_r_539_, 0);
lean_dec(v_unused_562_);
v___x_548_ = v_r_539_;
v_isShared_549_ = v_isSharedCheck_559_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_v_546_);
lean_inc(v_k_545_);
lean_dec(v_r_539_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_559_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_553_; 
v___x_550_ = lean_unsigned_to_nat(3u);
v___x_551_ = lean_unsigned_to_nat(1u);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 4, v_l_523_);
lean_ctor_set(v___x_548_, 3, v_l_523_);
lean_ctor_set(v___x_548_, 2, v_v_541_);
lean_ctor_set(v___x_548_, 1, v_k_540_);
lean_ctor_set(v___x_548_, 0, v___x_551_);
v___x_553_ = v___x_548_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v___x_551_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v_k_540_);
lean_ctor_set(v_reuseFailAlloc_558_, 2, v_v_541_);
lean_ctor_set(v_reuseFailAlloc_558_, 3, v_l_523_);
lean_ctor_set(v_reuseFailAlloc_558_, 4, v_l_523_);
v___x_553_ = v_reuseFailAlloc_558_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
lean_object* v___x_555_; 
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 4, v_l_523_);
lean_ctor_set(v___x_543_, 2, v_v_443_);
lean_ctor_set(v___x_543_, 1, v_k_442_);
lean_ctor_set(v___x_543_, 0, v___x_551_);
v___x_555_ = v___x_543_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v___x_551_);
lean_ctor_set(v_reuseFailAlloc_557_, 1, v_k_442_);
lean_ctor_set(v_reuseFailAlloc_557_, 2, v_v_443_);
lean_ctor_set(v_reuseFailAlloc_557_, 3, v_l_523_);
lean_ctor_set(v_reuseFailAlloc_557_, 4, v_l_523_);
v___x_555_ = v_reuseFailAlloc_557_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
lean_object* v___x_556_; 
v___x_556_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_556_, 0, v___x_550_);
lean_ctor_set(v___x_556_, 1, v_k_545_);
lean_ctor_set(v___x_556_, 2, v_v_546_);
lean_ctor_set(v___x_556_, 3, v___x_553_);
lean_ctor_set(v___x_556_, 4, v___x_555_);
return v___x_556_;
}
}
}
}
}
else
{
lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_567_ = lean_unsigned_to_nat(2u);
v___x_568_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
lean_ctor_set(v___x_568_, 1, v_k_442_);
lean_ctor_set(v___x_568_, 2, v_v_443_);
lean_ctor_set(v___x_568_, 3, v_l_444_);
lean_ctor_set(v___x_568_, 4, v_r_539_);
return v___x_568_;
}
}
}
else
{
lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_569_ = lean_unsigned_to_nat(1u);
v___x_570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
lean_ctor_set(v___x_570_, 1, v_k_442_);
lean_ctor_set(v___x_570_, 2, v_v_443_);
lean_ctor_set(v___x_570_, 3, v_l_444_);
lean_ctor_set(v___x_570_, 4, v_l_444_);
return v___x_570_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceL(lean_object* v_00_u03b1_571_, lean_object* v_00_u03b2_572_, lean_object* v_k_573_, lean_object* v_v_574_, lean_object* v_l_575_, lean_object* v_r_576_, lean_object* v_hlb_577_, lean_object* v_hrb_578_, lean_object* v_hlr_579_){
_start:
{
if (!lean_is_scalar(v_r_576_))
{
if (!lean_is_scalar(v_l_575_))
{
lean_object* v_size_580_; lean_object* v_size_581_; lean_object* v_k_582_; lean_object* v_v_583_; lean_object* v_l_584_; lean_object* v_r_585_; lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v___x_588_; 
v_size_580_ = lean_ctor_get(v_r_576_, 0);
v_size_581_ = lean_ctor_get(v_l_575_, 0);
v_k_582_ = lean_ctor_get(v_l_575_, 1);
v_v_583_ = lean_ctor_get(v_l_575_, 2);
v_l_584_ = lean_ctor_get(v_l_575_, 3);
v_r_585_ = lean_ctor_get(v_l_575_, 4);
lean_inc(v_r_585_);
v___x_586_ = lean_unsigned_to_nat(3u);
v___x_587_ = lean_nat_mul(v___x_586_, v_size_580_);
v___x_588_ = lean_nat_dec_lt(v___x_587_, v_size_581_);
lean_dec(v___x_587_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
lean_dec(v_r_585_);
v___x_589_ = lean_unsigned_to_nat(1u);
v___x_590_ = lean_nat_add(v___x_589_, v_size_581_);
v___x_591_ = lean_nat_add(v___x_590_, v_size_580_);
lean_dec(v___x_590_);
v___x_592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_592_, 0, v___x_591_);
lean_ctor_set(v___x_592_, 1, v_k_573_);
lean_ctor_set(v___x_592_, 2, v_v_574_);
lean_ctor_set(v___x_592_, 3, v_l_575_);
lean_ctor_set(v___x_592_, 4, v_r_576_);
return v___x_592_;
}
else
{
lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_647_; 
lean_inc(v_l_584_);
lean_inc(v_v_583_);
lean_inc(v_k_582_);
lean_inc(v_size_581_);
v_isSharedCheck_647_ = !lean_is_exclusive(v_l_575_);
if (v_isSharedCheck_647_ == 0)
{
lean_object* v_unused_648_; lean_object* v_unused_649_; lean_object* v_unused_650_; lean_object* v_unused_651_; lean_object* v_unused_652_; 
v_unused_648_ = lean_ctor_get(v_l_575_, 4);
lean_dec(v_unused_648_);
v_unused_649_ = lean_ctor_get(v_l_575_, 3);
lean_dec(v_unused_649_);
v_unused_650_ = lean_ctor_get(v_l_575_, 2);
lean_dec(v_unused_650_);
v_unused_651_ = lean_ctor_get(v_l_575_, 1);
lean_dec(v_unused_651_);
v_unused_652_ = lean_ctor_get(v_l_575_, 0);
lean_dec(v_unused_652_);
v___x_594_ = v_l_575_;
v_isShared_595_ = v_isSharedCheck_647_;
goto v_resetjp_593_;
}
else
{
lean_dec(v_l_575_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_647_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
lean_object* v_size_596_; lean_object* v_size_597_; lean_object* v_k_598_; lean_object* v_v_599_; lean_object* v_l_600_; lean_object* v_r_601_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v_size_596_ = lean_ctor_get(v_l_584_, 0);
v_size_597_ = lean_ctor_get(v_r_585_, 0);
v_k_598_ = lean_ctor_get(v_r_585_, 1);
v_v_599_ = lean_ctor_get(v_r_585_, 2);
v_l_600_ = lean_ctor_get(v_r_585_, 3);
v_r_601_ = lean_ctor_get(v_r_585_, 4);
v___x_602_ = lean_unsigned_to_nat(2u);
v___x_603_ = lean_nat_mul(v___x_602_, v_size_596_);
v___x_604_ = lean_nat_dec_lt(v_size_597_, v___x_603_);
lean_dec(v___x_603_);
if (v___x_604_ == 0)
{
lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_632_; 
lean_inc(v_r_601_);
lean_inc(v_l_600_);
lean_inc(v_v_599_);
lean_inc(v_k_598_);
v_isSharedCheck_632_ = !lean_is_exclusive(v_r_585_);
if (v_isSharedCheck_632_ == 0)
{
lean_object* v_unused_633_; lean_object* v_unused_634_; lean_object* v_unused_635_; lean_object* v_unused_636_; lean_object* v_unused_637_; 
v_unused_633_ = lean_ctor_get(v_r_585_, 4);
lean_dec(v_unused_633_);
v_unused_634_ = lean_ctor_get(v_r_585_, 3);
lean_dec(v_unused_634_);
v_unused_635_ = lean_ctor_get(v_r_585_, 2);
lean_dec(v_unused_635_);
v_unused_636_ = lean_ctor_get(v_r_585_, 1);
lean_dec(v_unused_636_);
v_unused_637_ = lean_ctor_get(v_r_585_, 0);
lean_dec(v_unused_637_);
v___x_606_ = v_r_585_;
v_isShared_607_ = v_isSharedCheck_632_;
goto v_resetjp_605_;
}
else
{
lean_dec(v_r_585_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_632_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___x_622_; lean_object* v___y_624_; 
v___x_608_ = lean_unsigned_to_nat(1u);
v___x_609_ = lean_nat_add(v___x_608_, v_size_581_);
lean_dec(v_size_581_);
v___x_610_ = lean_nat_add(v___x_609_, v_size_580_);
lean_dec(v___x_609_);
v___x_622_ = lean_nat_add(v___x_608_, v_size_596_);
if (!lean_is_scalar(v_l_600_))
{
lean_object* v_size_630_; 
v_size_630_ = lean_ctor_get(v_l_600_, 0);
lean_inc(v_size_630_);
v___y_624_ = v_size_630_;
goto v___jp_623_;
}
else
{
lean_object* v___x_631_; 
v___x_631_ = lean_unsigned_to_nat(0u);
v___y_624_ = v___x_631_;
goto v___jp_623_;
}
v___jp_611_:
{
lean_object* v___x_615_; lean_object* v___x_617_; 
v___x_615_ = lean_nat_add(v___y_612_, v___y_614_);
lean_dec(v___y_614_);
lean_dec(v___y_612_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_r_576_);
lean_ctor_set(v___x_606_, 3, v_r_601_);
lean_ctor_set(v___x_606_, 2, v_v_574_);
lean_ctor_set(v___x_606_, 1, v_k_573_);
lean_ctor_set(v___x_606_, 0, v___x_615_);
v___x_617_ = v___x_606_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_615_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_k_573_);
lean_ctor_set(v_reuseFailAlloc_621_, 2, v_v_574_);
lean_ctor_set(v_reuseFailAlloc_621_, 3, v_r_601_);
lean_ctor_set(v_reuseFailAlloc_621_, 4, v_r_576_);
v___x_617_ = v_reuseFailAlloc_621_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
lean_object* v___x_619_; 
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 4, v___x_617_);
lean_ctor_set(v___x_594_, 3, v___y_613_);
lean_ctor_set(v___x_594_, 2, v_v_599_);
lean_ctor_set(v___x_594_, 1, v_k_598_);
lean_ctor_set(v___x_594_, 0, v___x_610_);
v___x_619_ = v___x_594_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_620_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_620_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_620_, 3, v___y_613_);
lean_ctor_set(v_reuseFailAlloc_620_, 4, v___x_617_);
v___x_619_ = v_reuseFailAlloc_620_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
return v___x_619_;
}
}
}
v___jp_623_:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; 
v___x_625_ = lean_nat_add(v___x_622_, v___y_624_);
lean_dec(v___y_624_);
lean_dec(v___x_622_);
v___x_626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_626_, 0, v___x_625_);
lean_ctor_set(v___x_626_, 1, v_k_582_);
lean_ctor_set(v___x_626_, 2, v_v_583_);
lean_ctor_set(v___x_626_, 3, v_l_584_);
lean_ctor_set(v___x_626_, 4, v_l_600_);
v___x_627_ = lean_nat_add(v___x_608_, v_size_580_);
if (!lean_is_scalar(v_r_601_))
{
lean_object* v_size_628_; 
v_size_628_ = lean_ctor_get(v_r_601_, 0);
lean_inc(v_size_628_);
v___y_612_ = v___x_627_;
v___y_613_ = v___x_626_;
v___y_614_ = v_size_628_;
goto v___jp_611_;
}
else
{
lean_object* v___x_629_; 
v___x_629_ = lean_unsigned_to_nat(0u);
v___y_612_ = v___x_627_;
v___y_613_ = v___x_626_;
v___y_614_ = v___x_629_;
goto v___jp_611_;
}
}
}
}
else
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_644_; 
v___x_638_ = lean_unsigned_to_nat(1u);
v___x_639_ = lean_nat_add(v___x_638_, v_size_581_);
lean_dec(v_size_581_);
v___x_640_ = lean_nat_add(v___x_639_, v_size_580_);
lean_dec(v___x_639_);
v___x_641_ = lean_nat_add(v___x_638_, v_size_580_);
v___x_642_ = lean_nat_add(v___x_641_, v_size_597_);
lean_dec(v___x_641_);
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 4, v_r_576_);
lean_ctor_set(v___x_594_, 3, v_r_585_);
lean_ctor_set(v___x_594_, 2, v_v_574_);
lean_ctor_set(v___x_594_, 1, v_k_573_);
lean_ctor_set(v___x_594_, 0, v___x_642_);
v___x_644_ = v___x_594_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v_k_573_);
lean_ctor_set(v_reuseFailAlloc_646_, 2, v_v_574_);
lean_ctor_set(v_reuseFailAlloc_646_, 3, v_r_585_);
lean_ctor_set(v_reuseFailAlloc_646_, 4, v_r_576_);
v___x_644_ = v_reuseFailAlloc_646_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
lean_object* v___x_645_; 
v___x_645_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_645_, 0, v___x_640_);
lean_ctor_set(v___x_645_, 1, v_k_582_);
lean_ctor_set(v___x_645_, 2, v_v_583_);
lean_ctor_set(v___x_645_, 3, v_l_584_);
lean_ctor_set(v___x_645_, 4, v___x_644_);
return v___x_645_;
}
}
}
}
}
else
{
lean_object* v_size_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; 
v_size_653_ = lean_ctor_get(v_r_576_, 0);
v___x_654_ = lean_unsigned_to_nat(1u);
v___x_655_ = lean_nat_add(v___x_654_, v_size_653_);
v___x_656_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_656_, 0, v___x_655_);
lean_ctor_set(v___x_656_, 1, v_k_573_);
lean_ctor_set(v___x_656_, 2, v_v_574_);
lean_ctor_set(v___x_656_, 3, v_l_575_);
lean_ctor_set(v___x_656_, 4, v_r_576_);
return v___x_656_;
}
}
else
{
if (!lean_is_scalar(v_l_575_))
{
lean_object* v_l_657_; 
v_l_657_ = lean_ctor_get(v_l_575_, 3);
if (!lean_is_scalar(v_l_657_))
{
lean_object* v_r_658_; lean_object* v_k_659_; lean_object* v_v_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_670_; 
lean_inc_ref(v_l_657_);
v_r_658_ = lean_ctor_get(v_l_575_, 4);
v_k_659_ = lean_ctor_get(v_l_575_, 1);
v_v_660_ = lean_ctor_get(v_l_575_, 2);
v_isSharedCheck_670_ = !lean_is_exclusive(v_l_575_);
if (v_isSharedCheck_670_ == 0)
{
lean_object* v_unused_671_; lean_object* v_unused_672_; 
v_unused_671_ = lean_ctor_get(v_l_575_, 3);
lean_dec(v_unused_671_);
v_unused_672_ = lean_ctor_get(v_l_575_, 0);
lean_dec(v_unused_672_);
v___x_662_ = v_l_575_;
v_isShared_663_ = v_isSharedCheck_670_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_r_658_);
lean_inc(v_v_660_);
lean_inc(v_k_659_);
lean_dec(v_l_575_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_670_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_667_; 
v___x_664_ = lean_unsigned_to_nat(3u);
v___x_665_ = lean_unsigned_to_nat(1u);
lean_inc(v_r_658_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 3, v_r_658_);
lean_ctor_set(v___x_662_, 2, v_v_574_);
lean_ctor_set(v___x_662_, 1, v_k_573_);
lean_ctor_set(v___x_662_, 0, v___x_665_);
v___x_667_ = v___x_662_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v___x_665_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_k_573_);
lean_ctor_set(v_reuseFailAlloc_669_, 2, v_v_574_);
lean_ctor_set(v_reuseFailAlloc_669_, 3, v_r_658_);
lean_ctor_set(v_reuseFailAlloc_669_, 4, v_r_658_);
v___x_667_ = v_reuseFailAlloc_669_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
lean_object* v___x_668_; 
v___x_668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_668_, 0, v___x_664_);
lean_ctor_set(v___x_668_, 1, v_k_659_);
lean_ctor_set(v___x_668_, 2, v_v_660_);
lean_ctor_set(v___x_668_, 3, v_l_657_);
lean_ctor_set(v___x_668_, 4, v___x_667_);
return v___x_668_;
}
}
}
else
{
lean_object* v_r_673_; 
v_r_673_ = lean_ctor_get(v_l_575_, 4);
lean_inc(v_r_673_);
if (!lean_is_scalar(v_r_673_))
{
lean_object* v_k_674_; lean_object* v_v_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_697_; 
lean_inc(v_l_657_);
v_k_674_ = lean_ctor_get(v_l_575_, 1);
v_v_675_ = lean_ctor_get(v_l_575_, 2);
v_isSharedCheck_697_ = !lean_is_exclusive(v_l_575_);
if (v_isSharedCheck_697_ == 0)
{
lean_object* v_unused_698_; lean_object* v_unused_699_; lean_object* v_unused_700_; 
v_unused_698_ = lean_ctor_get(v_l_575_, 4);
lean_dec(v_unused_698_);
v_unused_699_ = lean_ctor_get(v_l_575_, 3);
lean_dec(v_unused_699_);
v_unused_700_ = lean_ctor_get(v_l_575_, 0);
lean_dec(v_unused_700_);
v___x_677_ = v_l_575_;
v_isShared_678_ = v_isSharedCheck_697_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_v_675_);
lean_inc(v_k_674_);
lean_dec(v_l_575_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_697_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v_k_679_; lean_object* v_v_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_693_; 
v_k_679_ = lean_ctor_get(v_r_673_, 1);
v_v_680_ = lean_ctor_get(v_r_673_, 2);
v_isSharedCheck_693_ = !lean_is_exclusive(v_r_673_);
if (v_isSharedCheck_693_ == 0)
{
lean_object* v_unused_694_; lean_object* v_unused_695_; lean_object* v_unused_696_; 
v_unused_694_ = lean_ctor_get(v_r_673_, 4);
lean_dec(v_unused_694_);
v_unused_695_ = lean_ctor_get(v_r_673_, 3);
lean_dec(v_unused_695_);
v_unused_696_ = lean_ctor_get(v_r_673_, 0);
lean_dec(v_unused_696_);
v___x_682_ = v_r_673_;
v_isShared_683_ = v_isSharedCheck_693_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_v_680_);
lean_inc(v_k_679_);
lean_dec(v_r_673_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_693_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_687_; 
v___x_684_ = lean_unsigned_to_nat(3u);
v___x_685_ = lean_unsigned_to_nat(1u);
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 4, v_l_657_);
lean_ctor_set(v___x_682_, 3, v_l_657_);
lean_ctor_set(v___x_682_, 2, v_v_675_);
lean_ctor_set(v___x_682_, 1, v_k_674_);
lean_ctor_set(v___x_682_, 0, v___x_685_);
v___x_687_ = v___x_682_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_685_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_k_674_);
lean_ctor_set(v_reuseFailAlloc_692_, 2, v_v_675_);
lean_ctor_set(v_reuseFailAlloc_692_, 3, v_l_657_);
lean_ctor_set(v_reuseFailAlloc_692_, 4, v_l_657_);
v___x_687_ = v_reuseFailAlloc_692_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
lean_object* v___x_689_; 
if (v_isShared_678_ == 0)
{
lean_ctor_set(v___x_677_, 4, v_l_657_);
lean_ctor_set(v___x_677_, 2, v_v_574_);
lean_ctor_set(v___x_677_, 1, v_k_573_);
lean_ctor_set(v___x_677_, 0, v___x_685_);
v___x_689_ = v___x_677_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_685_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v_k_573_);
lean_ctor_set(v_reuseFailAlloc_691_, 2, v_v_574_);
lean_ctor_set(v_reuseFailAlloc_691_, 3, v_l_657_);
lean_ctor_set(v_reuseFailAlloc_691_, 4, v_l_657_);
v___x_689_ = v_reuseFailAlloc_691_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
lean_object* v___x_690_; 
v___x_690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_690_, 0, v___x_684_);
lean_ctor_set(v___x_690_, 1, v_k_679_);
lean_ctor_set(v___x_690_, 2, v_v_680_);
lean_ctor_set(v___x_690_, 3, v___x_687_);
lean_ctor_set(v___x_690_, 4, v___x_689_);
return v___x_690_;
}
}
}
}
}
else
{
lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_701_ = lean_unsigned_to_nat(2u);
v___x_702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_702_, 0, v___x_701_);
lean_ctor_set(v___x_702_, 1, v_k_573_);
lean_ctor_set(v___x_702_, 2, v_v_574_);
lean_ctor_set(v___x_702_, 3, v_l_575_);
lean_ctor_set(v___x_702_, 4, v_r_673_);
return v___x_702_;
}
}
}
else
{
lean_object* v___x_703_; lean_object* v___x_704_; 
v___x_703_ = lean_unsigned_to_nat(1u);
v___x_704_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_704_, 0, v___x_703_);
lean_ctor_set(v___x_704_, 1, v_k_573_);
lean_ctor_set(v___x_704_, 2, v_v_574_);
lean_ctor_set(v___x_704_, 3, v_l_575_);
lean_ctor_set(v___x_704_, 4, v_l_575_);
return v___x_704_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceLErase___redArg(lean_object* v_k_705_, lean_object* v_v_706_, lean_object* v_l_707_, lean_object* v_r_708_){
_start:
{
if (!lean_is_scalar(v_r_708_))
{
if (!lean_is_scalar(v_l_707_))
{
lean_object* v_size_709_; lean_object* v_size_710_; lean_object* v_k_711_; lean_object* v_v_712_; lean_object* v_l_713_; lean_object* v_r_714_; lean_object* v___x_715_; lean_object* v___x_716_; uint8_t v___x_717_; 
v_size_709_ = lean_ctor_get(v_r_708_, 0);
v_size_710_ = lean_ctor_get(v_l_707_, 0);
v_k_711_ = lean_ctor_get(v_l_707_, 1);
v_v_712_ = lean_ctor_get(v_l_707_, 2);
v_l_713_ = lean_ctor_get(v_l_707_, 3);
v_r_714_ = lean_ctor_get(v_l_707_, 4);
lean_inc(v_r_714_);
v___x_715_ = lean_unsigned_to_nat(3u);
v___x_716_ = lean_nat_mul(v___x_715_, v_size_709_);
v___x_717_ = lean_nat_dec_lt(v___x_716_, v_size_710_);
lean_dec(v___x_716_);
if (v___x_717_ == 0)
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
lean_dec(v_r_714_);
v___x_718_ = lean_unsigned_to_nat(1u);
v___x_719_ = lean_nat_add(v___x_718_, v_size_710_);
v___x_720_ = lean_nat_add(v___x_719_, v_size_709_);
lean_dec(v___x_719_);
v___x_721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_721_, 0, v___x_720_);
lean_ctor_set(v___x_721_, 1, v_k_705_);
lean_ctor_set(v___x_721_, 2, v_v_706_);
lean_ctor_set(v___x_721_, 3, v_l_707_);
lean_ctor_set(v___x_721_, 4, v_r_708_);
return v___x_721_;
}
else
{
lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_776_; 
lean_inc(v_l_713_);
lean_inc(v_v_712_);
lean_inc(v_k_711_);
lean_inc(v_size_710_);
v_isSharedCheck_776_ = !lean_is_exclusive(v_l_707_);
if (v_isSharedCheck_776_ == 0)
{
lean_object* v_unused_777_; lean_object* v_unused_778_; lean_object* v_unused_779_; lean_object* v_unused_780_; lean_object* v_unused_781_; 
v_unused_777_ = lean_ctor_get(v_l_707_, 4);
lean_dec(v_unused_777_);
v_unused_778_ = lean_ctor_get(v_l_707_, 3);
lean_dec(v_unused_778_);
v_unused_779_ = lean_ctor_get(v_l_707_, 2);
lean_dec(v_unused_779_);
v_unused_780_ = lean_ctor_get(v_l_707_, 1);
lean_dec(v_unused_780_);
v_unused_781_ = lean_ctor_get(v_l_707_, 0);
lean_dec(v_unused_781_);
v___x_723_ = v_l_707_;
v_isShared_724_ = v_isSharedCheck_776_;
goto v_resetjp_722_;
}
else
{
lean_dec(v_l_707_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_776_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v_size_725_; lean_object* v_size_726_; lean_object* v_k_727_; lean_object* v_v_728_; lean_object* v_l_729_; lean_object* v_r_730_; lean_object* v___x_731_; lean_object* v___x_732_; uint8_t v___x_733_; 
v_size_725_ = lean_ctor_get(v_l_713_, 0);
v_size_726_ = lean_ctor_get(v_r_714_, 0);
v_k_727_ = lean_ctor_get(v_r_714_, 1);
v_v_728_ = lean_ctor_get(v_r_714_, 2);
v_l_729_ = lean_ctor_get(v_r_714_, 3);
v_r_730_ = lean_ctor_get(v_r_714_, 4);
v___x_731_ = lean_unsigned_to_nat(2u);
v___x_732_ = lean_nat_mul(v___x_731_, v_size_725_);
v___x_733_ = lean_nat_dec_lt(v_size_726_, v___x_732_);
lean_dec(v___x_732_);
if (v___x_733_ == 0)
{
lean_object* v___x_735_; uint8_t v_isShared_736_; uint8_t v_isSharedCheck_761_; 
lean_inc(v_r_730_);
lean_inc(v_l_729_);
lean_inc(v_v_728_);
lean_inc(v_k_727_);
v_isSharedCheck_761_ = !lean_is_exclusive(v_r_714_);
if (v_isSharedCheck_761_ == 0)
{
lean_object* v_unused_762_; lean_object* v_unused_763_; lean_object* v_unused_764_; lean_object* v_unused_765_; lean_object* v_unused_766_; 
v_unused_762_ = lean_ctor_get(v_r_714_, 4);
lean_dec(v_unused_762_);
v_unused_763_ = lean_ctor_get(v_r_714_, 3);
lean_dec(v_unused_763_);
v_unused_764_ = lean_ctor_get(v_r_714_, 2);
lean_dec(v_unused_764_);
v_unused_765_ = lean_ctor_get(v_r_714_, 1);
lean_dec(v_unused_765_);
v_unused_766_ = lean_ctor_get(v_r_714_, 0);
lean_dec(v_unused_766_);
v___x_735_ = v_r_714_;
v_isShared_736_ = v_isSharedCheck_761_;
goto v_resetjp_734_;
}
else
{
lean_dec(v_r_714_);
v___x_735_ = lean_box(0);
v_isShared_736_ = v_isSharedCheck_761_;
goto v_resetjp_734_;
}
v_resetjp_734_:
{
lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___y_741_; lean_object* v___y_742_; lean_object* v___y_743_; lean_object* v___x_751_; lean_object* v___y_753_; 
v___x_737_ = lean_unsigned_to_nat(1u);
v___x_738_ = lean_nat_add(v___x_737_, v_size_710_);
lean_dec(v_size_710_);
v___x_739_ = lean_nat_add(v___x_738_, v_size_709_);
lean_dec(v___x_738_);
v___x_751_ = lean_nat_add(v___x_737_, v_size_725_);
if (!lean_is_scalar(v_l_729_))
{
lean_object* v_size_759_; 
v_size_759_ = lean_ctor_get(v_l_729_, 0);
lean_inc(v_size_759_);
v___y_753_ = v_size_759_;
goto v___jp_752_;
}
else
{
lean_object* v___x_760_; 
v___x_760_ = lean_unsigned_to_nat(0u);
v___y_753_ = v___x_760_;
goto v___jp_752_;
}
v___jp_740_:
{
lean_object* v___x_744_; lean_object* v___x_746_; 
v___x_744_ = lean_nat_add(v___y_741_, v___y_743_);
lean_dec(v___y_743_);
lean_dec(v___y_741_);
if (v_isShared_736_ == 0)
{
lean_ctor_set(v___x_735_, 4, v_r_708_);
lean_ctor_set(v___x_735_, 3, v_r_730_);
lean_ctor_set(v___x_735_, 2, v_v_706_);
lean_ctor_set(v___x_735_, 1, v_k_705_);
lean_ctor_set(v___x_735_, 0, v___x_744_);
v___x_746_ = v___x_735_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_744_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v_k_705_);
lean_ctor_set(v_reuseFailAlloc_750_, 2, v_v_706_);
lean_ctor_set(v_reuseFailAlloc_750_, 3, v_r_730_);
lean_ctor_set(v_reuseFailAlloc_750_, 4, v_r_708_);
v___x_746_ = v_reuseFailAlloc_750_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v___x_748_; 
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 4, v___x_746_);
lean_ctor_set(v___x_723_, 3, v___y_742_);
lean_ctor_set(v___x_723_, 2, v_v_728_);
lean_ctor_set(v___x_723_, 1, v_k_727_);
lean_ctor_set(v___x_723_, 0, v___x_739_);
v___x_748_ = v___x_723_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_739_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_k_727_);
lean_ctor_set(v_reuseFailAlloc_749_, 2, v_v_728_);
lean_ctor_set(v_reuseFailAlloc_749_, 3, v___y_742_);
lean_ctor_set(v_reuseFailAlloc_749_, 4, v___x_746_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
v___jp_752_:
{
lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_754_ = lean_nat_add(v___x_751_, v___y_753_);
lean_dec(v___y_753_);
lean_dec(v___x_751_);
v___x_755_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_755_, 0, v___x_754_);
lean_ctor_set(v___x_755_, 1, v_k_711_);
lean_ctor_set(v___x_755_, 2, v_v_712_);
lean_ctor_set(v___x_755_, 3, v_l_713_);
lean_ctor_set(v___x_755_, 4, v_l_729_);
v___x_756_ = lean_nat_add(v___x_737_, v_size_709_);
if (!lean_is_scalar(v_r_730_))
{
lean_object* v_size_757_; 
v_size_757_ = lean_ctor_get(v_r_730_, 0);
lean_inc(v_size_757_);
v___y_741_ = v___x_756_;
v___y_742_ = v___x_755_;
v___y_743_ = v_size_757_;
goto v___jp_740_;
}
else
{
lean_object* v___x_758_; 
v___x_758_ = lean_unsigned_to_nat(0u);
v___y_741_ = v___x_756_;
v___y_742_ = v___x_755_;
v___y_743_ = v___x_758_;
goto v___jp_740_;
}
}
}
}
else
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_773_; 
v___x_767_ = lean_unsigned_to_nat(1u);
v___x_768_ = lean_nat_add(v___x_767_, v_size_710_);
lean_dec(v_size_710_);
v___x_769_ = lean_nat_add(v___x_768_, v_size_709_);
lean_dec(v___x_768_);
v___x_770_ = lean_nat_add(v___x_767_, v_size_709_);
v___x_771_ = lean_nat_add(v___x_770_, v_size_726_);
lean_dec(v___x_770_);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 4, v_r_708_);
lean_ctor_set(v___x_723_, 3, v_r_714_);
lean_ctor_set(v___x_723_, 2, v_v_706_);
lean_ctor_set(v___x_723_, 1, v_k_705_);
lean_ctor_set(v___x_723_, 0, v___x_771_);
v___x_773_ = v___x_723_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v___x_771_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v_k_705_);
lean_ctor_set(v_reuseFailAlloc_775_, 2, v_v_706_);
lean_ctor_set(v_reuseFailAlloc_775_, 3, v_r_714_);
lean_ctor_set(v_reuseFailAlloc_775_, 4, v_r_708_);
v___x_773_ = v_reuseFailAlloc_775_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
lean_object* v___x_774_; 
v___x_774_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_774_, 0, v___x_769_);
lean_ctor_set(v___x_774_, 1, v_k_711_);
lean_ctor_set(v___x_774_, 2, v_v_712_);
lean_ctor_set(v___x_774_, 3, v_l_713_);
lean_ctor_set(v___x_774_, 4, v___x_773_);
return v___x_774_;
}
}
}
}
}
else
{
lean_object* v_size_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
v_size_782_ = lean_ctor_get(v_r_708_, 0);
v___x_783_ = lean_unsigned_to_nat(1u);
v___x_784_ = lean_nat_add(v___x_783_, v_size_782_);
v___x_785_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_785_, 0, v___x_784_);
lean_ctor_set(v___x_785_, 1, v_k_705_);
lean_ctor_set(v___x_785_, 2, v_v_706_);
lean_ctor_set(v___x_785_, 3, v_l_707_);
lean_ctor_set(v___x_785_, 4, v_r_708_);
return v___x_785_;
}
}
else
{
if (!lean_is_scalar(v_l_707_))
{
lean_object* v_l_786_; 
v_l_786_ = lean_ctor_get(v_l_707_, 3);
if (!lean_is_scalar(v_l_786_))
{
lean_object* v_r_787_; 
lean_inc_ref(v_l_786_);
v_r_787_ = lean_ctor_get(v_l_707_, 4);
lean_inc(v_r_787_);
if (!lean_is_scalar(v_r_787_))
{
lean_object* v_size_788_; lean_object* v_k_789_; lean_object* v_v_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_802_; 
v_size_788_ = lean_ctor_get(v_l_707_, 0);
v_k_789_ = lean_ctor_get(v_l_707_, 1);
v_v_790_ = lean_ctor_get(v_l_707_, 2);
v_isSharedCheck_802_ = !lean_is_exclusive(v_l_707_);
if (v_isSharedCheck_802_ == 0)
{
lean_object* v_unused_803_; lean_object* v_unused_804_; 
v_unused_803_ = lean_ctor_get(v_l_707_, 4);
lean_dec(v_unused_803_);
v_unused_804_ = lean_ctor_get(v_l_707_, 3);
lean_dec(v_unused_804_);
v___x_792_ = v_l_707_;
v_isShared_793_ = v_isSharedCheck_802_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_v_790_);
lean_inc(v_k_789_);
lean_inc(v_size_788_);
lean_dec(v_l_707_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_802_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v_size_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_799_; 
v_size_794_ = lean_ctor_get(v_r_787_, 0);
v___x_795_ = lean_unsigned_to_nat(1u);
v___x_796_ = lean_nat_add(v___x_795_, v_size_788_);
lean_dec(v_size_788_);
v___x_797_ = lean_nat_add(v___x_795_, v_size_794_);
if (v_isShared_793_ == 0)
{
lean_ctor_set(v___x_792_, 4, v_r_708_);
lean_ctor_set(v___x_792_, 3, v_r_787_);
lean_ctor_set(v___x_792_, 2, v_v_706_);
lean_ctor_set(v___x_792_, 1, v_k_705_);
lean_ctor_set(v___x_792_, 0, v___x_797_);
v___x_799_ = v___x_792_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_797_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_k_705_);
lean_ctor_set(v_reuseFailAlloc_801_, 2, v_v_706_);
lean_ctor_set(v_reuseFailAlloc_801_, 3, v_r_787_);
lean_ctor_set(v_reuseFailAlloc_801_, 4, v_r_708_);
v___x_799_ = v_reuseFailAlloc_801_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
lean_object* v___x_800_; 
v___x_800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_800_, 0, v___x_796_);
lean_ctor_set(v___x_800_, 1, v_k_789_);
lean_ctor_set(v___x_800_, 2, v_v_790_);
lean_ctor_set(v___x_800_, 3, v_l_786_);
lean_ctor_set(v___x_800_, 4, v___x_799_);
return v___x_800_;
}
}
}
else
{
lean_object* v_k_805_; lean_object* v_v_806_; lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_816_; 
v_k_805_ = lean_ctor_get(v_l_707_, 1);
v_v_806_ = lean_ctor_get(v_l_707_, 2);
v_isSharedCheck_816_ = !lean_is_exclusive(v_l_707_);
if (v_isSharedCheck_816_ == 0)
{
lean_object* v_unused_817_; lean_object* v_unused_818_; lean_object* v_unused_819_; 
v_unused_817_ = lean_ctor_get(v_l_707_, 4);
lean_dec(v_unused_817_);
v_unused_818_ = lean_ctor_get(v_l_707_, 3);
lean_dec(v_unused_818_);
v_unused_819_ = lean_ctor_get(v_l_707_, 0);
lean_dec(v_unused_819_);
v___x_808_ = v_l_707_;
v_isShared_809_ = v_isSharedCheck_816_;
goto v_resetjp_807_;
}
else
{
lean_inc(v_v_806_);
lean_inc(v_k_805_);
lean_dec(v_l_707_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_816_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_813_; 
v___x_810_ = lean_unsigned_to_nat(3u);
v___x_811_ = lean_unsigned_to_nat(1u);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 3, v_r_787_);
lean_ctor_set(v___x_808_, 2, v_v_706_);
lean_ctor_set(v___x_808_, 1, v_k_705_);
lean_ctor_set(v___x_808_, 0, v___x_811_);
v___x_813_ = v___x_808_;
goto v_reusejp_812_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v___x_811_);
lean_ctor_set(v_reuseFailAlloc_815_, 1, v_k_705_);
lean_ctor_set(v_reuseFailAlloc_815_, 2, v_v_706_);
lean_ctor_set(v_reuseFailAlloc_815_, 3, v_r_787_);
lean_ctor_set(v_reuseFailAlloc_815_, 4, v_r_787_);
v___x_813_ = v_reuseFailAlloc_815_;
goto v_reusejp_812_;
}
v_reusejp_812_:
{
lean_object* v___x_814_; 
v___x_814_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_814_, 0, v___x_810_);
lean_ctor_set(v___x_814_, 1, v_k_805_);
lean_ctor_set(v___x_814_, 2, v_v_806_);
lean_ctor_set(v___x_814_, 3, v_l_786_);
lean_ctor_set(v___x_814_, 4, v___x_813_);
return v___x_814_;
}
}
}
}
else
{
lean_object* v_r_820_; 
v_r_820_ = lean_ctor_get(v_l_707_, 4);
lean_inc(v_r_820_);
if (!lean_is_scalar(v_r_820_))
{
lean_object* v_k_821_; lean_object* v_v_822_; lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_844_; 
lean_inc(v_l_786_);
v_k_821_ = lean_ctor_get(v_l_707_, 1);
v_v_822_ = lean_ctor_get(v_l_707_, 2);
v_isSharedCheck_844_ = !lean_is_exclusive(v_l_707_);
if (v_isSharedCheck_844_ == 0)
{
lean_object* v_unused_845_; lean_object* v_unused_846_; lean_object* v_unused_847_; 
v_unused_845_ = lean_ctor_get(v_l_707_, 4);
lean_dec(v_unused_845_);
v_unused_846_ = lean_ctor_get(v_l_707_, 3);
lean_dec(v_unused_846_);
v_unused_847_ = lean_ctor_get(v_l_707_, 0);
lean_dec(v_unused_847_);
v___x_824_ = v_l_707_;
v_isShared_825_ = v_isSharedCheck_844_;
goto v_resetjp_823_;
}
else
{
lean_inc(v_v_822_);
lean_inc(v_k_821_);
lean_dec(v_l_707_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_844_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
lean_object* v_k_826_; lean_object* v_v_827_; lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_840_; 
v_k_826_ = lean_ctor_get(v_r_820_, 1);
v_v_827_ = lean_ctor_get(v_r_820_, 2);
v_isSharedCheck_840_ = !lean_is_exclusive(v_r_820_);
if (v_isSharedCheck_840_ == 0)
{
lean_object* v_unused_841_; lean_object* v_unused_842_; lean_object* v_unused_843_; 
v_unused_841_ = lean_ctor_get(v_r_820_, 4);
lean_dec(v_unused_841_);
v_unused_842_ = lean_ctor_get(v_r_820_, 3);
lean_dec(v_unused_842_);
v_unused_843_ = lean_ctor_get(v_r_820_, 0);
lean_dec(v_unused_843_);
v___x_829_ = v_r_820_;
v_isShared_830_ = v_isSharedCheck_840_;
goto v_resetjp_828_;
}
else
{
lean_inc(v_v_827_);
lean_inc(v_k_826_);
lean_dec(v_r_820_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_840_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_834_; 
v___x_831_ = lean_unsigned_to_nat(3u);
v___x_832_ = lean_unsigned_to_nat(1u);
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 4, v_l_786_);
lean_ctor_set(v___x_829_, 3, v_l_786_);
lean_ctor_set(v___x_829_, 2, v_v_822_);
lean_ctor_set(v___x_829_, 1, v_k_821_);
lean_ctor_set(v___x_829_, 0, v___x_832_);
v___x_834_ = v___x_829_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v___x_832_);
lean_ctor_set(v_reuseFailAlloc_839_, 1, v_k_821_);
lean_ctor_set(v_reuseFailAlloc_839_, 2, v_v_822_);
lean_ctor_set(v_reuseFailAlloc_839_, 3, v_l_786_);
lean_ctor_set(v_reuseFailAlloc_839_, 4, v_l_786_);
v___x_834_ = v_reuseFailAlloc_839_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
lean_object* v___x_836_; 
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 4, v_l_786_);
lean_ctor_set(v___x_824_, 2, v_v_706_);
lean_ctor_set(v___x_824_, 1, v_k_705_);
lean_ctor_set(v___x_824_, 0, v___x_832_);
v___x_836_ = v___x_824_;
goto v_reusejp_835_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v___x_832_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v_k_705_);
lean_ctor_set(v_reuseFailAlloc_838_, 2, v_v_706_);
lean_ctor_set(v_reuseFailAlloc_838_, 3, v_l_786_);
lean_ctor_set(v_reuseFailAlloc_838_, 4, v_l_786_);
v___x_836_ = v_reuseFailAlloc_838_;
goto v_reusejp_835_;
}
v_reusejp_835_:
{
lean_object* v___x_837_; 
v___x_837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_837_, 0, v___x_831_);
lean_ctor_set(v___x_837_, 1, v_k_826_);
lean_ctor_set(v___x_837_, 2, v_v_827_);
lean_ctor_set(v___x_837_, 3, v___x_834_);
lean_ctor_set(v___x_837_, 4, v___x_836_);
return v___x_837_;
}
}
}
}
}
else
{
lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_848_ = lean_unsigned_to_nat(2u);
v___x_849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
lean_ctor_set(v___x_849_, 1, v_k_705_);
lean_ctor_set(v___x_849_, 2, v_v_706_);
lean_ctor_set(v___x_849_, 3, v_l_707_);
lean_ctor_set(v___x_849_, 4, v_r_820_);
return v___x_849_;
}
}
}
else
{
lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_850_ = lean_unsigned_to_nat(1u);
v___x_851_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
lean_ctor_set(v___x_851_, 1, v_k_705_);
lean_ctor_set(v___x_851_, 2, v_v_706_);
lean_ctor_set(v___x_851_, 3, v_l_707_);
lean_ctor_set(v___x_851_, 4, v_l_707_);
return v___x_851_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceLErase(lean_object* v_00_u03b1_852_, lean_object* v_00_u03b2_853_, lean_object* v_k_854_, lean_object* v_v_855_, lean_object* v_l_856_, lean_object* v_r_857_, lean_object* v_hlb_858_, lean_object* v_hrb_859_, lean_object* v_hlr_860_){
_start:
{
if (!lean_is_scalar(v_r_857_))
{
if (!lean_is_scalar(v_l_856_))
{
lean_object* v_size_861_; lean_object* v_size_862_; lean_object* v_k_863_; lean_object* v_v_864_; lean_object* v_l_865_; lean_object* v_r_866_; lean_object* v___x_867_; lean_object* v___x_868_; uint8_t v___x_869_; 
v_size_861_ = lean_ctor_get(v_r_857_, 0);
v_size_862_ = lean_ctor_get(v_l_856_, 0);
v_k_863_ = lean_ctor_get(v_l_856_, 1);
v_v_864_ = lean_ctor_get(v_l_856_, 2);
v_l_865_ = lean_ctor_get(v_l_856_, 3);
v_r_866_ = lean_ctor_get(v_l_856_, 4);
lean_inc(v_r_866_);
v___x_867_ = lean_unsigned_to_nat(3u);
v___x_868_ = lean_nat_mul(v___x_867_, v_size_861_);
v___x_869_ = lean_nat_dec_lt(v___x_868_, v_size_862_);
lean_dec(v___x_868_);
if (v___x_869_ == 0)
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
lean_dec(v_r_866_);
v___x_870_ = lean_unsigned_to_nat(1u);
v___x_871_ = lean_nat_add(v___x_870_, v_size_862_);
v___x_872_ = lean_nat_add(v___x_871_, v_size_861_);
lean_dec(v___x_871_);
v___x_873_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_873_, 0, v___x_872_);
lean_ctor_set(v___x_873_, 1, v_k_854_);
lean_ctor_set(v___x_873_, 2, v_v_855_);
lean_ctor_set(v___x_873_, 3, v_l_856_);
lean_ctor_set(v___x_873_, 4, v_r_857_);
return v___x_873_;
}
else
{
lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_928_; 
lean_inc(v_l_865_);
lean_inc(v_v_864_);
lean_inc(v_k_863_);
lean_inc(v_size_862_);
v_isSharedCheck_928_ = !lean_is_exclusive(v_l_856_);
if (v_isSharedCheck_928_ == 0)
{
lean_object* v_unused_929_; lean_object* v_unused_930_; lean_object* v_unused_931_; lean_object* v_unused_932_; lean_object* v_unused_933_; 
v_unused_929_ = lean_ctor_get(v_l_856_, 4);
lean_dec(v_unused_929_);
v_unused_930_ = lean_ctor_get(v_l_856_, 3);
lean_dec(v_unused_930_);
v_unused_931_ = lean_ctor_get(v_l_856_, 2);
lean_dec(v_unused_931_);
v_unused_932_ = lean_ctor_get(v_l_856_, 1);
lean_dec(v_unused_932_);
v_unused_933_ = lean_ctor_get(v_l_856_, 0);
lean_dec(v_unused_933_);
v___x_875_ = v_l_856_;
v_isShared_876_ = v_isSharedCheck_928_;
goto v_resetjp_874_;
}
else
{
lean_dec(v_l_856_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_928_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
lean_object* v_size_877_; lean_object* v_size_878_; lean_object* v_k_879_; lean_object* v_v_880_; lean_object* v_l_881_; lean_object* v_r_882_; lean_object* v___x_883_; lean_object* v___x_884_; uint8_t v___x_885_; 
v_size_877_ = lean_ctor_get(v_l_865_, 0);
v_size_878_ = lean_ctor_get(v_r_866_, 0);
v_k_879_ = lean_ctor_get(v_r_866_, 1);
v_v_880_ = lean_ctor_get(v_r_866_, 2);
v_l_881_ = lean_ctor_get(v_r_866_, 3);
v_r_882_ = lean_ctor_get(v_r_866_, 4);
v___x_883_ = lean_unsigned_to_nat(2u);
v___x_884_ = lean_nat_mul(v___x_883_, v_size_877_);
v___x_885_ = lean_nat_dec_lt(v_size_878_, v___x_884_);
lean_dec(v___x_884_);
if (v___x_885_ == 0)
{
lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_913_; 
lean_inc(v_r_882_);
lean_inc(v_l_881_);
lean_inc(v_v_880_);
lean_inc(v_k_879_);
v_isSharedCheck_913_ = !lean_is_exclusive(v_r_866_);
if (v_isSharedCheck_913_ == 0)
{
lean_object* v_unused_914_; lean_object* v_unused_915_; lean_object* v_unused_916_; lean_object* v_unused_917_; lean_object* v_unused_918_; 
v_unused_914_ = lean_ctor_get(v_r_866_, 4);
lean_dec(v_unused_914_);
v_unused_915_ = lean_ctor_get(v_r_866_, 3);
lean_dec(v_unused_915_);
v_unused_916_ = lean_ctor_get(v_r_866_, 2);
lean_dec(v_unused_916_);
v_unused_917_ = lean_ctor_get(v_r_866_, 1);
lean_dec(v_unused_917_);
v_unused_918_ = lean_ctor_get(v_r_866_, 0);
lean_dec(v_unused_918_);
v___x_887_ = v_r_866_;
v_isShared_888_ = v_isSharedCheck_913_;
goto v_resetjp_886_;
}
else
{
lean_dec(v_r_866_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_913_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___x_903_; lean_object* v___y_905_; 
v___x_889_ = lean_unsigned_to_nat(1u);
v___x_890_ = lean_nat_add(v___x_889_, v_size_862_);
lean_dec(v_size_862_);
v___x_891_ = lean_nat_add(v___x_890_, v_size_861_);
lean_dec(v___x_890_);
v___x_903_ = lean_nat_add(v___x_889_, v_size_877_);
if (!lean_is_scalar(v_l_881_))
{
lean_object* v_size_911_; 
v_size_911_ = lean_ctor_get(v_l_881_, 0);
lean_inc(v_size_911_);
v___y_905_ = v_size_911_;
goto v___jp_904_;
}
else
{
lean_object* v___x_912_; 
v___x_912_ = lean_unsigned_to_nat(0u);
v___y_905_ = v___x_912_;
goto v___jp_904_;
}
v___jp_892_:
{
lean_object* v___x_896_; lean_object* v___x_898_; 
v___x_896_ = lean_nat_add(v___y_893_, v___y_895_);
lean_dec(v___y_895_);
lean_dec(v___y_893_);
if (v_isShared_888_ == 0)
{
lean_ctor_set(v___x_887_, 4, v_r_857_);
lean_ctor_set(v___x_887_, 3, v_r_882_);
lean_ctor_set(v___x_887_, 2, v_v_855_);
lean_ctor_set(v___x_887_, 1, v_k_854_);
lean_ctor_set(v___x_887_, 0, v___x_896_);
v___x_898_ = v___x_887_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v___x_896_);
lean_ctor_set(v_reuseFailAlloc_902_, 1, v_k_854_);
lean_ctor_set(v_reuseFailAlloc_902_, 2, v_v_855_);
lean_ctor_set(v_reuseFailAlloc_902_, 3, v_r_882_);
lean_ctor_set(v_reuseFailAlloc_902_, 4, v_r_857_);
v___x_898_ = v_reuseFailAlloc_902_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
lean_object* v___x_900_; 
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 4, v___x_898_);
lean_ctor_set(v___x_875_, 3, v___y_894_);
lean_ctor_set(v___x_875_, 2, v_v_880_);
lean_ctor_set(v___x_875_, 1, v_k_879_);
lean_ctor_set(v___x_875_, 0, v___x_891_);
v___x_900_ = v___x_875_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v___x_891_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v_k_879_);
lean_ctor_set(v_reuseFailAlloc_901_, 2, v_v_880_);
lean_ctor_set(v_reuseFailAlloc_901_, 3, v___y_894_);
lean_ctor_set(v_reuseFailAlloc_901_, 4, v___x_898_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
return v___x_900_;
}
}
}
v___jp_904_:
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_906_ = lean_nat_add(v___x_903_, v___y_905_);
lean_dec(v___y_905_);
lean_dec(v___x_903_);
v___x_907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_907_, 0, v___x_906_);
lean_ctor_set(v___x_907_, 1, v_k_863_);
lean_ctor_set(v___x_907_, 2, v_v_864_);
lean_ctor_set(v___x_907_, 3, v_l_865_);
lean_ctor_set(v___x_907_, 4, v_l_881_);
v___x_908_ = lean_nat_add(v___x_889_, v_size_861_);
if (!lean_is_scalar(v_r_882_))
{
lean_object* v_size_909_; 
v_size_909_ = lean_ctor_get(v_r_882_, 0);
lean_inc(v_size_909_);
v___y_893_ = v___x_908_;
v___y_894_ = v___x_907_;
v___y_895_ = v_size_909_;
goto v___jp_892_;
}
else
{
lean_object* v___x_910_; 
v___x_910_ = lean_unsigned_to_nat(0u);
v___y_893_ = v___x_908_;
v___y_894_ = v___x_907_;
v___y_895_ = v___x_910_;
goto v___jp_892_;
}
}
}
}
else
{
lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_925_; 
v___x_919_ = lean_unsigned_to_nat(1u);
v___x_920_ = lean_nat_add(v___x_919_, v_size_862_);
lean_dec(v_size_862_);
v___x_921_ = lean_nat_add(v___x_920_, v_size_861_);
lean_dec(v___x_920_);
v___x_922_ = lean_nat_add(v___x_919_, v_size_861_);
v___x_923_ = lean_nat_add(v___x_922_, v_size_878_);
lean_dec(v___x_922_);
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 4, v_r_857_);
lean_ctor_set(v___x_875_, 3, v_r_866_);
lean_ctor_set(v___x_875_, 2, v_v_855_);
lean_ctor_set(v___x_875_, 1, v_k_854_);
lean_ctor_set(v___x_875_, 0, v___x_923_);
v___x_925_ = v___x_875_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v___x_923_);
lean_ctor_set(v_reuseFailAlloc_927_, 1, v_k_854_);
lean_ctor_set(v_reuseFailAlloc_927_, 2, v_v_855_);
lean_ctor_set(v_reuseFailAlloc_927_, 3, v_r_866_);
lean_ctor_set(v_reuseFailAlloc_927_, 4, v_r_857_);
v___x_925_ = v_reuseFailAlloc_927_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
lean_object* v___x_926_; 
v___x_926_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_926_, 0, v___x_921_);
lean_ctor_set(v___x_926_, 1, v_k_863_);
lean_ctor_set(v___x_926_, 2, v_v_864_);
lean_ctor_set(v___x_926_, 3, v_l_865_);
lean_ctor_set(v___x_926_, 4, v___x_925_);
return v___x_926_;
}
}
}
}
}
else
{
lean_object* v_size_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v_size_934_ = lean_ctor_get(v_r_857_, 0);
v___x_935_ = lean_unsigned_to_nat(1u);
v___x_936_ = lean_nat_add(v___x_935_, v_size_934_);
v___x_937_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_937_, 0, v___x_936_);
lean_ctor_set(v___x_937_, 1, v_k_854_);
lean_ctor_set(v___x_937_, 2, v_v_855_);
lean_ctor_set(v___x_937_, 3, v_l_856_);
lean_ctor_set(v___x_937_, 4, v_r_857_);
return v___x_937_;
}
}
else
{
if (!lean_is_scalar(v_l_856_))
{
lean_object* v_l_938_; 
v_l_938_ = lean_ctor_get(v_l_856_, 3);
if (!lean_is_scalar(v_l_938_))
{
lean_object* v_r_939_; 
lean_inc_ref(v_l_938_);
v_r_939_ = lean_ctor_get(v_l_856_, 4);
lean_inc(v_r_939_);
if (!lean_is_scalar(v_r_939_))
{
lean_object* v_size_940_; lean_object* v_k_941_; lean_object* v_v_942_; lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_954_; 
v_size_940_ = lean_ctor_get(v_l_856_, 0);
v_k_941_ = lean_ctor_get(v_l_856_, 1);
v_v_942_ = lean_ctor_get(v_l_856_, 2);
v_isSharedCheck_954_ = !lean_is_exclusive(v_l_856_);
if (v_isSharedCheck_954_ == 0)
{
lean_object* v_unused_955_; lean_object* v_unused_956_; 
v_unused_955_ = lean_ctor_get(v_l_856_, 4);
lean_dec(v_unused_955_);
v_unused_956_ = lean_ctor_get(v_l_856_, 3);
lean_dec(v_unused_956_);
v___x_944_ = v_l_856_;
v_isShared_945_ = v_isSharedCheck_954_;
goto v_resetjp_943_;
}
else
{
lean_inc(v_v_942_);
lean_inc(v_k_941_);
lean_inc(v_size_940_);
lean_dec(v_l_856_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_954_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
lean_object* v_size_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_951_; 
v_size_946_ = lean_ctor_get(v_r_939_, 0);
v___x_947_ = lean_unsigned_to_nat(1u);
v___x_948_ = lean_nat_add(v___x_947_, v_size_940_);
lean_dec(v_size_940_);
v___x_949_ = lean_nat_add(v___x_947_, v_size_946_);
if (v_isShared_945_ == 0)
{
lean_ctor_set(v___x_944_, 4, v_r_857_);
lean_ctor_set(v___x_944_, 3, v_r_939_);
lean_ctor_set(v___x_944_, 2, v_v_855_);
lean_ctor_set(v___x_944_, 1, v_k_854_);
lean_ctor_set(v___x_944_, 0, v___x_949_);
v___x_951_ = v___x_944_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v___x_949_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v_k_854_);
lean_ctor_set(v_reuseFailAlloc_953_, 2, v_v_855_);
lean_ctor_set(v_reuseFailAlloc_953_, 3, v_r_939_);
lean_ctor_set(v_reuseFailAlloc_953_, 4, v_r_857_);
v___x_951_ = v_reuseFailAlloc_953_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
lean_object* v___x_952_; 
v___x_952_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_952_, 0, v___x_948_);
lean_ctor_set(v___x_952_, 1, v_k_941_);
lean_ctor_set(v___x_952_, 2, v_v_942_);
lean_ctor_set(v___x_952_, 3, v_l_938_);
lean_ctor_set(v___x_952_, 4, v___x_951_);
return v___x_952_;
}
}
}
else
{
lean_object* v_k_957_; lean_object* v_v_958_; lean_object* v___x_960_; uint8_t v_isShared_961_; uint8_t v_isSharedCheck_968_; 
v_k_957_ = lean_ctor_get(v_l_856_, 1);
v_v_958_ = lean_ctor_get(v_l_856_, 2);
v_isSharedCheck_968_ = !lean_is_exclusive(v_l_856_);
if (v_isSharedCheck_968_ == 0)
{
lean_object* v_unused_969_; lean_object* v_unused_970_; lean_object* v_unused_971_; 
v_unused_969_ = lean_ctor_get(v_l_856_, 4);
lean_dec(v_unused_969_);
v_unused_970_ = lean_ctor_get(v_l_856_, 3);
lean_dec(v_unused_970_);
v_unused_971_ = lean_ctor_get(v_l_856_, 0);
lean_dec(v_unused_971_);
v___x_960_ = v_l_856_;
v_isShared_961_ = v_isSharedCheck_968_;
goto v_resetjp_959_;
}
else
{
lean_inc(v_v_958_);
lean_inc(v_k_957_);
lean_dec(v_l_856_);
v___x_960_ = lean_box(0);
v_isShared_961_ = v_isSharedCheck_968_;
goto v_resetjp_959_;
}
v_resetjp_959_:
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_965_; 
v___x_962_ = lean_unsigned_to_nat(3u);
v___x_963_ = lean_unsigned_to_nat(1u);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 3, v_r_939_);
lean_ctor_set(v___x_960_, 2, v_v_855_);
lean_ctor_set(v___x_960_, 1, v_k_854_);
lean_ctor_set(v___x_960_, 0, v___x_963_);
v___x_965_ = v___x_960_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v___x_963_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_k_854_);
lean_ctor_set(v_reuseFailAlloc_967_, 2, v_v_855_);
lean_ctor_set(v_reuseFailAlloc_967_, 3, v_r_939_);
lean_ctor_set(v_reuseFailAlloc_967_, 4, v_r_939_);
v___x_965_ = v_reuseFailAlloc_967_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
lean_object* v___x_966_; 
v___x_966_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_966_, 0, v___x_962_);
lean_ctor_set(v___x_966_, 1, v_k_957_);
lean_ctor_set(v___x_966_, 2, v_v_958_);
lean_ctor_set(v___x_966_, 3, v_l_938_);
lean_ctor_set(v___x_966_, 4, v___x_965_);
return v___x_966_;
}
}
}
}
else
{
lean_object* v_r_972_; 
v_r_972_ = lean_ctor_get(v_l_856_, 4);
lean_inc(v_r_972_);
if (!lean_is_scalar(v_r_972_))
{
lean_object* v_k_973_; lean_object* v_v_974_; lean_object* v___x_976_; uint8_t v_isShared_977_; uint8_t v_isSharedCheck_996_; 
lean_inc(v_l_938_);
v_k_973_ = lean_ctor_get(v_l_856_, 1);
v_v_974_ = lean_ctor_get(v_l_856_, 2);
v_isSharedCheck_996_ = !lean_is_exclusive(v_l_856_);
if (v_isSharedCheck_996_ == 0)
{
lean_object* v_unused_997_; lean_object* v_unused_998_; lean_object* v_unused_999_; 
v_unused_997_ = lean_ctor_get(v_l_856_, 4);
lean_dec(v_unused_997_);
v_unused_998_ = lean_ctor_get(v_l_856_, 3);
lean_dec(v_unused_998_);
v_unused_999_ = lean_ctor_get(v_l_856_, 0);
lean_dec(v_unused_999_);
v___x_976_ = v_l_856_;
v_isShared_977_ = v_isSharedCheck_996_;
goto v_resetjp_975_;
}
else
{
lean_inc(v_v_974_);
lean_inc(v_k_973_);
lean_dec(v_l_856_);
v___x_976_ = lean_box(0);
v_isShared_977_ = v_isSharedCheck_996_;
goto v_resetjp_975_;
}
v_resetjp_975_:
{
lean_object* v_k_978_; lean_object* v_v_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_992_; 
v_k_978_ = lean_ctor_get(v_r_972_, 1);
v_v_979_ = lean_ctor_get(v_r_972_, 2);
v_isSharedCheck_992_ = !lean_is_exclusive(v_r_972_);
if (v_isSharedCheck_992_ == 0)
{
lean_object* v_unused_993_; lean_object* v_unused_994_; lean_object* v_unused_995_; 
v_unused_993_ = lean_ctor_get(v_r_972_, 4);
lean_dec(v_unused_993_);
v_unused_994_ = lean_ctor_get(v_r_972_, 3);
lean_dec(v_unused_994_);
v_unused_995_ = lean_ctor_get(v_r_972_, 0);
lean_dec(v_unused_995_);
v___x_981_ = v_r_972_;
v_isShared_982_ = v_isSharedCheck_992_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_v_979_);
lean_inc(v_k_978_);
lean_dec(v_r_972_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_992_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_986_; 
v___x_983_ = lean_unsigned_to_nat(3u);
v___x_984_ = lean_unsigned_to_nat(1u);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 4, v_l_938_);
lean_ctor_set(v___x_981_, 3, v_l_938_);
lean_ctor_set(v___x_981_, 2, v_v_974_);
lean_ctor_set(v___x_981_, 1, v_k_973_);
lean_ctor_set(v___x_981_, 0, v___x_984_);
v___x_986_ = v___x_981_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v___x_984_);
lean_ctor_set(v_reuseFailAlloc_991_, 1, v_k_973_);
lean_ctor_set(v_reuseFailAlloc_991_, 2, v_v_974_);
lean_ctor_set(v_reuseFailAlloc_991_, 3, v_l_938_);
lean_ctor_set(v_reuseFailAlloc_991_, 4, v_l_938_);
v___x_986_ = v_reuseFailAlloc_991_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
lean_object* v___x_988_; 
if (v_isShared_977_ == 0)
{
lean_ctor_set(v___x_976_, 4, v_l_938_);
lean_ctor_set(v___x_976_, 2, v_v_855_);
lean_ctor_set(v___x_976_, 1, v_k_854_);
lean_ctor_set(v___x_976_, 0, v___x_984_);
v___x_988_ = v___x_976_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v___x_984_);
lean_ctor_set(v_reuseFailAlloc_990_, 1, v_k_854_);
lean_ctor_set(v_reuseFailAlloc_990_, 2, v_v_855_);
lean_ctor_set(v_reuseFailAlloc_990_, 3, v_l_938_);
lean_ctor_set(v_reuseFailAlloc_990_, 4, v_l_938_);
v___x_988_ = v_reuseFailAlloc_990_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
lean_object* v___x_989_; 
v___x_989_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_989_, 0, v___x_983_);
lean_ctor_set(v___x_989_, 1, v_k_978_);
lean_ctor_set(v___x_989_, 2, v_v_979_);
lean_ctor_set(v___x_989_, 3, v___x_986_);
lean_ctor_set(v___x_989_, 4, v___x_988_);
return v___x_989_;
}
}
}
}
}
else
{
lean_object* v___x_1000_; lean_object* v___x_1001_; 
v___x_1000_ = lean_unsigned_to_nat(2u);
v___x_1001_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1001_, 0, v___x_1000_);
lean_ctor_set(v___x_1001_, 1, v_k_854_);
lean_ctor_set(v___x_1001_, 2, v_v_855_);
lean_ctor_set(v___x_1001_, 3, v_l_856_);
lean_ctor_set(v___x_1001_, 4, v_r_972_);
return v___x_1001_;
}
}
}
else
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1002_ = lean_unsigned_to_nat(1u);
v___x_1003_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1002_);
lean_ctor_set(v___x_1003_, 1, v_k_854_);
lean_ctor_set(v___x_1003_, 2, v_v_855_);
lean_ctor_set(v___x_1003_, 3, v_l_856_);
lean_ctor_set(v___x_1003_, 4, v_l_856_);
return v___x_1003_;
}
}
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
v___x_1007_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__2));
v___x_1008_ = lean_unsigned_to_nat(35u);
v___x_1009_ = lean_unsigned_to_nat(182u);
v___x_1010_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__1));
v___x_1011_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__0));
v___x_1012_ = l_mkPanicMessageWithDecl(v___x_1011_, v___x_1010_, v___x_1009_, v___x_1008_, v___x_1007_);
return v___x_1012_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__4(void){
_start:
{
lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1013_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__2));
v___x_1014_ = lean_unsigned_to_nat(21u);
v___x_1015_ = lean_unsigned_to_nat(183u);
v___x_1016_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__1));
v___x_1017_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__0));
v___x_1018_ = l_mkPanicMessageWithDecl(v___x_1017_, v___x_1016_, v___x_1015_, v___x_1014_, v___x_1013_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg(lean_object* v_k_1019_, lean_object* v_v_1020_, lean_object* v_l_1021_, lean_object* v_r_1022_){
_start:
{
if (!lean_is_scalar(v_r_1022_))
{
if (!lean_is_scalar(v_l_1021_))
{
lean_object* v_size_1023_; lean_object* v_size_1024_; lean_object* v_k_1025_; lean_object* v_v_1026_; lean_object* v_l_1027_; lean_object* v_r_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; uint8_t v___x_1031_; 
v_size_1023_ = lean_ctor_get(v_r_1022_, 0);
v_size_1024_ = lean_ctor_get(v_l_1021_, 0);
v_k_1025_ = lean_ctor_get(v_l_1021_, 1);
v_v_1026_ = lean_ctor_get(v_l_1021_, 2);
v_l_1027_ = lean_ctor_get(v_l_1021_, 3);
v_r_1028_ = lean_ctor_get(v_l_1021_, 4);
lean_inc(v_r_1028_);
v___x_1029_ = lean_unsigned_to_nat(3u);
v___x_1030_ = lean_nat_mul(v___x_1029_, v_size_1023_);
v___x_1031_ = lean_nat_dec_lt(v___x_1030_, v_size_1024_);
lean_dec(v___x_1030_);
if (v___x_1031_ == 0)
{
lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
lean_dec(v_r_1028_);
v___x_1032_ = lean_unsigned_to_nat(1u);
v___x_1033_ = lean_nat_add(v___x_1032_, v_size_1024_);
v___x_1034_ = lean_nat_add(v___x_1033_, v_size_1023_);
lean_dec(v___x_1033_);
v___x_1035_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1034_);
lean_ctor_set(v___x_1035_, 1, v_k_1019_);
lean_ctor_set(v___x_1035_, 2, v_v_1020_);
lean_ctor_set(v___x_1035_, 3, v_l_1021_);
lean_ctor_set(v___x_1035_, 4, v_r_1022_);
return v___x_1035_;
}
else
{
lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1095_; 
lean_inc(v_l_1027_);
lean_inc(v_v_1026_);
lean_inc(v_k_1025_);
lean_inc(v_size_1024_);
v_isSharedCheck_1095_ = !lean_is_exclusive(v_l_1021_);
if (v_isSharedCheck_1095_ == 0)
{
lean_object* v_unused_1096_; lean_object* v_unused_1097_; lean_object* v_unused_1098_; lean_object* v_unused_1099_; lean_object* v_unused_1100_; 
v_unused_1096_ = lean_ctor_get(v_l_1021_, 4);
lean_dec(v_unused_1096_);
v_unused_1097_ = lean_ctor_get(v_l_1021_, 3);
lean_dec(v_unused_1097_);
v_unused_1098_ = lean_ctor_get(v_l_1021_, 2);
lean_dec(v_unused_1098_);
v_unused_1099_ = lean_ctor_get(v_l_1021_, 1);
lean_dec(v_unused_1099_);
v_unused_1100_ = lean_ctor_get(v_l_1021_, 0);
lean_dec(v_unused_1100_);
v___x_1037_ = v_l_1021_;
v_isShared_1038_ = v_isSharedCheck_1095_;
goto v_resetjp_1036_;
}
else
{
lean_dec(v_l_1021_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1095_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v___x_1039_; 
v___x_1039_ = lean_box(1);
if (!lean_is_scalar(v_l_1027_))
{
if (!lean_is_scalar(v_r_1028_))
{
lean_object* v_size_1040_; lean_object* v_size_1041_; lean_object* v_k_1042_; lean_object* v_v_1043_; lean_object* v_l_1044_; lean_object* v_r_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; uint8_t v___x_1048_; 
v_size_1040_ = lean_ctor_get(v_l_1027_, 0);
v_size_1041_ = lean_ctor_get(v_r_1028_, 0);
v_k_1042_ = lean_ctor_get(v_r_1028_, 1);
v_v_1043_ = lean_ctor_get(v_r_1028_, 2);
v_l_1044_ = lean_ctor_get(v_r_1028_, 3);
v_r_1045_ = lean_ctor_get(v_r_1028_, 4);
v___x_1046_ = lean_unsigned_to_nat(2u);
v___x_1047_ = lean_nat_mul(v___x_1046_, v_size_1040_);
v___x_1048_ = lean_nat_dec_lt(v_size_1041_, v___x_1047_);
lean_dec(v___x_1047_);
if (v___x_1048_ == 0)
{
lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1076_; 
lean_inc(v_r_1045_);
lean_inc(v_l_1044_);
lean_inc(v_v_1043_);
lean_inc(v_k_1042_);
v_isSharedCheck_1076_ = !lean_is_exclusive(v_r_1028_);
if (v_isSharedCheck_1076_ == 0)
{
lean_object* v_unused_1077_; lean_object* v_unused_1078_; lean_object* v_unused_1079_; lean_object* v_unused_1080_; lean_object* v_unused_1081_; 
v_unused_1077_ = lean_ctor_get(v_r_1028_, 4);
lean_dec(v_unused_1077_);
v_unused_1078_ = lean_ctor_get(v_r_1028_, 3);
lean_dec(v_unused_1078_);
v_unused_1079_ = lean_ctor_get(v_r_1028_, 2);
lean_dec(v_unused_1079_);
v_unused_1080_ = lean_ctor_get(v_r_1028_, 1);
lean_dec(v_unused_1080_);
v_unused_1081_ = lean_ctor_get(v_r_1028_, 0);
lean_dec(v_unused_1081_);
v___x_1050_ = v_r_1028_;
v_isShared_1051_ = v_isSharedCheck_1076_;
goto v_resetjp_1049_;
}
else
{
lean_dec(v_r_1028_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1076_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1058_; lean_object* v___x_1066_; lean_object* v___y_1068_; 
v___x_1052_ = lean_unsigned_to_nat(1u);
v___x_1053_ = lean_nat_add(v___x_1052_, v_size_1024_);
lean_dec(v_size_1024_);
v___x_1054_ = lean_nat_add(v___x_1053_, v_size_1023_);
lean_dec(v___x_1053_);
v___x_1066_ = lean_nat_add(v___x_1052_, v_size_1040_);
if (!lean_is_scalar(v_l_1044_))
{
lean_object* v_size_1074_; 
v_size_1074_ = lean_ctor_get(v_l_1044_, 0);
lean_inc(v_size_1074_);
v___y_1068_ = v_size_1074_;
goto v___jp_1067_;
}
else
{
lean_object* v___x_1075_; 
v___x_1075_ = lean_unsigned_to_nat(0u);
v___y_1068_ = v___x_1075_;
goto v___jp_1067_;
}
v___jp_1055_:
{
lean_object* v___x_1059_; lean_object* v___x_1061_; 
v___x_1059_ = lean_nat_add(v___y_1057_, v___y_1058_);
lean_dec(v___y_1058_);
lean_dec(v___y_1057_);
if (v_isShared_1051_ == 0)
{
lean_ctor_set(v___x_1050_, 4, v_r_1022_);
lean_ctor_set(v___x_1050_, 3, v_r_1045_);
lean_ctor_set(v___x_1050_, 2, v_v_1020_);
lean_ctor_set(v___x_1050_, 1, v_k_1019_);
lean_ctor_set(v___x_1050_, 0, v___x_1059_);
v___x_1061_ = v___x_1050_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v___x_1059_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v_k_1019_);
lean_ctor_set(v_reuseFailAlloc_1065_, 2, v_v_1020_);
lean_ctor_set(v_reuseFailAlloc_1065_, 3, v_r_1045_);
lean_ctor_set(v_reuseFailAlloc_1065_, 4, v_r_1022_);
v___x_1061_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
lean_object* v___x_1063_; 
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 4, v___x_1061_);
lean_ctor_set(v___x_1037_, 3, v___y_1056_);
lean_ctor_set(v___x_1037_, 2, v_v_1043_);
lean_ctor_set(v___x_1037_, 1, v_k_1042_);
lean_ctor_set(v___x_1037_, 0, v___x_1054_);
v___x_1063_ = v___x_1037_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1064_; 
v_reuseFailAlloc_1064_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1064_, 0, v___x_1054_);
lean_ctor_set(v_reuseFailAlloc_1064_, 1, v_k_1042_);
lean_ctor_set(v_reuseFailAlloc_1064_, 2, v_v_1043_);
lean_ctor_set(v_reuseFailAlloc_1064_, 3, v___y_1056_);
lean_ctor_set(v_reuseFailAlloc_1064_, 4, v___x_1061_);
v___x_1063_ = v_reuseFailAlloc_1064_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
return v___x_1063_;
}
}
}
v___jp_1067_:
{
lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1069_ = lean_nat_add(v___x_1066_, v___y_1068_);
lean_dec(v___y_1068_);
lean_dec(v___x_1066_);
v___x_1070_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1070_, 0, v___x_1069_);
lean_ctor_set(v___x_1070_, 1, v_k_1025_);
lean_ctor_set(v___x_1070_, 2, v_v_1026_);
lean_ctor_set(v___x_1070_, 3, v_l_1027_);
lean_ctor_set(v___x_1070_, 4, v_l_1044_);
v___x_1071_ = lean_nat_add(v___x_1052_, v_size_1023_);
if (!lean_is_scalar(v_r_1045_))
{
lean_object* v_size_1072_; 
v_size_1072_ = lean_ctor_get(v_r_1045_, 0);
lean_inc(v_size_1072_);
v___y_1056_ = v___x_1070_;
v___y_1057_ = v___x_1071_;
v___y_1058_ = v_size_1072_;
goto v___jp_1055_;
}
else
{
lean_object* v___x_1073_; 
v___x_1073_ = lean_unsigned_to_nat(0u);
v___y_1056_ = v___x_1070_;
v___y_1057_ = v___x_1071_;
v___y_1058_ = v___x_1073_;
goto v___jp_1055_;
}
}
}
}
else
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1088_; 
v___x_1082_ = lean_unsigned_to_nat(1u);
v___x_1083_ = lean_nat_add(v___x_1082_, v_size_1024_);
lean_dec(v_size_1024_);
v___x_1084_ = lean_nat_add(v___x_1083_, v_size_1023_);
lean_dec(v___x_1083_);
v___x_1085_ = lean_nat_add(v___x_1082_, v_size_1023_);
v___x_1086_ = lean_nat_add(v___x_1085_, v_size_1041_);
lean_dec(v___x_1085_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 4, v_r_1022_);
lean_ctor_set(v___x_1037_, 3, v_r_1028_);
lean_ctor_set(v___x_1037_, 2, v_v_1020_);
lean_ctor_set(v___x_1037_, 1, v_k_1019_);
lean_ctor_set(v___x_1037_, 0, v___x_1086_);
v___x_1088_ = v___x_1037_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v___x_1086_);
lean_ctor_set(v_reuseFailAlloc_1090_, 1, v_k_1019_);
lean_ctor_set(v_reuseFailAlloc_1090_, 2, v_v_1020_);
lean_ctor_set(v_reuseFailAlloc_1090_, 3, v_r_1028_);
lean_ctor_set(v_reuseFailAlloc_1090_, 4, v_r_1022_);
v___x_1088_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
lean_object* v___x_1089_; 
v___x_1089_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1084_);
lean_ctor_set(v___x_1089_, 1, v_k_1025_);
lean_ctor_set(v___x_1089_, 2, v_v_1026_);
lean_ctor_set(v___x_1089_, 3, v_l_1027_);
lean_ctor_set(v___x_1089_, 4, v___x_1088_);
return v___x_1089_;
}
}
}
else
{
lean_object* v___x_1091_; lean_object* v___x_1092_; 
lean_dec_ref_known(v_l_1027_, 5);
lean_del_object(v___x_1037_);
lean_dec(v_v_1026_);
lean_dec(v_k_1025_);
lean_dec(v_size_1024_);
lean_dec_ref_known(v_r_1022_, 5);
lean_dec(v_v_1020_);
lean_dec(v_k_1019_);
v___x_1091_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__3);
v___x_1092_ = l_panic___redArg(v___x_1039_, v___x_1091_);
return v___x_1092_;
}
}
else
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
lean_del_object(v___x_1037_);
lean_dec(v_r_1028_);
lean_dec(v_v_1026_);
lean_dec(v_k_1025_);
lean_dec(v_size_1024_);
lean_dec_ref_known(v_r_1022_, 5);
lean_dec(v_v_1020_);
lean_dec(v_k_1019_);
v___x_1093_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__4);
v___x_1094_ = l_panic___redArg(v___x_1039_, v___x_1093_);
return v___x_1094_;
}
}
}
}
else
{
lean_object* v_size_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; 
v_size_1101_ = lean_ctor_get(v_r_1022_, 0);
v___x_1102_ = lean_unsigned_to_nat(1u);
v___x_1103_ = lean_nat_add(v___x_1102_, v_size_1101_);
v___x_1104_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1104_, 0, v___x_1103_);
lean_ctor_set(v___x_1104_, 1, v_k_1019_);
lean_ctor_set(v___x_1104_, 2, v_v_1020_);
lean_ctor_set(v___x_1104_, 3, v_l_1021_);
lean_ctor_set(v___x_1104_, 4, v_r_1022_);
return v___x_1104_;
}
}
else
{
if (!lean_is_scalar(v_l_1021_))
{
lean_object* v_l_1105_; 
v_l_1105_ = lean_ctor_get(v_l_1021_, 3);
if (!lean_is_scalar(v_l_1105_))
{
lean_object* v_r_1106_; 
lean_inc_ref(v_l_1105_);
v_r_1106_ = lean_ctor_get(v_l_1021_, 4);
lean_inc(v_r_1106_);
if (!lean_is_scalar(v_r_1106_))
{
lean_object* v_size_1107_; lean_object* v_k_1108_; lean_object* v_v_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1121_; 
v_size_1107_ = lean_ctor_get(v_l_1021_, 0);
v_k_1108_ = lean_ctor_get(v_l_1021_, 1);
v_v_1109_ = lean_ctor_get(v_l_1021_, 2);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_l_1021_);
if (v_isSharedCheck_1121_ == 0)
{
lean_object* v_unused_1122_; lean_object* v_unused_1123_; 
v_unused_1122_ = lean_ctor_get(v_l_1021_, 4);
lean_dec(v_unused_1122_);
v_unused_1123_ = lean_ctor_get(v_l_1021_, 3);
lean_dec(v_unused_1123_);
v___x_1111_ = v_l_1021_;
v_isShared_1112_ = v_isSharedCheck_1121_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_v_1109_);
lean_inc(v_k_1108_);
lean_inc(v_size_1107_);
lean_dec(v_l_1021_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1121_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v_size_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1118_; 
v_size_1113_ = lean_ctor_get(v_r_1106_, 0);
v___x_1114_ = lean_unsigned_to_nat(1u);
v___x_1115_ = lean_nat_add(v___x_1114_, v_size_1107_);
lean_dec(v_size_1107_);
v___x_1116_ = lean_nat_add(v___x_1114_, v_size_1113_);
if (v_isShared_1112_ == 0)
{
lean_ctor_set(v___x_1111_, 4, v_r_1022_);
lean_ctor_set(v___x_1111_, 3, v_r_1106_);
lean_ctor_set(v___x_1111_, 2, v_v_1020_);
lean_ctor_set(v___x_1111_, 1, v_k_1019_);
lean_ctor_set(v___x_1111_, 0, v___x_1116_);
v___x_1118_ = v___x_1111_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v___x_1116_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v_k_1019_);
lean_ctor_set(v_reuseFailAlloc_1120_, 2, v_v_1020_);
lean_ctor_set(v_reuseFailAlloc_1120_, 3, v_r_1106_);
lean_ctor_set(v_reuseFailAlloc_1120_, 4, v_r_1022_);
v___x_1118_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
lean_object* v___x_1119_; 
v___x_1119_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1115_);
lean_ctor_set(v___x_1119_, 1, v_k_1108_);
lean_ctor_set(v___x_1119_, 2, v_v_1109_);
lean_ctor_set(v___x_1119_, 3, v_l_1105_);
lean_ctor_set(v___x_1119_, 4, v___x_1118_);
return v___x_1119_;
}
}
}
else
{
lean_object* v_k_1124_; lean_object* v_v_1125_; lean_object* v___x_1127_; uint8_t v_isShared_1128_; uint8_t v_isSharedCheck_1135_; 
v_k_1124_ = lean_ctor_get(v_l_1021_, 1);
v_v_1125_ = lean_ctor_get(v_l_1021_, 2);
v_isSharedCheck_1135_ = !lean_is_exclusive(v_l_1021_);
if (v_isSharedCheck_1135_ == 0)
{
lean_object* v_unused_1136_; lean_object* v_unused_1137_; lean_object* v_unused_1138_; 
v_unused_1136_ = lean_ctor_get(v_l_1021_, 4);
lean_dec(v_unused_1136_);
v_unused_1137_ = lean_ctor_get(v_l_1021_, 3);
lean_dec(v_unused_1137_);
v_unused_1138_ = lean_ctor_get(v_l_1021_, 0);
lean_dec(v_unused_1138_);
v___x_1127_ = v_l_1021_;
v_isShared_1128_ = v_isSharedCheck_1135_;
goto v_resetjp_1126_;
}
else
{
lean_inc(v_v_1125_);
lean_inc(v_k_1124_);
lean_dec(v_l_1021_);
v___x_1127_ = lean_box(0);
v_isShared_1128_ = v_isSharedCheck_1135_;
goto v_resetjp_1126_;
}
v_resetjp_1126_:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1132_; 
v___x_1129_ = lean_unsigned_to_nat(3u);
v___x_1130_ = lean_unsigned_to_nat(1u);
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 3, v_r_1106_);
lean_ctor_set(v___x_1127_, 2, v_v_1020_);
lean_ctor_set(v___x_1127_, 1, v_k_1019_);
lean_ctor_set(v___x_1127_, 0, v___x_1130_);
v___x_1132_ = v___x_1127_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v___x_1130_);
lean_ctor_set(v_reuseFailAlloc_1134_, 1, v_k_1019_);
lean_ctor_set(v_reuseFailAlloc_1134_, 2, v_v_1020_);
lean_ctor_set(v_reuseFailAlloc_1134_, 3, v_r_1106_);
lean_ctor_set(v_reuseFailAlloc_1134_, 4, v_r_1106_);
v___x_1132_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
lean_object* v___x_1133_; 
v___x_1133_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1129_);
lean_ctor_set(v___x_1133_, 1, v_k_1124_);
lean_ctor_set(v___x_1133_, 2, v_v_1125_);
lean_ctor_set(v___x_1133_, 3, v_l_1105_);
lean_ctor_set(v___x_1133_, 4, v___x_1132_);
return v___x_1133_;
}
}
}
}
else
{
lean_object* v_r_1139_; 
v_r_1139_ = lean_ctor_get(v_l_1021_, 4);
lean_inc(v_r_1139_);
if (!lean_is_scalar(v_r_1139_))
{
lean_object* v_k_1140_; lean_object* v_v_1141_; lean_object* v___x_1143_; uint8_t v_isShared_1144_; uint8_t v_isSharedCheck_1163_; 
lean_inc(v_l_1105_);
v_k_1140_ = lean_ctor_get(v_l_1021_, 1);
v_v_1141_ = lean_ctor_get(v_l_1021_, 2);
v_isSharedCheck_1163_ = !lean_is_exclusive(v_l_1021_);
if (v_isSharedCheck_1163_ == 0)
{
lean_object* v_unused_1164_; lean_object* v_unused_1165_; lean_object* v_unused_1166_; 
v_unused_1164_ = lean_ctor_get(v_l_1021_, 4);
lean_dec(v_unused_1164_);
v_unused_1165_ = lean_ctor_get(v_l_1021_, 3);
lean_dec(v_unused_1165_);
v_unused_1166_ = lean_ctor_get(v_l_1021_, 0);
lean_dec(v_unused_1166_);
v___x_1143_ = v_l_1021_;
v_isShared_1144_ = v_isSharedCheck_1163_;
goto v_resetjp_1142_;
}
else
{
lean_inc(v_v_1141_);
lean_inc(v_k_1140_);
lean_dec(v_l_1021_);
v___x_1143_ = lean_box(0);
v_isShared_1144_ = v_isSharedCheck_1163_;
goto v_resetjp_1142_;
}
v_resetjp_1142_:
{
lean_object* v_k_1145_; lean_object* v_v_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1159_; 
v_k_1145_ = lean_ctor_get(v_r_1139_, 1);
v_v_1146_ = lean_ctor_get(v_r_1139_, 2);
v_isSharedCheck_1159_ = !lean_is_exclusive(v_r_1139_);
if (v_isSharedCheck_1159_ == 0)
{
lean_object* v_unused_1160_; lean_object* v_unused_1161_; lean_object* v_unused_1162_; 
v_unused_1160_ = lean_ctor_get(v_r_1139_, 4);
lean_dec(v_unused_1160_);
v_unused_1161_ = lean_ctor_get(v_r_1139_, 3);
lean_dec(v_unused_1161_);
v_unused_1162_ = lean_ctor_get(v_r_1139_, 0);
lean_dec(v_unused_1162_);
v___x_1148_ = v_r_1139_;
v_isShared_1149_ = v_isSharedCheck_1159_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_v_1146_);
lean_inc(v_k_1145_);
lean_dec(v_r_1139_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1159_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1153_; 
v___x_1150_ = lean_unsigned_to_nat(3u);
v___x_1151_ = lean_unsigned_to_nat(1u);
if (v_isShared_1149_ == 0)
{
lean_ctor_set(v___x_1148_, 4, v_l_1105_);
lean_ctor_set(v___x_1148_, 3, v_l_1105_);
lean_ctor_set(v___x_1148_, 2, v_v_1141_);
lean_ctor_set(v___x_1148_, 1, v_k_1140_);
lean_ctor_set(v___x_1148_, 0, v___x_1151_);
v___x_1153_ = v___x_1148_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v___x_1151_);
lean_ctor_set(v_reuseFailAlloc_1158_, 1, v_k_1140_);
lean_ctor_set(v_reuseFailAlloc_1158_, 2, v_v_1141_);
lean_ctor_set(v_reuseFailAlloc_1158_, 3, v_l_1105_);
lean_ctor_set(v_reuseFailAlloc_1158_, 4, v_l_1105_);
v___x_1153_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
lean_object* v___x_1155_; 
if (v_isShared_1144_ == 0)
{
lean_ctor_set(v___x_1143_, 4, v_l_1105_);
lean_ctor_set(v___x_1143_, 2, v_v_1020_);
lean_ctor_set(v___x_1143_, 1, v_k_1019_);
lean_ctor_set(v___x_1143_, 0, v___x_1151_);
v___x_1155_ = v___x_1143_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v___x_1151_);
lean_ctor_set(v_reuseFailAlloc_1157_, 1, v_k_1019_);
lean_ctor_set(v_reuseFailAlloc_1157_, 2, v_v_1020_);
lean_ctor_set(v_reuseFailAlloc_1157_, 3, v_l_1105_);
lean_ctor_set(v_reuseFailAlloc_1157_, 4, v_l_1105_);
v___x_1155_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
lean_object* v___x_1156_; 
v___x_1156_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1150_);
lean_ctor_set(v___x_1156_, 1, v_k_1145_);
lean_ctor_set(v___x_1156_, 2, v_v_1146_);
lean_ctor_set(v___x_1156_, 3, v___x_1153_);
lean_ctor_set(v___x_1156_, 4, v___x_1155_);
return v___x_1156_;
}
}
}
}
}
else
{
lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1167_ = lean_unsigned_to_nat(2u);
v___x_1168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1167_);
lean_ctor_set(v___x_1168_, 1, v_k_1019_);
lean_ctor_set(v___x_1168_, 2, v_v_1020_);
lean_ctor_set(v___x_1168_, 3, v_l_1021_);
lean_ctor_set(v___x_1168_, 4, v_r_1139_);
return v___x_1168_;
}
}
}
else
{
lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1169_ = lean_unsigned_to_nat(1u);
v___x_1170_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1169_);
lean_ctor_set(v___x_1170_, 1, v_k_1019_);
lean_ctor_set(v___x_1170_, 2, v_v_1020_);
lean_ctor_set(v___x_1170_, 3, v_l_1021_);
lean_ctor_set(v___x_1170_, 4, v_l_1021_);
return v___x_1170_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceL_x21(lean_object* v_00_u03b1_1171_, lean_object* v_00_u03b2_1172_, lean_object* v_k_1173_, lean_object* v_v_1174_, lean_object* v_l_1175_, lean_object* v_r_1176_){
_start:
{
if (!lean_is_scalar(v_r_1176_))
{
if (!lean_is_scalar(v_l_1175_))
{
lean_object* v_size_1177_; lean_object* v_size_1178_; lean_object* v_k_1179_; lean_object* v_v_1180_; lean_object* v_l_1181_; lean_object* v_r_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; uint8_t v___x_1185_; 
v_size_1177_ = lean_ctor_get(v_r_1176_, 0);
v_size_1178_ = lean_ctor_get(v_l_1175_, 0);
v_k_1179_ = lean_ctor_get(v_l_1175_, 1);
v_v_1180_ = lean_ctor_get(v_l_1175_, 2);
v_l_1181_ = lean_ctor_get(v_l_1175_, 3);
v_r_1182_ = lean_ctor_get(v_l_1175_, 4);
lean_inc(v_r_1182_);
v___x_1183_ = lean_unsigned_to_nat(3u);
v___x_1184_ = lean_nat_mul(v___x_1183_, v_size_1177_);
v___x_1185_ = lean_nat_dec_lt(v___x_1184_, v_size_1178_);
lean_dec(v___x_1184_);
if (v___x_1185_ == 0)
{
lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
lean_dec(v_r_1182_);
v___x_1186_ = lean_unsigned_to_nat(1u);
v___x_1187_ = lean_nat_add(v___x_1186_, v_size_1178_);
v___x_1188_ = lean_nat_add(v___x_1187_, v_size_1177_);
lean_dec(v___x_1187_);
v___x_1189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
lean_ctor_set(v___x_1189_, 1, v_k_1173_);
lean_ctor_set(v___x_1189_, 2, v_v_1174_);
lean_ctor_set(v___x_1189_, 3, v_l_1175_);
lean_ctor_set(v___x_1189_, 4, v_r_1176_);
return v___x_1189_;
}
else
{
lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1249_; 
lean_inc(v_l_1181_);
lean_inc(v_v_1180_);
lean_inc(v_k_1179_);
lean_inc(v_size_1178_);
v_isSharedCheck_1249_ = !lean_is_exclusive(v_l_1175_);
if (v_isSharedCheck_1249_ == 0)
{
lean_object* v_unused_1250_; lean_object* v_unused_1251_; lean_object* v_unused_1252_; lean_object* v_unused_1253_; lean_object* v_unused_1254_; 
v_unused_1250_ = lean_ctor_get(v_l_1175_, 4);
lean_dec(v_unused_1250_);
v_unused_1251_ = lean_ctor_get(v_l_1175_, 3);
lean_dec(v_unused_1251_);
v_unused_1252_ = lean_ctor_get(v_l_1175_, 2);
lean_dec(v_unused_1252_);
v_unused_1253_ = lean_ctor_get(v_l_1175_, 1);
lean_dec(v_unused_1253_);
v_unused_1254_ = lean_ctor_get(v_l_1175_, 0);
lean_dec(v_unused_1254_);
v___x_1191_ = v_l_1175_;
v_isShared_1192_ = v_isSharedCheck_1249_;
goto v_resetjp_1190_;
}
else
{
lean_dec(v_l_1175_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1249_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v___x_1193_; 
v___x_1193_ = lean_box(1);
if (!lean_is_scalar(v_l_1181_))
{
if (!lean_is_scalar(v_r_1182_))
{
lean_object* v_size_1194_; lean_object* v_size_1195_; lean_object* v_k_1196_; lean_object* v_v_1197_; lean_object* v_l_1198_; lean_object* v_r_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; uint8_t v___x_1202_; 
v_size_1194_ = lean_ctor_get(v_l_1181_, 0);
v_size_1195_ = lean_ctor_get(v_r_1182_, 0);
v_k_1196_ = lean_ctor_get(v_r_1182_, 1);
v_v_1197_ = lean_ctor_get(v_r_1182_, 2);
v_l_1198_ = lean_ctor_get(v_r_1182_, 3);
v_r_1199_ = lean_ctor_get(v_r_1182_, 4);
v___x_1200_ = lean_unsigned_to_nat(2u);
v___x_1201_ = lean_nat_mul(v___x_1200_, v_size_1194_);
v___x_1202_ = lean_nat_dec_lt(v_size_1195_, v___x_1201_);
lean_dec(v___x_1201_);
if (v___x_1202_ == 0)
{
lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1230_; 
lean_inc(v_r_1199_);
lean_inc(v_l_1198_);
lean_inc(v_v_1197_);
lean_inc(v_k_1196_);
v_isSharedCheck_1230_ = !lean_is_exclusive(v_r_1182_);
if (v_isSharedCheck_1230_ == 0)
{
lean_object* v_unused_1231_; lean_object* v_unused_1232_; lean_object* v_unused_1233_; lean_object* v_unused_1234_; lean_object* v_unused_1235_; 
v_unused_1231_ = lean_ctor_get(v_r_1182_, 4);
lean_dec(v_unused_1231_);
v_unused_1232_ = lean_ctor_get(v_r_1182_, 3);
lean_dec(v_unused_1232_);
v_unused_1233_ = lean_ctor_get(v_r_1182_, 2);
lean_dec(v_unused_1233_);
v_unused_1234_ = lean_ctor_get(v_r_1182_, 1);
lean_dec(v_unused_1234_);
v_unused_1235_ = lean_ctor_get(v_r_1182_, 0);
lean_dec(v_unused_1235_);
v___x_1204_ = v_r_1182_;
v_isShared_1205_ = v_isSharedCheck_1230_;
goto v_resetjp_1203_;
}
else
{
lean_dec(v_r_1182_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1230_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___y_1210_; lean_object* v___y_1211_; lean_object* v___y_1212_; lean_object* v___x_1220_; lean_object* v___y_1222_; 
v___x_1206_ = lean_unsigned_to_nat(1u);
v___x_1207_ = lean_nat_add(v___x_1206_, v_size_1178_);
lean_dec(v_size_1178_);
v___x_1208_ = lean_nat_add(v___x_1207_, v_size_1177_);
lean_dec(v___x_1207_);
v___x_1220_ = lean_nat_add(v___x_1206_, v_size_1194_);
if (!lean_is_scalar(v_l_1198_))
{
lean_object* v_size_1228_; 
v_size_1228_ = lean_ctor_get(v_l_1198_, 0);
lean_inc(v_size_1228_);
v___y_1222_ = v_size_1228_;
goto v___jp_1221_;
}
else
{
lean_object* v___x_1229_; 
v___x_1229_ = lean_unsigned_to_nat(0u);
v___y_1222_ = v___x_1229_;
goto v___jp_1221_;
}
v___jp_1209_:
{
lean_object* v___x_1213_; lean_object* v___x_1215_; 
v___x_1213_ = lean_nat_add(v___y_1211_, v___y_1212_);
lean_dec(v___y_1212_);
lean_dec(v___y_1211_);
if (v_isShared_1205_ == 0)
{
lean_ctor_set(v___x_1204_, 4, v_r_1176_);
lean_ctor_set(v___x_1204_, 3, v_r_1199_);
lean_ctor_set(v___x_1204_, 2, v_v_1174_);
lean_ctor_set(v___x_1204_, 1, v_k_1173_);
lean_ctor_set(v___x_1204_, 0, v___x_1213_);
v___x_1215_ = v___x_1204_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v___x_1213_);
lean_ctor_set(v_reuseFailAlloc_1219_, 1, v_k_1173_);
lean_ctor_set(v_reuseFailAlloc_1219_, 2, v_v_1174_);
lean_ctor_set(v_reuseFailAlloc_1219_, 3, v_r_1199_);
lean_ctor_set(v_reuseFailAlloc_1219_, 4, v_r_1176_);
v___x_1215_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
lean_object* v___x_1217_; 
if (v_isShared_1192_ == 0)
{
lean_ctor_set(v___x_1191_, 4, v___x_1215_);
lean_ctor_set(v___x_1191_, 3, v___y_1210_);
lean_ctor_set(v___x_1191_, 2, v_v_1197_);
lean_ctor_set(v___x_1191_, 1, v_k_1196_);
lean_ctor_set(v___x_1191_, 0, v___x_1208_);
v___x_1217_ = v___x_1191_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v___x_1208_);
lean_ctor_set(v_reuseFailAlloc_1218_, 1, v_k_1196_);
lean_ctor_set(v_reuseFailAlloc_1218_, 2, v_v_1197_);
lean_ctor_set(v_reuseFailAlloc_1218_, 3, v___y_1210_);
lean_ctor_set(v_reuseFailAlloc_1218_, 4, v___x_1215_);
v___x_1217_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
return v___x_1217_;
}
}
}
v___jp_1221_:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; 
v___x_1223_ = lean_nat_add(v___x_1220_, v___y_1222_);
lean_dec(v___y_1222_);
lean_dec(v___x_1220_);
v___x_1224_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1224_, 0, v___x_1223_);
lean_ctor_set(v___x_1224_, 1, v_k_1179_);
lean_ctor_set(v___x_1224_, 2, v_v_1180_);
lean_ctor_set(v___x_1224_, 3, v_l_1181_);
lean_ctor_set(v___x_1224_, 4, v_l_1198_);
v___x_1225_ = lean_nat_add(v___x_1206_, v_size_1177_);
if (!lean_is_scalar(v_r_1199_))
{
lean_object* v_size_1226_; 
v_size_1226_ = lean_ctor_get(v_r_1199_, 0);
lean_inc(v_size_1226_);
v___y_1210_ = v___x_1224_;
v___y_1211_ = v___x_1225_;
v___y_1212_ = v_size_1226_;
goto v___jp_1209_;
}
else
{
lean_object* v___x_1227_; 
v___x_1227_ = lean_unsigned_to_nat(0u);
v___y_1210_ = v___x_1224_;
v___y_1211_ = v___x_1225_;
v___y_1212_ = v___x_1227_;
goto v___jp_1209_;
}
}
}
}
else
{
lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1242_; 
v___x_1236_ = lean_unsigned_to_nat(1u);
v___x_1237_ = lean_nat_add(v___x_1236_, v_size_1178_);
lean_dec(v_size_1178_);
v___x_1238_ = lean_nat_add(v___x_1237_, v_size_1177_);
lean_dec(v___x_1237_);
v___x_1239_ = lean_nat_add(v___x_1236_, v_size_1177_);
v___x_1240_ = lean_nat_add(v___x_1239_, v_size_1195_);
lean_dec(v___x_1239_);
if (v_isShared_1192_ == 0)
{
lean_ctor_set(v___x_1191_, 4, v_r_1176_);
lean_ctor_set(v___x_1191_, 3, v_r_1182_);
lean_ctor_set(v___x_1191_, 2, v_v_1174_);
lean_ctor_set(v___x_1191_, 1, v_k_1173_);
lean_ctor_set(v___x_1191_, 0, v___x_1240_);
v___x_1242_ = v___x_1191_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v___x_1240_);
lean_ctor_set(v_reuseFailAlloc_1244_, 1, v_k_1173_);
lean_ctor_set(v_reuseFailAlloc_1244_, 2, v_v_1174_);
lean_ctor_set(v_reuseFailAlloc_1244_, 3, v_r_1182_);
lean_ctor_set(v_reuseFailAlloc_1244_, 4, v_r_1176_);
v___x_1242_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
lean_object* v___x_1243_; 
v___x_1243_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1243_, 0, v___x_1238_);
lean_ctor_set(v___x_1243_, 1, v_k_1179_);
lean_ctor_set(v___x_1243_, 2, v_v_1180_);
lean_ctor_set(v___x_1243_, 3, v_l_1181_);
lean_ctor_set(v___x_1243_, 4, v___x_1242_);
return v___x_1243_;
}
}
}
else
{
lean_object* v___x_1245_; lean_object* v___x_1246_; 
lean_dec_ref_known(v_l_1181_, 5);
lean_del_object(v___x_1191_);
lean_dec(v_v_1180_);
lean_dec(v_k_1179_);
lean_dec(v_size_1178_);
lean_dec_ref_known(v_r_1176_, 5);
lean_dec(v_v_1174_);
lean_dec(v_k_1173_);
v___x_1245_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__3);
v___x_1246_ = l_panic___redArg(v___x_1193_, v___x_1245_);
return v___x_1246_;
}
}
else
{
lean_object* v___x_1247_; lean_object* v___x_1248_; 
lean_del_object(v___x_1191_);
lean_dec(v_r_1182_);
lean_dec(v_v_1180_);
lean_dec(v_k_1179_);
lean_dec(v_size_1178_);
lean_dec_ref_known(v_r_1176_, 5);
lean_dec(v_v_1174_);
lean_dec(v_k_1173_);
v___x_1247_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__4);
v___x_1248_ = l_panic___redArg(v___x_1193_, v___x_1247_);
return v___x_1248_;
}
}
}
}
else
{
lean_object* v_size_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
v_size_1255_ = lean_ctor_get(v_r_1176_, 0);
v___x_1256_ = lean_unsigned_to_nat(1u);
v___x_1257_ = lean_nat_add(v___x_1256_, v_size_1255_);
v___x_1258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1257_);
lean_ctor_set(v___x_1258_, 1, v_k_1173_);
lean_ctor_set(v___x_1258_, 2, v_v_1174_);
lean_ctor_set(v___x_1258_, 3, v_l_1175_);
lean_ctor_set(v___x_1258_, 4, v_r_1176_);
return v___x_1258_;
}
}
else
{
if (!lean_is_scalar(v_l_1175_))
{
lean_object* v_l_1259_; 
v_l_1259_ = lean_ctor_get(v_l_1175_, 3);
if (!lean_is_scalar(v_l_1259_))
{
lean_object* v_r_1260_; 
lean_inc_ref(v_l_1259_);
v_r_1260_ = lean_ctor_get(v_l_1175_, 4);
lean_inc(v_r_1260_);
if (!lean_is_scalar(v_r_1260_))
{
lean_object* v_size_1261_; lean_object* v_k_1262_; lean_object* v_v_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1275_; 
v_size_1261_ = lean_ctor_get(v_l_1175_, 0);
v_k_1262_ = lean_ctor_get(v_l_1175_, 1);
v_v_1263_ = lean_ctor_get(v_l_1175_, 2);
v_isSharedCheck_1275_ = !lean_is_exclusive(v_l_1175_);
if (v_isSharedCheck_1275_ == 0)
{
lean_object* v_unused_1276_; lean_object* v_unused_1277_; 
v_unused_1276_ = lean_ctor_get(v_l_1175_, 4);
lean_dec(v_unused_1276_);
v_unused_1277_ = lean_ctor_get(v_l_1175_, 3);
lean_dec(v_unused_1277_);
v___x_1265_ = v_l_1175_;
v_isShared_1266_ = v_isSharedCheck_1275_;
goto v_resetjp_1264_;
}
else
{
lean_inc(v_v_1263_);
lean_inc(v_k_1262_);
lean_inc(v_size_1261_);
lean_dec(v_l_1175_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1275_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v_size_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1272_; 
v_size_1267_ = lean_ctor_get(v_r_1260_, 0);
v___x_1268_ = lean_unsigned_to_nat(1u);
v___x_1269_ = lean_nat_add(v___x_1268_, v_size_1261_);
lean_dec(v_size_1261_);
v___x_1270_ = lean_nat_add(v___x_1268_, v_size_1267_);
if (v_isShared_1266_ == 0)
{
lean_ctor_set(v___x_1265_, 4, v_r_1176_);
lean_ctor_set(v___x_1265_, 3, v_r_1260_);
lean_ctor_set(v___x_1265_, 2, v_v_1174_);
lean_ctor_set(v___x_1265_, 1, v_k_1173_);
lean_ctor_set(v___x_1265_, 0, v___x_1270_);
v___x_1272_ = v___x_1265_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v___x_1270_);
lean_ctor_set(v_reuseFailAlloc_1274_, 1, v_k_1173_);
lean_ctor_set(v_reuseFailAlloc_1274_, 2, v_v_1174_);
lean_ctor_set(v_reuseFailAlloc_1274_, 3, v_r_1260_);
lean_ctor_set(v_reuseFailAlloc_1274_, 4, v_r_1176_);
v___x_1272_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
lean_object* v___x_1273_; 
v___x_1273_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1269_);
lean_ctor_set(v___x_1273_, 1, v_k_1262_);
lean_ctor_set(v___x_1273_, 2, v_v_1263_);
lean_ctor_set(v___x_1273_, 3, v_l_1259_);
lean_ctor_set(v___x_1273_, 4, v___x_1272_);
return v___x_1273_;
}
}
}
else
{
lean_object* v_k_1278_; lean_object* v_v_1279_; lean_object* v___x_1281_; uint8_t v_isShared_1282_; uint8_t v_isSharedCheck_1289_; 
v_k_1278_ = lean_ctor_get(v_l_1175_, 1);
v_v_1279_ = lean_ctor_get(v_l_1175_, 2);
v_isSharedCheck_1289_ = !lean_is_exclusive(v_l_1175_);
if (v_isSharedCheck_1289_ == 0)
{
lean_object* v_unused_1290_; lean_object* v_unused_1291_; lean_object* v_unused_1292_; 
v_unused_1290_ = lean_ctor_get(v_l_1175_, 4);
lean_dec(v_unused_1290_);
v_unused_1291_ = lean_ctor_get(v_l_1175_, 3);
lean_dec(v_unused_1291_);
v_unused_1292_ = lean_ctor_get(v_l_1175_, 0);
lean_dec(v_unused_1292_);
v___x_1281_ = v_l_1175_;
v_isShared_1282_ = v_isSharedCheck_1289_;
goto v_resetjp_1280_;
}
else
{
lean_inc(v_v_1279_);
lean_inc(v_k_1278_);
lean_dec(v_l_1175_);
v___x_1281_ = lean_box(0);
v_isShared_1282_ = v_isSharedCheck_1289_;
goto v_resetjp_1280_;
}
v_resetjp_1280_:
{
lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1286_; 
v___x_1283_ = lean_unsigned_to_nat(3u);
v___x_1284_ = lean_unsigned_to_nat(1u);
if (v_isShared_1282_ == 0)
{
lean_ctor_set(v___x_1281_, 3, v_r_1260_);
lean_ctor_set(v___x_1281_, 2, v_v_1174_);
lean_ctor_set(v___x_1281_, 1, v_k_1173_);
lean_ctor_set(v___x_1281_, 0, v___x_1284_);
v___x_1286_ = v___x_1281_;
goto v_reusejp_1285_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v___x_1284_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_k_1173_);
lean_ctor_set(v_reuseFailAlloc_1288_, 2, v_v_1174_);
lean_ctor_set(v_reuseFailAlloc_1288_, 3, v_r_1260_);
lean_ctor_set(v_reuseFailAlloc_1288_, 4, v_r_1260_);
v___x_1286_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1285_;
}
v_reusejp_1285_:
{
lean_object* v___x_1287_; 
v___x_1287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1283_);
lean_ctor_set(v___x_1287_, 1, v_k_1278_);
lean_ctor_set(v___x_1287_, 2, v_v_1279_);
lean_ctor_set(v___x_1287_, 3, v_l_1259_);
lean_ctor_set(v___x_1287_, 4, v___x_1286_);
return v___x_1287_;
}
}
}
}
else
{
lean_object* v_r_1293_; 
v_r_1293_ = lean_ctor_get(v_l_1175_, 4);
lean_inc(v_r_1293_);
if (!lean_is_scalar(v_r_1293_))
{
lean_object* v_k_1294_; lean_object* v_v_1295_; lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1317_; 
lean_inc(v_l_1259_);
v_k_1294_ = lean_ctor_get(v_l_1175_, 1);
v_v_1295_ = lean_ctor_get(v_l_1175_, 2);
v_isSharedCheck_1317_ = !lean_is_exclusive(v_l_1175_);
if (v_isSharedCheck_1317_ == 0)
{
lean_object* v_unused_1318_; lean_object* v_unused_1319_; lean_object* v_unused_1320_; 
v_unused_1318_ = lean_ctor_get(v_l_1175_, 4);
lean_dec(v_unused_1318_);
v_unused_1319_ = lean_ctor_get(v_l_1175_, 3);
lean_dec(v_unused_1319_);
v_unused_1320_ = lean_ctor_get(v_l_1175_, 0);
lean_dec(v_unused_1320_);
v___x_1297_ = v_l_1175_;
v_isShared_1298_ = v_isSharedCheck_1317_;
goto v_resetjp_1296_;
}
else
{
lean_inc(v_v_1295_);
lean_inc(v_k_1294_);
lean_dec(v_l_1175_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1317_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
lean_object* v_k_1299_; lean_object* v_v_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1313_; 
v_k_1299_ = lean_ctor_get(v_r_1293_, 1);
v_v_1300_ = lean_ctor_get(v_r_1293_, 2);
v_isSharedCheck_1313_ = !lean_is_exclusive(v_r_1293_);
if (v_isSharedCheck_1313_ == 0)
{
lean_object* v_unused_1314_; lean_object* v_unused_1315_; lean_object* v_unused_1316_; 
v_unused_1314_ = lean_ctor_get(v_r_1293_, 4);
lean_dec(v_unused_1314_);
v_unused_1315_ = lean_ctor_get(v_r_1293_, 3);
lean_dec(v_unused_1315_);
v_unused_1316_ = lean_ctor_get(v_r_1293_, 0);
lean_dec(v_unused_1316_);
v___x_1302_ = v_r_1293_;
v_isShared_1303_ = v_isSharedCheck_1313_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_v_1300_);
lean_inc(v_k_1299_);
lean_dec(v_r_1293_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1313_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1307_; 
v___x_1304_ = lean_unsigned_to_nat(3u);
v___x_1305_ = lean_unsigned_to_nat(1u);
if (v_isShared_1303_ == 0)
{
lean_ctor_set(v___x_1302_, 4, v_l_1259_);
lean_ctor_set(v___x_1302_, 3, v_l_1259_);
lean_ctor_set(v___x_1302_, 2, v_v_1295_);
lean_ctor_set(v___x_1302_, 1, v_k_1294_);
lean_ctor_set(v___x_1302_, 0, v___x_1305_);
v___x_1307_ = v___x_1302_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1312_; 
v_reuseFailAlloc_1312_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1312_, 0, v___x_1305_);
lean_ctor_set(v_reuseFailAlloc_1312_, 1, v_k_1294_);
lean_ctor_set(v_reuseFailAlloc_1312_, 2, v_v_1295_);
lean_ctor_set(v_reuseFailAlloc_1312_, 3, v_l_1259_);
lean_ctor_set(v_reuseFailAlloc_1312_, 4, v_l_1259_);
v___x_1307_ = v_reuseFailAlloc_1312_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
lean_object* v___x_1309_; 
if (v_isShared_1298_ == 0)
{
lean_ctor_set(v___x_1297_, 4, v_l_1259_);
lean_ctor_set(v___x_1297_, 2, v_v_1174_);
lean_ctor_set(v___x_1297_, 1, v_k_1173_);
lean_ctor_set(v___x_1297_, 0, v___x_1305_);
v___x_1309_ = v___x_1297_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1311_; 
v_reuseFailAlloc_1311_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1311_, 0, v___x_1305_);
lean_ctor_set(v_reuseFailAlloc_1311_, 1, v_k_1173_);
lean_ctor_set(v_reuseFailAlloc_1311_, 2, v_v_1174_);
lean_ctor_set(v_reuseFailAlloc_1311_, 3, v_l_1259_);
lean_ctor_set(v_reuseFailAlloc_1311_, 4, v_l_1259_);
v___x_1309_ = v_reuseFailAlloc_1311_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
lean_object* v___x_1310_; 
v___x_1310_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1310_, 0, v___x_1304_);
lean_ctor_set(v___x_1310_, 1, v_k_1299_);
lean_ctor_set(v___x_1310_, 2, v_v_1300_);
lean_ctor_set(v___x_1310_, 3, v___x_1307_);
lean_ctor_set(v___x_1310_, 4, v___x_1309_);
return v___x_1310_;
}
}
}
}
}
else
{
lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1321_ = lean_unsigned_to_nat(2u);
v___x_1322_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1322_, 0, v___x_1321_);
lean_ctor_set(v___x_1322_, 1, v_k_1173_);
lean_ctor_set(v___x_1322_, 2, v_v_1174_);
lean_ctor_set(v___x_1322_, 3, v_l_1175_);
lean_ctor_set(v___x_1322_, 4, v_r_1293_);
return v___x_1322_;
}
}
}
else
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1323_ = lean_unsigned_to_nat(1u);
v___x_1324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1324_, 0, v___x_1323_);
lean_ctor_set(v___x_1324_, 1, v_k_1173_);
lean_ctor_set(v___x_1324_, 2, v_v_1174_);
lean_ctor_set(v___x_1324_, 3, v_l_1175_);
lean_ctor_set(v___x_1324_, 4, v_l_1175_);
return v___x_1324_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceR___redArg(lean_object* v_k_1325_, lean_object* v_v_1326_, lean_object* v_l_1327_, lean_object* v_r_1328_){
_start:
{
if (!lean_is_scalar(v_l_1327_))
{
if (!lean_is_scalar(v_r_1328_))
{
lean_object* v_size_1329_; lean_object* v_size_1330_; lean_object* v_k_1331_; lean_object* v_v_1332_; lean_object* v_l_1333_; lean_object* v_r_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; uint8_t v___x_1337_; 
v_size_1329_ = lean_ctor_get(v_l_1327_, 0);
v_size_1330_ = lean_ctor_get(v_r_1328_, 0);
v_k_1331_ = lean_ctor_get(v_r_1328_, 1);
v_v_1332_ = lean_ctor_get(v_r_1328_, 2);
v_l_1333_ = lean_ctor_get(v_r_1328_, 3);
lean_inc(v_l_1333_);
v_r_1334_ = lean_ctor_get(v_r_1328_, 4);
v___x_1335_ = lean_unsigned_to_nat(3u);
v___x_1336_ = lean_nat_mul(v___x_1335_, v_size_1329_);
v___x_1337_ = lean_nat_dec_lt(v___x_1336_, v_size_1330_);
lean_dec(v___x_1336_);
if (v___x_1337_ == 0)
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
lean_dec(v_l_1333_);
v___x_1338_ = lean_unsigned_to_nat(1u);
v___x_1339_ = lean_nat_add(v___x_1338_, v_size_1329_);
v___x_1340_ = lean_nat_add(v___x_1339_, v_size_1330_);
lean_dec(v___x_1339_);
v___x_1341_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1341_, 0, v___x_1340_);
lean_ctor_set(v___x_1341_, 1, v_k_1325_);
lean_ctor_set(v___x_1341_, 2, v_v_1326_);
lean_ctor_set(v___x_1341_, 3, v_l_1327_);
lean_ctor_set(v___x_1341_, 4, v_r_1328_);
return v___x_1341_;
}
else
{
lean_object* v___x_1343_; uint8_t v_isShared_1344_; uint8_t v_isSharedCheck_1394_; 
lean_inc(v_r_1334_);
lean_inc(v_v_1332_);
lean_inc(v_k_1331_);
lean_inc(v_size_1330_);
v_isSharedCheck_1394_ = !lean_is_exclusive(v_r_1328_);
if (v_isSharedCheck_1394_ == 0)
{
lean_object* v_unused_1395_; lean_object* v_unused_1396_; lean_object* v_unused_1397_; lean_object* v_unused_1398_; lean_object* v_unused_1399_; 
v_unused_1395_ = lean_ctor_get(v_r_1328_, 4);
lean_dec(v_unused_1395_);
v_unused_1396_ = lean_ctor_get(v_r_1328_, 3);
lean_dec(v_unused_1396_);
v_unused_1397_ = lean_ctor_get(v_r_1328_, 2);
lean_dec(v_unused_1397_);
v_unused_1398_ = lean_ctor_get(v_r_1328_, 1);
lean_dec(v_unused_1398_);
v_unused_1399_ = lean_ctor_get(v_r_1328_, 0);
lean_dec(v_unused_1399_);
v___x_1343_ = v_r_1328_;
v_isShared_1344_ = v_isSharedCheck_1394_;
goto v_resetjp_1342_;
}
else
{
lean_dec(v_r_1328_);
v___x_1343_ = lean_box(0);
v_isShared_1344_ = v_isSharedCheck_1394_;
goto v_resetjp_1342_;
}
v_resetjp_1342_:
{
lean_object* v_size_1345_; lean_object* v_k_1346_; lean_object* v_v_1347_; lean_object* v_l_1348_; lean_object* v_r_1349_; lean_object* v_size_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; uint8_t v___x_1353_; 
v_size_1345_ = lean_ctor_get(v_l_1333_, 0);
v_k_1346_ = lean_ctor_get(v_l_1333_, 1);
v_v_1347_ = lean_ctor_get(v_l_1333_, 2);
v_l_1348_ = lean_ctor_get(v_l_1333_, 3);
v_r_1349_ = lean_ctor_get(v_l_1333_, 4);
v_size_1350_ = lean_ctor_get(v_r_1334_, 0);
v___x_1351_ = lean_unsigned_to_nat(2u);
v___x_1352_ = lean_nat_mul(v___x_1351_, v_size_1350_);
v___x_1353_ = lean_nat_dec_lt(v_size_1345_, v___x_1352_);
lean_dec(v___x_1352_);
if (v___x_1353_ == 0)
{
lean_object* v___x_1355_; uint8_t v_isShared_1356_; uint8_t v_isSharedCheck_1380_; 
lean_inc(v_r_1349_);
lean_inc(v_l_1348_);
lean_inc(v_v_1347_);
lean_inc(v_k_1346_);
v_isSharedCheck_1380_ = !lean_is_exclusive(v_l_1333_);
if (v_isSharedCheck_1380_ == 0)
{
lean_object* v_unused_1381_; lean_object* v_unused_1382_; lean_object* v_unused_1383_; lean_object* v_unused_1384_; lean_object* v_unused_1385_; 
v_unused_1381_ = lean_ctor_get(v_l_1333_, 4);
lean_dec(v_unused_1381_);
v_unused_1382_ = lean_ctor_get(v_l_1333_, 3);
lean_dec(v_unused_1382_);
v_unused_1383_ = lean_ctor_get(v_l_1333_, 2);
lean_dec(v_unused_1383_);
v_unused_1384_ = lean_ctor_get(v_l_1333_, 1);
lean_dec(v_unused_1384_);
v_unused_1385_ = lean_ctor_get(v_l_1333_, 0);
lean_dec(v_unused_1385_);
v___x_1355_ = v_l_1333_;
v_isShared_1356_ = v_isSharedCheck_1380_;
goto v_resetjp_1354_;
}
else
{
lean_dec(v_l_1333_);
v___x_1355_ = lean_box(0);
v_isShared_1356_ = v_isSharedCheck_1380_;
goto v_resetjp_1354_;
}
v_resetjp_1354_:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___y_1361_; lean_object* v___y_1362_; lean_object* v___y_1363_; lean_object* v___y_1372_; 
v___x_1357_ = lean_unsigned_to_nat(1u);
v___x_1358_ = lean_nat_add(v___x_1357_, v_size_1329_);
v___x_1359_ = lean_nat_add(v___x_1358_, v_size_1330_);
lean_dec(v_size_1330_);
if (!lean_is_scalar(v_l_1348_))
{
lean_object* v_size_1378_; 
v_size_1378_ = lean_ctor_get(v_l_1348_, 0);
lean_inc(v_size_1378_);
v___y_1372_ = v_size_1378_;
goto v___jp_1371_;
}
else
{
lean_object* v___x_1379_; 
v___x_1379_ = lean_unsigned_to_nat(0u);
v___y_1372_ = v___x_1379_;
goto v___jp_1371_;
}
v___jp_1360_:
{
lean_object* v___x_1364_; lean_object* v___x_1366_; 
v___x_1364_ = lean_nat_add(v___y_1362_, v___y_1363_);
lean_dec(v___y_1363_);
lean_dec(v___y_1362_);
if (v_isShared_1356_ == 0)
{
lean_ctor_set(v___x_1355_, 4, v_r_1334_);
lean_ctor_set(v___x_1355_, 3, v_r_1349_);
lean_ctor_set(v___x_1355_, 2, v_v_1332_);
lean_ctor_set(v___x_1355_, 1, v_k_1331_);
lean_ctor_set(v___x_1355_, 0, v___x_1364_);
v___x_1366_ = v___x_1355_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1370_; 
v_reuseFailAlloc_1370_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1370_, 0, v___x_1364_);
lean_ctor_set(v_reuseFailAlloc_1370_, 1, v_k_1331_);
lean_ctor_set(v_reuseFailAlloc_1370_, 2, v_v_1332_);
lean_ctor_set(v_reuseFailAlloc_1370_, 3, v_r_1349_);
lean_ctor_set(v_reuseFailAlloc_1370_, 4, v_r_1334_);
v___x_1366_ = v_reuseFailAlloc_1370_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
lean_object* v___x_1368_; 
if (v_isShared_1344_ == 0)
{
lean_ctor_set(v___x_1343_, 4, v___x_1366_);
lean_ctor_set(v___x_1343_, 3, v___y_1361_);
lean_ctor_set(v___x_1343_, 2, v_v_1347_);
lean_ctor_set(v___x_1343_, 1, v_k_1346_);
lean_ctor_set(v___x_1343_, 0, v___x_1359_);
v___x_1368_ = v___x_1343_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v___x_1359_);
lean_ctor_set(v_reuseFailAlloc_1369_, 1, v_k_1346_);
lean_ctor_set(v_reuseFailAlloc_1369_, 2, v_v_1347_);
lean_ctor_set(v_reuseFailAlloc_1369_, 3, v___y_1361_);
lean_ctor_set(v_reuseFailAlloc_1369_, 4, v___x_1366_);
v___x_1368_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
return v___x_1368_;
}
}
}
v___jp_1371_:
{
lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
v___x_1373_ = lean_nat_add(v___x_1358_, v___y_1372_);
lean_dec(v___y_1372_);
lean_dec(v___x_1358_);
v___x_1374_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1374_, 0, v___x_1373_);
lean_ctor_set(v___x_1374_, 1, v_k_1325_);
lean_ctor_set(v___x_1374_, 2, v_v_1326_);
lean_ctor_set(v___x_1374_, 3, v_l_1327_);
lean_ctor_set(v___x_1374_, 4, v_l_1348_);
v___x_1375_ = lean_nat_add(v___x_1357_, v_size_1350_);
if (!lean_is_scalar(v_r_1349_))
{
lean_object* v_size_1376_; 
v_size_1376_ = lean_ctor_get(v_r_1349_, 0);
lean_inc(v_size_1376_);
v___y_1361_ = v___x_1374_;
v___y_1362_ = v___x_1375_;
v___y_1363_ = v_size_1376_;
goto v___jp_1360_;
}
else
{
lean_object* v___x_1377_; 
v___x_1377_ = lean_unsigned_to_nat(0u);
v___y_1361_ = v___x_1374_;
v___y_1362_ = v___x_1375_;
v___y_1363_ = v___x_1377_;
goto v___jp_1360_;
}
}
}
}
else
{
lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1391_; 
v___x_1386_ = lean_unsigned_to_nat(1u);
v___x_1387_ = lean_nat_add(v___x_1386_, v_size_1329_);
v___x_1388_ = lean_nat_add(v___x_1387_, v_size_1330_);
lean_dec(v_size_1330_);
v___x_1389_ = lean_nat_add(v___x_1387_, v_size_1345_);
lean_dec(v___x_1387_);
if (v_isShared_1344_ == 0)
{
lean_ctor_set(v___x_1343_, 4, v_l_1333_);
lean_ctor_set(v___x_1343_, 3, v_l_1327_);
lean_ctor_set(v___x_1343_, 2, v_v_1326_);
lean_ctor_set(v___x_1343_, 1, v_k_1325_);
lean_ctor_set(v___x_1343_, 0, v___x_1389_);
v___x_1391_ = v___x_1343_;
goto v_reusejp_1390_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v___x_1389_);
lean_ctor_set(v_reuseFailAlloc_1393_, 1, v_k_1325_);
lean_ctor_set(v_reuseFailAlloc_1393_, 2, v_v_1326_);
lean_ctor_set(v_reuseFailAlloc_1393_, 3, v_l_1327_);
lean_ctor_set(v_reuseFailAlloc_1393_, 4, v_l_1333_);
v___x_1391_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1390_;
}
v_reusejp_1390_:
{
lean_object* v___x_1392_; 
v___x_1392_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1392_, 0, v___x_1388_);
lean_ctor_set(v___x_1392_, 1, v_k_1331_);
lean_ctor_set(v___x_1392_, 2, v_v_1332_);
lean_ctor_set(v___x_1392_, 3, v___x_1391_);
lean_ctor_set(v___x_1392_, 4, v_r_1334_);
return v___x_1392_;
}
}
}
}
}
else
{
lean_object* v_size_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v_size_1400_ = lean_ctor_get(v_l_1327_, 0);
v___x_1401_ = lean_unsigned_to_nat(1u);
v___x_1402_ = lean_nat_add(v___x_1401_, v_size_1400_);
v___x_1403_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1402_);
lean_ctor_set(v___x_1403_, 1, v_k_1325_);
lean_ctor_set(v___x_1403_, 2, v_v_1326_);
lean_ctor_set(v___x_1403_, 3, v_l_1327_);
lean_ctor_set(v___x_1403_, 4, v_r_1328_);
return v___x_1403_;
}
}
else
{
if (!lean_is_scalar(v_r_1328_))
{
lean_object* v_l_1404_; 
v_l_1404_ = lean_ctor_get(v_r_1328_, 3);
lean_inc(v_l_1404_);
if (!lean_is_scalar(v_l_1404_))
{
lean_object* v_r_1405_; lean_object* v_k_1406_; lean_object* v_v_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1429_; 
v_r_1405_ = lean_ctor_get(v_r_1328_, 4);
v_k_1406_ = lean_ctor_get(v_r_1328_, 1);
v_v_1407_ = lean_ctor_get(v_r_1328_, 2);
v_isSharedCheck_1429_ = !lean_is_exclusive(v_r_1328_);
if (v_isSharedCheck_1429_ == 0)
{
lean_object* v_unused_1430_; lean_object* v_unused_1431_; 
v_unused_1430_ = lean_ctor_get(v_r_1328_, 3);
lean_dec(v_unused_1430_);
v_unused_1431_ = lean_ctor_get(v_r_1328_, 0);
lean_dec(v_unused_1431_);
v___x_1409_ = v_r_1328_;
v_isShared_1410_ = v_isSharedCheck_1429_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_r_1405_);
lean_inc(v_v_1407_);
lean_inc(v_k_1406_);
lean_dec(v_r_1328_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1429_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v_k_1411_; lean_object* v_v_1412_; lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1425_; 
v_k_1411_ = lean_ctor_get(v_l_1404_, 1);
v_v_1412_ = lean_ctor_get(v_l_1404_, 2);
v_isSharedCheck_1425_ = !lean_is_exclusive(v_l_1404_);
if (v_isSharedCheck_1425_ == 0)
{
lean_object* v_unused_1426_; lean_object* v_unused_1427_; lean_object* v_unused_1428_; 
v_unused_1426_ = lean_ctor_get(v_l_1404_, 4);
lean_dec(v_unused_1426_);
v_unused_1427_ = lean_ctor_get(v_l_1404_, 3);
lean_dec(v_unused_1427_);
v_unused_1428_ = lean_ctor_get(v_l_1404_, 0);
lean_dec(v_unused_1428_);
v___x_1414_ = v_l_1404_;
v_isShared_1415_ = v_isSharedCheck_1425_;
goto v_resetjp_1413_;
}
else
{
lean_inc(v_v_1412_);
lean_inc(v_k_1411_);
lean_dec(v_l_1404_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1425_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1419_; 
v___x_1416_ = lean_unsigned_to_nat(3u);
v___x_1417_ = lean_unsigned_to_nat(1u);
lean_inc_n(v_r_1405_, 2);
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 4, v_r_1405_);
lean_ctor_set(v___x_1414_, 3, v_r_1405_);
lean_ctor_set(v___x_1414_, 2, v_v_1326_);
lean_ctor_set(v___x_1414_, 1, v_k_1325_);
lean_ctor_set(v___x_1414_, 0, v___x_1417_);
v___x_1419_ = v___x_1414_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v___x_1417_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v_k_1325_);
lean_ctor_set(v_reuseFailAlloc_1424_, 2, v_v_1326_);
lean_ctor_set(v_reuseFailAlloc_1424_, 3, v_r_1405_);
lean_ctor_set(v_reuseFailAlloc_1424_, 4, v_r_1405_);
v___x_1419_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
lean_object* v___x_1421_; 
lean_inc(v_r_1405_);
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 3, v_r_1405_);
lean_ctor_set(v___x_1409_, 0, v___x_1417_);
v___x_1421_ = v___x_1409_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v___x_1417_);
lean_ctor_set(v_reuseFailAlloc_1423_, 1, v_k_1406_);
lean_ctor_set(v_reuseFailAlloc_1423_, 2, v_v_1407_);
lean_ctor_set(v_reuseFailAlloc_1423_, 3, v_r_1405_);
lean_ctor_set(v_reuseFailAlloc_1423_, 4, v_r_1405_);
v___x_1421_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
lean_object* v___x_1422_; 
v___x_1422_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1422_, 0, v___x_1416_);
lean_ctor_set(v___x_1422_, 1, v_k_1411_);
lean_ctor_set(v___x_1422_, 2, v_v_1412_);
lean_ctor_set(v___x_1422_, 3, v___x_1419_);
lean_ctor_set(v___x_1422_, 4, v___x_1421_);
return v___x_1422_;
}
}
}
}
}
else
{
lean_object* v_r_1432_; 
v_r_1432_ = lean_ctor_get(v_r_1328_, 4);
lean_inc(v_r_1432_);
if (!lean_is_scalar(v_r_1432_))
{
lean_object* v_k_1433_; lean_object* v_v_1434_; lean_object* v___x_1436_; uint8_t v_isShared_1437_; uint8_t v_isSharedCheck_1444_; 
v_k_1433_ = lean_ctor_get(v_r_1328_, 1);
v_v_1434_ = lean_ctor_get(v_r_1328_, 2);
v_isSharedCheck_1444_ = !lean_is_exclusive(v_r_1328_);
if (v_isSharedCheck_1444_ == 0)
{
lean_object* v_unused_1445_; lean_object* v_unused_1446_; lean_object* v_unused_1447_; 
v_unused_1445_ = lean_ctor_get(v_r_1328_, 4);
lean_dec(v_unused_1445_);
v_unused_1446_ = lean_ctor_get(v_r_1328_, 3);
lean_dec(v_unused_1446_);
v_unused_1447_ = lean_ctor_get(v_r_1328_, 0);
lean_dec(v_unused_1447_);
v___x_1436_ = v_r_1328_;
v_isShared_1437_ = v_isSharedCheck_1444_;
goto v_resetjp_1435_;
}
else
{
lean_inc(v_v_1434_);
lean_inc(v_k_1433_);
lean_dec(v_r_1328_);
v___x_1436_ = lean_box(0);
v_isShared_1437_ = v_isSharedCheck_1444_;
goto v_resetjp_1435_;
}
v_resetjp_1435_:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1441_; 
v___x_1438_ = lean_unsigned_to_nat(3u);
v___x_1439_ = lean_unsigned_to_nat(1u);
if (v_isShared_1437_ == 0)
{
lean_ctor_set(v___x_1436_, 4, v_l_1404_);
lean_ctor_set(v___x_1436_, 2, v_v_1326_);
lean_ctor_set(v___x_1436_, 1, v_k_1325_);
lean_ctor_set(v___x_1436_, 0, v___x_1439_);
v___x_1441_ = v___x_1436_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v___x_1439_);
lean_ctor_set(v_reuseFailAlloc_1443_, 1, v_k_1325_);
lean_ctor_set(v_reuseFailAlloc_1443_, 2, v_v_1326_);
lean_ctor_set(v_reuseFailAlloc_1443_, 3, v_l_1404_);
lean_ctor_set(v_reuseFailAlloc_1443_, 4, v_l_1404_);
v___x_1441_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
lean_object* v___x_1442_; 
v___x_1442_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1438_);
lean_ctor_set(v___x_1442_, 1, v_k_1433_);
lean_ctor_set(v___x_1442_, 2, v_v_1434_);
lean_ctor_set(v___x_1442_, 3, v___x_1441_);
lean_ctor_set(v___x_1442_, 4, v_r_1432_);
return v___x_1442_;
}
}
}
else
{
lean_object* v___x_1448_; lean_object* v___x_1449_; 
v___x_1448_ = lean_unsigned_to_nat(2u);
v___x_1449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1449_, 0, v___x_1448_);
lean_ctor_set(v___x_1449_, 1, v_k_1325_);
lean_ctor_set(v___x_1449_, 2, v_v_1326_);
lean_ctor_set(v___x_1449_, 3, v_r_1432_);
lean_ctor_set(v___x_1449_, 4, v_r_1328_);
return v___x_1449_;
}
}
}
else
{
lean_object* v___x_1450_; lean_object* v___x_1451_; 
v___x_1450_ = lean_unsigned_to_nat(1u);
v___x_1451_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1450_);
lean_ctor_set(v___x_1451_, 1, v_k_1325_);
lean_ctor_set(v___x_1451_, 2, v_v_1326_);
lean_ctor_set(v___x_1451_, 3, v_r_1328_);
lean_ctor_set(v___x_1451_, 4, v_r_1328_);
return v___x_1451_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceR(lean_object* v_00_u03b1_1452_, lean_object* v_00_u03b2_1453_, lean_object* v_k_1454_, lean_object* v_v_1455_, lean_object* v_l_1456_, lean_object* v_r_1457_, lean_object* v_hlb_1458_, lean_object* v_hrb_1459_, lean_object* v_hlr_1460_){
_start:
{
if (!lean_is_scalar(v_l_1456_))
{
if (!lean_is_scalar(v_r_1457_))
{
lean_object* v_size_1461_; lean_object* v_size_1462_; lean_object* v_k_1463_; lean_object* v_v_1464_; lean_object* v_l_1465_; lean_object* v_r_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; uint8_t v___x_1469_; 
v_size_1461_ = lean_ctor_get(v_l_1456_, 0);
v_size_1462_ = lean_ctor_get(v_r_1457_, 0);
v_k_1463_ = lean_ctor_get(v_r_1457_, 1);
v_v_1464_ = lean_ctor_get(v_r_1457_, 2);
v_l_1465_ = lean_ctor_get(v_r_1457_, 3);
lean_inc(v_l_1465_);
v_r_1466_ = lean_ctor_get(v_r_1457_, 4);
v___x_1467_ = lean_unsigned_to_nat(3u);
v___x_1468_ = lean_nat_mul(v___x_1467_, v_size_1461_);
v___x_1469_ = lean_nat_dec_lt(v___x_1468_, v_size_1462_);
lean_dec(v___x_1468_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; 
lean_dec(v_l_1465_);
v___x_1470_ = lean_unsigned_to_nat(1u);
v___x_1471_ = lean_nat_add(v___x_1470_, v_size_1461_);
v___x_1472_ = lean_nat_add(v___x_1471_, v_size_1462_);
lean_dec(v___x_1471_);
v___x_1473_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1472_);
lean_ctor_set(v___x_1473_, 1, v_k_1454_);
lean_ctor_set(v___x_1473_, 2, v_v_1455_);
lean_ctor_set(v___x_1473_, 3, v_l_1456_);
lean_ctor_set(v___x_1473_, 4, v_r_1457_);
return v___x_1473_;
}
else
{
lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1526_; 
lean_inc(v_r_1466_);
lean_inc(v_v_1464_);
lean_inc(v_k_1463_);
lean_inc(v_size_1462_);
v_isSharedCheck_1526_ = !lean_is_exclusive(v_r_1457_);
if (v_isSharedCheck_1526_ == 0)
{
lean_object* v_unused_1527_; lean_object* v_unused_1528_; lean_object* v_unused_1529_; lean_object* v_unused_1530_; lean_object* v_unused_1531_; 
v_unused_1527_ = lean_ctor_get(v_r_1457_, 4);
lean_dec(v_unused_1527_);
v_unused_1528_ = lean_ctor_get(v_r_1457_, 3);
lean_dec(v_unused_1528_);
v_unused_1529_ = lean_ctor_get(v_r_1457_, 2);
lean_dec(v_unused_1529_);
v_unused_1530_ = lean_ctor_get(v_r_1457_, 1);
lean_dec(v_unused_1530_);
v_unused_1531_ = lean_ctor_get(v_r_1457_, 0);
lean_dec(v_unused_1531_);
v___x_1475_ = v_r_1457_;
v_isShared_1476_ = v_isSharedCheck_1526_;
goto v_resetjp_1474_;
}
else
{
lean_dec(v_r_1457_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1526_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
lean_object* v_size_1477_; lean_object* v_k_1478_; lean_object* v_v_1479_; lean_object* v_l_1480_; lean_object* v_r_1481_; lean_object* v_size_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; uint8_t v___x_1485_; 
v_size_1477_ = lean_ctor_get(v_l_1465_, 0);
v_k_1478_ = lean_ctor_get(v_l_1465_, 1);
v_v_1479_ = lean_ctor_get(v_l_1465_, 2);
v_l_1480_ = lean_ctor_get(v_l_1465_, 3);
v_r_1481_ = lean_ctor_get(v_l_1465_, 4);
v_size_1482_ = lean_ctor_get(v_r_1466_, 0);
v___x_1483_ = lean_unsigned_to_nat(2u);
v___x_1484_ = lean_nat_mul(v___x_1483_, v_size_1482_);
v___x_1485_ = lean_nat_dec_lt(v_size_1477_, v___x_1484_);
lean_dec(v___x_1484_);
if (v___x_1485_ == 0)
{
lean_object* v___x_1487_; uint8_t v_isShared_1488_; uint8_t v_isSharedCheck_1512_; 
lean_inc(v_r_1481_);
lean_inc(v_l_1480_);
lean_inc(v_v_1479_);
lean_inc(v_k_1478_);
v_isSharedCheck_1512_ = !lean_is_exclusive(v_l_1465_);
if (v_isSharedCheck_1512_ == 0)
{
lean_object* v_unused_1513_; lean_object* v_unused_1514_; lean_object* v_unused_1515_; lean_object* v_unused_1516_; lean_object* v_unused_1517_; 
v_unused_1513_ = lean_ctor_get(v_l_1465_, 4);
lean_dec(v_unused_1513_);
v_unused_1514_ = lean_ctor_get(v_l_1465_, 3);
lean_dec(v_unused_1514_);
v_unused_1515_ = lean_ctor_get(v_l_1465_, 2);
lean_dec(v_unused_1515_);
v_unused_1516_ = lean_ctor_get(v_l_1465_, 1);
lean_dec(v_unused_1516_);
v_unused_1517_ = lean_ctor_get(v_l_1465_, 0);
lean_dec(v_unused_1517_);
v___x_1487_ = v_l_1465_;
v_isShared_1488_ = v_isSharedCheck_1512_;
goto v_resetjp_1486_;
}
else
{
lean_dec(v_l_1465_);
v___x_1487_ = lean_box(0);
v_isShared_1488_ = v_isSharedCheck_1512_;
goto v_resetjp_1486_;
}
v_resetjp_1486_:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___y_1493_; lean_object* v___y_1494_; lean_object* v___y_1495_; lean_object* v___y_1504_; 
v___x_1489_ = lean_unsigned_to_nat(1u);
v___x_1490_ = lean_nat_add(v___x_1489_, v_size_1461_);
v___x_1491_ = lean_nat_add(v___x_1490_, v_size_1462_);
lean_dec(v_size_1462_);
if (!lean_is_scalar(v_l_1480_))
{
lean_object* v_size_1510_; 
v_size_1510_ = lean_ctor_get(v_l_1480_, 0);
lean_inc(v_size_1510_);
v___y_1504_ = v_size_1510_;
goto v___jp_1503_;
}
else
{
lean_object* v___x_1511_; 
v___x_1511_ = lean_unsigned_to_nat(0u);
v___y_1504_ = v___x_1511_;
goto v___jp_1503_;
}
v___jp_1492_:
{
lean_object* v___x_1496_; lean_object* v___x_1498_; 
v___x_1496_ = lean_nat_add(v___y_1494_, v___y_1495_);
lean_dec(v___y_1495_);
lean_dec(v___y_1494_);
if (v_isShared_1488_ == 0)
{
lean_ctor_set(v___x_1487_, 4, v_r_1466_);
lean_ctor_set(v___x_1487_, 3, v_r_1481_);
lean_ctor_set(v___x_1487_, 2, v_v_1464_);
lean_ctor_set(v___x_1487_, 1, v_k_1463_);
lean_ctor_set(v___x_1487_, 0, v___x_1496_);
v___x_1498_ = v___x_1487_;
goto v_reusejp_1497_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v___x_1496_);
lean_ctor_set(v_reuseFailAlloc_1502_, 1, v_k_1463_);
lean_ctor_set(v_reuseFailAlloc_1502_, 2, v_v_1464_);
lean_ctor_set(v_reuseFailAlloc_1502_, 3, v_r_1481_);
lean_ctor_set(v_reuseFailAlloc_1502_, 4, v_r_1466_);
v___x_1498_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1497_;
}
v_reusejp_1497_:
{
lean_object* v___x_1500_; 
if (v_isShared_1476_ == 0)
{
lean_ctor_set(v___x_1475_, 4, v___x_1498_);
lean_ctor_set(v___x_1475_, 3, v___y_1493_);
lean_ctor_set(v___x_1475_, 2, v_v_1479_);
lean_ctor_set(v___x_1475_, 1, v_k_1478_);
lean_ctor_set(v___x_1475_, 0, v___x_1491_);
v___x_1500_ = v___x_1475_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v___x_1491_);
lean_ctor_set(v_reuseFailAlloc_1501_, 1, v_k_1478_);
lean_ctor_set(v_reuseFailAlloc_1501_, 2, v_v_1479_);
lean_ctor_set(v_reuseFailAlloc_1501_, 3, v___y_1493_);
lean_ctor_set(v_reuseFailAlloc_1501_, 4, v___x_1498_);
v___x_1500_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
return v___x_1500_;
}
}
}
v___jp_1503_:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v___x_1505_ = lean_nat_add(v___x_1490_, v___y_1504_);
lean_dec(v___y_1504_);
lean_dec(v___x_1490_);
v___x_1506_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1506_, 0, v___x_1505_);
lean_ctor_set(v___x_1506_, 1, v_k_1454_);
lean_ctor_set(v___x_1506_, 2, v_v_1455_);
lean_ctor_set(v___x_1506_, 3, v_l_1456_);
lean_ctor_set(v___x_1506_, 4, v_l_1480_);
v___x_1507_ = lean_nat_add(v___x_1489_, v_size_1482_);
if (!lean_is_scalar(v_r_1481_))
{
lean_object* v_size_1508_; 
v_size_1508_ = lean_ctor_get(v_r_1481_, 0);
lean_inc(v_size_1508_);
v___y_1493_ = v___x_1506_;
v___y_1494_ = v___x_1507_;
v___y_1495_ = v_size_1508_;
goto v___jp_1492_;
}
else
{
lean_object* v___x_1509_; 
v___x_1509_ = lean_unsigned_to_nat(0u);
v___y_1493_ = v___x_1506_;
v___y_1494_ = v___x_1507_;
v___y_1495_ = v___x_1509_;
goto v___jp_1492_;
}
}
}
}
else
{
lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1523_; 
v___x_1518_ = lean_unsigned_to_nat(1u);
v___x_1519_ = lean_nat_add(v___x_1518_, v_size_1461_);
v___x_1520_ = lean_nat_add(v___x_1519_, v_size_1462_);
lean_dec(v_size_1462_);
v___x_1521_ = lean_nat_add(v___x_1519_, v_size_1477_);
lean_dec(v___x_1519_);
if (v_isShared_1476_ == 0)
{
lean_ctor_set(v___x_1475_, 4, v_l_1465_);
lean_ctor_set(v___x_1475_, 3, v_l_1456_);
lean_ctor_set(v___x_1475_, 2, v_v_1455_);
lean_ctor_set(v___x_1475_, 1, v_k_1454_);
lean_ctor_set(v___x_1475_, 0, v___x_1521_);
v___x_1523_ = v___x_1475_;
goto v_reusejp_1522_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v___x_1521_);
lean_ctor_set(v_reuseFailAlloc_1525_, 1, v_k_1454_);
lean_ctor_set(v_reuseFailAlloc_1525_, 2, v_v_1455_);
lean_ctor_set(v_reuseFailAlloc_1525_, 3, v_l_1456_);
lean_ctor_set(v_reuseFailAlloc_1525_, 4, v_l_1465_);
v___x_1523_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1522_;
}
v_reusejp_1522_:
{
lean_object* v___x_1524_; 
v___x_1524_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1520_);
lean_ctor_set(v___x_1524_, 1, v_k_1463_);
lean_ctor_set(v___x_1524_, 2, v_v_1464_);
lean_ctor_set(v___x_1524_, 3, v___x_1523_);
lean_ctor_set(v___x_1524_, 4, v_r_1466_);
return v___x_1524_;
}
}
}
}
}
else
{
lean_object* v_size_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; 
v_size_1532_ = lean_ctor_get(v_l_1456_, 0);
v___x_1533_ = lean_unsigned_to_nat(1u);
v___x_1534_ = lean_nat_add(v___x_1533_, v_size_1532_);
v___x_1535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1534_);
lean_ctor_set(v___x_1535_, 1, v_k_1454_);
lean_ctor_set(v___x_1535_, 2, v_v_1455_);
lean_ctor_set(v___x_1535_, 3, v_l_1456_);
lean_ctor_set(v___x_1535_, 4, v_r_1457_);
return v___x_1535_;
}
}
else
{
if (!lean_is_scalar(v_r_1457_))
{
lean_object* v_l_1536_; 
v_l_1536_ = lean_ctor_get(v_r_1457_, 3);
lean_inc(v_l_1536_);
if (!lean_is_scalar(v_l_1536_))
{
lean_object* v_r_1537_; lean_object* v_k_1538_; lean_object* v_v_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1561_; 
v_r_1537_ = lean_ctor_get(v_r_1457_, 4);
v_k_1538_ = lean_ctor_get(v_r_1457_, 1);
v_v_1539_ = lean_ctor_get(v_r_1457_, 2);
v_isSharedCheck_1561_ = !lean_is_exclusive(v_r_1457_);
if (v_isSharedCheck_1561_ == 0)
{
lean_object* v_unused_1562_; lean_object* v_unused_1563_; 
v_unused_1562_ = lean_ctor_get(v_r_1457_, 3);
lean_dec(v_unused_1562_);
v_unused_1563_ = lean_ctor_get(v_r_1457_, 0);
lean_dec(v_unused_1563_);
v___x_1541_ = v_r_1457_;
v_isShared_1542_ = v_isSharedCheck_1561_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_r_1537_);
lean_inc(v_v_1539_);
lean_inc(v_k_1538_);
lean_dec(v_r_1457_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1561_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v_k_1543_; lean_object* v_v_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1557_; 
v_k_1543_ = lean_ctor_get(v_l_1536_, 1);
v_v_1544_ = lean_ctor_get(v_l_1536_, 2);
v_isSharedCheck_1557_ = !lean_is_exclusive(v_l_1536_);
if (v_isSharedCheck_1557_ == 0)
{
lean_object* v_unused_1558_; lean_object* v_unused_1559_; lean_object* v_unused_1560_; 
v_unused_1558_ = lean_ctor_get(v_l_1536_, 4);
lean_dec(v_unused_1558_);
v_unused_1559_ = lean_ctor_get(v_l_1536_, 3);
lean_dec(v_unused_1559_);
v_unused_1560_ = lean_ctor_get(v_l_1536_, 0);
lean_dec(v_unused_1560_);
v___x_1546_ = v_l_1536_;
v_isShared_1547_ = v_isSharedCheck_1557_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_v_1544_);
lean_inc(v_k_1543_);
lean_dec(v_l_1536_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1557_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1551_; 
v___x_1548_ = lean_unsigned_to_nat(3u);
v___x_1549_ = lean_unsigned_to_nat(1u);
lean_inc_n(v_r_1537_, 2);
if (v_isShared_1547_ == 0)
{
lean_ctor_set(v___x_1546_, 4, v_r_1537_);
lean_ctor_set(v___x_1546_, 3, v_r_1537_);
lean_ctor_set(v___x_1546_, 2, v_v_1455_);
lean_ctor_set(v___x_1546_, 1, v_k_1454_);
lean_ctor_set(v___x_1546_, 0, v___x_1549_);
v___x_1551_ = v___x_1546_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v___x_1549_);
lean_ctor_set(v_reuseFailAlloc_1556_, 1, v_k_1454_);
lean_ctor_set(v_reuseFailAlloc_1556_, 2, v_v_1455_);
lean_ctor_set(v_reuseFailAlloc_1556_, 3, v_r_1537_);
lean_ctor_set(v_reuseFailAlloc_1556_, 4, v_r_1537_);
v___x_1551_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
lean_object* v___x_1553_; 
lean_inc(v_r_1537_);
if (v_isShared_1542_ == 0)
{
lean_ctor_set(v___x_1541_, 3, v_r_1537_);
lean_ctor_set(v___x_1541_, 0, v___x_1549_);
v___x_1553_ = v___x_1541_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1549_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_k_1538_);
lean_ctor_set(v_reuseFailAlloc_1555_, 2, v_v_1539_);
lean_ctor_set(v_reuseFailAlloc_1555_, 3, v_r_1537_);
lean_ctor_set(v_reuseFailAlloc_1555_, 4, v_r_1537_);
v___x_1553_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
lean_object* v___x_1554_; 
v___x_1554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1554_, 0, v___x_1548_);
lean_ctor_set(v___x_1554_, 1, v_k_1543_);
lean_ctor_set(v___x_1554_, 2, v_v_1544_);
lean_ctor_set(v___x_1554_, 3, v___x_1551_);
lean_ctor_set(v___x_1554_, 4, v___x_1553_);
return v___x_1554_;
}
}
}
}
}
else
{
lean_object* v_r_1564_; 
v_r_1564_ = lean_ctor_get(v_r_1457_, 4);
lean_inc(v_r_1564_);
if (!lean_is_scalar(v_r_1564_))
{
lean_object* v_k_1565_; lean_object* v_v_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1576_; 
v_k_1565_ = lean_ctor_get(v_r_1457_, 1);
v_v_1566_ = lean_ctor_get(v_r_1457_, 2);
v_isSharedCheck_1576_ = !lean_is_exclusive(v_r_1457_);
if (v_isSharedCheck_1576_ == 0)
{
lean_object* v_unused_1577_; lean_object* v_unused_1578_; lean_object* v_unused_1579_; 
v_unused_1577_ = lean_ctor_get(v_r_1457_, 4);
lean_dec(v_unused_1577_);
v_unused_1578_ = lean_ctor_get(v_r_1457_, 3);
lean_dec(v_unused_1578_);
v_unused_1579_ = lean_ctor_get(v_r_1457_, 0);
lean_dec(v_unused_1579_);
v___x_1568_ = v_r_1457_;
v_isShared_1569_ = v_isSharedCheck_1576_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_v_1566_);
lean_inc(v_k_1565_);
lean_dec(v_r_1457_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1576_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1573_; 
v___x_1570_ = lean_unsigned_to_nat(3u);
v___x_1571_ = lean_unsigned_to_nat(1u);
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 4, v_l_1536_);
lean_ctor_set(v___x_1568_, 2, v_v_1455_);
lean_ctor_set(v___x_1568_, 1, v_k_1454_);
lean_ctor_set(v___x_1568_, 0, v___x_1571_);
v___x_1573_ = v___x_1568_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v___x_1571_);
lean_ctor_set(v_reuseFailAlloc_1575_, 1, v_k_1454_);
lean_ctor_set(v_reuseFailAlloc_1575_, 2, v_v_1455_);
lean_ctor_set(v_reuseFailAlloc_1575_, 3, v_l_1536_);
lean_ctor_set(v_reuseFailAlloc_1575_, 4, v_l_1536_);
v___x_1573_ = v_reuseFailAlloc_1575_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
lean_object* v___x_1574_; 
v___x_1574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1570_);
lean_ctor_set(v___x_1574_, 1, v_k_1565_);
lean_ctor_set(v___x_1574_, 2, v_v_1566_);
lean_ctor_set(v___x_1574_, 3, v___x_1573_);
lean_ctor_set(v___x_1574_, 4, v_r_1564_);
return v___x_1574_;
}
}
}
else
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1580_ = lean_unsigned_to_nat(2u);
v___x_1581_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1580_);
lean_ctor_set(v___x_1581_, 1, v_k_1454_);
lean_ctor_set(v___x_1581_, 2, v_v_1455_);
lean_ctor_set(v___x_1581_, 3, v_r_1564_);
lean_ctor_set(v___x_1581_, 4, v_r_1457_);
return v___x_1581_;
}
}
}
else
{
lean_object* v___x_1582_; lean_object* v___x_1583_; 
v___x_1582_ = lean_unsigned_to_nat(1u);
v___x_1583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1583_, 0, v___x_1582_);
lean_ctor_set(v___x_1583_, 1, v_k_1454_);
lean_ctor_set(v___x_1583_, 2, v_v_1455_);
lean_ctor_set(v___x_1583_, 3, v_r_1457_);
lean_ctor_set(v___x_1583_, 4, v_r_1457_);
return v___x_1583_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceRErase___redArg(lean_object* v_k_1584_, lean_object* v_v_1585_, lean_object* v_l_1586_, lean_object* v_r_1587_){
_start:
{
if (!lean_is_scalar(v_l_1586_))
{
if (!lean_is_scalar(v_r_1587_))
{
lean_object* v_size_1588_; lean_object* v_size_1589_; lean_object* v_k_1590_; lean_object* v_v_1591_; lean_object* v_l_1592_; lean_object* v_r_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; uint8_t v___x_1596_; 
v_size_1588_ = lean_ctor_get(v_l_1586_, 0);
v_size_1589_ = lean_ctor_get(v_r_1587_, 0);
v_k_1590_ = lean_ctor_get(v_r_1587_, 1);
v_v_1591_ = lean_ctor_get(v_r_1587_, 2);
v_l_1592_ = lean_ctor_get(v_r_1587_, 3);
lean_inc(v_l_1592_);
v_r_1593_ = lean_ctor_get(v_r_1587_, 4);
v___x_1594_ = lean_unsigned_to_nat(3u);
v___x_1595_ = lean_nat_mul(v___x_1594_, v_size_1588_);
v___x_1596_ = lean_nat_dec_lt(v___x_1595_, v_size_1589_);
lean_dec(v___x_1595_);
if (v___x_1596_ == 0)
{
lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; 
lean_dec(v_l_1592_);
v___x_1597_ = lean_unsigned_to_nat(1u);
v___x_1598_ = lean_nat_add(v___x_1597_, v_size_1588_);
v___x_1599_ = lean_nat_add(v___x_1598_, v_size_1589_);
lean_dec(v___x_1598_);
v___x_1600_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1600_, 0, v___x_1599_);
lean_ctor_set(v___x_1600_, 1, v_k_1584_);
lean_ctor_set(v___x_1600_, 2, v_v_1585_);
lean_ctor_set(v___x_1600_, 3, v_l_1586_);
lean_ctor_set(v___x_1600_, 4, v_r_1587_);
return v___x_1600_;
}
else
{
lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1653_; 
lean_inc(v_r_1593_);
lean_inc(v_v_1591_);
lean_inc(v_k_1590_);
lean_inc(v_size_1589_);
v_isSharedCheck_1653_ = !lean_is_exclusive(v_r_1587_);
if (v_isSharedCheck_1653_ == 0)
{
lean_object* v_unused_1654_; lean_object* v_unused_1655_; lean_object* v_unused_1656_; lean_object* v_unused_1657_; lean_object* v_unused_1658_; 
v_unused_1654_ = lean_ctor_get(v_r_1587_, 4);
lean_dec(v_unused_1654_);
v_unused_1655_ = lean_ctor_get(v_r_1587_, 3);
lean_dec(v_unused_1655_);
v_unused_1656_ = lean_ctor_get(v_r_1587_, 2);
lean_dec(v_unused_1656_);
v_unused_1657_ = lean_ctor_get(v_r_1587_, 1);
lean_dec(v_unused_1657_);
v_unused_1658_ = lean_ctor_get(v_r_1587_, 0);
lean_dec(v_unused_1658_);
v___x_1602_ = v_r_1587_;
v_isShared_1603_ = v_isSharedCheck_1653_;
goto v_resetjp_1601_;
}
else
{
lean_dec(v_r_1587_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1653_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v_size_1604_; lean_object* v_k_1605_; lean_object* v_v_1606_; lean_object* v_l_1607_; lean_object* v_r_1608_; lean_object* v_size_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; uint8_t v___x_1612_; 
v_size_1604_ = lean_ctor_get(v_l_1592_, 0);
v_k_1605_ = lean_ctor_get(v_l_1592_, 1);
v_v_1606_ = lean_ctor_get(v_l_1592_, 2);
v_l_1607_ = lean_ctor_get(v_l_1592_, 3);
v_r_1608_ = lean_ctor_get(v_l_1592_, 4);
v_size_1609_ = lean_ctor_get(v_r_1593_, 0);
v___x_1610_ = lean_unsigned_to_nat(2u);
v___x_1611_ = lean_nat_mul(v___x_1610_, v_size_1609_);
v___x_1612_ = lean_nat_dec_lt(v_size_1604_, v___x_1611_);
lean_dec(v___x_1611_);
if (v___x_1612_ == 0)
{
lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1639_; 
lean_inc(v_r_1608_);
lean_inc(v_l_1607_);
lean_inc(v_v_1606_);
lean_inc(v_k_1605_);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_l_1592_);
if (v_isSharedCheck_1639_ == 0)
{
lean_object* v_unused_1640_; lean_object* v_unused_1641_; lean_object* v_unused_1642_; lean_object* v_unused_1643_; lean_object* v_unused_1644_; 
v_unused_1640_ = lean_ctor_get(v_l_1592_, 4);
lean_dec(v_unused_1640_);
v_unused_1641_ = lean_ctor_get(v_l_1592_, 3);
lean_dec(v_unused_1641_);
v_unused_1642_ = lean_ctor_get(v_l_1592_, 2);
lean_dec(v_unused_1642_);
v_unused_1643_ = lean_ctor_get(v_l_1592_, 1);
lean_dec(v_unused_1643_);
v_unused_1644_ = lean_ctor_get(v_l_1592_, 0);
lean_dec(v_unused_1644_);
v___x_1614_ = v_l_1592_;
v_isShared_1615_ = v_isSharedCheck_1639_;
goto v_resetjp_1613_;
}
else
{
lean_dec(v_l_1592_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1639_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___y_1620_; lean_object* v___y_1621_; lean_object* v___y_1622_; lean_object* v___y_1631_; 
v___x_1616_ = lean_unsigned_to_nat(1u);
v___x_1617_ = lean_nat_add(v___x_1616_, v_size_1588_);
v___x_1618_ = lean_nat_add(v___x_1617_, v_size_1589_);
lean_dec(v_size_1589_);
if (!lean_is_scalar(v_l_1607_))
{
lean_object* v_size_1637_; 
v_size_1637_ = lean_ctor_get(v_l_1607_, 0);
lean_inc(v_size_1637_);
v___y_1631_ = v_size_1637_;
goto v___jp_1630_;
}
else
{
lean_object* v___x_1638_; 
v___x_1638_ = lean_unsigned_to_nat(0u);
v___y_1631_ = v___x_1638_;
goto v___jp_1630_;
}
v___jp_1619_:
{
lean_object* v___x_1623_; lean_object* v___x_1625_; 
v___x_1623_ = lean_nat_add(v___y_1620_, v___y_1622_);
lean_dec(v___y_1622_);
lean_dec(v___y_1620_);
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 4, v_r_1593_);
lean_ctor_set(v___x_1614_, 3, v_r_1608_);
lean_ctor_set(v___x_1614_, 2, v_v_1591_);
lean_ctor_set(v___x_1614_, 1, v_k_1590_);
lean_ctor_set(v___x_1614_, 0, v___x_1623_);
v___x_1625_ = v___x_1614_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1623_);
lean_ctor_set(v_reuseFailAlloc_1629_, 1, v_k_1590_);
lean_ctor_set(v_reuseFailAlloc_1629_, 2, v_v_1591_);
lean_ctor_set(v_reuseFailAlloc_1629_, 3, v_r_1608_);
lean_ctor_set(v_reuseFailAlloc_1629_, 4, v_r_1593_);
v___x_1625_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
lean_object* v___x_1627_; 
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 4, v___x_1625_);
lean_ctor_set(v___x_1602_, 3, v___y_1621_);
lean_ctor_set(v___x_1602_, 2, v_v_1606_);
lean_ctor_set(v___x_1602_, 1, v_k_1605_);
lean_ctor_set(v___x_1602_, 0, v___x_1618_);
v___x_1627_ = v___x_1602_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1618_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v_k_1605_);
lean_ctor_set(v_reuseFailAlloc_1628_, 2, v_v_1606_);
lean_ctor_set(v_reuseFailAlloc_1628_, 3, v___y_1621_);
lean_ctor_set(v_reuseFailAlloc_1628_, 4, v___x_1625_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
return v___x_1627_;
}
}
}
v___jp_1630_:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; 
v___x_1632_ = lean_nat_add(v___x_1617_, v___y_1631_);
lean_dec(v___y_1631_);
lean_dec(v___x_1617_);
v___x_1633_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1633_, 0, v___x_1632_);
lean_ctor_set(v___x_1633_, 1, v_k_1584_);
lean_ctor_set(v___x_1633_, 2, v_v_1585_);
lean_ctor_set(v___x_1633_, 3, v_l_1586_);
lean_ctor_set(v___x_1633_, 4, v_l_1607_);
v___x_1634_ = lean_nat_add(v___x_1616_, v_size_1609_);
if (!lean_is_scalar(v_r_1608_))
{
lean_object* v_size_1635_; 
v_size_1635_ = lean_ctor_get(v_r_1608_, 0);
lean_inc(v_size_1635_);
v___y_1620_ = v___x_1634_;
v___y_1621_ = v___x_1633_;
v___y_1622_ = v_size_1635_;
goto v___jp_1619_;
}
else
{
lean_object* v___x_1636_; 
v___x_1636_ = lean_unsigned_to_nat(0u);
v___y_1620_ = v___x_1634_;
v___y_1621_ = v___x_1633_;
v___y_1622_ = v___x_1636_;
goto v___jp_1619_;
}
}
}
}
else
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1650_; 
v___x_1645_ = lean_unsigned_to_nat(1u);
v___x_1646_ = lean_nat_add(v___x_1645_, v_size_1588_);
v___x_1647_ = lean_nat_add(v___x_1646_, v_size_1589_);
lean_dec(v_size_1589_);
v___x_1648_ = lean_nat_add(v___x_1646_, v_size_1604_);
lean_dec(v___x_1646_);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 4, v_l_1592_);
lean_ctor_set(v___x_1602_, 3, v_l_1586_);
lean_ctor_set(v___x_1602_, 2, v_v_1585_);
lean_ctor_set(v___x_1602_, 1, v_k_1584_);
lean_ctor_set(v___x_1602_, 0, v___x_1648_);
v___x_1650_ = v___x_1602_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v___x_1648_);
lean_ctor_set(v_reuseFailAlloc_1652_, 1, v_k_1584_);
lean_ctor_set(v_reuseFailAlloc_1652_, 2, v_v_1585_);
lean_ctor_set(v_reuseFailAlloc_1652_, 3, v_l_1586_);
lean_ctor_set(v_reuseFailAlloc_1652_, 4, v_l_1592_);
v___x_1650_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
lean_object* v___x_1651_; 
v___x_1651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1651_, 0, v___x_1647_);
lean_ctor_set(v___x_1651_, 1, v_k_1590_);
lean_ctor_set(v___x_1651_, 2, v_v_1591_);
lean_ctor_set(v___x_1651_, 3, v___x_1650_);
lean_ctor_set(v___x_1651_, 4, v_r_1593_);
return v___x_1651_;
}
}
}
}
}
else
{
lean_object* v_size_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
v_size_1659_ = lean_ctor_get(v_l_1586_, 0);
v___x_1660_ = lean_unsigned_to_nat(1u);
v___x_1661_ = lean_nat_add(v___x_1660_, v_size_1659_);
v___x_1662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1662_, 0, v___x_1661_);
lean_ctor_set(v___x_1662_, 1, v_k_1584_);
lean_ctor_set(v___x_1662_, 2, v_v_1585_);
lean_ctor_set(v___x_1662_, 3, v_l_1586_);
lean_ctor_set(v___x_1662_, 4, v_r_1587_);
return v___x_1662_;
}
}
else
{
if (!lean_is_scalar(v_r_1587_))
{
lean_object* v_l_1663_; 
v_l_1663_ = lean_ctor_get(v_r_1587_, 3);
lean_inc(v_l_1663_);
if (!lean_is_scalar(v_l_1663_))
{
lean_object* v_r_1664_; 
v_r_1664_ = lean_ctor_get(v_r_1587_, 4);
lean_inc(v_r_1664_);
if (!lean_is_scalar(v_r_1664_))
{
lean_object* v_size_1665_; lean_object* v_k_1666_; lean_object* v_v_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1679_; 
v_size_1665_ = lean_ctor_get(v_r_1587_, 0);
v_k_1666_ = lean_ctor_get(v_r_1587_, 1);
v_v_1667_ = lean_ctor_get(v_r_1587_, 2);
v_isSharedCheck_1679_ = !lean_is_exclusive(v_r_1587_);
if (v_isSharedCheck_1679_ == 0)
{
lean_object* v_unused_1680_; lean_object* v_unused_1681_; 
v_unused_1680_ = lean_ctor_get(v_r_1587_, 4);
lean_dec(v_unused_1680_);
v_unused_1681_ = lean_ctor_get(v_r_1587_, 3);
lean_dec(v_unused_1681_);
v___x_1669_ = v_r_1587_;
v_isShared_1670_ = v_isSharedCheck_1679_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_v_1667_);
lean_inc(v_k_1666_);
lean_inc(v_size_1665_);
lean_dec(v_r_1587_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1679_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v_size_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1676_; 
v_size_1671_ = lean_ctor_get(v_l_1663_, 0);
v___x_1672_ = lean_unsigned_to_nat(1u);
v___x_1673_ = lean_nat_add(v___x_1672_, v_size_1665_);
lean_dec(v_size_1665_);
v___x_1674_ = lean_nat_add(v___x_1672_, v_size_1671_);
if (v_isShared_1670_ == 0)
{
lean_ctor_set(v___x_1669_, 4, v_l_1663_);
lean_ctor_set(v___x_1669_, 3, v_l_1586_);
lean_ctor_set(v___x_1669_, 2, v_v_1585_);
lean_ctor_set(v___x_1669_, 1, v_k_1584_);
lean_ctor_set(v___x_1669_, 0, v___x_1674_);
v___x_1676_ = v___x_1669_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1678_; 
v_reuseFailAlloc_1678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1678_, 0, v___x_1674_);
lean_ctor_set(v_reuseFailAlloc_1678_, 1, v_k_1584_);
lean_ctor_set(v_reuseFailAlloc_1678_, 2, v_v_1585_);
lean_ctor_set(v_reuseFailAlloc_1678_, 3, v_l_1586_);
lean_ctor_set(v_reuseFailAlloc_1678_, 4, v_l_1663_);
v___x_1676_ = v_reuseFailAlloc_1678_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
lean_object* v___x_1677_; 
v___x_1677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1673_);
lean_ctor_set(v___x_1677_, 1, v_k_1666_);
lean_ctor_set(v___x_1677_, 2, v_v_1667_);
lean_ctor_set(v___x_1677_, 3, v___x_1676_);
lean_ctor_set(v___x_1677_, 4, v_r_1664_);
return v___x_1677_;
}
}
}
else
{
lean_object* v_k_1682_; lean_object* v_v_1683_; lean_object* v___x_1685_; uint8_t v_isShared_1686_; uint8_t v_isSharedCheck_1705_; 
v_k_1682_ = lean_ctor_get(v_r_1587_, 1);
v_v_1683_ = lean_ctor_get(v_r_1587_, 2);
v_isSharedCheck_1705_ = !lean_is_exclusive(v_r_1587_);
if (v_isSharedCheck_1705_ == 0)
{
lean_object* v_unused_1706_; lean_object* v_unused_1707_; lean_object* v_unused_1708_; 
v_unused_1706_ = lean_ctor_get(v_r_1587_, 4);
lean_dec(v_unused_1706_);
v_unused_1707_ = lean_ctor_get(v_r_1587_, 3);
lean_dec(v_unused_1707_);
v_unused_1708_ = lean_ctor_get(v_r_1587_, 0);
lean_dec(v_unused_1708_);
v___x_1685_ = v_r_1587_;
v_isShared_1686_ = v_isSharedCheck_1705_;
goto v_resetjp_1684_;
}
else
{
lean_inc(v_v_1683_);
lean_inc(v_k_1682_);
lean_dec(v_r_1587_);
v___x_1685_ = lean_box(0);
v_isShared_1686_ = v_isSharedCheck_1705_;
goto v_resetjp_1684_;
}
v_resetjp_1684_:
{
lean_object* v_k_1687_; lean_object* v_v_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1701_; 
v_k_1687_ = lean_ctor_get(v_l_1663_, 1);
v_v_1688_ = lean_ctor_get(v_l_1663_, 2);
v_isSharedCheck_1701_ = !lean_is_exclusive(v_l_1663_);
if (v_isSharedCheck_1701_ == 0)
{
lean_object* v_unused_1702_; lean_object* v_unused_1703_; lean_object* v_unused_1704_; 
v_unused_1702_ = lean_ctor_get(v_l_1663_, 4);
lean_dec(v_unused_1702_);
v_unused_1703_ = lean_ctor_get(v_l_1663_, 3);
lean_dec(v_unused_1703_);
v_unused_1704_ = lean_ctor_get(v_l_1663_, 0);
lean_dec(v_unused_1704_);
v___x_1690_ = v_l_1663_;
v_isShared_1691_ = v_isSharedCheck_1701_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_v_1688_);
lean_inc(v_k_1687_);
lean_dec(v_l_1663_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1701_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1695_; 
v___x_1692_ = lean_unsigned_to_nat(3u);
v___x_1693_ = lean_unsigned_to_nat(1u);
if (v_isShared_1691_ == 0)
{
lean_ctor_set(v___x_1690_, 4, v_r_1664_);
lean_ctor_set(v___x_1690_, 3, v_r_1664_);
lean_ctor_set(v___x_1690_, 2, v_v_1585_);
lean_ctor_set(v___x_1690_, 1, v_k_1584_);
lean_ctor_set(v___x_1690_, 0, v___x_1693_);
v___x_1695_ = v___x_1690_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v___x_1693_);
lean_ctor_set(v_reuseFailAlloc_1700_, 1, v_k_1584_);
lean_ctor_set(v_reuseFailAlloc_1700_, 2, v_v_1585_);
lean_ctor_set(v_reuseFailAlloc_1700_, 3, v_r_1664_);
lean_ctor_set(v_reuseFailAlloc_1700_, 4, v_r_1664_);
v___x_1695_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
lean_object* v___x_1697_; 
if (v_isShared_1686_ == 0)
{
lean_ctor_set(v___x_1685_, 3, v_r_1664_);
lean_ctor_set(v___x_1685_, 0, v___x_1693_);
v___x_1697_ = v___x_1685_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1699_; 
v_reuseFailAlloc_1699_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1699_, 0, v___x_1693_);
lean_ctor_set(v_reuseFailAlloc_1699_, 1, v_k_1682_);
lean_ctor_set(v_reuseFailAlloc_1699_, 2, v_v_1683_);
lean_ctor_set(v_reuseFailAlloc_1699_, 3, v_r_1664_);
lean_ctor_set(v_reuseFailAlloc_1699_, 4, v_r_1664_);
v___x_1697_ = v_reuseFailAlloc_1699_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
lean_object* v___x_1698_; 
v___x_1698_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1698_, 0, v___x_1692_);
lean_ctor_set(v___x_1698_, 1, v_k_1687_);
lean_ctor_set(v___x_1698_, 2, v_v_1688_);
lean_ctor_set(v___x_1698_, 3, v___x_1695_);
lean_ctor_set(v___x_1698_, 4, v___x_1697_);
return v___x_1698_;
}
}
}
}
}
}
else
{
lean_object* v_r_1709_; 
v_r_1709_ = lean_ctor_get(v_r_1587_, 4);
lean_inc(v_r_1709_);
if (!lean_is_scalar(v_r_1709_))
{
lean_object* v_k_1710_; lean_object* v_v_1711_; lean_object* v___x_1713_; uint8_t v_isShared_1714_; uint8_t v_isSharedCheck_1721_; 
v_k_1710_ = lean_ctor_get(v_r_1587_, 1);
v_v_1711_ = lean_ctor_get(v_r_1587_, 2);
v_isSharedCheck_1721_ = !lean_is_exclusive(v_r_1587_);
if (v_isSharedCheck_1721_ == 0)
{
lean_object* v_unused_1722_; lean_object* v_unused_1723_; lean_object* v_unused_1724_; 
v_unused_1722_ = lean_ctor_get(v_r_1587_, 4);
lean_dec(v_unused_1722_);
v_unused_1723_ = lean_ctor_get(v_r_1587_, 3);
lean_dec(v_unused_1723_);
v_unused_1724_ = lean_ctor_get(v_r_1587_, 0);
lean_dec(v_unused_1724_);
v___x_1713_ = v_r_1587_;
v_isShared_1714_ = v_isSharedCheck_1721_;
goto v_resetjp_1712_;
}
else
{
lean_inc(v_v_1711_);
lean_inc(v_k_1710_);
lean_dec(v_r_1587_);
v___x_1713_ = lean_box(0);
v_isShared_1714_ = v_isSharedCheck_1721_;
goto v_resetjp_1712_;
}
v_resetjp_1712_:
{
lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1718_; 
v___x_1715_ = lean_unsigned_to_nat(3u);
v___x_1716_ = lean_unsigned_to_nat(1u);
if (v_isShared_1714_ == 0)
{
lean_ctor_set(v___x_1713_, 4, v_l_1663_);
lean_ctor_set(v___x_1713_, 2, v_v_1585_);
lean_ctor_set(v___x_1713_, 1, v_k_1584_);
lean_ctor_set(v___x_1713_, 0, v___x_1716_);
v___x_1718_ = v___x_1713_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v___x_1716_);
lean_ctor_set(v_reuseFailAlloc_1720_, 1, v_k_1584_);
lean_ctor_set(v_reuseFailAlloc_1720_, 2, v_v_1585_);
lean_ctor_set(v_reuseFailAlloc_1720_, 3, v_l_1663_);
lean_ctor_set(v_reuseFailAlloc_1720_, 4, v_l_1663_);
v___x_1718_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
lean_object* v___x_1719_; 
v___x_1719_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1719_, 0, v___x_1715_);
lean_ctor_set(v___x_1719_, 1, v_k_1710_);
lean_ctor_set(v___x_1719_, 2, v_v_1711_);
lean_ctor_set(v___x_1719_, 3, v___x_1718_);
lean_ctor_set(v___x_1719_, 4, v_r_1709_);
return v___x_1719_;
}
}
}
else
{
lean_object* v_size_1725_; lean_object* v_k_1726_; lean_object* v_v_1727_; lean_object* v___x_1729_; uint8_t v_isShared_1730_; uint8_t v_isSharedCheck_1736_; 
v_size_1725_ = lean_ctor_get(v_r_1587_, 0);
v_k_1726_ = lean_ctor_get(v_r_1587_, 1);
v_v_1727_ = lean_ctor_get(v_r_1587_, 2);
v_isSharedCheck_1736_ = !lean_is_exclusive(v_r_1587_);
if (v_isSharedCheck_1736_ == 0)
{
lean_object* v_unused_1737_; lean_object* v_unused_1738_; 
v_unused_1737_ = lean_ctor_get(v_r_1587_, 4);
lean_dec(v_unused_1737_);
v_unused_1738_ = lean_ctor_get(v_r_1587_, 3);
lean_dec(v_unused_1738_);
v___x_1729_ = v_r_1587_;
v_isShared_1730_ = v_isSharedCheck_1736_;
goto v_resetjp_1728_;
}
else
{
lean_inc(v_v_1727_);
lean_inc(v_k_1726_);
lean_inc(v_size_1725_);
lean_dec(v_r_1587_);
v___x_1729_ = lean_box(0);
v_isShared_1730_ = v_isSharedCheck_1736_;
goto v_resetjp_1728_;
}
v_resetjp_1728_:
{
lean_object* v___x_1732_; 
if (v_isShared_1730_ == 0)
{
lean_ctor_set(v___x_1729_, 3, v_r_1709_);
v___x_1732_ = v___x_1729_;
goto v_reusejp_1731_;
}
else
{
lean_object* v_reuseFailAlloc_1735_; 
v_reuseFailAlloc_1735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1735_, 0, v_size_1725_);
lean_ctor_set(v_reuseFailAlloc_1735_, 1, v_k_1726_);
lean_ctor_set(v_reuseFailAlloc_1735_, 2, v_v_1727_);
lean_ctor_set(v_reuseFailAlloc_1735_, 3, v_r_1709_);
lean_ctor_set(v_reuseFailAlloc_1735_, 4, v_r_1709_);
v___x_1732_ = v_reuseFailAlloc_1735_;
goto v_reusejp_1731_;
}
v_reusejp_1731_:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; 
v___x_1733_ = lean_unsigned_to_nat(2u);
v___x_1734_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1733_);
lean_ctor_set(v___x_1734_, 1, v_k_1584_);
lean_ctor_set(v___x_1734_, 2, v_v_1585_);
lean_ctor_set(v___x_1734_, 3, v_r_1709_);
lean_ctor_set(v___x_1734_, 4, v___x_1732_);
return v___x_1734_;
}
}
}
}
}
else
{
lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1739_ = lean_unsigned_to_nat(1u);
v___x_1740_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
lean_ctor_set(v___x_1740_, 1, v_k_1584_);
lean_ctor_set(v___x_1740_, 2, v_v_1585_);
lean_ctor_set(v___x_1740_, 3, v_r_1587_);
lean_ctor_set(v___x_1740_, 4, v_r_1587_);
return v___x_1740_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceRErase(lean_object* v_00_u03b1_1741_, lean_object* v_00_u03b2_1742_, lean_object* v_k_1743_, lean_object* v_v_1744_, lean_object* v_l_1745_, lean_object* v_r_1746_, lean_object* v_hlb_1747_, lean_object* v_hrb_1748_, lean_object* v_hlr_1749_){
_start:
{
if (!lean_is_scalar(v_l_1745_))
{
if (!lean_is_scalar(v_r_1746_))
{
lean_object* v_size_1750_; lean_object* v_size_1751_; lean_object* v_k_1752_; lean_object* v_v_1753_; lean_object* v_l_1754_; lean_object* v_r_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; uint8_t v___x_1758_; 
v_size_1750_ = lean_ctor_get(v_l_1745_, 0);
v_size_1751_ = lean_ctor_get(v_r_1746_, 0);
v_k_1752_ = lean_ctor_get(v_r_1746_, 1);
v_v_1753_ = lean_ctor_get(v_r_1746_, 2);
v_l_1754_ = lean_ctor_get(v_r_1746_, 3);
lean_inc(v_l_1754_);
v_r_1755_ = lean_ctor_get(v_r_1746_, 4);
v___x_1756_ = lean_unsigned_to_nat(3u);
v___x_1757_ = lean_nat_mul(v___x_1756_, v_size_1750_);
v___x_1758_ = lean_nat_dec_lt(v___x_1757_, v_size_1751_);
lean_dec(v___x_1757_);
if (v___x_1758_ == 0)
{
lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; 
lean_dec(v_l_1754_);
v___x_1759_ = lean_unsigned_to_nat(1u);
v___x_1760_ = lean_nat_add(v___x_1759_, v_size_1750_);
v___x_1761_ = lean_nat_add(v___x_1760_, v_size_1751_);
lean_dec(v___x_1760_);
v___x_1762_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1761_);
lean_ctor_set(v___x_1762_, 1, v_k_1743_);
lean_ctor_set(v___x_1762_, 2, v_v_1744_);
lean_ctor_set(v___x_1762_, 3, v_l_1745_);
lean_ctor_set(v___x_1762_, 4, v_r_1746_);
return v___x_1762_;
}
else
{
lean_object* v___x_1764_; uint8_t v_isShared_1765_; uint8_t v_isSharedCheck_1815_; 
lean_inc(v_r_1755_);
lean_inc(v_v_1753_);
lean_inc(v_k_1752_);
lean_inc(v_size_1751_);
v_isSharedCheck_1815_ = !lean_is_exclusive(v_r_1746_);
if (v_isSharedCheck_1815_ == 0)
{
lean_object* v_unused_1816_; lean_object* v_unused_1817_; lean_object* v_unused_1818_; lean_object* v_unused_1819_; lean_object* v_unused_1820_; 
v_unused_1816_ = lean_ctor_get(v_r_1746_, 4);
lean_dec(v_unused_1816_);
v_unused_1817_ = lean_ctor_get(v_r_1746_, 3);
lean_dec(v_unused_1817_);
v_unused_1818_ = lean_ctor_get(v_r_1746_, 2);
lean_dec(v_unused_1818_);
v_unused_1819_ = lean_ctor_get(v_r_1746_, 1);
lean_dec(v_unused_1819_);
v_unused_1820_ = lean_ctor_get(v_r_1746_, 0);
lean_dec(v_unused_1820_);
v___x_1764_ = v_r_1746_;
v_isShared_1765_ = v_isSharedCheck_1815_;
goto v_resetjp_1763_;
}
else
{
lean_dec(v_r_1746_);
v___x_1764_ = lean_box(0);
v_isShared_1765_ = v_isSharedCheck_1815_;
goto v_resetjp_1763_;
}
v_resetjp_1763_:
{
lean_object* v_size_1766_; lean_object* v_k_1767_; lean_object* v_v_1768_; lean_object* v_l_1769_; lean_object* v_r_1770_; lean_object* v_size_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; uint8_t v___x_1774_; 
v_size_1766_ = lean_ctor_get(v_l_1754_, 0);
v_k_1767_ = lean_ctor_get(v_l_1754_, 1);
v_v_1768_ = lean_ctor_get(v_l_1754_, 2);
v_l_1769_ = lean_ctor_get(v_l_1754_, 3);
v_r_1770_ = lean_ctor_get(v_l_1754_, 4);
v_size_1771_ = lean_ctor_get(v_r_1755_, 0);
v___x_1772_ = lean_unsigned_to_nat(2u);
v___x_1773_ = lean_nat_mul(v___x_1772_, v_size_1771_);
v___x_1774_ = lean_nat_dec_lt(v_size_1766_, v___x_1773_);
lean_dec(v___x_1773_);
if (v___x_1774_ == 0)
{
lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1801_; 
lean_inc(v_r_1770_);
lean_inc(v_l_1769_);
lean_inc(v_v_1768_);
lean_inc(v_k_1767_);
v_isSharedCheck_1801_ = !lean_is_exclusive(v_l_1754_);
if (v_isSharedCheck_1801_ == 0)
{
lean_object* v_unused_1802_; lean_object* v_unused_1803_; lean_object* v_unused_1804_; lean_object* v_unused_1805_; lean_object* v_unused_1806_; 
v_unused_1802_ = lean_ctor_get(v_l_1754_, 4);
lean_dec(v_unused_1802_);
v_unused_1803_ = lean_ctor_get(v_l_1754_, 3);
lean_dec(v_unused_1803_);
v_unused_1804_ = lean_ctor_get(v_l_1754_, 2);
lean_dec(v_unused_1804_);
v_unused_1805_ = lean_ctor_get(v_l_1754_, 1);
lean_dec(v_unused_1805_);
v_unused_1806_ = lean_ctor_get(v_l_1754_, 0);
lean_dec(v_unused_1806_);
v___x_1776_ = v_l_1754_;
v_isShared_1777_ = v_isSharedCheck_1801_;
goto v_resetjp_1775_;
}
else
{
lean_dec(v_l_1754_);
v___x_1776_ = lean_box(0);
v_isShared_1777_ = v_isSharedCheck_1801_;
goto v_resetjp_1775_;
}
v_resetjp_1775_:
{
lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___y_1782_; lean_object* v___y_1783_; lean_object* v___y_1784_; lean_object* v___y_1793_; 
v___x_1778_ = lean_unsigned_to_nat(1u);
v___x_1779_ = lean_nat_add(v___x_1778_, v_size_1750_);
v___x_1780_ = lean_nat_add(v___x_1779_, v_size_1751_);
lean_dec(v_size_1751_);
if (!lean_is_scalar(v_l_1769_))
{
lean_object* v_size_1799_; 
v_size_1799_ = lean_ctor_get(v_l_1769_, 0);
lean_inc(v_size_1799_);
v___y_1793_ = v_size_1799_;
goto v___jp_1792_;
}
else
{
lean_object* v___x_1800_; 
v___x_1800_ = lean_unsigned_to_nat(0u);
v___y_1793_ = v___x_1800_;
goto v___jp_1792_;
}
v___jp_1781_:
{
lean_object* v___x_1785_; lean_object* v___x_1787_; 
v___x_1785_ = lean_nat_add(v___y_1782_, v___y_1784_);
lean_dec(v___y_1784_);
lean_dec(v___y_1782_);
if (v_isShared_1777_ == 0)
{
lean_ctor_set(v___x_1776_, 4, v_r_1755_);
lean_ctor_set(v___x_1776_, 3, v_r_1770_);
lean_ctor_set(v___x_1776_, 2, v_v_1753_);
lean_ctor_set(v___x_1776_, 1, v_k_1752_);
lean_ctor_set(v___x_1776_, 0, v___x_1785_);
v___x_1787_ = v___x_1776_;
goto v_reusejp_1786_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v___x_1785_);
lean_ctor_set(v_reuseFailAlloc_1791_, 1, v_k_1752_);
lean_ctor_set(v_reuseFailAlloc_1791_, 2, v_v_1753_);
lean_ctor_set(v_reuseFailAlloc_1791_, 3, v_r_1770_);
lean_ctor_set(v_reuseFailAlloc_1791_, 4, v_r_1755_);
v___x_1787_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1786_;
}
v_reusejp_1786_:
{
lean_object* v___x_1789_; 
if (v_isShared_1765_ == 0)
{
lean_ctor_set(v___x_1764_, 4, v___x_1787_);
lean_ctor_set(v___x_1764_, 3, v___y_1783_);
lean_ctor_set(v___x_1764_, 2, v_v_1768_);
lean_ctor_set(v___x_1764_, 1, v_k_1767_);
lean_ctor_set(v___x_1764_, 0, v___x_1780_);
v___x_1789_ = v___x_1764_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1790_; 
v_reuseFailAlloc_1790_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1790_, 0, v___x_1780_);
lean_ctor_set(v_reuseFailAlloc_1790_, 1, v_k_1767_);
lean_ctor_set(v_reuseFailAlloc_1790_, 2, v_v_1768_);
lean_ctor_set(v_reuseFailAlloc_1790_, 3, v___y_1783_);
lean_ctor_set(v_reuseFailAlloc_1790_, 4, v___x_1787_);
v___x_1789_ = v_reuseFailAlloc_1790_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
return v___x_1789_;
}
}
}
v___jp_1792_:
{
lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
v___x_1794_ = lean_nat_add(v___x_1779_, v___y_1793_);
lean_dec(v___y_1793_);
lean_dec(v___x_1779_);
v___x_1795_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1795_, 0, v___x_1794_);
lean_ctor_set(v___x_1795_, 1, v_k_1743_);
lean_ctor_set(v___x_1795_, 2, v_v_1744_);
lean_ctor_set(v___x_1795_, 3, v_l_1745_);
lean_ctor_set(v___x_1795_, 4, v_l_1769_);
v___x_1796_ = lean_nat_add(v___x_1778_, v_size_1771_);
if (!lean_is_scalar(v_r_1770_))
{
lean_object* v_size_1797_; 
v_size_1797_ = lean_ctor_get(v_r_1770_, 0);
lean_inc(v_size_1797_);
v___y_1782_ = v___x_1796_;
v___y_1783_ = v___x_1795_;
v___y_1784_ = v_size_1797_;
goto v___jp_1781_;
}
else
{
lean_object* v___x_1798_; 
v___x_1798_ = lean_unsigned_to_nat(0u);
v___y_1782_ = v___x_1796_;
v___y_1783_ = v___x_1795_;
v___y_1784_ = v___x_1798_;
goto v___jp_1781_;
}
}
}
}
else
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1812_; 
v___x_1807_ = lean_unsigned_to_nat(1u);
v___x_1808_ = lean_nat_add(v___x_1807_, v_size_1750_);
v___x_1809_ = lean_nat_add(v___x_1808_, v_size_1751_);
lean_dec(v_size_1751_);
v___x_1810_ = lean_nat_add(v___x_1808_, v_size_1766_);
lean_dec(v___x_1808_);
if (v_isShared_1765_ == 0)
{
lean_ctor_set(v___x_1764_, 4, v_l_1754_);
lean_ctor_set(v___x_1764_, 3, v_l_1745_);
lean_ctor_set(v___x_1764_, 2, v_v_1744_);
lean_ctor_set(v___x_1764_, 1, v_k_1743_);
lean_ctor_set(v___x_1764_, 0, v___x_1810_);
v___x_1812_ = v___x_1764_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1814_; 
v_reuseFailAlloc_1814_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1814_, 0, v___x_1810_);
lean_ctor_set(v_reuseFailAlloc_1814_, 1, v_k_1743_);
lean_ctor_set(v_reuseFailAlloc_1814_, 2, v_v_1744_);
lean_ctor_set(v_reuseFailAlloc_1814_, 3, v_l_1745_);
lean_ctor_set(v_reuseFailAlloc_1814_, 4, v_l_1754_);
v___x_1812_ = v_reuseFailAlloc_1814_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
lean_object* v___x_1813_; 
v___x_1813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1809_);
lean_ctor_set(v___x_1813_, 1, v_k_1752_);
lean_ctor_set(v___x_1813_, 2, v_v_1753_);
lean_ctor_set(v___x_1813_, 3, v___x_1812_);
lean_ctor_set(v___x_1813_, 4, v_r_1755_);
return v___x_1813_;
}
}
}
}
}
else
{
lean_object* v_size_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; 
v_size_1821_ = lean_ctor_get(v_l_1745_, 0);
v___x_1822_ = lean_unsigned_to_nat(1u);
v___x_1823_ = lean_nat_add(v___x_1822_, v_size_1821_);
v___x_1824_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1824_, 0, v___x_1823_);
lean_ctor_set(v___x_1824_, 1, v_k_1743_);
lean_ctor_set(v___x_1824_, 2, v_v_1744_);
lean_ctor_set(v___x_1824_, 3, v_l_1745_);
lean_ctor_set(v___x_1824_, 4, v_r_1746_);
return v___x_1824_;
}
}
else
{
if (!lean_is_scalar(v_r_1746_))
{
lean_object* v_l_1825_; 
v_l_1825_ = lean_ctor_get(v_r_1746_, 3);
lean_inc(v_l_1825_);
if (!lean_is_scalar(v_l_1825_))
{
lean_object* v_r_1826_; 
v_r_1826_ = lean_ctor_get(v_r_1746_, 4);
lean_inc(v_r_1826_);
if (!lean_is_scalar(v_r_1826_))
{
lean_object* v_size_1827_; lean_object* v_k_1828_; lean_object* v_v_1829_; lean_object* v___x_1831_; uint8_t v_isShared_1832_; uint8_t v_isSharedCheck_1841_; 
v_size_1827_ = lean_ctor_get(v_r_1746_, 0);
v_k_1828_ = lean_ctor_get(v_r_1746_, 1);
v_v_1829_ = lean_ctor_get(v_r_1746_, 2);
v_isSharedCheck_1841_ = !lean_is_exclusive(v_r_1746_);
if (v_isSharedCheck_1841_ == 0)
{
lean_object* v_unused_1842_; lean_object* v_unused_1843_; 
v_unused_1842_ = lean_ctor_get(v_r_1746_, 4);
lean_dec(v_unused_1842_);
v_unused_1843_ = lean_ctor_get(v_r_1746_, 3);
lean_dec(v_unused_1843_);
v___x_1831_ = v_r_1746_;
v_isShared_1832_ = v_isSharedCheck_1841_;
goto v_resetjp_1830_;
}
else
{
lean_inc(v_v_1829_);
lean_inc(v_k_1828_);
lean_inc(v_size_1827_);
lean_dec(v_r_1746_);
v___x_1831_ = lean_box(0);
v_isShared_1832_ = v_isSharedCheck_1841_;
goto v_resetjp_1830_;
}
v_resetjp_1830_:
{
lean_object* v_size_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1838_; 
v_size_1833_ = lean_ctor_get(v_l_1825_, 0);
v___x_1834_ = lean_unsigned_to_nat(1u);
v___x_1835_ = lean_nat_add(v___x_1834_, v_size_1827_);
lean_dec(v_size_1827_);
v___x_1836_ = lean_nat_add(v___x_1834_, v_size_1833_);
if (v_isShared_1832_ == 0)
{
lean_ctor_set(v___x_1831_, 4, v_l_1825_);
lean_ctor_set(v___x_1831_, 3, v_l_1745_);
lean_ctor_set(v___x_1831_, 2, v_v_1744_);
lean_ctor_set(v___x_1831_, 1, v_k_1743_);
lean_ctor_set(v___x_1831_, 0, v___x_1836_);
v___x_1838_ = v___x_1831_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1840_; 
v_reuseFailAlloc_1840_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1840_, 0, v___x_1836_);
lean_ctor_set(v_reuseFailAlloc_1840_, 1, v_k_1743_);
lean_ctor_set(v_reuseFailAlloc_1840_, 2, v_v_1744_);
lean_ctor_set(v_reuseFailAlloc_1840_, 3, v_l_1745_);
lean_ctor_set(v_reuseFailAlloc_1840_, 4, v_l_1825_);
v___x_1838_ = v_reuseFailAlloc_1840_;
goto v_reusejp_1837_;
}
v_reusejp_1837_:
{
lean_object* v___x_1839_; 
v___x_1839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1839_, 0, v___x_1835_);
lean_ctor_set(v___x_1839_, 1, v_k_1828_);
lean_ctor_set(v___x_1839_, 2, v_v_1829_);
lean_ctor_set(v___x_1839_, 3, v___x_1838_);
lean_ctor_set(v___x_1839_, 4, v_r_1826_);
return v___x_1839_;
}
}
}
else
{
lean_object* v_k_1844_; lean_object* v_v_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1867_; 
v_k_1844_ = lean_ctor_get(v_r_1746_, 1);
v_v_1845_ = lean_ctor_get(v_r_1746_, 2);
v_isSharedCheck_1867_ = !lean_is_exclusive(v_r_1746_);
if (v_isSharedCheck_1867_ == 0)
{
lean_object* v_unused_1868_; lean_object* v_unused_1869_; lean_object* v_unused_1870_; 
v_unused_1868_ = lean_ctor_get(v_r_1746_, 4);
lean_dec(v_unused_1868_);
v_unused_1869_ = lean_ctor_get(v_r_1746_, 3);
lean_dec(v_unused_1869_);
v_unused_1870_ = lean_ctor_get(v_r_1746_, 0);
lean_dec(v_unused_1870_);
v___x_1847_ = v_r_1746_;
v_isShared_1848_ = v_isSharedCheck_1867_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_v_1845_);
lean_inc(v_k_1844_);
lean_dec(v_r_1746_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1867_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v_k_1849_; lean_object* v_v_1850_; lean_object* v___x_1852_; uint8_t v_isShared_1853_; uint8_t v_isSharedCheck_1863_; 
v_k_1849_ = lean_ctor_get(v_l_1825_, 1);
v_v_1850_ = lean_ctor_get(v_l_1825_, 2);
v_isSharedCheck_1863_ = !lean_is_exclusive(v_l_1825_);
if (v_isSharedCheck_1863_ == 0)
{
lean_object* v_unused_1864_; lean_object* v_unused_1865_; lean_object* v_unused_1866_; 
v_unused_1864_ = lean_ctor_get(v_l_1825_, 4);
lean_dec(v_unused_1864_);
v_unused_1865_ = lean_ctor_get(v_l_1825_, 3);
lean_dec(v_unused_1865_);
v_unused_1866_ = lean_ctor_get(v_l_1825_, 0);
lean_dec(v_unused_1866_);
v___x_1852_ = v_l_1825_;
v_isShared_1853_ = v_isSharedCheck_1863_;
goto v_resetjp_1851_;
}
else
{
lean_inc(v_v_1850_);
lean_inc(v_k_1849_);
lean_dec(v_l_1825_);
v___x_1852_ = lean_box(0);
v_isShared_1853_ = v_isSharedCheck_1863_;
goto v_resetjp_1851_;
}
v_resetjp_1851_:
{
lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1857_; 
v___x_1854_ = lean_unsigned_to_nat(3u);
v___x_1855_ = lean_unsigned_to_nat(1u);
if (v_isShared_1853_ == 0)
{
lean_ctor_set(v___x_1852_, 4, v_r_1826_);
lean_ctor_set(v___x_1852_, 3, v_r_1826_);
lean_ctor_set(v___x_1852_, 2, v_v_1744_);
lean_ctor_set(v___x_1852_, 1, v_k_1743_);
lean_ctor_set(v___x_1852_, 0, v___x_1855_);
v___x_1857_ = v___x_1852_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v___x_1855_);
lean_ctor_set(v_reuseFailAlloc_1862_, 1, v_k_1743_);
lean_ctor_set(v_reuseFailAlloc_1862_, 2, v_v_1744_);
lean_ctor_set(v_reuseFailAlloc_1862_, 3, v_r_1826_);
lean_ctor_set(v_reuseFailAlloc_1862_, 4, v_r_1826_);
v___x_1857_ = v_reuseFailAlloc_1862_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
lean_object* v___x_1859_; 
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 3, v_r_1826_);
lean_ctor_set(v___x_1847_, 0, v___x_1855_);
v___x_1859_ = v___x_1847_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v___x_1855_);
lean_ctor_set(v_reuseFailAlloc_1861_, 1, v_k_1844_);
lean_ctor_set(v_reuseFailAlloc_1861_, 2, v_v_1845_);
lean_ctor_set(v_reuseFailAlloc_1861_, 3, v_r_1826_);
lean_ctor_set(v_reuseFailAlloc_1861_, 4, v_r_1826_);
v___x_1859_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
lean_object* v___x_1860_; 
v___x_1860_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1860_, 0, v___x_1854_);
lean_ctor_set(v___x_1860_, 1, v_k_1849_);
lean_ctor_set(v___x_1860_, 2, v_v_1850_);
lean_ctor_set(v___x_1860_, 3, v___x_1857_);
lean_ctor_set(v___x_1860_, 4, v___x_1859_);
return v___x_1860_;
}
}
}
}
}
}
else
{
lean_object* v_r_1871_; 
v_r_1871_ = lean_ctor_get(v_r_1746_, 4);
lean_inc(v_r_1871_);
if (!lean_is_scalar(v_r_1871_))
{
lean_object* v_k_1872_; lean_object* v_v_1873_; lean_object* v___x_1875_; uint8_t v_isShared_1876_; uint8_t v_isSharedCheck_1883_; 
v_k_1872_ = lean_ctor_get(v_r_1746_, 1);
v_v_1873_ = lean_ctor_get(v_r_1746_, 2);
v_isSharedCheck_1883_ = !lean_is_exclusive(v_r_1746_);
if (v_isSharedCheck_1883_ == 0)
{
lean_object* v_unused_1884_; lean_object* v_unused_1885_; lean_object* v_unused_1886_; 
v_unused_1884_ = lean_ctor_get(v_r_1746_, 4);
lean_dec(v_unused_1884_);
v_unused_1885_ = lean_ctor_get(v_r_1746_, 3);
lean_dec(v_unused_1885_);
v_unused_1886_ = lean_ctor_get(v_r_1746_, 0);
lean_dec(v_unused_1886_);
v___x_1875_ = v_r_1746_;
v_isShared_1876_ = v_isSharedCheck_1883_;
goto v_resetjp_1874_;
}
else
{
lean_inc(v_v_1873_);
lean_inc(v_k_1872_);
lean_dec(v_r_1746_);
v___x_1875_ = lean_box(0);
v_isShared_1876_ = v_isSharedCheck_1883_;
goto v_resetjp_1874_;
}
v_resetjp_1874_:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1880_; 
v___x_1877_ = lean_unsigned_to_nat(3u);
v___x_1878_ = lean_unsigned_to_nat(1u);
if (v_isShared_1876_ == 0)
{
lean_ctor_set(v___x_1875_, 4, v_l_1825_);
lean_ctor_set(v___x_1875_, 2, v_v_1744_);
lean_ctor_set(v___x_1875_, 1, v_k_1743_);
lean_ctor_set(v___x_1875_, 0, v___x_1878_);
v___x_1880_ = v___x_1875_;
goto v_reusejp_1879_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v___x_1878_);
lean_ctor_set(v_reuseFailAlloc_1882_, 1, v_k_1743_);
lean_ctor_set(v_reuseFailAlloc_1882_, 2, v_v_1744_);
lean_ctor_set(v_reuseFailAlloc_1882_, 3, v_l_1825_);
lean_ctor_set(v_reuseFailAlloc_1882_, 4, v_l_1825_);
v___x_1880_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1879_;
}
v_reusejp_1879_:
{
lean_object* v___x_1881_; 
v___x_1881_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1877_);
lean_ctor_set(v___x_1881_, 1, v_k_1872_);
lean_ctor_set(v___x_1881_, 2, v_v_1873_);
lean_ctor_set(v___x_1881_, 3, v___x_1880_);
lean_ctor_set(v___x_1881_, 4, v_r_1871_);
return v___x_1881_;
}
}
}
else
{
lean_object* v_size_1887_; lean_object* v_k_1888_; lean_object* v_v_1889_; lean_object* v___x_1891_; uint8_t v_isShared_1892_; uint8_t v_isSharedCheck_1898_; 
v_size_1887_ = lean_ctor_get(v_r_1746_, 0);
v_k_1888_ = lean_ctor_get(v_r_1746_, 1);
v_v_1889_ = lean_ctor_get(v_r_1746_, 2);
v_isSharedCheck_1898_ = !lean_is_exclusive(v_r_1746_);
if (v_isSharedCheck_1898_ == 0)
{
lean_object* v_unused_1899_; lean_object* v_unused_1900_; 
v_unused_1899_ = lean_ctor_get(v_r_1746_, 4);
lean_dec(v_unused_1899_);
v_unused_1900_ = lean_ctor_get(v_r_1746_, 3);
lean_dec(v_unused_1900_);
v___x_1891_ = v_r_1746_;
v_isShared_1892_ = v_isSharedCheck_1898_;
goto v_resetjp_1890_;
}
else
{
lean_inc(v_v_1889_);
lean_inc(v_k_1888_);
lean_inc(v_size_1887_);
lean_dec(v_r_1746_);
v___x_1891_ = lean_box(0);
v_isShared_1892_ = v_isSharedCheck_1898_;
goto v_resetjp_1890_;
}
v_resetjp_1890_:
{
lean_object* v___x_1894_; 
if (v_isShared_1892_ == 0)
{
lean_ctor_set(v___x_1891_, 3, v_r_1871_);
v___x_1894_ = v___x_1891_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1897_; 
v_reuseFailAlloc_1897_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1897_, 0, v_size_1887_);
lean_ctor_set(v_reuseFailAlloc_1897_, 1, v_k_1888_);
lean_ctor_set(v_reuseFailAlloc_1897_, 2, v_v_1889_);
lean_ctor_set(v_reuseFailAlloc_1897_, 3, v_r_1871_);
lean_ctor_set(v_reuseFailAlloc_1897_, 4, v_r_1871_);
v___x_1894_ = v_reuseFailAlloc_1897_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
lean_object* v___x_1895_; lean_object* v___x_1896_; 
v___x_1895_ = lean_unsigned_to_nat(2u);
v___x_1896_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1896_, 0, v___x_1895_);
lean_ctor_set(v___x_1896_, 1, v_k_1743_);
lean_ctor_set(v___x_1896_, 2, v_v_1744_);
lean_ctor_set(v___x_1896_, 3, v_r_1871_);
lean_ctor_set(v___x_1896_, 4, v___x_1894_);
return v___x_1896_;
}
}
}
}
}
else
{
lean_object* v___x_1901_; lean_object* v___x_1902_; 
v___x_1901_ = lean_unsigned_to_nat(1u);
v___x_1902_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1901_);
lean_ctor_set(v___x_1902_, 1, v_k_1743_);
lean_ctor_set(v___x_1902_, 2, v_v_1744_);
lean_ctor_set(v___x_1902_, 3, v_r_1746_);
lean_ctor_set(v___x_1902_, 4, v_r_1746_);
return v___x_1902_;
}
}
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1905_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__1));
v___x_1906_ = lean_unsigned_to_nat(35u);
v___x_1907_ = lean_unsigned_to_nat(276u);
v___x_1908_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__0));
v___x_1909_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__0));
v___x_1910_ = l_mkPanicMessageWithDecl(v___x_1909_, v___x_1908_, v___x_1907_, v___x_1906_, v___x_1905_);
return v___x_1910_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1911_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__1));
v___x_1912_ = lean_unsigned_to_nat(21u);
v___x_1913_ = lean_unsigned_to_nat(277u);
v___x_1914_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__0));
v___x_1915_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__0));
v___x_1916_ = l_mkPanicMessageWithDecl(v___x_1915_, v___x_1914_, v___x_1913_, v___x_1912_, v___x_1911_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg(lean_object* v_k_1917_, lean_object* v_v_1918_, lean_object* v_l_1919_, lean_object* v_r_1920_){
_start:
{
if (!lean_is_scalar(v_l_1919_))
{
if (!lean_is_scalar(v_r_1920_))
{
lean_object* v_size_1921_; lean_object* v_size_1922_; lean_object* v_k_1923_; lean_object* v_v_1924_; lean_object* v_l_1925_; lean_object* v_r_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; uint8_t v___x_1929_; 
v_size_1921_ = lean_ctor_get(v_l_1919_, 0);
v_size_1922_ = lean_ctor_get(v_r_1920_, 0);
v_k_1923_ = lean_ctor_get(v_r_1920_, 1);
v_v_1924_ = lean_ctor_get(v_r_1920_, 2);
v_l_1925_ = lean_ctor_get(v_r_1920_, 3);
lean_inc(v_l_1925_);
v_r_1926_ = lean_ctor_get(v_r_1920_, 4);
v___x_1927_ = lean_unsigned_to_nat(3u);
v___x_1928_ = lean_nat_mul(v___x_1927_, v_size_1921_);
v___x_1929_ = lean_nat_dec_lt(v___x_1928_, v_size_1922_);
lean_dec(v___x_1928_);
if (v___x_1929_ == 0)
{
lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; 
lean_dec(v_l_1925_);
v___x_1930_ = lean_unsigned_to_nat(1u);
v___x_1931_ = lean_nat_add(v___x_1930_, v_size_1921_);
v___x_1932_ = lean_nat_add(v___x_1931_, v_size_1922_);
lean_dec(v___x_1931_);
v___x_1933_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1933_, 0, v___x_1932_);
lean_ctor_set(v___x_1933_, 1, v_k_1917_);
lean_ctor_set(v___x_1933_, 2, v_v_1918_);
lean_ctor_set(v___x_1933_, 3, v_l_1919_);
lean_ctor_set(v___x_1933_, 4, v_r_1920_);
return v___x_1933_;
}
else
{
lean_object* v___x_1935_; uint8_t v_isShared_1936_; uint8_t v_isSharedCheck_1991_; 
lean_inc(v_r_1926_);
lean_inc(v_v_1924_);
lean_inc(v_k_1923_);
lean_inc(v_size_1922_);
v_isSharedCheck_1991_ = !lean_is_exclusive(v_r_1920_);
if (v_isSharedCheck_1991_ == 0)
{
lean_object* v_unused_1992_; lean_object* v_unused_1993_; lean_object* v_unused_1994_; lean_object* v_unused_1995_; lean_object* v_unused_1996_; 
v_unused_1992_ = lean_ctor_get(v_r_1920_, 4);
lean_dec(v_unused_1992_);
v_unused_1993_ = lean_ctor_get(v_r_1920_, 3);
lean_dec(v_unused_1993_);
v_unused_1994_ = lean_ctor_get(v_r_1920_, 2);
lean_dec(v_unused_1994_);
v_unused_1995_ = lean_ctor_get(v_r_1920_, 1);
lean_dec(v_unused_1995_);
v_unused_1996_ = lean_ctor_get(v_r_1920_, 0);
lean_dec(v_unused_1996_);
v___x_1935_ = v_r_1920_;
v_isShared_1936_ = v_isSharedCheck_1991_;
goto v_resetjp_1934_;
}
else
{
lean_dec(v_r_1920_);
v___x_1935_ = lean_box(0);
v_isShared_1936_ = v_isSharedCheck_1991_;
goto v_resetjp_1934_;
}
v_resetjp_1934_:
{
lean_object* v___x_1937_; 
v___x_1937_ = lean_box(1);
if (!lean_is_scalar(v_l_1925_))
{
if (!lean_is_scalar(v_r_1926_))
{
lean_object* v_size_1938_; lean_object* v_k_1939_; lean_object* v_v_1940_; lean_object* v_l_1941_; lean_object* v_r_1942_; lean_object* v_size_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; uint8_t v___x_1946_; 
v_size_1938_ = lean_ctor_get(v_l_1925_, 0);
v_k_1939_ = lean_ctor_get(v_l_1925_, 1);
v_v_1940_ = lean_ctor_get(v_l_1925_, 2);
v_l_1941_ = lean_ctor_get(v_l_1925_, 3);
v_r_1942_ = lean_ctor_get(v_l_1925_, 4);
v_size_1943_ = lean_ctor_get(v_r_1926_, 0);
v___x_1944_ = lean_unsigned_to_nat(2u);
v___x_1945_ = lean_nat_mul(v___x_1944_, v_size_1943_);
v___x_1946_ = lean_nat_dec_lt(v_size_1938_, v___x_1945_);
lean_dec(v___x_1945_);
if (v___x_1946_ == 0)
{
lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1973_; 
lean_inc(v_r_1942_);
lean_inc(v_l_1941_);
lean_inc(v_v_1940_);
lean_inc(v_k_1939_);
v_isSharedCheck_1973_ = !lean_is_exclusive(v_l_1925_);
if (v_isSharedCheck_1973_ == 0)
{
lean_object* v_unused_1974_; lean_object* v_unused_1975_; lean_object* v_unused_1976_; lean_object* v_unused_1977_; lean_object* v_unused_1978_; 
v_unused_1974_ = lean_ctor_get(v_l_1925_, 4);
lean_dec(v_unused_1974_);
v_unused_1975_ = lean_ctor_get(v_l_1925_, 3);
lean_dec(v_unused_1975_);
v_unused_1976_ = lean_ctor_get(v_l_1925_, 2);
lean_dec(v_unused_1976_);
v_unused_1977_ = lean_ctor_get(v_l_1925_, 1);
lean_dec(v_unused_1977_);
v_unused_1978_ = lean_ctor_get(v_l_1925_, 0);
lean_dec(v_unused_1978_);
v___x_1948_ = v_l_1925_;
v_isShared_1949_ = v_isSharedCheck_1973_;
goto v_resetjp_1947_;
}
else
{
lean_dec(v_l_1925_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1973_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1965_; 
v___x_1950_ = lean_unsigned_to_nat(1u);
v___x_1951_ = lean_nat_add(v___x_1950_, v_size_1921_);
v___x_1952_ = lean_nat_add(v___x_1951_, v_size_1922_);
lean_dec(v_size_1922_);
if (!lean_is_scalar(v_l_1941_))
{
lean_object* v_size_1971_; 
v_size_1971_ = lean_ctor_get(v_l_1941_, 0);
lean_inc(v_size_1971_);
v___y_1965_ = v_size_1971_;
goto v___jp_1964_;
}
else
{
lean_object* v___x_1972_; 
v___x_1972_ = lean_unsigned_to_nat(0u);
v___y_1965_ = v___x_1972_;
goto v___jp_1964_;
}
v___jp_1953_:
{
lean_object* v___x_1957_; lean_object* v___x_1959_; 
v___x_1957_ = lean_nat_add(v___y_1954_, v___y_1956_);
lean_dec(v___y_1956_);
lean_dec(v___y_1954_);
if (v_isShared_1949_ == 0)
{
lean_ctor_set(v___x_1948_, 4, v_r_1926_);
lean_ctor_set(v___x_1948_, 3, v_r_1942_);
lean_ctor_set(v___x_1948_, 2, v_v_1924_);
lean_ctor_set(v___x_1948_, 1, v_k_1923_);
lean_ctor_set(v___x_1948_, 0, v___x_1957_);
v___x_1959_ = v___x_1948_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v___x_1957_);
lean_ctor_set(v_reuseFailAlloc_1963_, 1, v_k_1923_);
lean_ctor_set(v_reuseFailAlloc_1963_, 2, v_v_1924_);
lean_ctor_set(v_reuseFailAlloc_1963_, 3, v_r_1942_);
lean_ctor_set(v_reuseFailAlloc_1963_, 4, v_r_1926_);
v___x_1959_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
lean_object* v___x_1961_; 
if (v_isShared_1936_ == 0)
{
lean_ctor_set(v___x_1935_, 4, v___x_1959_);
lean_ctor_set(v___x_1935_, 3, v___y_1955_);
lean_ctor_set(v___x_1935_, 2, v_v_1940_);
lean_ctor_set(v___x_1935_, 1, v_k_1939_);
lean_ctor_set(v___x_1935_, 0, v___x_1952_);
v___x_1961_ = v___x_1935_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v___x_1952_);
lean_ctor_set(v_reuseFailAlloc_1962_, 1, v_k_1939_);
lean_ctor_set(v_reuseFailAlloc_1962_, 2, v_v_1940_);
lean_ctor_set(v_reuseFailAlloc_1962_, 3, v___y_1955_);
lean_ctor_set(v_reuseFailAlloc_1962_, 4, v___x_1959_);
v___x_1961_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
return v___x_1961_;
}
}
}
v___jp_1964_:
{
lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; 
v___x_1966_ = lean_nat_add(v___x_1951_, v___y_1965_);
lean_dec(v___y_1965_);
lean_dec(v___x_1951_);
v___x_1967_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1966_);
lean_ctor_set(v___x_1967_, 1, v_k_1917_);
lean_ctor_set(v___x_1967_, 2, v_v_1918_);
lean_ctor_set(v___x_1967_, 3, v_l_1919_);
lean_ctor_set(v___x_1967_, 4, v_l_1941_);
v___x_1968_ = lean_nat_add(v___x_1950_, v_size_1943_);
if (!lean_is_scalar(v_r_1942_))
{
lean_object* v_size_1969_; 
v_size_1969_ = lean_ctor_get(v_r_1942_, 0);
lean_inc(v_size_1969_);
v___y_1954_ = v___x_1968_;
v___y_1955_ = v___x_1967_;
v___y_1956_ = v_size_1969_;
goto v___jp_1953_;
}
else
{
lean_object* v___x_1970_; 
v___x_1970_ = lean_unsigned_to_nat(0u);
v___y_1954_ = v___x_1968_;
v___y_1955_ = v___x_1967_;
v___y_1956_ = v___x_1970_;
goto v___jp_1953_;
}
}
}
}
else
{
lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1984_; 
v___x_1979_ = lean_unsigned_to_nat(1u);
v___x_1980_ = lean_nat_add(v___x_1979_, v_size_1921_);
v___x_1981_ = lean_nat_add(v___x_1980_, v_size_1922_);
lean_dec(v_size_1922_);
v___x_1982_ = lean_nat_add(v___x_1980_, v_size_1938_);
lean_dec(v___x_1980_);
if (v_isShared_1936_ == 0)
{
lean_ctor_set(v___x_1935_, 4, v_l_1925_);
lean_ctor_set(v___x_1935_, 3, v_l_1919_);
lean_ctor_set(v___x_1935_, 2, v_v_1918_);
lean_ctor_set(v___x_1935_, 1, v_k_1917_);
lean_ctor_set(v___x_1935_, 0, v___x_1982_);
v___x_1984_ = v___x_1935_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1986_; 
v_reuseFailAlloc_1986_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1986_, 0, v___x_1982_);
lean_ctor_set(v_reuseFailAlloc_1986_, 1, v_k_1917_);
lean_ctor_set(v_reuseFailAlloc_1986_, 2, v_v_1918_);
lean_ctor_set(v_reuseFailAlloc_1986_, 3, v_l_1919_);
lean_ctor_set(v_reuseFailAlloc_1986_, 4, v_l_1925_);
v___x_1984_ = v_reuseFailAlloc_1986_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
lean_object* v___x_1985_; 
v___x_1985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1985_, 0, v___x_1981_);
lean_ctor_set(v___x_1985_, 1, v_k_1923_);
lean_ctor_set(v___x_1985_, 2, v_v_1924_);
lean_ctor_set(v___x_1985_, 3, v___x_1984_);
lean_ctor_set(v___x_1985_, 4, v_r_1926_);
return v___x_1985_;
}
}
}
else
{
lean_object* v___x_1987_; lean_object* v___x_1988_; 
lean_dec_ref_known(v_l_1925_, 5);
lean_del_object(v___x_1935_);
lean_dec(v_v_1924_);
lean_dec(v_k_1923_);
lean_dec(v_size_1922_);
lean_dec_ref_known(v_l_1919_, 5);
lean_dec(v_v_1918_);
lean_dec(v_k_1917_);
v___x_1987_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__2, &l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__2_once, _init_l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__2);
v___x_1988_ = l_panic___redArg(v___x_1937_, v___x_1987_);
return v___x_1988_;
}
}
else
{
lean_object* v___x_1989_; lean_object* v___x_1990_; 
lean_del_object(v___x_1935_);
lean_dec(v_r_1926_);
lean_dec(v_v_1924_);
lean_dec(v_k_1923_);
lean_dec(v_size_1922_);
lean_dec_ref_known(v_l_1919_, 5);
lean_dec(v_v_1918_);
lean_dec(v_k_1917_);
v___x_1989_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__3);
v___x_1990_ = l_panic___redArg(v___x_1937_, v___x_1989_);
return v___x_1990_;
}
}
}
}
else
{
lean_object* v_size_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; 
v_size_1997_ = lean_ctor_get(v_l_1919_, 0);
v___x_1998_ = lean_unsigned_to_nat(1u);
v___x_1999_ = lean_nat_add(v___x_1998_, v_size_1997_);
v___x_2000_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2000_, 0, v___x_1999_);
lean_ctor_set(v___x_2000_, 1, v_k_1917_);
lean_ctor_set(v___x_2000_, 2, v_v_1918_);
lean_ctor_set(v___x_2000_, 3, v_l_1919_);
lean_ctor_set(v___x_2000_, 4, v_r_1920_);
return v___x_2000_;
}
}
else
{
if (!lean_is_scalar(v_r_1920_))
{
lean_object* v_l_2001_; 
v_l_2001_ = lean_ctor_get(v_r_1920_, 3);
lean_inc(v_l_2001_);
if (!lean_is_scalar(v_l_2001_))
{
lean_object* v_r_2002_; 
v_r_2002_ = lean_ctor_get(v_r_1920_, 4);
lean_inc(v_r_2002_);
if (!lean_is_scalar(v_r_2002_))
{
lean_object* v_size_2003_; lean_object* v_k_2004_; lean_object* v_v_2005_; lean_object* v___x_2007_; uint8_t v_isShared_2008_; uint8_t v_isSharedCheck_2017_; 
v_size_2003_ = lean_ctor_get(v_r_1920_, 0);
v_k_2004_ = lean_ctor_get(v_r_1920_, 1);
v_v_2005_ = lean_ctor_get(v_r_1920_, 2);
v_isSharedCheck_2017_ = !lean_is_exclusive(v_r_1920_);
if (v_isSharedCheck_2017_ == 0)
{
lean_object* v_unused_2018_; lean_object* v_unused_2019_; 
v_unused_2018_ = lean_ctor_get(v_r_1920_, 4);
lean_dec(v_unused_2018_);
v_unused_2019_ = lean_ctor_get(v_r_1920_, 3);
lean_dec(v_unused_2019_);
v___x_2007_ = v_r_1920_;
v_isShared_2008_ = v_isSharedCheck_2017_;
goto v_resetjp_2006_;
}
else
{
lean_inc(v_v_2005_);
lean_inc(v_k_2004_);
lean_inc(v_size_2003_);
lean_dec(v_r_1920_);
v___x_2007_ = lean_box(0);
v_isShared_2008_ = v_isSharedCheck_2017_;
goto v_resetjp_2006_;
}
v_resetjp_2006_:
{
lean_object* v_size_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2014_; 
v_size_2009_ = lean_ctor_get(v_l_2001_, 0);
v___x_2010_ = lean_unsigned_to_nat(1u);
v___x_2011_ = lean_nat_add(v___x_2010_, v_size_2003_);
lean_dec(v_size_2003_);
v___x_2012_ = lean_nat_add(v___x_2010_, v_size_2009_);
if (v_isShared_2008_ == 0)
{
lean_ctor_set(v___x_2007_, 4, v_l_2001_);
lean_ctor_set(v___x_2007_, 3, v_l_1919_);
lean_ctor_set(v___x_2007_, 2, v_v_1918_);
lean_ctor_set(v___x_2007_, 1, v_k_1917_);
lean_ctor_set(v___x_2007_, 0, v___x_2012_);
v___x_2014_ = v___x_2007_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v___x_2012_);
lean_ctor_set(v_reuseFailAlloc_2016_, 1, v_k_1917_);
lean_ctor_set(v_reuseFailAlloc_2016_, 2, v_v_1918_);
lean_ctor_set(v_reuseFailAlloc_2016_, 3, v_l_1919_);
lean_ctor_set(v_reuseFailAlloc_2016_, 4, v_l_2001_);
v___x_2014_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
lean_object* v___x_2015_; 
v___x_2015_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2011_);
lean_ctor_set(v___x_2015_, 1, v_k_2004_);
lean_ctor_set(v___x_2015_, 2, v_v_2005_);
lean_ctor_set(v___x_2015_, 3, v___x_2014_);
lean_ctor_set(v___x_2015_, 4, v_r_2002_);
return v___x_2015_;
}
}
}
else
{
lean_object* v_k_2020_; lean_object* v_v_2021_; lean_object* v___x_2023_; uint8_t v_isShared_2024_; uint8_t v_isSharedCheck_2043_; 
v_k_2020_ = lean_ctor_get(v_r_1920_, 1);
v_v_2021_ = lean_ctor_get(v_r_1920_, 2);
v_isSharedCheck_2043_ = !lean_is_exclusive(v_r_1920_);
if (v_isSharedCheck_2043_ == 0)
{
lean_object* v_unused_2044_; lean_object* v_unused_2045_; lean_object* v_unused_2046_; 
v_unused_2044_ = lean_ctor_get(v_r_1920_, 4);
lean_dec(v_unused_2044_);
v_unused_2045_ = lean_ctor_get(v_r_1920_, 3);
lean_dec(v_unused_2045_);
v_unused_2046_ = lean_ctor_get(v_r_1920_, 0);
lean_dec(v_unused_2046_);
v___x_2023_ = v_r_1920_;
v_isShared_2024_ = v_isSharedCheck_2043_;
goto v_resetjp_2022_;
}
else
{
lean_inc(v_v_2021_);
lean_inc(v_k_2020_);
lean_dec(v_r_1920_);
v___x_2023_ = lean_box(0);
v_isShared_2024_ = v_isSharedCheck_2043_;
goto v_resetjp_2022_;
}
v_resetjp_2022_:
{
lean_object* v_k_2025_; lean_object* v_v_2026_; lean_object* v___x_2028_; uint8_t v_isShared_2029_; uint8_t v_isSharedCheck_2039_; 
v_k_2025_ = lean_ctor_get(v_l_2001_, 1);
v_v_2026_ = lean_ctor_get(v_l_2001_, 2);
v_isSharedCheck_2039_ = !lean_is_exclusive(v_l_2001_);
if (v_isSharedCheck_2039_ == 0)
{
lean_object* v_unused_2040_; lean_object* v_unused_2041_; lean_object* v_unused_2042_; 
v_unused_2040_ = lean_ctor_get(v_l_2001_, 4);
lean_dec(v_unused_2040_);
v_unused_2041_ = lean_ctor_get(v_l_2001_, 3);
lean_dec(v_unused_2041_);
v_unused_2042_ = lean_ctor_get(v_l_2001_, 0);
lean_dec(v_unused_2042_);
v___x_2028_ = v_l_2001_;
v_isShared_2029_ = v_isSharedCheck_2039_;
goto v_resetjp_2027_;
}
else
{
lean_inc(v_v_2026_);
lean_inc(v_k_2025_);
lean_dec(v_l_2001_);
v___x_2028_ = lean_box(0);
v_isShared_2029_ = v_isSharedCheck_2039_;
goto v_resetjp_2027_;
}
v_resetjp_2027_:
{
lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2033_; 
v___x_2030_ = lean_unsigned_to_nat(3u);
v___x_2031_ = lean_unsigned_to_nat(1u);
if (v_isShared_2029_ == 0)
{
lean_ctor_set(v___x_2028_, 4, v_r_2002_);
lean_ctor_set(v___x_2028_, 3, v_r_2002_);
lean_ctor_set(v___x_2028_, 2, v_v_1918_);
lean_ctor_set(v___x_2028_, 1, v_k_1917_);
lean_ctor_set(v___x_2028_, 0, v___x_2031_);
v___x_2033_ = v___x_2028_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2038_; 
v_reuseFailAlloc_2038_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2038_, 0, v___x_2031_);
lean_ctor_set(v_reuseFailAlloc_2038_, 1, v_k_1917_);
lean_ctor_set(v_reuseFailAlloc_2038_, 2, v_v_1918_);
lean_ctor_set(v_reuseFailAlloc_2038_, 3, v_r_2002_);
lean_ctor_set(v_reuseFailAlloc_2038_, 4, v_r_2002_);
v___x_2033_ = v_reuseFailAlloc_2038_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
lean_object* v___x_2035_; 
if (v_isShared_2024_ == 0)
{
lean_ctor_set(v___x_2023_, 3, v_r_2002_);
lean_ctor_set(v___x_2023_, 0, v___x_2031_);
v___x_2035_ = v___x_2023_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v___x_2031_);
lean_ctor_set(v_reuseFailAlloc_2037_, 1, v_k_2020_);
lean_ctor_set(v_reuseFailAlloc_2037_, 2, v_v_2021_);
lean_ctor_set(v_reuseFailAlloc_2037_, 3, v_r_2002_);
lean_ctor_set(v_reuseFailAlloc_2037_, 4, v_r_2002_);
v___x_2035_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
lean_object* v___x_2036_; 
v___x_2036_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2036_, 0, v___x_2030_);
lean_ctor_set(v___x_2036_, 1, v_k_2025_);
lean_ctor_set(v___x_2036_, 2, v_v_2026_);
lean_ctor_set(v___x_2036_, 3, v___x_2033_);
lean_ctor_set(v___x_2036_, 4, v___x_2035_);
return v___x_2036_;
}
}
}
}
}
}
else
{
lean_object* v_r_2047_; 
v_r_2047_ = lean_ctor_get(v_r_1920_, 4);
lean_inc(v_r_2047_);
if (!lean_is_scalar(v_r_2047_))
{
lean_object* v_k_2048_; lean_object* v_v_2049_; lean_object* v___x_2051_; uint8_t v_isShared_2052_; uint8_t v_isSharedCheck_2059_; 
v_k_2048_ = lean_ctor_get(v_r_1920_, 1);
v_v_2049_ = lean_ctor_get(v_r_1920_, 2);
v_isSharedCheck_2059_ = !lean_is_exclusive(v_r_1920_);
if (v_isSharedCheck_2059_ == 0)
{
lean_object* v_unused_2060_; lean_object* v_unused_2061_; lean_object* v_unused_2062_; 
v_unused_2060_ = lean_ctor_get(v_r_1920_, 4);
lean_dec(v_unused_2060_);
v_unused_2061_ = lean_ctor_get(v_r_1920_, 3);
lean_dec(v_unused_2061_);
v_unused_2062_ = lean_ctor_get(v_r_1920_, 0);
lean_dec(v_unused_2062_);
v___x_2051_ = v_r_1920_;
v_isShared_2052_ = v_isSharedCheck_2059_;
goto v_resetjp_2050_;
}
else
{
lean_inc(v_v_2049_);
lean_inc(v_k_2048_);
lean_dec(v_r_1920_);
v___x_2051_ = lean_box(0);
v_isShared_2052_ = v_isSharedCheck_2059_;
goto v_resetjp_2050_;
}
v_resetjp_2050_:
{
lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2056_; 
v___x_2053_ = lean_unsigned_to_nat(3u);
v___x_2054_ = lean_unsigned_to_nat(1u);
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 4, v_l_2001_);
lean_ctor_set(v___x_2051_, 2, v_v_1918_);
lean_ctor_set(v___x_2051_, 1, v_k_1917_);
lean_ctor_set(v___x_2051_, 0, v___x_2054_);
v___x_2056_ = v___x_2051_;
goto v_reusejp_2055_;
}
else
{
lean_object* v_reuseFailAlloc_2058_; 
v_reuseFailAlloc_2058_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2058_, 0, v___x_2054_);
lean_ctor_set(v_reuseFailAlloc_2058_, 1, v_k_1917_);
lean_ctor_set(v_reuseFailAlloc_2058_, 2, v_v_1918_);
lean_ctor_set(v_reuseFailAlloc_2058_, 3, v_l_2001_);
lean_ctor_set(v_reuseFailAlloc_2058_, 4, v_l_2001_);
v___x_2056_ = v_reuseFailAlloc_2058_;
goto v_reusejp_2055_;
}
v_reusejp_2055_:
{
lean_object* v___x_2057_; 
v___x_2057_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2057_, 0, v___x_2053_);
lean_ctor_set(v___x_2057_, 1, v_k_2048_);
lean_ctor_set(v___x_2057_, 2, v_v_2049_);
lean_ctor_set(v___x_2057_, 3, v___x_2056_);
lean_ctor_set(v___x_2057_, 4, v_r_2047_);
return v___x_2057_;
}
}
}
else
{
lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2063_ = lean_unsigned_to_nat(2u);
v___x_2064_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2064_, 0, v___x_2063_);
lean_ctor_set(v___x_2064_, 1, v_k_1917_);
lean_ctor_set(v___x_2064_, 2, v_v_1918_);
lean_ctor_set(v___x_2064_, 3, v_r_2047_);
lean_ctor_set(v___x_2064_, 4, v_r_1920_);
return v___x_2064_;
}
}
}
else
{
lean_object* v___x_2065_; lean_object* v___x_2066_; 
v___x_2065_ = lean_unsigned_to_nat(1u);
v___x_2066_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2066_, 0, v___x_2065_);
lean_ctor_set(v___x_2066_, 1, v_k_1917_);
lean_ctor_set(v___x_2066_, 2, v_v_1918_);
lean_ctor_set(v___x_2066_, 3, v_r_1920_);
lean_ctor_set(v___x_2066_, 4, v_r_1920_);
return v___x_2066_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balanceR_x21(lean_object* v_00_u03b1_2067_, lean_object* v_00_u03b2_2068_, lean_object* v_k_2069_, lean_object* v_v_2070_, lean_object* v_l_2071_, lean_object* v_r_2072_){
_start:
{
if (!lean_is_scalar(v_l_2071_))
{
if (!lean_is_scalar(v_r_2072_))
{
lean_object* v_size_2073_; lean_object* v_size_2074_; lean_object* v_k_2075_; lean_object* v_v_2076_; lean_object* v_l_2077_; lean_object* v_r_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; uint8_t v___x_2081_; 
v_size_2073_ = lean_ctor_get(v_l_2071_, 0);
v_size_2074_ = lean_ctor_get(v_r_2072_, 0);
v_k_2075_ = lean_ctor_get(v_r_2072_, 1);
v_v_2076_ = lean_ctor_get(v_r_2072_, 2);
v_l_2077_ = lean_ctor_get(v_r_2072_, 3);
lean_inc(v_l_2077_);
v_r_2078_ = lean_ctor_get(v_r_2072_, 4);
v___x_2079_ = lean_unsigned_to_nat(3u);
v___x_2080_ = lean_nat_mul(v___x_2079_, v_size_2073_);
v___x_2081_ = lean_nat_dec_lt(v___x_2080_, v_size_2074_);
lean_dec(v___x_2080_);
if (v___x_2081_ == 0)
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; 
lean_dec(v_l_2077_);
v___x_2082_ = lean_unsigned_to_nat(1u);
v___x_2083_ = lean_nat_add(v___x_2082_, v_size_2073_);
v___x_2084_ = lean_nat_add(v___x_2083_, v_size_2074_);
lean_dec(v___x_2083_);
v___x_2085_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2085_, 0, v___x_2084_);
lean_ctor_set(v___x_2085_, 1, v_k_2069_);
lean_ctor_set(v___x_2085_, 2, v_v_2070_);
lean_ctor_set(v___x_2085_, 3, v_l_2071_);
lean_ctor_set(v___x_2085_, 4, v_r_2072_);
return v___x_2085_;
}
else
{
lean_object* v___x_2087_; uint8_t v_isShared_2088_; uint8_t v_isSharedCheck_2143_; 
lean_inc(v_r_2078_);
lean_inc(v_v_2076_);
lean_inc(v_k_2075_);
lean_inc(v_size_2074_);
v_isSharedCheck_2143_ = !lean_is_exclusive(v_r_2072_);
if (v_isSharedCheck_2143_ == 0)
{
lean_object* v_unused_2144_; lean_object* v_unused_2145_; lean_object* v_unused_2146_; lean_object* v_unused_2147_; lean_object* v_unused_2148_; 
v_unused_2144_ = lean_ctor_get(v_r_2072_, 4);
lean_dec(v_unused_2144_);
v_unused_2145_ = lean_ctor_get(v_r_2072_, 3);
lean_dec(v_unused_2145_);
v_unused_2146_ = lean_ctor_get(v_r_2072_, 2);
lean_dec(v_unused_2146_);
v_unused_2147_ = lean_ctor_get(v_r_2072_, 1);
lean_dec(v_unused_2147_);
v_unused_2148_ = lean_ctor_get(v_r_2072_, 0);
lean_dec(v_unused_2148_);
v___x_2087_ = v_r_2072_;
v_isShared_2088_ = v_isSharedCheck_2143_;
goto v_resetjp_2086_;
}
else
{
lean_dec(v_r_2072_);
v___x_2087_ = lean_box(0);
v_isShared_2088_ = v_isSharedCheck_2143_;
goto v_resetjp_2086_;
}
v_resetjp_2086_:
{
lean_object* v___x_2089_; 
v___x_2089_ = lean_box(1);
if (!lean_is_scalar(v_l_2077_))
{
if (!lean_is_scalar(v_r_2078_))
{
lean_object* v_size_2090_; lean_object* v_k_2091_; lean_object* v_v_2092_; lean_object* v_l_2093_; lean_object* v_r_2094_; lean_object* v_size_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; uint8_t v___x_2098_; 
v_size_2090_ = lean_ctor_get(v_l_2077_, 0);
v_k_2091_ = lean_ctor_get(v_l_2077_, 1);
v_v_2092_ = lean_ctor_get(v_l_2077_, 2);
v_l_2093_ = lean_ctor_get(v_l_2077_, 3);
v_r_2094_ = lean_ctor_get(v_l_2077_, 4);
v_size_2095_ = lean_ctor_get(v_r_2078_, 0);
v___x_2096_ = lean_unsigned_to_nat(2u);
v___x_2097_ = lean_nat_mul(v___x_2096_, v_size_2095_);
v___x_2098_ = lean_nat_dec_lt(v_size_2090_, v___x_2097_);
lean_dec(v___x_2097_);
if (v___x_2098_ == 0)
{
lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2125_; 
lean_inc(v_r_2094_);
lean_inc(v_l_2093_);
lean_inc(v_v_2092_);
lean_inc(v_k_2091_);
v_isSharedCheck_2125_ = !lean_is_exclusive(v_l_2077_);
if (v_isSharedCheck_2125_ == 0)
{
lean_object* v_unused_2126_; lean_object* v_unused_2127_; lean_object* v_unused_2128_; lean_object* v_unused_2129_; lean_object* v_unused_2130_; 
v_unused_2126_ = lean_ctor_get(v_l_2077_, 4);
lean_dec(v_unused_2126_);
v_unused_2127_ = lean_ctor_get(v_l_2077_, 3);
lean_dec(v_unused_2127_);
v_unused_2128_ = lean_ctor_get(v_l_2077_, 2);
lean_dec(v_unused_2128_);
v_unused_2129_ = lean_ctor_get(v_l_2077_, 1);
lean_dec(v_unused_2129_);
v_unused_2130_ = lean_ctor_get(v_l_2077_, 0);
lean_dec(v_unused_2130_);
v___x_2100_ = v_l_2077_;
v_isShared_2101_ = v_isSharedCheck_2125_;
goto v_resetjp_2099_;
}
else
{
lean_dec(v_l_2077_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2125_;
goto v_resetjp_2099_;
}
v_resetjp_2099_:
{
lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___y_2106_; lean_object* v___y_2107_; lean_object* v___y_2108_; lean_object* v___y_2117_; 
v___x_2102_ = lean_unsigned_to_nat(1u);
v___x_2103_ = lean_nat_add(v___x_2102_, v_size_2073_);
v___x_2104_ = lean_nat_add(v___x_2103_, v_size_2074_);
lean_dec(v_size_2074_);
if (!lean_is_scalar(v_l_2093_))
{
lean_object* v_size_2123_; 
v_size_2123_ = lean_ctor_get(v_l_2093_, 0);
lean_inc(v_size_2123_);
v___y_2117_ = v_size_2123_;
goto v___jp_2116_;
}
else
{
lean_object* v___x_2124_; 
v___x_2124_ = lean_unsigned_to_nat(0u);
v___y_2117_ = v___x_2124_;
goto v___jp_2116_;
}
v___jp_2105_:
{
lean_object* v___x_2109_; lean_object* v___x_2111_; 
v___x_2109_ = lean_nat_add(v___y_2106_, v___y_2108_);
lean_dec(v___y_2108_);
lean_dec(v___y_2106_);
if (v_isShared_2101_ == 0)
{
lean_ctor_set(v___x_2100_, 4, v_r_2078_);
lean_ctor_set(v___x_2100_, 3, v_r_2094_);
lean_ctor_set(v___x_2100_, 2, v_v_2076_);
lean_ctor_set(v___x_2100_, 1, v_k_2075_);
lean_ctor_set(v___x_2100_, 0, v___x_2109_);
v___x_2111_ = v___x_2100_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v___x_2109_);
lean_ctor_set(v_reuseFailAlloc_2115_, 1, v_k_2075_);
lean_ctor_set(v_reuseFailAlloc_2115_, 2, v_v_2076_);
lean_ctor_set(v_reuseFailAlloc_2115_, 3, v_r_2094_);
lean_ctor_set(v_reuseFailAlloc_2115_, 4, v_r_2078_);
v___x_2111_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
lean_object* v___x_2113_; 
if (v_isShared_2088_ == 0)
{
lean_ctor_set(v___x_2087_, 4, v___x_2111_);
lean_ctor_set(v___x_2087_, 3, v___y_2107_);
lean_ctor_set(v___x_2087_, 2, v_v_2092_);
lean_ctor_set(v___x_2087_, 1, v_k_2091_);
lean_ctor_set(v___x_2087_, 0, v___x_2104_);
v___x_2113_ = v___x_2087_;
goto v_reusejp_2112_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v___x_2104_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_k_2091_);
lean_ctor_set(v_reuseFailAlloc_2114_, 2, v_v_2092_);
lean_ctor_set(v_reuseFailAlloc_2114_, 3, v___y_2107_);
lean_ctor_set(v_reuseFailAlloc_2114_, 4, v___x_2111_);
v___x_2113_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2112_;
}
v_reusejp_2112_:
{
return v___x_2113_;
}
}
}
v___jp_2116_:
{
lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; 
v___x_2118_ = lean_nat_add(v___x_2103_, v___y_2117_);
lean_dec(v___y_2117_);
lean_dec(v___x_2103_);
v___x_2119_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2119_, 0, v___x_2118_);
lean_ctor_set(v___x_2119_, 1, v_k_2069_);
lean_ctor_set(v___x_2119_, 2, v_v_2070_);
lean_ctor_set(v___x_2119_, 3, v_l_2071_);
lean_ctor_set(v___x_2119_, 4, v_l_2093_);
v___x_2120_ = lean_nat_add(v___x_2102_, v_size_2095_);
if (!lean_is_scalar(v_r_2094_))
{
lean_object* v_size_2121_; 
v_size_2121_ = lean_ctor_get(v_r_2094_, 0);
lean_inc(v_size_2121_);
v___y_2106_ = v___x_2120_;
v___y_2107_ = v___x_2119_;
v___y_2108_ = v_size_2121_;
goto v___jp_2105_;
}
else
{
lean_object* v___x_2122_; 
v___x_2122_ = lean_unsigned_to_nat(0u);
v___y_2106_ = v___x_2120_;
v___y_2107_ = v___x_2119_;
v___y_2108_ = v___x_2122_;
goto v___jp_2105_;
}
}
}
}
else
{
lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2136_; 
v___x_2131_ = lean_unsigned_to_nat(1u);
v___x_2132_ = lean_nat_add(v___x_2131_, v_size_2073_);
v___x_2133_ = lean_nat_add(v___x_2132_, v_size_2074_);
lean_dec(v_size_2074_);
v___x_2134_ = lean_nat_add(v___x_2132_, v_size_2090_);
lean_dec(v___x_2132_);
if (v_isShared_2088_ == 0)
{
lean_ctor_set(v___x_2087_, 4, v_l_2077_);
lean_ctor_set(v___x_2087_, 3, v_l_2071_);
lean_ctor_set(v___x_2087_, 2, v_v_2070_);
lean_ctor_set(v___x_2087_, 1, v_k_2069_);
lean_ctor_set(v___x_2087_, 0, v___x_2134_);
v___x_2136_ = v___x_2087_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v___x_2134_);
lean_ctor_set(v_reuseFailAlloc_2138_, 1, v_k_2069_);
lean_ctor_set(v_reuseFailAlloc_2138_, 2, v_v_2070_);
lean_ctor_set(v_reuseFailAlloc_2138_, 3, v_l_2071_);
lean_ctor_set(v_reuseFailAlloc_2138_, 4, v_l_2077_);
v___x_2136_ = v_reuseFailAlloc_2138_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
lean_object* v___x_2137_; 
v___x_2137_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2137_, 0, v___x_2133_);
lean_ctor_set(v___x_2137_, 1, v_k_2075_);
lean_ctor_set(v___x_2137_, 2, v_v_2076_);
lean_ctor_set(v___x_2137_, 3, v___x_2136_);
lean_ctor_set(v___x_2137_, 4, v_r_2078_);
return v___x_2137_;
}
}
}
else
{
lean_object* v___x_2139_; lean_object* v___x_2140_; 
lean_dec_ref_known(v_l_2077_, 5);
lean_del_object(v___x_2087_);
lean_dec(v_v_2076_);
lean_dec(v_k_2075_);
lean_dec(v_size_2074_);
lean_dec_ref_known(v_l_2071_, 5);
lean_dec(v_v_2070_);
lean_dec(v_k_2069_);
v___x_2139_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__2, &l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__2_once, _init_l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__2);
v___x_2140_ = l_panic___redArg(v___x_2089_, v___x_2139_);
return v___x_2140_;
}
}
else
{
lean_object* v___x_2141_; lean_object* v___x_2142_; 
lean_del_object(v___x_2087_);
lean_dec(v_r_2078_);
lean_dec(v_v_2076_);
lean_dec(v_k_2075_);
lean_dec(v_size_2074_);
lean_dec_ref_known(v_l_2071_, 5);
lean_dec(v_v_2070_);
lean_dec(v_k_2069_);
v___x_2141_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_balanceR_x21___redArg___closed__3);
v___x_2142_ = l_panic___redArg(v___x_2089_, v___x_2141_);
return v___x_2142_;
}
}
}
}
else
{
lean_object* v_size_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; 
v_size_2149_ = lean_ctor_get(v_l_2071_, 0);
v___x_2150_ = lean_unsigned_to_nat(1u);
v___x_2151_ = lean_nat_add(v___x_2150_, v_size_2149_);
v___x_2152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2152_, 0, v___x_2151_);
lean_ctor_set(v___x_2152_, 1, v_k_2069_);
lean_ctor_set(v___x_2152_, 2, v_v_2070_);
lean_ctor_set(v___x_2152_, 3, v_l_2071_);
lean_ctor_set(v___x_2152_, 4, v_r_2072_);
return v___x_2152_;
}
}
else
{
if (!lean_is_scalar(v_r_2072_))
{
lean_object* v_l_2153_; 
v_l_2153_ = lean_ctor_get(v_r_2072_, 3);
lean_inc(v_l_2153_);
if (!lean_is_scalar(v_l_2153_))
{
lean_object* v_r_2154_; 
v_r_2154_ = lean_ctor_get(v_r_2072_, 4);
lean_inc(v_r_2154_);
if (!lean_is_scalar(v_r_2154_))
{
lean_object* v_size_2155_; lean_object* v_k_2156_; lean_object* v_v_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2169_; 
v_size_2155_ = lean_ctor_get(v_r_2072_, 0);
v_k_2156_ = lean_ctor_get(v_r_2072_, 1);
v_v_2157_ = lean_ctor_get(v_r_2072_, 2);
v_isSharedCheck_2169_ = !lean_is_exclusive(v_r_2072_);
if (v_isSharedCheck_2169_ == 0)
{
lean_object* v_unused_2170_; lean_object* v_unused_2171_; 
v_unused_2170_ = lean_ctor_get(v_r_2072_, 4);
lean_dec(v_unused_2170_);
v_unused_2171_ = lean_ctor_get(v_r_2072_, 3);
lean_dec(v_unused_2171_);
v___x_2159_ = v_r_2072_;
v_isShared_2160_ = v_isSharedCheck_2169_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_v_2157_);
lean_inc(v_k_2156_);
lean_inc(v_size_2155_);
lean_dec(v_r_2072_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2169_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
lean_object* v_size_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2166_; 
v_size_2161_ = lean_ctor_get(v_l_2153_, 0);
v___x_2162_ = lean_unsigned_to_nat(1u);
v___x_2163_ = lean_nat_add(v___x_2162_, v_size_2155_);
lean_dec(v_size_2155_);
v___x_2164_ = lean_nat_add(v___x_2162_, v_size_2161_);
if (v_isShared_2160_ == 0)
{
lean_ctor_set(v___x_2159_, 4, v_l_2153_);
lean_ctor_set(v___x_2159_, 3, v_l_2071_);
lean_ctor_set(v___x_2159_, 2, v_v_2070_);
lean_ctor_set(v___x_2159_, 1, v_k_2069_);
lean_ctor_set(v___x_2159_, 0, v___x_2164_);
v___x_2166_ = v___x_2159_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2168_; 
v_reuseFailAlloc_2168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2168_, 0, v___x_2164_);
lean_ctor_set(v_reuseFailAlloc_2168_, 1, v_k_2069_);
lean_ctor_set(v_reuseFailAlloc_2168_, 2, v_v_2070_);
lean_ctor_set(v_reuseFailAlloc_2168_, 3, v_l_2071_);
lean_ctor_set(v_reuseFailAlloc_2168_, 4, v_l_2153_);
v___x_2166_ = v_reuseFailAlloc_2168_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
lean_object* v___x_2167_; 
v___x_2167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2167_, 0, v___x_2163_);
lean_ctor_set(v___x_2167_, 1, v_k_2156_);
lean_ctor_set(v___x_2167_, 2, v_v_2157_);
lean_ctor_set(v___x_2167_, 3, v___x_2166_);
lean_ctor_set(v___x_2167_, 4, v_r_2154_);
return v___x_2167_;
}
}
}
else
{
lean_object* v_k_2172_; lean_object* v_v_2173_; lean_object* v___x_2175_; uint8_t v_isShared_2176_; uint8_t v_isSharedCheck_2195_; 
v_k_2172_ = lean_ctor_get(v_r_2072_, 1);
v_v_2173_ = lean_ctor_get(v_r_2072_, 2);
v_isSharedCheck_2195_ = !lean_is_exclusive(v_r_2072_);
if (v_isSharedCheck_2195_ == 0)
{
lean_object* v_unused_2196_; lean_object* v_unused_2197_; lean_object* v_unused_2198_; 
v_unused_2196_ = lean_ctor_get(v_r_2072_, 4);
lean_dec(v_unused_2196_);
v_unused_2197_ = lean_ctor_get(v_r_2072_, 3);
lean_dec(v_unused_2197_);
v_unused_2198_ = lean_ctor_get(v_r_2072_, 0);
lean_dec(v_unused_2198_);
v___x_2175_ = v_r_2072_;
v_isShared_2176_ = v_isSharedCheck_2195_;
goto v_resetjp_2174_;
}
else
{
lean_inc(v_v_2173_);
lean_inc(v_k_2172_);
lean_dec(v_r_2072_);
v___x_2175_ = lean_box(0);
v_isShared_2176_ = v_isSharedCheck_2195_;
goto v_resetjp_2174_;
}
v_resetjp_2174_:
{
lean_object* v_k_2177_; lean_object* v_v_2178_; lean_object* v___x_2180_; uint8_t v_isShared_2181_; uint8_t v_isSharedCheck_2191_; 
v_k_2177_ = lean_ctor_get(v_l_2153_, 1);
v_v_2178_ = lean_ctor_get(v_l_2153_, 2);
v_isSharedCheck_2191_ = !lean_is_exclusive(v_l_2153_);
if (v_isSharedCheck_2191_ == 0)
{
lean_object* v_unused_2192_; lean_object* v_unused_2193_; lean_object* v_unused_2194_; 
v_unused_2192_ = lean_ctor_get(v_l_2153_, 4);
lean_dec(v_unused_2192_);
v_unused_2193_ = lean_ctor_get(v_l_2153_, 3);
lean_dec(v_unused_2193_);
v_unused_2194_ = lean_ctor_get(v_l_2153_, 0);
lean_dec(v_unused_2194_);
v___x_2180_ = v_l_2153_;
v_isShared_2181_ = v_isSharedCheck_2191_;
goto v_resetjp_2179_;
}
else
{
lean_inc(v_v_2178_);
lean_inc(v_k_2177_);
lean_dec(v_l_2153_);
v___x_2180_ = lean_box(0);
v_isShared_2181_ = v_isSharedCheck_2191_;
goto v_resetjp_2179_;
}
v_resetjp_2179_:
{
lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2185_; 
v___x_2182_ = lean_unsigned_to_nat(3u);
v___x_2183_ = lean_unsigned_to_nat(1u);
if (v_isShared_2181_ == 0)
{
lean_ctor_set(v___x_2180_, 4, v_r_2154_);
lean_ctor_set(v___x_2180_, 3, v_r_2154_);
lean_ctor_set(v___x_2180_, 2, v_v_2070_);
lean_ctor_set(v___x_2180_, 1, v_k_2069_);
lean_ctor_set(v___x_2180_, 0, v___x_2183_);
v___x_2185_ = v___x_2180_;
goto v_reusejp_2184_;
}
else
{
lean_object* v_reuseFailAlloc_2190_; 
v_reuseFailAlloc_2190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2190_, 0, v___x_2183_);
lean_ctor_set(v_reuseFailAlloc_2190_, 1, v_k_2069_);
lean_ctor_set(v_reuseFailAlloc_2190_, 2, v_v_2070_);
lean_ctor_set(v_reuseFailAlloc_2190_, 3, v_r_2154_);
lean_ctor_set(v_reuseFailAlloc_2190_, 4, v_r_2154_);
v___x_2185_ = v_reuseFailAlloc_2190_;
goto v_reusejp_2184_;
}
v_reusejp_2184_:
{
lean_object* v___x_2187_; 
if (v_isShared_2176_ == 0)
{
lean_ctor_set(v___x_2175_, 3, v_r_2154_);
lean_ctor_set(v___x_2175_, 0, v___x_2183_);
v___x_2187_ = v___x_2175_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2189_; 
v_reuseFailAlloc_2189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2189_, 0, v___x_2183_);
lean_ctor_set(v_reuseFailAlloc_2189_, 1, v_k_2172_);
lean_ctor_set(v_reuseFailAlloc_2189_, 2, v_v_2173_);
lean_ctor_set(v_reuseFailAlloc_2189_, 3, v_r_2154_);
lean_ctor_set(v_reuseFailAlloc_2189_, 4, v_r_2154_);
v___x_2187_ = v_reuseFailAlloc_2189_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
lean_object* v___x_2188_; 
v___x_2188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2182_);
lean_ctor_set(v___x_2188_, 1, v_k_2177_);
lean_ctor_set(v___x_2188_, 2, v_v_2178_);
lean_ctor_set(v___x_2188_, 3, v___x_2185_);
lean_ctor_set(v___x_2188_, 4, v___x_2187_);
return v___x_2188_;
}
}
}
}
}
}
else
{
lean_object* v_r_2199_; 
v_r_2199_ = lean_ctor_get(v_r_2072_, 4);
lean_inc(v_r_2199_);
if (!lean_is_scalar(v_r_2199_))
{
lean_object* v_k_2200_; lean_object* v_v_2201_; lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2211_; 
v_k_2200_ = lean_ctor_get(v_r_2072_, 1);
v_v_2201_ = lean_ctor_get(v_r_2072_, 2);
v_isSharedCheck_2211_ = !lean_is_exclusive(v_r_2072_);
if (v_isSharedCheck_2211_ == 0)
{
lean_object* v_unused_2212_; lean_object* v_unused_2213_; lean_object* v_unused_2214_; 
v_unused_2212_ = lean_ctor_get(v_r_2072_, 4);
lean_dec(v_unused_2212_);
v_unused_2213_ = lean_ctor_get(v_r_2072_, 3);
lean_dec(v_unused_2213_);
v_unused_2214_ = lean_ctor_get(v_r_2072_, 0);
lean_dec(v_unused_2214_);
v___x_2203_ = v_r_2072_;
v_isShared_2204_ = v_isSharedCheck_2211_;
goto v_resetjp_2202_;
}
else
{
lean_inc(v_v_2201_);
lean_inc(v_k_2200_);
lean_dec(v_r_2072_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2211_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2208_; 
v___x_2205_ = lean_unsigned_to_nat(3u);
v___x_2206_ = lean_unsigned_to_nat(1u);
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 4, v_l_2153_);
lean_ctor_set(v___x_2203_, 2, v_v_2070_);
lean_ctor_set(v___x_2203_, 1, v_k_2069_);
lean_ctor_set(v___x_2203_, 0, v___x_2206_);
v___x_2208_ = v___x_2203_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v___x_2206_);
lean_ctor_set(v_reuseFailAlloc_2210_, 1, v_k_2069_);
lean_ctor_set(v_reuseFailAlloc_2210_, 2, v_v_2070_);
lean_ctor_set(v_reuseFailAlloc_2210_, 3, v_l_2153_);
lean_ctor_set(v_reuseFailAlloc_2210_, 4, v_l_2153_);
v___x_2208_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
lean_object* v___x_2209_; 
v___x_2209_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2209_, 0, v___x_2205_);
lean_ctor_set(v___x_2209_, 1, v_k_2200_);
lean_ctor_set(v___x_2209_, 2, v_v_2201_);
lean_ctor_set(v___x_2209_, 3, v___x_2208_);
lean_ctor_set(v___x_2209_, 4, v_r_2199_);
return v___x_2209_;
}
}
}
else
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = lean_unsigned_to_nat(2u);
v___x_2216_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2215_);
lean_ctor_set(v___x_2216_, 1, v_k_2069_);
lean_ctor_set(v___x_2216_, 2, v_v_2070_);
lean_ctor_set(v___x_2216_, 3, v_r_2199_);
lean_ctor_set(v___x_2216_, 4, v_r_2072_);
return v___x_2216_;
}
}
}
else
{
lean_object* v___x_2217_; lean_object* v___x_2218_; 
v___x_2217_ = lean_unsigned_to_nat(1u);
v___x_2218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2218_, 0, v___x_2217_);
lean_ctor_set(v___x_2218_, 1, v_k_2069_);
lean_ctor_set(v___x_2218_, 2, v_v_2070_);
lean_ctor_set(v___x_2218_, 3, v_r_2072_);
lean_ctor_set(v___x_2218_, 4, v_r_2072_);
return v___x_2218_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object* v_k_2219_, lean_object* v_v_2220_, lean_object* v_l_2221_, lean_object* v_r_2222_){
_start:
{
if (!lean_is_scalar(v_l_2221_))
{
if (!lean_is_scalar(v_r_2222_))
{
lean_object* v_size_2223_; lean_object* v_k_2224_; lean_object* v_v_2225_; lean_object* v_l_2226_; lean_object* v_r_2227_; lean_object* v_size_2228_; lean_object* v_k_2229_; lean_object* v_v_2230_; lean_object* v_l_2231_; lean_object* v_r_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; uint8_t v___x_2235_; 
v_size_2223_ = lean_ctor_get(v_l_2221_, 0);
v_k_2224_ = lean_ctor_get(v_l_2221_, 1);
v_v_2225_ = lean_ctor_get(v_l_2221_, 2);
v_l_2226_ = lean_ctor_get(v_l_2221_, 3);
v_r_2227_ = lean_ctor_get(v_l_2221_, 4);
lean_inc(v_r_2227_);
v_size_2228_ = lean_ctor_get(v_r_2222_, 0);
v_k_2229_ = lean_ctor_get(v_r_2222_, 1);
v_v_2230_ = lean_ctor_get(v_r_2222_, 2);
v_l_2231_ = lean_ctor_get(v_r_2222_, 3);
lean_inc(v_l_2231_);
v_r_2232_ = lean_ctor_get(v_r_2222_, 4);
v___x_2233_ = lean_unsigned_to_nat(3u);
v___x_2234_ = lean_nat_mul(v___x_2233_, v_size_2223_);
v___x_2235_ = lean_nat_dec_lt(v___x_2234_, v_size_2228_);
lean_dec(v___x_2234_);
if (v___x_2235_ == 0)
{
lean_object* v___x_2236_; uint8_t v___x_2237_; 
lean_dec(v_l_2231_);
v___x_2236_ = lean_nat_mul(v___x_2233_, v_size_2228_);
v___x_2237_ = lean_nat_dec_lt(v___x_2236_, v_size_2223_);
lean_dec(v___x_2236_);
if (v___x_2237_ == 0)
{
lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; 
lean_dec(v_r_2227_);
v___x_2238_ = lean_unsigned_to_nat(1u);
v___x_2239_ = lean_nat_add(v___x_2238_, v_size_2223_);
v___x_2240_ = lean_nat_add(v___x_2239_, v_size_2228_);
lean_dec(v___x_2239_);
v___x_2241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2241_, 0, v___x_2240_);
lean_ctor_set(v___x_2241_, 1, v_k_2219_);
lean_ctor_set(v___x_2241_, 2, v_v_2220_);
lean_ctor_set(v___x_2241_, 3, v_l_2221_);
lean_ctor_set(v___x_2241_, 4, v_r_2222_);
return v___x_2241_;
}
else
{
lean_object* v___x_2243_; uint8_t v_isShared_2244_; uint8_t v_isSharedCheck_2296_; 
lean_inc(v_l_2226_);
lean_inc(v_v_2225_);
lean_inc(v_k_2224_);
lean_inc(v_size_2223_);
v_isSharedCheck_2296_ = !lean_is_exclusive(v_l_2221_);
if (v_isSharedCheck_2296_ == 0)
{
lean_object* v_unused_2297_; lean_object* v_unused_2298_; lean_object* v_unused_2299_; lean_object* v_unused_2300_; lean_object* v_unused_2301_; 
v_unused_2297_ = lean_ctor_get(v_l_2221_, 4);
lean_dec(v_unused_2297_);
v_unused_2298_ = lean_ctor_get(v_l_2221_, 3);
lean_dec(v_unused_2298_);
v_unused_2299_ = lean_ctor_get(v_l_2221_, 2);
lean_dec(v_unused_2299_);
v_unused_2300_ = lean_ctor_get(v_l_2221_, 1);
lean_dec(v_unused_2300_);
v_unused_2301_ = lean_ctor_get(v_l_2221_, 0);
lean_dec(v_unused_2301_);
v___x_2243_ = v_l_2221_;
v_isShared_2244_ = v_isSharedCheck_2296_;
goto v_resetjp_2242_;
}
else
{
lean_dec(v_l_2221_);
v___x_2243_ = lean_box(0);
v_isShared_2244_ = v_isSharedCheck_2296_;
goto v_resetjp_2242_;
}
v_resetjp_2242_:
{
lean_object* v_size_2245_; lean_object* v_size_2246_; lean_object* v_k_2247_; lean_object* v_v_2248_; lean_object* v_l_2249_; lean_object* v_r_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; uint8_t v___x_2253_; 
v_size_2245_ = lean_ctor_get(v_l_2226_, 0);
v_size_2246_ = lean_ctor_get(v_r_2227_, 0);
v_k_2247_ = lean_ctor_get(v_r_2227_, 1);
v_v_2248_ = lean_ctor_get(v_r_2227_, 2);
v_l_2249_ = lean_ctor_get(v_r_2227_, 3);
v_r_2250_ = lean_ctor_get(v_r_2227_, 4);
v___x_2251_ = lean_unsigned_to_nat(2u);
v___x_2252_ = lean_nat_mul(v___x_2251_, v_size_2245_);
v___x_2253_ = lean_nat_dec_lt(v_size_2246_, v___x_2252_);
lean_dec(v___x_2252_);
if (v___x_2253_ == 0)
{
lean_object* v___x_2255_; uint8_t v_isShared_2256_; uint8_t v_isSharedCheck_2281_; 
lean_inc(v_r_2250_);
lean_inc(v_l_2249_);
lean_inc(v_v_2248_);
lean_inc(v_k_2247_);
v_isSharedCheck_2281_ = !lean_is_exclusive(v_r_2227_);
if (v_isSharedCheck_2281_ == 0)
{
lean_object* v_unused_2282_; lean_object* v_unused_2283_; lean_object* v_unused_2284_; lean_object* v_unused_2285_; lean_object* v_unused_2286_; 
v_unused_2282_ = lean_ctor_get(v_r_2227_, 4);
lean_dec(v_unused_2282_);
v_unused_2283_ = lean_ctor_get(v_r_2227_, 3);
lean_dec(v_unused_2283_);
v_unused_2284_ = lean_ctor_get(v_r_2227_, 2);
lean_dec(v_unused_2284_);
v_unused_2285_ = lean_ctor_get(v_r_2227_, 1);
lean_dec(v_unused_2285_);
v_unused_2286_ = lean_ctor_get(v_r_2227_, 0);
lean_dec(v_unused_2286_);
v___x_2255_ = v_r_2227_;
v_isShared_2256_ = v_isSharedCheck_2281_;
goto v_resetjp_2254_;
}
else
{
lean_dec(v_r_2227_);
v___x_2255_ = lean_box(0);
v_isShared_2256_ = v_isSharedCheck_2281_;
goto v_resetjp_2254_;
}
v_resetjp_2254_:
{
lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___y_2261_; lean_object* v___y_2262_; lean_object* v___y_2263_; lean_object* v___x_2271_; lean_object* v___y_2273_; 
v___x_2257_ = lean_unsigned_to_nat(1u);
v___x_2258_ = lean_nat_add(v___x_2257_, v_size_2223_);
lean_dec(v_size_2223_);
v___x_2259_ = lean_nat_add(v___x_2258_, v_size_2228_);
lean_dec(v___x_2258_);
v___x_2271_ = lean_nat_add(v___x_2257_, v_size_2245_);
if (!lean_is_scalar(v_l_2249_))
{
lean_object* v_size_2279_; 
v_size_2279_ = lean_ctor_get(v_l_2249_, 0);
lean_inc(v_size_2279_);
v___y_2273_ = v_size_2279_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2280_; 
v___x_2280_ = lean_unsigned_to_nat(0u);
v___y_2273_ = v___x_2280_;
goto v___jp_2272_;
}
v___jp_2260_:
{
lean_object* v___x_2264_; lean_object* v___x_2266_; 
v___x_2264_ = lean_nat_add(v___y_2262_, v___y_2263_);
lean_dec(v___y_2263_);
lean_dec(v___y_2262_);
if (v_isShared_2256_ == 0)
{
lean_ctor_set(v___x_2255_, 4, v_r_2222_);
lean_ctor_set(v___x_2255_, 3, v_r_2250_);
lean_ctor_set(v___x_2255_, 2, v_v_2220_);
lean_ctor_set(v___x_2255_, 1, v_k_2219_);
lean_ctor_set(v___x_2255_, 0, v___x_2264_);
v___x_2266_ = v___x_2255_;
goto v_reusejp_2265_;
}
else
{
lean_object* v_reuseFailAlloc_2270_; 
v_reuseFailAlloc_2270_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2270_, 0, v___x_2264_);
lean_ctor_set(v_reuseFailAlloc_2270_, 1, v_k_2219_);
lean_ctor_set(v_reuseFailAlloc_2270_, 2, v_v_2220_);
lean_ctor_set(v_reuseFailAlloc_2270_, 3, v_r_2250_);
lean_ctor_set(v_reuseFailAlloc_2270_, 4, v_r_2222_);
v___x_2266_ = v_reuseFailAlloc_2270_;
goto v_reusejp_2265_;
}
v_reusejp_2265_:
{
lean_object* v___x_2268_; 
if (v_isShared_2244_ == 0)
{
lean_ctor_set(v___x_2243_, 4, v___x_2266_);
lean_ctor_set(v___x_2243_, 3, v___y_2261_);
lean_ctor_set(v___x_2243_, 2, v_v_2248_);
lean_ctor_set(v___x_2243_, 1, v_k_2247_);
lean_ctor_set(v___x_2243_, 0, v___x_2259_);
v___x_2268_ = v___x_2243_;
goto v_reusejp_2267_;
}
else
{
lean_object* v_reuseFailAlloc_2269_; 
v_reuseFailAlloc_2269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2269_, 0, v___x_2259_);
lean_ctor_set(v_reuseFailAlloc_2269_, 1, v_k_2247_);
lean_ctor_set(v_reuseFailAlloc_2269_, 2, v_v_2248_);
lean_ctor_set(v_reuseFailAlloc_2269_, 3, v___y_2261_);
lean_ctor_set(v_reuseFailAlloc_2269_, 4, v___x_2266_);
v___x_2268_ = v_reuseFailAlloc_2269_;
goto v_reusejp_2267_;
}
v_reusejp_2267_:
{
return v___x_2268_;
}
}
}
v___jp_2272_:
{
lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; 
v___x_2274_ = lean_nat_add(v___x_2271_, v___y_2273_);
lean_dec(v___y_2273_);
lean_dec(v___x_2271_);
v___x_2275_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2275_, 0, v___x_2274_);
lean_ctor_set(v___x_2275_, 1, v_k_2224_);
lean_ctor_set(v___x_2275_, 2, v_v_2225_);
lean_ctor_set(v___x_2275_, 3, v_l_2226_);
lean_ctor_set(v___x_2275_, 4, v_l_2249_);
v___x_2276_ = lean_nat_add(v___x_2257_, v_size_2228_);
if (!lean_is_scalar(v_r_2250_))
{
lean_object* v_size_2277_; 
v_size_2277_ = lean_ctor_get(v_r_2250_, 0);
lean_inc(v_size_2277_);
v___y_2261_ = v___x_2275_;
v___y_2262_ = v___x_2276_;
v___y_2263_ = v_size_2277_;
goto v___jp_2260_;
}
else
{
lean_object* v___x_2278_; 
v___x_2278_ = lean_unsigned_to_nat(0u);
v___y_2261_ = v___x_2275_;
v___y_2262_ = v___x_2276_;
v___y_2263_ = v___x_2278_;
goto v___jp_2260_;
}
}
}
}
else
{
lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2293_; 
v___x_2287_ = lean_unsigned_to_nat(1u);
v___x_2288_ = lean_nat_add(v___x_2287_, v_size_2223_);
lean_dec(v_size_2223_);
v___x_2289_ = lean_nat_add(v___x_2288_, v_size_2228_);
lean_dec(v___x_2288_);
v___x_2290_ = lean_nat_add(v___x_2287_, v_size_2228_);
v___x_2291_ = lean_nat_add(v___x_2290_, v_size_2246_);
lean_dec(v___x_2290_);
if (v_isShared_2244_ == 0)
{
lean_ctor_set(v___x_2243_, 4, v_r_2222_);
lean_ctor_set(v___x_2243_, 3, v_r_2227_);
lean_ctor_set(v___x_2243_, 2, v_v_2220_);
lean_ctor_set(v___x_2243_, 1, v_k_2219_);
lean_ctor_set(v___x_2243_, 0, v___x_2291_);
v___x_2293_ = v___x_2243_;
goto v_reusejp_2292_;
}
else
{
lean_object* v_reuseFailAlloc_2295_; 
v_reuseFailAlloc_2295_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2295_, 0, v___x_2291_);
lean_ctor_set(v_reuseFailAlloc_2295_, 1, v_k_2219_);
lean_ctor_set(v_reuseFailAlloc_2295_, 2, v_v_2220_);
lean_ctor_set(v_reuseFailAlloc_2295_, 3, v_r_2227_);
lean_ctor_set(v_reuseFailAlloc_2295_, 4, v_r_2222_);
v___x_2293_ = v_reuseFailAlloc_2295_;
goto v_reusejp_2292_;
}
v_reusejp_2292_:
{
lean_object* v___x_2294_; 
v___x_2294_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2294_, 0, v___x_2289_);
lean_ctor_set(v___x_2294_, 1, v_k_2224_);
lean_ctor_set(v___x_2294_, 2, v_v_2225_);
lean_ctor_set(v___x_2294_, 3, v_l_2226_);
lean_ctor_set(v___x_2294_, 4, v___x_2293_);
return v___x_2294_;
}
}
}
}
}
else
{
lean_object* v___x_2303_; uint8_t v_isShared_2304_; uint8_t v_isSharedCheck_2354_; 
lean_inc(v_r_2232_);
lean_inc(v_v_2230_);
lean_inc(v_k_2229_);
lean_inc(v_size_2228_);
lean_dec(v_r_2227_);
v_isSharedCheck_2354_ = !lean_is_exclusive(v_r_2222_);
if (v_isSharedCheck_2354_ == 0)
{
lean_object* v_unused_2355_; lean_object* v_unused_2356_; lean_object* v_unused_2357_; lean_object* v_unused_2358_; lean_object* v_unused_2359_; 
v_unused_2355_ = lean_ctor_get(v_r_2222_, 4);
lean_dec(v_unused_2355_);
v_unused_2356_ = lean_ctor_get(v_r_2222_, 3);
lean_dec(v_unused_2356_);
v_unused_2357_ = lean_ctor_get(v_r_2222_, 2);
lean_dec(v_unused_2357_);
v_unused_2358_ = lean_ctor_get(v_r_2222_, 1);
lean_dec(v_unused_2358_);
v_unused_2359_ = lean_ctor_get(v_r_2222_, 0);
lean_dec(v_unused_2359_);
v___x_2303_ = v_r_2222_;
v_isShared_2304_ = v_isSharedCheck_2354_;
goto v_resetjp_2302_;
}
else
{
lean_dec(v_r_2222_);
v___x_2303_ = lean_box(0);
v_isShared_2304_ = v_isSharedCheck_2354_;
goto v_resetjp_2302_;
}
v_resetjp_2302_:
{
lean_object* v_size_2305_; lean_object* v_k_2306_; lean_object* v_v_2307_; lean_object* v_l_2308_; lean_object* v_r_2309_; lean_object* v_size_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; uint8_t v___x_2313_; 
v_size_2305_ = lean_ctor_get(v_l_2231_, 0);
v_k_2306_ = lean_ctor_get(v_l_2231_, 1);
v_v_2307_ = lean_ctor_get(v_l_2231_, 2);
v_l_2308_ = lean_ctor_get(v_l_2231_, 3);
v_r_2309_ = lean_ctor_get(v_l_2231_, 4);
v_size_2310_ = lean_ctor_get(v_r_2232_, 0);
v___x_2311_ = lean_unsigned_to_nat(2u);
v___x_2312_ = lean_nat_mul(v___x_2311_, v_size_2310_);
v___x_2313_ = lean_nat_dec_lt(v_size_2305_, v___x_2312_);
lean_dec(v___x_2312_);
if (v___x_2313_ == 0)
{
lean_object* v___x_2315_; uint8_t v_isShared_2316_; uint8_t v_isSharedCheck_2340_; 
lean_inc(v_r_2309_);
lean_inc(v_l_2308_);
lean_inc(v_v_2307_);
lean_inc(v_k_2306_);
v_isSharedCheck_2340_ = !lean_is_exclusive(v_l_2231_);
if (v_isSharedCheck_2340_ == 0)
{
lean_object* v_unused_2341_; lean_object* v_unused_2342_; lean_object* v_unused_2343_; lean_object* v_unused_2344_; lean_object* v_unused_2345_; 
v_unused_2341_ = lean_ctor_get(v_l_2231_, 4);
lean_dec(v_unused_2341_);
v_unused_2342_ = lean_ctor_get(v_l_2231_, 3);
lean_dec(v_unused_2342_);
v_unused_2343_ = lean_ctor_get(v_l_2231_, 2);
lean_dec(v_unused_2343_);
v_unused_2344_ = lean_ctor_get(v_l_2231_, 1);
lean_dec(v_unused_2344_);
v_unused_2345_ = lean_ctor_get(v_l_2231_, 0);
lean_dec(v_unused_2345_);
v___x_2315_ = v_l_2231_;
v_isShared_2316_ = v_isSharedCheck_2340_;
goto v_resetjp_2314_;
}
else
{
lean_dec(v_l_2231_);
v___x_2315_ = lean_box(0);
v_isShared_2316_ = v_isSharedCheck_2340_;
goto v_resetjp_2314_;
}
v_resetjp_2314_:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___y_2321_; lean_object* v___y_2322_; lean_object* v___y_2323_; lean_object* v___y_2332_; 
v___x_2317_ = lean_unsigned_to_nat(1u);
v___x_2318_ = lean_nat_add(v___x_2317_, v_size_2223_);
v___x_2319_ = lean_nat_add(v___x_2318_, v_size_2228_);
lean_dec(v_size_2228_);
if (!lean_is_scalar(v_l_2308_))
{
lean_object* v_size_2338_; 
v_size_2338_ = lean_ctor_get(v_l_2308_, 0);
lean_inc(v_size_2338_);
v___y_2332_ = v_size_2338_;
goto v___jp_2331_;
}
else
{
lean_object* v___x_2339_; 
v___x_2339_ = lean_unsigned_to_nat(0u);
v___y_2332_ = v___x_2339_;
goto v___jp_2331_;
}
v___jp_2320_:
{
lean_object* v___x_2324_; lean_object* v___x_2326_; 
v___x_2324_ = lean_nat_add(v___y_2321_, v___y_2323_);
lean_dec(v___y_2323_);
lean_dec(v___y_2321_);
if (v_isShared_2316_ == 0)
{
lean_ctor_set(v___x_2315_, 4, v_r_2232_);
lean_ctor_set(v___x_2315_, 3, v_r_2309_);
lean_ctor_set(v___x_2315_, 2, v_v_2230_);
lean_ctor_set(v___x_2315_, 1, v_k_2229_);
lean_ctor_set(v___x_2315_, 0, v___x_2324_);
v___x_2326_ = v___x_2315_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2330_; 
v_reuseFailAlloc_2330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2330_, 0, v___x_2324_);
lean_ctor_set(v_reuseFailAlloc_2330_, 1, v_k_2229_);
lean_ctor_set(v_reuseFailAlloc_2330_, 2, v_v_2230_);
lean_ctor_set(v_reuseFailAlloc_2330_, 3, v_r_2309_);
lean_ctor_set(v_reuseFailAlloc_2330_, 4, v_r_2232_);
v___x_2326_ = v_reuseFailAlloc_2330_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
lean_object* v___x_2328_; 
if (v_isShared_2304_ == 0)
{
lean_ctor_set(v___x_2303_, 4, v___x_2326_);
lean_ctor_set(v___x_2303_, 3, v___y_2322_);
lean_ctor_set(v___x_2303_, 2, v_v_2307_);
lean_ctor_set(v___x_2303_, 1, v_k_2306_);
lean_ctor_set(v___x_2303_, 0, v___x_2319_);
v___x_2328_ = v___x_2303_;
goto v_reusejp_2327_;
}
else
{
lean_object* v_reuseFailAlloc_2329_; 
v_reuseFailAlloc_2329_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2329_, 0, v___x_2319_);
lean_ctor_set(v_reuseFailAlloc_2329_, 1, v_k_2306_);
lean_ctor_set(v_reuseFailAlloc_2329_, 2, v_v_2307_);
lean_ctor_set(v_reuseFailAlloc_2329_, 3, v___y_2322_);
lean_ctor_set(v_reuseFailAlloc_2329_, 4, v___x_2326_);
v___x_2328_ = v_reuseFailAlloc_2329_;
goto v_reusejp_2327_;
}
v_reusejp_2327_:
{
return v___x_2328_;
}
}
}
v___jp_2331_:
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; 
v___x_2333_ = lean_nat_add(v___x_2318_, v___y_2332_);
lean_dec(v___y_2332_);
lean_dec(v___x_2318_);
v___x_2334_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2334_, 0, v___x_2333_);
lean_ctor_set(v___x_2334_, 1, v_k_2219_);
lean_ctor_set(v___x_2334_, 2, v_v_2220_);
lean_ctor_set(v___x_2334_, 3, v_l_2221_);
lean_ctor_set(v___x_2334_, 4, v_l_2308_);
v___x_2335_ = lean_nat_add(v___x_2317_, v_size_2310_);
if (!lean_is_scalar(v_r_2309_))
{
lean_object* v_size_2336_; 
v_size_2336_ = lean_ctor_get(v_r_2309_, 0);
lean_inc(v_size_2336_);
v___y_2321_ = v___x_2335_;
v___y_2322_ = v___x_2334_;
v___y_2323_ = v_size_2336_;
goto v___jp_2320_;
}
else
{
lean_object* v___x_2337_; 
v___x_2337_ = lean_unsigned_to_nat(0u);
v___y_2321_ = v___x_2335_;
v___y_2322_ = v___x_2334_;
v___y_2323_ = v___x_2337_;
goto v___jp_2320_;
}
}
}
}
else
{
lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2351_; 
v___x_2346_ = lean_unsigned_to_nat(1u);
v___x_2347_ = lean_nat_add(v___x_2346_, v_size_2223_);
v___x_2348_ = lean_nat_add(v___x_2347_, v_size_2228_);
lean_dec(v_size_2228_);
v___x_2349_ = lean_nat_add(v___x_2347_, v_size_2305_);
lean_dec(v___x_2347_);
if (v_isShared_2304_ == 0)
{
lean_ctor_set(v___x_2303_, 4, v_l_2231_);
lean_ctor_set(v___x_2303_, 3, v_l_2221_);
lean_ctor_set(v___x_2303_, 2, v_v_2220_);
lean_ctor_set(v___x_2303_, 1, v_k_2219_);
lean_ctor_set(v___x_2303_, 0, v___x_2349_);
v___x_2351_ = v___x_2303_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v___x_2349_);
lean_ctor_set(v_reuseFailAlloc_2353_, 1, v_k_2219_);
lean_ctor_set(v_reuseFailAlloc_2353_, 2, v_v_2220_);
lean_ctor_set(v_reuseFailAlloc_2353_, 3, v_l_2221_);
lean_ctor_set(v_reuseFailAlloc_2353_, 4, v_l_2231_);
v___x_2351_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
lean_object* v___x_2352_; 
v___x_2352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2352_, 0, v___x_2348_);
lean_ctor_set(v___x_2352_, 1, v_k_2229_);
lean_ctor_set(v___x_2352_, 2, v_v_2230_);
lean_ctor_set(v___x_2352_, 3, v___x_2351_);
lean_ctor_set(v___x_2352_, 4, v_r_2232_);
return v___x_2352_;
}
}
}
}
}
else
{
lean_object* v_l_2360_; 
v_l_2360_ = lean_ctor_get(v_l_2221_, 3);
if (!lean_is_scalar(v_l_2360_))
{
lean_object* v_r_2361_; 
lean_inc_ref(v_l_2360_);
v_r_2361_ = lean_ctor_get(v_l_2221_, 4);
lean_inc(v_r_2361_);
if (!lean_is_scalar(v_r_2361_))
{
lean_object* v_size_2362_; lean_object* v_k_2363_; lean_object* v_v_2364_; lean_object* v___x_2366_; uint8_t v_isShared_2367_; uint8_t v_isSharedCheck_2376_; 
v_size_2362_ = lean_ctor_get(v_l_2221_, 0);
v_k_2363_ = lean_ctor_get(v_l_2221_, 1);
v_v_2364_ = lean_ctor_get(v_l_2221_, 2);
v_isSharedCheck_2376_ = !lean_is_exclusive(v_l_2221_);
if (v_isSharedCheck_2376_ == 0)
{
lean_object* v_unused_2377_; lean_object* v_unused_2378_; 
v_unused_2377_ = lean_ctor_get(v_l_2221_, 4);
lean_dec(v_unused_2377_);
v_unused_2378_ = lean_ctor_get(v_l_2221_, 3);
lean_dec(v_unused_2378_);
v___x_2366_ = v_l_2221_;
v_isShared_2367_ = v_isSharedCheck_2376_;
goto v_resetjp_2365_;
}
else
{
lean_inc(v_v_2364_);
lean_inc(v_k_2363_);
lean_inc(v_size_2362_);
lean_dec(v_l_2221_);
v___x_2366_ = lean_box(0);
v_isShared_2367_ = v_isSharedCheck_2376_;
goto v_resetjp_2365_;
}
v_resetjp_2365_:
{
lean_object* v_size_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2373_; 
v_size_2368_ = lean_ctor_get(v_r_2361_, 0);
v___x_2369_ = lean_unsigned_to_nat(1u);
v___x_2370_ = lean_nat_add(v___x_2369_, v_size_2362_);
lean_dec(v_size_2362_);
v___x_2371_ = lean_nat_add(v___x_2369_, v_size_2368_);
if (v_isShared_2367_ == 0)
{
lean_ctor_set(v___x_2366_, 4, v_r_2222_);
lean_ctor_set(v___x_2366_, 3, v_r_2361_);
lean_ctor_set(v___x_2366_, 2, v_v_2220_);
lean_ctor_set(v___x_2366_, 1, v_k_2219_);
lean_ctor_set(v___x_2366_, 0, v___x_2371_);
v___x_2373_ = v___x_2366_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2375_; 
v_reuseFailAlloc_2375_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2375_, 0, v___x_2371_);
lean_ctor_set(v_reuseFailAlloc_2375_, 1, v_k_2219_);
lean_ctor_set(v_reuseFailAlloc_2375_, 2, v_v_2220_);
lean_ctor_set(v_reuseFailAlloc_2375_, 3, v_r_2361_);
lean_ctor_set(v_reuseFailAlloc_2375_, 4, v_r_2222_);
v___x_2373_ = v_reuseFailAlloc_2375_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
lean_object* v___x_2374_; 
v___x_2374_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2374_, 0, v___x_2370_);
lean_ctor_set(v___x_2374_, 1, v_k_2363_);
lean_ctor_set(v___x_2374_, 2, v_v_2364_);
lean_ctor_set(v___x_2374_, 3, v_l_2360_);
lean_ctor_set(v___x_2374_, 4, v___x_2373_);
return v___x_2374_;
}
}
}
else
{
lean_object* v_k_2379_; lean_object* v_v_2380_; lean_object* v___x_2382_; uint8_t v_isShared_2383_; uint8_t v_isSharedCheck_2390_; 
v_k_2379_ = lean_ctor_get(v_l_2221_, 1);
v_v_2380_ = lean_ctor_get(v_l_2221_, 2);
v_isSharedCheck_2390_ = !lean_is_exclusive(v_l_2221_);
if (v_isSharedCheck_2390_ == 0)
{
lean_object* v_unused_2391_; lean_object* v_unused_2392_; lean_object* v_unused_2393_; 
v_unused_2391_ = lean_ctor_get(v_l_2221_, 4);
lean_dec(v_unused_2391_);
v_unused_2392_ = lean_ctor_get(v_l_2221_, 3);
lean_dec(v_unused_2392_);
v_unused_2393_ = lean_ctor_get(v_l_2221_, 0);
lean_dec(v_unused_2393_);
v___x_2382_ = v_l_2221_;
v_isShared_2383_ = v_isSharedCheck_2390_;
goto v_resetjp_2381_;
}
else
{
lean_inc(v_v_2380_);
lean_inc(v_k_2379_);
lean_dec(v_l_2221_);
v___x_2382_ = lean_box(0);
v_isShared_2383_ = v_isSharedCheck_2390_;
goto v_resetjp_2381_;
}
v_resetjp_2381_:
{
lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2387_; 
v___x_2384_ = lean_unsigned_to_nat(3u);
v___x_2385_ = lean_unsigned_to_nat(1u);
if (v_isShared_2383_ == 0)
{
lean_ctor_set(v___x_2382_, 3, v_r_2361_);
lean_ctor_set(v___x_2382_, 2, v_v_2220_);
lean_ctor_set(v___x_2382_, 1, v_k_2219_);
lean_ctor_set(v___x_2382_, 0, v___x_2385_);
v___x_2387_ = v___x_2382_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2389_; 
v_reuseFailAlloc_2389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2389_, 0, v___x_2385_);
lean_ctor_set(v_reuseFailAlloc_2389_, 1, v_k_2219_);
lean_ctor_set(v_reuseFailAlloc_2389_, 2, v_v_2220_);
lean_ctor_set(v_reuseFailAlloc_2389_, 3, v_r_2361_);
lean_ctor_set(v_reuseFailAlloc_2389_, 4, v_r_2361_);
v___x_2387_ = v_reuseFailAlloc_2389_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
lean_object* v___x_2388_; 
v___x_2388_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2388_, 0, v___x_2384_);
lean_ctor_set(v___x_2388_, 1, v_k_2379_);
lean_ctor_set(v___x_2388_, 2, v_v_2380_);
lean_ctor_set(v___x_2388_, 3, v_l_2360_);
lean_ctor_set(v___x_2388_, 4, v___x_2387_);
return v___x_2388_;
}
}
}
}
else
{
lean_object* v_r_2394_; 
v_r_2394_ = lean_ctor_get(v_l_2221_, 4);
lean_inc(v_r_2394_);
if (!lean_is_scalar(v_r_2394_))
{
lean_object* v_k_2395_; lean_object* v_v_2396_; lean_object* v___x_2398_; uint8_t v_isShared_2399_; uint8_t v_isSharedCheck_2418_; 
lean_inc(v_l_2360_);
v_k_2395_ = lean_ctor_get(v_l_2221_, 1);
v_v_2396_ = lean_ctor_get(v_l_2221_, 2);
v_isSharedCheck_2418_ = !lean_is_exclusive(v_l_2221_);
if (v_isSharedCheck_2418_ == 0)
{
lean_object* v_unused_2419_; lean_object* v_unused_2420_; lean_object* v_unused_2421_; 
v_unused_2419_ = lean_ctor_get(v_l_2221_, 4);
lean_dec(v_unused_2419_);
v_unused_2420_ = lean_ctor_get(v_l_2221_, 3);
lean_dec(v_unused_2420_);
v_unused_2421_ = lean_ctor_get(v_l_2221_, 0);
lean_dec(v_unused_2421_);
v___x_2398_ = v_l_2221_;
v_isShared_2399_ = v_isSharedCheck_2418_;
goto v_resetjp_2397_;
}
else
{
lean_inc(v_v_2396_);
lean_inc(v_k_2395_);
lean_dec(v_l_2221_);
v___x_2398_ = lean_box(0);
v_isShared_2399_ = v_isSharedCheck_2418_;
goto v_resetjp_2397_;
}
v_resetjp_2397_:
{
lean_object* v_k_2400_; lean_object* v_v_2401_; lean_object* v___x_2403_; uint8_t v_isShared_2404_; uint8_t v_isSharedCheck_2414_; 
v_k_2400_ = lean_ctor_get(v_r_2394_, 1);
v_v_2401_ = lean_ctor_get(v_r_2394_, 2);
v_isSharedCheck_2414_ = !lean_is_exclusive(v_r_2394_);
if (v_isSharedCheck_2414_ == 0)
{
lean_object* v_unused_2415_; lean_object* v_unused_2416_; lean_object* v_unused_2417_; 
v_unused_2415_ = lean_ctor_get(v_r_2394_, 4);
lean_dec(v_unused_2415_);
v_unused_2416_ = lean_ctor_get(v_r_2394_, 3);
lean_dec(v_unused_2416_);
v_unused_2417_ = lean_ctor_get(v_r_2394_, 0);
lean_dec(v_unused_2417_);
v___x_2403_ = v_r_2394_;
v_isShared_2404_ = v_isSharedCheck_2414_;
goto v_resetjp_2402_;
}
else
{
lean_inc(v_v_2401_);
lean_inc(v_k_2400_);
lean_dec(v_r_2394_);
v___x_2403_ = lean_box(0);
v_isShared_2404_ = v_isSharedCheck_2414_;
goto v_resetjp_2402_;
}
v_resetjp_2402_:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2408_; 
v___x_2405_ = lean_unsigned_to_nat(3u);
v___x_2406_ = lean_unsigned_to_nat(1u);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 4, v_l_2360_);
lean_ctor_set(v___x_2403_, 3, v_l_2360_);
lean_ctor_set(v___x_2403_, 2, v_v_2396_);
lean_ctor_set(v___x_2403_, 1, v_k_2395_);
lean_ctor_set(v___x_2403_, 0, v___x_2406_);
v___x_2408_ = v___x_2403_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2413_, 1, v_k_2395_);
lean_ctor_set(v_reuseFailAlloc_2413_, 2, v_v_2396_);
lean_ctor_set(v_reuseFailAlloc_2413_, 3, v_l_2360_);
lean_ctor_set(v_reuseFailAlloc_2413_, 4, v_l_2360_);
v___x_2408_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2407_;
}
v_reusejp_2407_:
{
lean_object* v___x_2410_; 
if (v_isShared_2399_ == 0)
{
lean_ctor_set(v___x_2398_, 4, v_l_2360_);
lean_ctor_set(v___x_2398_, 2, v_v_2220_);
lean_ctor_set(v___x_2398_, 1, v_k_2219_);
lean_ctor_set(v___x_2398_, 0, v___x_2406_);
v___x_2410_ = v___x_2398_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2412_; 
v_reuseFailAlloc_2412_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2412_, 0, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2412_, 1, v_k_2219_);
lean_ctor_set(v_reuseFailAlloc_2412_, 2, v_v_2220_);
lean_ctor_set(v_reuseFailAlloc_2412_, 3, v_l_2360_);
lean_ctor_set(v_reuseFailAlloc_2412_, 4, v_l_2360_);
v___x_2410_ = v_reuseFailAlloc_2412_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
lean_object* v___x_2411_; 
v___x_2411_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2411_, 0, v___x_2405_);
lean_ctor_set(v___x_2411_, 1, v_k_2400_);
lean_ctor_set(v___x_2411_, 2, v_v_2401_);
lean_ctor_set(v___x_2411_, 3, v___x_2408_);
lean_ctor_set(v___x_2411_, 4, v___x_2410_);
return v___x_2411_;
}
}
}
}
}
else
{
lean_object* v___x_2422_; lean_object* v___x_2423_; 
v___x_2422_ = lean_unsigned_to_nat(2u);
v___x_2423_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2423_, 0, v___x_2422_);
lean_ctor_set(v___x_2423_, 1, v_k_2219_);
lean_ctor_set(v___x_2423_, 2, v_v_2220_);
lean_ctor_set(v___x_2423_, 3, v_l_2221_);
lean_ctor_set(v___x_2423_, 4, v_r_2394_);
return v___x_2423_;
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2222_))
{
lean_object* v_l_2424_; 
v_l_2424_ = lean_ctor_get(v_r_2222_, 3);
lean_inc(v_l_2424_);
if (!lean_is_scalar(v_l_2424_))
{
lean_object* v_r_2425_; 
v_r_2425_ = lean_ctor_get(v_r_2222_, 4);
lean_inc(v_r_2425_);
if (!lean_is_scalar(v_r_2425_))
{
lean_object* v_size_2426_; lean_object* v_k_2427_; lean_object* v_v_2428_; lean_object* v___x_2430_; uint8_t v_isShared_2431_; uint8_t v_isSharedCheck_2440_; 
v_size_2426_ = lean_ctor_get(v_r_2222_, 0);
v_k_2427_ = lean_ctor_get(v_r_2222_, 1);
v_v_2428_ = lean_ctor_get(v_r_2222_, 2);
v_isSharedCheck_2440_ = !lean_is_exclusive(v_r_2222_);
if (v_isSharedCheck_2440_ == 0)
{
lean_object* v_unused_2441_; lean_object* v_unused_2442_; 
v_unused_2441_ = lean_ctor_get(v_r_2222_, 4);
lean_dec(v_unused_2441_);
v_unused_2442_ = lean_ctor_get(v_r_2222_, 3);
lean_dec(v_unused_2442_);
v___x_2430_ = v_r_2222_;
v_isShared_2431_ = v_isSharedCheck_2440_;
goto v_resetjp_2429_;
}
else
{
lean_inc(v_v_2428_);
lean_inc(v_k_2427_);
lean_inc(v_size_2426_);
lean_dec(v_r_2222_);
v___x_2430_ = lean_box(0);
v_isShared_2431_ = v_isSharedCheck_2440_;
goto v_resetjp_2429_;
}
v_resetjp_2429_:
{
lean_object* v_size_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2437_; 
v_size_2432_ = lean_ctor_get(v_l_2424_, 0);
v___x_2433_ = lean_unsigned_to_nat(1u);
v___x_2434_ = lean_nat_add(v___x_2433_, v_size_2426_);
lean_dec(v_size_2426_);
v___x_2435_ = lean_nat_add(v___x_2433_, v_size_2432_);
if (v_isShared_2431_ == 0)
{
lean_ctor_set(v___x_2430_, 4, v_l_2424_);
lean_ctor_set(v___x_2430_, 3, v_l_2221_);
lean_ctor_set(v___x_2430_, 2, v_v_2220_);
lean_ctor_set(v___x_2430_, 1, v_k_2219_);
lean_ctor_set(v___x_2430_, 0, v___x_2435_);
v___x_2437_ = v___x_2430_;
goto v_reusejp_2436_;
}
else
{
lean_object* v_reuseFailAlloc_2439_; 
v_reuseFailAlloc_2439_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2439_, 0, v___x_2435_);
lean_ctor_set(v_reuseFailAlloc_2439_, 1, v_k_2219_);
lean_ctor_set(v_reuseFailAlloc_2439_, 2, v_v_2220_);
lean_ctor_set(v_reuseFailAlloc_2439_, 3, v_l_2221_);
lean_ctor_set(v_reuseFailAlloc_2439_, 4, v_l_2424_);
v___x_2437_ = v_reuseFailAlloc_2439_;
goto v_reusejp_2436_;
}
v_reusejp_2436_:
{
lean_object* v___x_2438_; 
v___x_2438_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2438_, 0, v___x_2434_);
lean_ctor_set(v___x_2438_, 1, v_k_2427_);
lean_ctor_set(v___x_2438_, 2, v_v_2428_);
lean_ctor_set(v___x_2438_, 3, v___x_2437_);
lean_ctor_set(v___x_2438_, 4, v_r_2425_);
return v___x_2438_;
}
}
}
else
{
lean_object* v_k_2443_; lean_object* v_v_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2466_; 
v_k_2443_ = lean_ctor_get(v_r_2222_, 1);
v_v_2444_ = lean_ctor_get(v_r_2222_, 2);
v_isSharedCheck_2466_ = !lean_is_exclusive(v_r_2222_);
if (v_isSharedCheck_2466_ == 0)
{
lean_object* v_unused_2467_; lean_object* v_unused_2468_; lean_object* v_unused_2469_; 
v_unused_2467_ = lean_ctor_get(v_r_2222_, 4);
lean_dec(v_unused_2467_);
v_unused_2468_ = lean_ctor_get(v_r_2222_, 3);
lean_dec(v_unused_2468_);
v_unused_2469_ = lean_ctor_get(v_r_2222_, 0);
lean_dec(v_unused_2469_);
v___x_2446_ = v_r_2222_;
v_isShared_2447_ = v_isSharedCheck_2466_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_v_2444_);
lean_inc(v_k_2443_);
lean_dec(v_r_2222_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2466_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
lean_object* v_k_2448_; lean_object* v_v_2449_; lean_object* v___x_2451_; uint8_t v_isShared_2452_; uint8_t v_isSharedCheck_2462_; 
v_k_2448_ = lean_ctor_get(v_l_2424_, 1);
v_v_2449_ = lean_ctor_get(v_l_2424_, 2);
v_isSharedCheck_2462_ = !lean_is_exclusive(v_l_2424_);
if (v_isSharedCheck_2462_ == 0)
{
lean_object* v_unused_2463_; lean_object* v_unused_2464_; lean_object* v_unused_2465_; 
v_unused_2463_ = lean_ctor_get(v_l_2424_, 4);
lean_dec(v_unused_2463_);
v_unused_2464_ = lean_ctor_get(v_l_2424_, 3);
lean_dec(v_unused_2464_);
v_unused_2465_ = lean_ctor_get(v_l_2424_, 0);
lean_dec(v_unused_2465_);
v___x_2451_ = v_l_2424_;
v_isShared_2452_ = v_isSharedCheck_2462_;
goto v_resetjp_2450_;
}
else
{
lean_inc(v_v_2449_);
lean_inc(v_k_2448_);
lean_dec(v_l_2424_);
v___x_2451_ = lean_box(0);
v_isShared_2452_ = v_isSharedCheck_2462_;
goto v_resetjp_2450_;
}
v_resetjp_2450_:
{
lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2456_; 
v___x_2453_ = lean_unsigned_to_nat(3u);
v___x_2454_ = lean_unsigned_to_nat(1u);
if (v_isShared_2452_ == 0)
{
lean_ctor_set(v___x_2451_, 4, v_r_2425_);
lean_ctor_set(v___x_2451_, 3, v_r_2425_);
lean_ctor_set(v___x_2451_, 2, v_v_2220_);
lean_ctor_set(v___x_2451_, 1, v_k_2219_);
lean_ctor_set(v___x_2451_, 0, v___x_2454_);
v___x_2456_ = v___x_2451_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2461_; 
v_reuseFailAlloc_2461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2461_, 0, v___x_2454_);
lean_ctor_set(v_reuseFailAlloc_2461_, 1, v_k_2219_);
lean_ctor_set(v_reuseFailAlloc_2461_, 2, v_v_2220_);
lean_ctor_set(v_reuseFailAlloc_2461_, 3, v_r_2425_);
lean_ctor_set(v_reuseFailAlloc_2461_, 4, v_r_2425_);
v___x_2456_ = v_reuseFailAlloc_2461_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
lean_object* v___x_2458_; 
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 3, v_r_2425_);
lean_ctor_set(v___x_2446_, 0, v___x_2454_);
v___x_2458_ = v___x_2446_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v___x_2454_);
lean_ctor_set(v_reuseFailAlloc_2460_, 1, v_k_2443_);
lean_ctor_set(v_reuseFailAlloc_2460_, 2, v_v_2444_);
lean_ctor_set(v_reuseFailAlloc_2460_, 3, v_r_2425_);
lean_ctor_set(v_reuseFailAlloc_2460_, 4, v_r_2425_);
v___x_2458_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
lean_object* v___x_2459_; 
v___x_2459_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2459_, 0, v___x_2453_);
lean_ctor_set(v___x_2459_, 1, v_k_2448_);
lean_ctor_set(v___x_2459_, 2, v_v_2449_);
lean_ctor_set(v___x_2459_, 3, v___x_2456_);
lean_ctor_set(v___x_2459_, 4, v___x_2458_);
return v___x_2459_;
}
}
}
}
}
}
else
{
lean_object* v_r_2470_; 
v_r_2470_ = lean_ctor_get(v_r_2222_, 4);
lean_inc(v_r_2470_);
if (!lean_is_scalar(v_r_2470_))
{
lean_object* v_k_2471_; lean_object* v_v_2472_; lean_object* v___x_2474_; uint8_t v_isShared_2475_; uint8_t v_isSharedCheck_2482_; 
v_k_2471_ = lean_ctor_get(v_r_2222_, 1);
v_v_2472_ = lean_ctor_get(v_r_2222_, 2);
v_isSharedCheck_2482_ = !lean_is_exclusive(v_r_2222_);
if (v_isSharedCheck_2482_ == 0)
{
lean_object* v_unused_2483_; lean_object* v_unused_2484_; lean_object* v_unused_2485_; 
v_unused_2483_ = lean_ctor_get(v_r_2222_, 4);
lean_dec(v_unused_2483_);
v_unused_2484_ = lean_ctor_get(v_r_2222_, 3);
lean_dec(v_unused_2484_);
v_unused_2485_ = lean_ctor_get(v_r_2222_, 0);
lean_dec(v_unused_2485_);
v___x_2474_ = v_r_2222_;
v_isShared_2475_ = v_isSharedCheck_2482_;
goto v_resetjp_2473_;
}
else
{
lean_inc(v_v_2472_);
lean_inc(v_k_2471_);
lean_dec(v_r_2222_);
v___x_2474_ = lean_box(0);
v_isShared_2475_ = v_isSharedCheck_2482_;
goto v_resetjp_2473_;
}
v_resetjp_2473_:
{
lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2479_; 
v___x_2476_ = lean_unsigned_to_nat(3u);
v___x_2477_ = lean_unsigned_to_nat(1u);
if (v_isShared_2475_ == 0)
{
lean_ctor_set(v___x_2474_, 4, v_l_2424_);
lean_ctor_set(v___x_2474_, 2, v_v_2220_);
lean_ctor_set(v___x_2474_, 1, v_k_2219_);
lean_ctor_set(v___x_2474_, 0, v___x_2477_);
v___x_2479_ = v___x_2474_;
goto v_reusejp_2478_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v___x_2477_);
lean_ctor_set(v_reuseFailAlloc_2481_, 1, v_k_2219_);
lean_ctor_set(v_reuseFailAlloc_2481_, 2, v_v_2220_);
lean_ctor_set(v_reuseFailAlloc_2481_, 3, v_l_2424_);
lean_ctor_set(v_reuseFailAlloc_2481_, 4, v_l_2424_);
v___x_2479_ = v_reuseFailAlloc_2481_;
goto v_reusejp_2478_;
}
v_reusejp_2478_:
{
lean_object* v___x_2480_; 
v___x_2480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2480_, 0, v___x_2476_);
lean_ctor_set(v___x_2480_, 1, v_k_2471_);
lean_ctor_set(v___x_2480_, 2, v_v_2472_);
lean_ctor_set(v___x_2480_, 3, v___x_2479_);
lean_ctor_set(v___x_2480_, 4, v_r_2470_);
return v___x_2480_;
}
}
}
else
{
lean_object* v___x_2486_; lean_object* v___x_2487_; 
v___x_2486_ = lean_unsigned_to_nat(2u);
v___x_2487_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2487_, 0, v___x_2486_);
lean_ctor_set(v___x_2487_, 1, v_k_2219_);
lean_ctor_set(v___x_2487_, 2, v_v_2220_);
lean_ctor_set(v___x_2487_, 3, v_r_2470_);
lean_ctor_set(v___x_2487_, 4, v_r_2222_);
return v___x_2487_;
}
}
}
else
{
lean_object* v___x_2488_; lean_object* v___x_2489_; 
v___x_2488_ = lean_unsigned_to_nat(1u);
v___x_2489_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2489_, 0, v___x_2488_);
lean_ctor_set(v___x_2489_, 1, v_k_2219_);
lean_ctor_set(v___x_2489_, 2, v_v_2220_);
lean_ctor_set(v___x_2489_, 3, v_r_2222_);
lean_ctor_set(v___x_2489_, 4, v_r_2222_);
return v___x_2489_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance(lean_object* v_00_u03b1_2490_, lean_object* v_00_u03b2_2491_, lean_object* v_k_2492_, lean_object* v_v_2493_, lean_object* v_l_2494_, lean_object* v_r_2495_, lean_object* v_hl_2496_, lean_object* v_hr_2497_, lean_object* v_h_2498_){
_start:
{
lean_object* v___x_2499_; 
v___x_2499_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_2492_, v_v_2493_, v_l_2494_, v_r_2495_);
return v___x_2499_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_balance_x21_spec__0___redArg(lean_object* v_msg_2500_){
_start:
{
lean_object* v___x_2501_; lean_object* v___x_2502_; 
v___x_2501_ = lean_box(1);
v___x_2502_ = lean_panic_fn_borrowed(v___x_2501_, v_msg_2500_);
return v___x_2502_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_balance_x21_spec__0(lean_object* v_00_u03b1_2503_, lean_object* v_00_u03b2_2504_, lean_object* v_msg_2505_){
_start:
{
lean_object* v___x_2506_; 
v___x_2506_ = l_panic___at___00Std_DTreeMap_Internal_Impl_balance_x21_spec__0___redArg(v_msg_2505_);
return v___x_2506_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; 
v___x_2509_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__1));
v___x_2510_ = lean_unsigned_to_nat(36u);
v___x_2511_ = lean_unsigned_to_nat(393u);
v___x_2512_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__0));
v___x_2513_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__0));
v___x_2514_ = l_mkPanicMessageWithDecl(v___x_2513_, v___x_2512_, v___x_2511_, v___x_2510_, v___x_2509_);
return v___x_2514_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; 
v___x_2515_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__1));
v___x_2516_ = lean_unsigned_to_nat(22u);
v___x_2517_ = lean_unsigned_to_nat(394u);
v___x_2518_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__0));
v___x_2519_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__0));
v___x_2520_ = l_mkPanicMessageWithDecl(v___x_2519_, v___x_2518_, v___x_2517_, v___x_2516_, v___x_2515_);
return v___x_2520_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__4(void){
_start:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; 
v___x_2521_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__1));
v___x_2522_ = lean_unsigned_to_nat(36u);
v___x_2523_ = lean_unsigned_to_nat(383u);
v___x_2524_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__0));
v___x_2525_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__0));
v___x_2526_ = l_mkPanicMessageWithDecl(v___x_2525_, v___x_2524_, v___x_2523_, v___x_2522_, v___x_2521_);
return v___x_2526_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__5(void){
_start:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; 
v___x_2527_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__1));
v___x_2528_ = lean_unsigned_to_nat(22u);
v___x_2529_ = lean_unsigned_to_nat(384u);
v___x_2530_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__0));
v___x_2531_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_balanceL_x21___redArg___closed__0));
v___x_2532_ = l_mkPanicMessageWithDecl(v___x_2531_, v___x_2530_, v___x_2529_, v___x_2528_, v___x_2527_);
return v___x_2532_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance_x21___redArg(lean_object* v_k_2533_, lean_object* v_v_2534_, lean_object* v_l_2535_, lean_object* v_r_2536_){
_start:
{
if (!lean_is_scalar(v_l_2535_))
{
if (!lean_is_scalar(v_r_2536_))
{
lean_object* v_size_2537_; lean_object* v_k_2538_; lean_object* v_v_2539_; lean_object* v_l_2540_; lean_object* v_r_2541_; lean_object* v_size_2542_; lean_object* v_k_2543_; lean_object* v_v_2544_; lean_object* v_l_2545_; lean_object* v_r_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; uint8_t v___x_2549_; 
v_size_2537_ = lean_ctor_get(v_l_2535_, 0);
v_k_2538_ = lean_ctor_get(v_l_2535_, 1);
v_v_2539_ = lean_ctor_get(v_l_2535_, 2);
v_l_2540_ = lean_ctor_get(v_l_2535_, 3);
v_r_2541_ = lean_ctor_get(v_l_2535_, 4);
lean_inc(v_r_2541_);
v_size_2542_ = lean_ctor_get(v_r_2536_, 0);
v_k_2543_ = lean_ctor_get(v_r_2536_, 1);
v_v_2544_ = lean_ctor_get(v_r_2536_, 2);
v_l_2545_ = lean_ctor_get(v_r_2536_, 3);
lean_inc(v_l_2545_);
v_r_2546_ = lean_ctor_get(v_r_2536_, 4);
v___x_2547_ = lean_unsigned_to_nat(3u);
v___x_2548_ = lean_nat_mul(v___x_2547_, v_size_2537_);
v___x_2549_ = lean_nat_dec_lt(v___x_2548_, v_size_2542_);
lean_dec(v___x_2548_);
if (v___x_2549_ == 0)
{
lean_object* v___x_2550_; uint8_t v___x_2551_; 
lean_dec(v_l_2545_);
v___x_2550_ = lean_nat_mul(v___x_2547_, v_size_2542_);
v___x_2551_ = lean_nat_dec_lt(v___x_2550_, v_size_2537_);
lean_dec(v___x_2550_);
if (v___x_2551_ == 0)
{
lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; 
lean_dec(v_r_2541_);
v___x_2552_ = lean_unsigned_to_nat(1u);
v___x_2553_ = lean_nat_add(v___x_2552_, v_size_2537_);
v___x_2554_ = lean_nat_add(v___x_2553_, v_size_2542_);
lean_dec(v___x_2553_);
v___x_2555_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2555_, 0, v___x_2554_);
lean_ctor_set(v___x_2555_, 1, v_k_2533_);
lean_ctor_set(v___x_2555_, 2, v_v_2534_);
lean_ctor_set(v___x_2555_, 3, v_l_2535_);
lean_ctor_set(v___x_2555_, 4, v_r_2536_);
return v___x_2555_;
}
else
{
lean_object* v___x_2557_; uint8_t v_isShared_2558_; uint8_t v_isSharedCheck_2614_; 
lean_inc(v_l_2540_);
lean_inc(v_v_2539_);
lean_inc(v_k_2538_);
lean_inc(v_size_2537_);
v_isSharedCheck_2614_ = !lean_is_exclusive(v_l_2535_);
if (v_isSharedCheck_2614_ == 0)
{
lean_object* v_unused_2615_; lean_object* v_unused_2616_; lean_object* v_unused_2617_; lean_object* v_unused_2618_; lean_object* v_unused_2619_; 
v_unused_2615_ = lean_ctor_get(v_l_2535_, 4);
lean_dec(v_unused_2615_);
v_unused_2616_ = lean_ctor_get(v_l_2535_, 3);
lean_dec(v_unused_2616_);
v_unused_2617_ = lean_ctor_get(v_l_2535_, 2);
lean_dec(v_unused_2617_);
v_unused_2618_ = lean_ctor_get(v_l_2535_, 1);
lean_dec(v_unused_2618_);
v_unused_2619_ = lean_ctor_get(v_l_2535_, 0);
lean_dec(v_unused_2619_);
v___x_2557_ = v_l_2535_;
v_isShared_2558_ = v_isSharedCheck_2614_;
goto v_resetjp_2556_;
}
else
{
lean_dec(v_l_2535_);
v___x_2557_ = lean_box(0);
v_isShared_2558_ = v_isSharedCheck_2614_;
goto v_resetjp_2556_;
}
v_resetjp_2556_:
{
if (!lean_is_scalar(v_l_2540_))
{
if (!lean_is_scalar(v_r_2541_))
{
lean_object* v_size_2559_; lean_object* v_size_2560_; lean_object* v_k_2561_; lean_object* v_v_2562_; lean_object* v_l_2563_; lean_object* v_r_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; uint8_t v___x_2567_; 
v_size_2559_ = lean_ctor_get(v_l_2540_, 0);
v_size_2560_ = lean_ctor_get(v_r_2541_, 0);
v_k_2561_ = lean_ctor_get(v_r_2541_, 1);
v_v_2562_ = lean_ctor_get(v_r_2541_, 2);
v_l_2563_ = lean_ctor_get(v_r_2541_, 3);
v_r_2564_ = lean_ctor_get(v_r_2541_, 4);
v___x_2565_ = lean_unsigned_to_nat(2u);
v___x_2566_ = lean_nat_mul(v___x_2565_, v_size_2559_);
v___x_2567_ = lean_nat_dec_lt(v_size_2560_, v___x_2566_);
lean_dec(v___x_2566_);
if (v___x_2567_ == 0)
{
lean_object* v___x_2569_; uint8_t v_isShared_2570_; uint8_t v_isSharedCheck_2595_; 
lean_inc(v_r_2564_);
lean_inc(v_l_2563_);
lean_inc(v_v_2562_);
lean_inc(v_k_2561_);
v_isSharedCheck_2595_ = !lean_is_exclusive(v_r_2541_);
if (v_isSharedCheck_2595_ == 0)
{
lean_object* v_unused_2596_; lean_object* v_unused_2597_; lean_object* v_unused_2598_; lean_object* v_unused_2599_; lean_object* v_unused_2600_; 
v_unused_2596_ = lean_ctor_get(v_r_2541_, 4);
lean_dec(v_unused_2596_);
v_unused_2597_ = lean_ctor_get(v_r_2541_, 3);
lean_dec(v_unused_2597_);
v_unused_2598_ = lean_ctor_get(v_r_2541_, 2);
lean_dec(v_unused_2598_);
v_unused_2599_ = lean_ctor_get(v_r_2541_, 1);
lean_dec(v_unused_2599_);
v_unused_2600_ = lean_ctor_get(v_r_2541_, 0);
lean_dec(v_unused_2600_);
v___x_2569_ = v_r_2541_;
v_isShared_2570_ = v_isSharedCheck_2595_;
goto v_resetjp_2568_;
}
else
{
lean_dec(v_r_2541_);
v___x_2569_ = lean_box(0);
v_isShared_2570_ = v_isSharedCheck_2595_;
goto v_resetjp_2568_;
}
v_resetjp_2568_:
{
lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___y_2575_; lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___x_2585_; lean_object* v___y_2587_; 
v___x_2571_ = lean_unsigned_to_nat(1u);
v___x_2572_ = lean_nat_add(v___x_2571_, v_size_2537_);
lean_dec(v_size_2537_);
v___x_2573_ = lean_nat_add(v___x_2572_, v_size_2542_);
lean_dec(v___x_2572_);
v___x_2585_ = lean_nat_add(v___x_2571_, v_size_2559_);
if (!lean_is_scalar(v_l_2563_))
{
lean_object* v_size_2593_; 
v_size_2593_ = lean_ctor_get(v_l_2563_, 0);
lean_inc(v_size_2593_);
v___y_2587_ = v_size_2593_;
goto v___jp_2586_;
}
else
{
lean_object* v___x_2594_; 
v___x_2594_ = lean_unsigned_to_nat(0u);
v___y_2587_ = v___x_2594_;
goto v___jp_2586_;
}
v___jp_2574_:
{
lean_object* v___x_2578_; lean_object* v___x_2580_; 
v___x_2578_ = lean_nat_add(v___y_2575_, v___y_2577_);
lean_dec(v___y_2577_);
lean_dec(v___y_2575_);
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 4, v_r_2536_);
lean_ctor_set(v___x_2569_, 3, v_r_2564_);
lean_ctor_set(v___x_2569_, 2, v_v_2534_);
lean_ctor_set(v___x_2569_, 1, v_k_2533_);
lean_ctor_set(v___x_2569_, 0, v___x_2578_);
v___x_2580_ = v___x_2569_;
goto v_reusejp_2579_;
}
else
{
lean_object* v_reuseFailAlloc_2584_; 
v_reuseFailAlloc_2584_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2584_, 0, v___x_2578_);
lean_ctor_set(v_reuseFailAlloc_2584_, 1, v_k_2533_);
lean_ctor_set(v_reuseFailAlloc_2584_, 2, v_v_2534_);
lean_ctor_set(v_reuseFailAlloc_2584_, 3, v_r_2564_);
lean_ctor_set(v_reuseFailAlloc_2584_, 4, v_r_2536_);
v___x_2580_ = v_reuseFailAlloc_2584_;
goto v_reusejp_2579_;
}
v_reusejp_2579_:
{
lean_object* v___x_2582_; 
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v___x_2580_);
lean_ctor_set(v___x_2557_, 3, v___y_2576_);
lean_ctor_set(v___x_2557_, 2, v_v_2562_);
lean_ctor_set(v___x_2557_, 1, v_k_2561_);
lean_ctor_set(v___x_2557_, 0, v___x_2573_);
v___x_2582_ = v___x_2557_;
goto v_reusejp_2581_;
}
else
{
lean_object* v_reuseFailAlloc_2583_; 
v_reuseFailAlloc_2583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2583_, 0, v___x_2573_);
lean_ctor_set(v_reuseFailAlloc_2583_, 1, v_k_2561_);
lean_ctor_set(v_reuseFailAlloc_2583_, 2, v_v_2562_);
lean_ctor_set(v_reuseFailAlloc_2583_, 3, v___y_2576_);
lean_ctor_set(v_reuseFailAlloc_2583_, 4, v___x_2580_);
v___x_2582_ = v_reuseFailAlloc_2583_;
goto v_reusejp_2581_;
}
v_reusejp_2581_:
{
return v___x_2582_;
}
}
}
v___jp_2586_:
{
lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; 
v___x_2588_ = lean_nat_add(v___x_2585_, v___y_2587_);
lean_dec(v___y_2587_);
lean_dec(v___x_2585_);
v___x_2589_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2589_, 0, v___x_2588_);
lean_ctor_set(v___x_2589_, 1, v_k_2538_);
lean_ctor_set(v___x_2589_, 2, v_v_2539_);
lean_ctor_set(v___x_2589_, 3, v_l_2540_);
lean_ctor_set(v___x_2589_, 4, v_l_2563_);
v___x_2590_ = lean_nat_add(v___x_2571_, v_size_2542_);
if (!lean_is_scalar(v_r_2564_))
{
lean_object* v_size_2591_; 
v_size_2591_ = lean_ctor_get(v_r_2564_, 0);
lean_inc(v_size_2591_);
v___y_2575_ = v___x_2590_;
v___y_2576_ = v___x_2589_;
v___y_2577_ = v_size_2591_;
goto v___jp_2574_;
}
else
{
lean_object* v___x_2592_; 
v___x_2592_ = lean_unsigned_to_nat(0u);
v___y_2575_ = v___x_2590_;
v___y_2576_ = v___x_2589_;
v___y_2577_ = v___x_2592_;
goto v___jp_2574_;
}
}
}
}
else
{
lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2607_; 
v___x_2601_ = lean_unsigned_to_nat(1u);
v___x_2602_ = lean_nat_add(v___x_2601_, v_size_2537_);
lean_dec(v_size_2537_);
v___x_2603_ = lean_nat_add(v___x_2602_, v_size_2542_);
lean_dec(v___x_2602_);
v___x_2604_ = lean_nat_add(v___x_2601_, v_size_2542_);
v___x_2605_ = lean_nat_add(v___x_2604_, v_size_2560_);
lean_dec(v___x_2604_);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v_r_2536_);
lean_ctor_set(v___x_2557_, 3, v_r_2541_);
lean_ctor_set(v___x_2557_, 2, v_v_2534_);
lean_ctor_set(v___x_2557_, 1, v_k_2533_);
lean_ctor_set(v___x_2557_, 0, v___x_2605_);
v___x_2607_ = v___x_2557_;
goto v_reusejp_2606_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v___x_2605_);
lean_ctor_set(v_reuseFailAlloc_2609_, 1, v_k_2533_);
lean_ctor_set(v_reuseFailAlloc_2609_, 2, v_v_2534_);
lean_ctor_set(v_reuseFailAlloc_2609_, 3, v_r_2541_);
lean_ctor_set(v_reuseFailAlloc_2609_, 4, v_r_2536_);
v___x_2607_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2606_;
}
v_reusejp_2606_:
{
lean_object* v___x_2608_; 
v___x_2608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2608_, 0, v___x_2603_);
lean_ctor_set(v___x_2608_, 1, v_k_2538_);
lean_ctor_set(v___x_2608_, 2, v_v_2539_);
lean_ctor_set(v___x_2608_, 3, v_l_2540_);
lean_ctor_set(v___x_2608_, 4, v___x_2607_);
return v___x_2608_;
}
}
}
else
{
lean_object* v___x_2610_; lean_object* v___x_2611_; 
lean_dec_ref_known(v_l_2540_, 5);
lean_del_object(v___x_2557_);
lean_dec(v_v_2539_);
lean_dec(v_k_2538_);
lean_dec(v_size_2537_);
lean_dec_ref_known(v_r_2536_, 5);
lean_dec(v_v_2534_);
lean_dec(v_k_2533_);
v___x_2610_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__2, &l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__2_once, _init_l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__2);
v___x_2611_ = l_panic___at___00Std_DTreeMap_Internal_Impl_balance_x21_spec__0___redArg(v___x_2610_);
return v___x_2611_;
}
}
else
{
lean_object* v___x_2612_; lean_object* v___x_2613_; 
lean_del_object(v___x_2557_);
lean_dec(v_r_2541_);
lean_dec(v_v_2539_);
lean_dec(v_k_2538_);
lean_dec_ref_known(v_r_2536_, 5);
lean_dec(v_size_2537_);
lean_dec(v_v_2534_);
lean_dec(v_k_2533_);
v___x_2612_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__3);
v___x_2613_ = l_panic___at___00Std_DTreeMap_Internal_Impl_balance_x21_spec__0___redArg(v___x_2612_);
return v___x_2613_;
}
}
}
}
else
{
lean_object* v___x_2621_; uint8_t v_isShared_2622_; uint8_t v_isSharedCheck_2676_; 
lean_inc(v_r_2546_);
lean_inc(v_v_2544_);
lean_inc(v_k_2543_);
lean_inc(v_size_2542_);
lean_dec(v_r_2541_);
v_isSharedCheck_2676_ = !lean_is_exclusive(v_r_2536_);
if (v_isSharedCheck_2676_ == 0)
{
lean_object* v_unused_2677_; lean_object* v_unused_2678_; lean_object* v_unused_2679_; lean_object* v_unused_2680_; lean_object* v_unused_2681_; 
v_unused_2677_ = lean_ctor_get(v_r_2536_, 4);
lean_dec(v_unused_2677_);
v_unused_2678_ = lean_ctor_get(v_r_2536_, 3);
lean_dec(v_unused_2678_);
v_unused_2679_ = lean_ctor_get(v_r_2536_, 2);
lean_dec(v_unused_2679_);
v_unused_2680_ = lean_ctor_get(v_r_2536_, 1);
lean_dec(v_unused_2680_);
v_unused_2681_ = lean_ctor_get(v_r_2536_, 0);
lean_dec(v_unused_2681_);
v___x_2621_ = v_r_2536_;
v_isShared_2622_ = v_isSharedCheck_2676_;
goto v_resetjp_2620_;
}
else
{
lean_dec(v_r_2536_);
v___x_2621_ = lean_box(0);
v_isShared_2622_ = v_isSharedCheck_2676_;
goto v_resetjp_2620_;
}
v_resetjp_2620_:
{
if (!lean_is_scalar(v_l_2545_))
{
if (!lean_is_scalar(v_r_2546_))
{
lean_object* v_size_2623_; lean_object* v_k_2624_; lean_object* v_v_2625_; lean_object* v_l_2626_; lean_object* v_r_2627_; lean_object* v_size_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; uint8_t v___x_2631_; 
v_size_2623_ = lean_ctor_get(v_l_2545_, 0);
v_k_2624_ = lean_ctor_get(v_l_2545_, 1);
v_v_2625_ = lean_ctor_get(v_l_2545_, 2);
v_l_2626_ = lean_ctor_get(v_l_2545_, 3);
v_r_2627_ = lean_ctor_get(v_l_2545_, 4);
v_size_2628_ = lean_ctor_get(v_r_2546_, 0);
v___x_2629_ = lean_unsigned_to_nat(2u);
v___x_2630_ = lean_nat_mul(v___x_2629_, v_size_2628_);
v___x_2631_ = lean_nat_dec_lt(v_size_2623_, v___x_2630_);
lean_dec(v___x_2630_);
if (v___x_2631_ == 0)
{
lean_object* v___x_2633_; uint8_t v_isShared_2634_; uint8_t v_isSharedCheck_2658_; 
lean_inc(v_r_2627_);
lean_inc(v_l_2626_);
lean_inc(v_v_2625_);
lean_inc(v_k_2624_);
v_isSharedCheck_2658_ = !lean_is_exclusive(v_l_2545_);
if (v_isSharedCheck_2658_ == 0)
{
lean_object* v_unused_2659_; lean_object* v_unused_2660_; lean_object* v_unused_2661_; lean_object* v_unused_2662_; lean_object* v_unused_2663_; 
v_unused_2659_ = lean_ctor_get(v_l_2545_, 4);
lean_dec(v_unused_2659_);
v_unused_2660_ = lean_ctor_get(v_l_2545_, 3);
lean_dec(v_unused_2660_);
v_unused_2661_ = lean_ctor_get(v_l_2545_, 2);
lean_dec(v_unused_2661_);
v_unused_2662_ = lean_ctor_get(v_l_2545_, 1);
lean_dec(v_unused_2662_);
v_unused_2663_ = lean_ctor_get(v_l_2545_, 0);
lean_dec(v_unused_2663_);
v___x_2633_ = v_l_2545_;
v_isShared_2634_ = v_isSharedCheck_2658_;
goto v_resetjp_2632_;
}
else
{
lean_dec(v_l_2545_);
v___x_2633_ = lean_box(0);
v_isShared_2634_ = v_isSharedCheck_2658_;
goto v_resetjp_2632_;
}
v_resetjp_2632_:
{
lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2650_; 
v___x_2635_ = lean_unsigned_to_nat(1u);
v___x_2636_ = lean_nat_add(v___x_2635_, v_size_2537_);
v___x_2637_ = lean_nat_add(v___x_2636_, v_size_2542_);
lean_dec(v_size_2542_);
if (!lean_is_scalar(v_l_2626_))
{
lean_object* v_size_2656_; 
v_size_2656_ = lean_ctor_get(v_l_2626_, 0);
lean_inc(v_size_2656_);
v___y_2650_ = v_size_2656_;
goto v___jp_2649_;
}
else
{
lean_object* v___x_2657_; 
v___x_2657_ = lean_unsigned_to_nat(0u);
v___y_2650_ = v___x_2657_;
goto v___jp_2649_;
}
v___jp_2638_:
{
lean_object* v___x_2642_; lean_object* v___x_2644_; 
v___x_2642_ = lean_nat_add(v___y_2640_, v___y_2641_);
lean_dec(v___y_2641_);
lean_dec(v___y_2640_);
if (v_isShared_2634_ == 0)
{
lean_ctor_set(v___x_2633_, 4, v_r_2546_);
lean_ctor_set(v___x_2633_, 3, v_r_2627_);
lean_ctor_set(v___x_2633_, 2, v_v_2544_);
lean_ctor_set(v___x_2633_, 1, v_k_2543_);
lean_ctor_set(v___x_2633_, 0, v___x_2642_);
v___x_2644_ = v___x_2633_;
goto v_reusejp_2643_;
}
else
{
lean_object* v_reuseFailAlloc_2648_; 
v_reuseFailAlloc_2648_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2648_, 0, v___x_2642_);
lean_ctor_set(v_reuseFailAlloc_2648_, 1, v_k_2543_);
lean_ctor_set(v_reuseFailAlloc_2648_, 2, v_v_2544_);
lean_ctor_set(v_reuseFailAlloc_2648_, 3, v_r_2627_);
lean_ctor_set(v_reuseFailAlloc_2648_, 4, v_r_2546_);
v___x_2644_ = v_reuseFailAlloc_2648_;
goto v_reusejp_2643_;
}
v_reusejp_2643_:
{
lean_object* v___x_2646_; 
if (v_isShared_2622_ == 0)
{
lean_ctor_set(v___x_2621_, 4, v___x_2644_);
lean_ctor_set(v___x_2621_, 3, v___y_2639_);
lean_ctor_set(v___x_2621_, 2, v_v_2625_);
lean_ctor_set(v___x_2621_, 1, v_k_2624_);
lean_ctor_set(v___x_2621_, 0, v___x_2637_);
v___x_2646_ = v___x_2621_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v___x_2637_);
lean_ctor_set(v_reuseFailAlloc_2647_, 1, v_k_2624_);
lean_ctor_set(v_reuseFailAlloc_2647_, 2, v_v_2625_);
lean_ctor_set(v_reuseFailAlloc_2647_, 3, v___y_2639_);
lean_ctor_set(v_reuseFailAlloc_2647_, 4, v___x_2644_);
v___x_2646_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
return v___x_2646_;
}
}
}
v___jp_2649_:
{
lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; 
v___x_2651_ = lean_nat_add(v___x_2636_, v___y_2650_);
lean_dec(v___y_2650_);
lean_dec(v___x_2636_);
v___x_2652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2652_, 0, v___x_2651_);
lean_ctor_set(v___x_2652_, 1, v_k_2533_);
lean_ctor_set(v___x_2652_, 2, v_v_2534_);
lean_ctor_set(v___x_2652_, 3, v_l_2535_);
lean_ctor_set(v___x_2652_, 4, v_l_2626_);
v___x_2653_ = lean_nat_add(v___x_2635_, v_size_2628_);
if (!lean_is_scalar(v_r_2627_))
{
lean_object* v_size_2654_; 
v_size_2654_ = lean_ctor_get(v_r_2627_, 0);
lean_inc(v_size_2654_);
v___y_2639_ = v___x_2652_;
v___y_2640_ = v___x_2653_;
v___y_2641_ = v_size_2654_;
goto v___jp_2638_;
}
else
{
lean_object* v___x_2655_; 
v___x_2655_ = lean_unsigned_to_nat(0u);
v___y_2639_ = v___x_2652_;
v___y_2640_ = v___x_2653_;
v___y_2641_ = v___x_2655_;
goto v___jp_2638_;
}
}
}
}
else
{
lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2669_; 
v___x_2664_ = lean_unsigned_to_nat(1u);
v___x_2665_ = lean_nat_add(v___x_2664_, v_size_2537_);
v___x_2666_ = lean_nat_add(v___x_2665_, v_size_2542_);
lean_dec(v_size_2542_);
v___x_2667_ = lean_nat_add(v___x_2665_, v_size_2623_);
lean_dec(v___x_2665_);
if (v_isShared_2622_ == 0)
{
lean_ctor_set(v___x_2621_, 4, v_l_2545_);
lean_ctor_set(v___x_2621_, 3, v_l_2535_);
lean_ctor_set(v___x_2621_, 2, v_v_2534_);
lean_ctor_set(v___x_2621_, 1, v_k_2533_);
lean_ctor_set(v___x_2621_, 0, v___x_2667_);
v___x_2669_ = v___x_2621_;
goto v_reusejp_2668_;
}
else
{
lean_object* v_reuseFailAlloc_2671_; 
v_reuseFailAlloc_2671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2671_, 0, v___x_2667_);
lean_ctor_set(v_reuseFailAlloc_2671_, 1, v_k_2533_);
lean_ctor_set(v_reuseFailAlloc_2671_, 2, v_v_2534_);
lean_ctor_set(v_reuseFailAlloc_2671_, 3, v_l_2535_);
lean_ctor_set(v_reuseFailAlloc_2671_, 4, v_l_2545_);
v___x_2669_ = v_reuseFailAlloc_2671_;
goto v_reusejp_2668_;
}
v_reusejp_2668_:
{
lean_object* v___x_2670_; 
v___x_2670_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2670_, 0, v___x_2666_);
lean_ctor_set(v___x_2670_, 1, v_k_2543_);
lean_ctor_set(v___x_2670_, 2, v_v_2544_);
lean_ctor_set(v___x_2670_, 3, v___x_2669_);
lean_ctor_set(v___x_2670_, 4, v_r_2546_);
return v___x_2670_;
}
}
}
else
{
lean_object* v___x_2672_; lean_object* v___x_2673_; 
lean_dec_ref_known(v_l_2545_, 5);
lean_del_object(v___x_2621_);
lean_dec(v_v_2544_);
lean_dec(v_k_2543_);
lean_dec(v_size_2542_);
lean_dec_ref_known(v_l_2535_, 5);
lean_dec(v_v_2534_);
lean_dec(v_k_2533_);
v___x_2672_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__4);
v___x_2673_ = l_panic___at___00Std_DTreeMap_Internal_Impl_balance_x21_spec__0___redArg(v___x_2672_);
return v___x_2673_;
}
}
else
{
lean_object* v___x_2674_; lean_object* v___x_2675_; 
lean_del_object(v___x_2621_);
lean_dec(v_r_2546_);
lean_dec(v_v_2544_);
lean_dec(v_k_2543_);
lean_dec(v_size_2542_);
lean_dec_ref_known(v_l_2535_, 5);
lean_dec(v_v_2534_);
lean_dec(v_k_2533_);
v___x_2674_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__5, &l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__5_once, _init_l_Std_DTreeMap_Internal_Impl_balance_x21___redArg___closed__5);
v___x_2675_ = l_panic___at___00Std_DTreeMap_Internal_Impl_balance_x21_spec__0___redArg(v___x_2674_);
return v___x_2675_;
}
}
}
}
else
{
lean_object* v_l_2682_; 
v_l_2682_ = lean_ctor_get(v_l_2535_, 3);
if (!lean_is_scalar(v_l_2682_))
{
lean_object* v_r_2683_; 
lean_inc_ref(v_l_2682_);
v_r_2683_ = lean_ctor_get(v_l_2535_, 4);
lean_inc(v_r_2683_);
if (!lean_is_scalar(v_r_2683_))
{
lean_object* v_size_2684_; lean_object* v_k_2685_; lean_object* v_v_2686_; lean_object* v___x_2688_; uint8_t v_isShared_2689_; uint8_t v_isSharedCheck_2698_; 
v_size_2684_ = lean_ctor_get(v_l_2535_, 0);
v_k_2685_ = lean_ctor_get(v_l_2535_, 1);
v_v_2686_ = lean_ctor_get(v_l_2535_, 2);
v_isSharedCheck_2698_ = !lean_is_exclusive(v_l_2535_);
if (v_isSharedCheck_2698_ == 0)
{
lean_object* v_unused_2699_; lean_object* v_unused_2700_; 
v_unused_2699_ = lean_ctor_get(v_l_2535_, 4);
lean_dec(v_unused_2699_);
v_unused_2700_ = lean_ctor_get(v_l_2535_, 3);
lean_dec(v_unused_2700_);
v___x_2688_ = v_l_2535_;
v_isShared_2689_ = v_isSharedCheck_2698_;
goto v_resetjp_2687_;
}
else
{
lean_inc(v_v_2686_);
lean_inc(v_k_2685_);
lean_inc(v_size_2684_);
lean_dec(v_l_2535_);
v___x_2688_ = lean_box(0);
v_isShared_2689_ = v_isSharedCheck_2698_;
goto v_resetjp_2687_;
}
v_resetjp_2687_:
{
lean_object* v_size_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2695_; 
v_size_2690_ = lean_ctor_get(v_r_2683_, 0);
v___x_2691_ = lean_unsigned_to_nat(1u);
v___x_2692_ = lean_nat_add(v___x_2691_, v_size_2684_);
lean_dec(v_size_2684_);
v___x_2693_ = lean_nat_add(v___x_2691_, v_size_2690_);
if (v_isShared_2689_ == 0)
{
lean_ctor_set(v___x_2688_, 4, v_r_2536_);
lean_ctor_set(v___x_2688_, 3, v_r_2683_);
lean_ctor_set(v___x_2688_, 2, v_v_2534_);
lean_ctor_set(v___x_2688_, 1, v_k_2533_);
lean_ctor_set(v___x_2688_, 0, v___x_2693_);
v___x_2695_ = v___x_2688_;
goto v_reusejp_2694_;
}
else
{
lean_object* v_reuseFailAlloc_2697_; 
v_reuseFailAlloc_2697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2697_, 0, v___x_2693_);
lean_ctor_set(v_reuseFailAlloc_2697_, 1, v_k_2533_);
lean_ctor_set(v_reuseFailAlloc_2697_, 2, v_v_2534_);
lean_ctor_set(v_reuseFailAlloc_2697_, 3, v_r_2683_);
lean_ctor_set(v_reuseFailAlloc_2697_, 4, v_r_2536_);
v___x_2695_ = v_reuseFailAlloc_2697_;
goto v_reusejp_2694_;
}
v_reusejp_2694_:
{
lean_object* v___x_2696_; 
v___x_2696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2696_, 0, v___x_2692_);
lean_ctor_set(v___x_2696_, 1, v_k_2685_);
lean_ctor_set(v___x_2696_, 2, v_v_2686_);
lean_ctor_set(v___x_2696_, 3, v_l_2682_);
lean_ctor_set(v___x_2696_, 4, v___x_2695_);
return v___x_2696_;
}
}
}
else
{
lean_object* v_k_2701_; lean_object* v_v_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2712_; 
v_k_2701_ = lean_ctor_get(v_l_2535_, 1);
v_v_2702_ = lean_ctor_get(v_l_2535_, 2);
v_isSharedCheck_2712_ = !lean_is_exclusive(v_l_2535_);
if (v_isSharedCheck_2712_ == 0)
{
lean_object* v_unused_2713_; lean_object* v_unused_2714_; lean_object* v_unused_2715_; 
v_unused_2713_ = lean_ctor_get(v_l_2535_, 4);
lean_dec(v_unused_2713_);
v_unused_2714_ = lean_ctor_get(v_l_2535_, 3);
lean_dec(v_unused_2714_);
v_unused_2715_ = lean_ctor_get(v_l_2535_, 0);
lean_dec(v_unused_2715_);
v___x_2704_ = v_l_2535_;
v_isShared_2705_ = v_isSharedCheck_2712_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_v_2702_);
lean_inc(v_k_2701_);
lean_dec(v_l_2535_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2712_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2709_; 
v___x_2706_ = lean_unsigned_to_nat(3u);
v___x_2707_ = lean_unsigned_to_nat(1u);
if (v_isShared_2705_ == 0)
{
lean_ctor_set(v___x_2704_, 3, v_r_2683_);
lean_ctor_set(v___x_2704_, 2, v_v_2534_);
lean_ctor_set(v___x_2704_, 1, v_k_2533_);
lean_ctor_set(v___x_2704_, 0, v___x_2707_);
v___x_2709_ = v___x_2704_;
goto v_reusejp_2708_;
}
else
{
lean_object* v_reuseFailAlloc_2711_; 
v_reuseFailAlloc_2711_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2711_, 0, v___x_2707_);
lean_ctor_set(v_reuseFailAlloc_2711_, 1, v_k_2533_);
lean_ctor_set(v_reuseFailAlloc_2711_, 2, v_v_2534_);
lean_ctor_set(v_reuseFailAlloc_2711_, 3, v_r_2683_);
lean_ctor_set(v_reuseFailAlloc_2711_, 4, v_r_2683_);
v___x_2709_ = v_reuseFailAlloc_2711_;
goto v_reusejp_2708_;
}
v_reusejp_2708_:
{
lean_object* v___x_2710_; 
v___x_2710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2710_, 0, v___x_2706_);
lean_ctor_set(v___x_2710_, 1, v_k_2701_);
lean_ctor_set(v___x_2710_, 2, v_v_2702_);
lean_ctor_set(v___x_2710_, 3, v_l_2682_);
lean_ctor_set(v___x_2710_, 4, v___x_2709_);
return v___x_2710_;
}
}
}
}
else
{
lean_object* v_r_2716_; 
v_r_2716_ = lean_ctor_get(v_l_2535_, 4);
lean_inc(v_r_2716_);
if (!lean_is_scalar(v_r_2716_))
{
lean_object* v_k_2717_; lean_object* v_v_2718_; lean_object* v___x_2720_; uint8_t v_isShared_2721_; uint8_t v_isSharedCheck_2740_; 
lean_inc(v_l_2682_);
v_k_2717_ = lean_ctor_get(v_l_2535_, 1);
v_v_2718_ = lean_ctor_get(v_l_2535_, 2);
v_isSharedCheck_2740_ = !lean_is_exclusive(v_l_2535_);
if (v_isSharedCheck_2740_ == 0)
{
lean_object* v_unused_2741_; lean_object* v_unused_2742_; lean_object* v_unused_2743_; 
v_unused_2741_ = lean_ctor_get(v_l_2535_, 4);
lean_dec(v_unused_2741_);
v_unused_2742_ = lean_ctor_get(v_l_2535_, 3);
lean_dec(v_unused_2742_);
v_unused_2743_ = lean_ctor_get(v_l_2535_, 0);
lean_dec(v_unused_2743_);
v___x_2720_ = v_l_2535_;
v_isShared_2721_ = v_isSharedCheck_2740_;
goto v_resetjp_2719_;
}
else
{
lean_inc(v_v_2718_);
lean_inc(v_k_2717_);
lean_dec(v_l_2535_);
v___x_2720_ = lean_box(0);
v_isShared_2721_ = v_isSharedCheck_2740_;
goto v_resetjp_2719_;
}
v_resetjp_2719_:
{
lean_object* v_k_2722_; lean_object* v_v_2723_; lean_object* v___x_2725_; uint8_t v_isShared_2726_; uint8_t v_isSharedCheck_2736_; 
v_k_2722_ = lean_ctor_get(v_r_2716_, 1);
v_v_2723_ = lean_ctor_get(v_r_2716_, 2);
v_isSharedCheck_2736_ = !lean_is_exclusive(v_r_2716_);
if (v_isSharedCheck_2736_ == 0)
{
lean_object* v_unused_2737_; lean_object* v_unused_2738_; lean_object* v_unused_2739_; 
v_unused_2737_ = lean_ctor_get(v_r_2716_, 4);
lean_dec(v_unused_2737_);
v_unused_2738_ = lean_ctor_get(v_r_2716_, 3);
lean_dec(v_unused_2738_);
v_unused_2739_ = lean_ctor_get(v_r_2716_, 0);
lean_dec(v_unused_2739_);
v___x_2725_ = v_r_2716_;
v_isShared_2726_ = v_isSharedCheck_2736_;
goto v_resetjp_2724_;
}
else
{
lean_inc(v_v_2723_);
lean_inc(v_k_2722_);
lean_dec(v_r_2716_);
v___x_2725_ = lean_box(0);
v_isShared_2726_ = v_isSharedCheck_2736_;
goto v_resetjp_2724_;
}
v_resetjp_2724_:
{
lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2730_; 
v___x_2727_ = lean_unsigned_to_nat(3u);
v___x_2728_ = lean_unsigned_to_nat(1u);
if (v_isShared_2726_ == 0)
{
lean_ctor_set(v___x_2725_, 4, v_l_2682_);
lean_ctor_set(v___x_2725_, 3, v_l_2682_);
lean_ctor_set(v___x_2725_, 2, v_v_2718_);
lean_ctor_set(v___x_2725_, 1, v_k_2717_);
lean_ctor_set(v___x_2725_, 0, v___x_2728_);
v___x_2730_ = v___x_2725_;
goto v_reusejp_2729_;
}
else
{
lean_object* v_reuseFailAlloc_2735_; 
v_reuseFailAlloc_2735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2735_, 0, v___x_2728_);
lean_ctor_set(v_reuseFailAlloc_2735_, 1, v_k_2717_);
lean_ctor_set(v_reuseFailAlloc_2735_, 2, v_v_2718_);
lean_ctor_set(v_reuseFailAlloc_2735_, 3, v_l_2682_);
lean_ctor_set(v_reuseFailAlloc_2735_, 4, v_l_2682_);
v___x_2730_ = v_reuseFailAlloc_2735_;
goto v_reusejp_2729_;
}
v_reusejp_2729_:
{
lean_object* v___x_2732_; 
if (v_isShared_2721_ == 0)
{
lean_ctor_set(v___x_2720_, 4, v_l_2682_);
lean_ctor_set(v___x_2720_, 2, v_v_2534_);
lean_ctor_set(v___x_2720_, 1, v_k_2533_);
lean_ctor_set(v___x_2720_, 0, v___x_2728_);
v___x_2732_ = v___x_2720_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v___x_2728_);
lean_ctor_set(v_reuseFailAlloc_2734_, 1, v_k_2533_);
lean_ctor_set(v_reuseFailAlloc_2734_, 2, v_v_2534_);
lean_ctor_set(v_reuseFailAlloc_2734_, 3, v_l_2682_);
lean_ctor_set(v_reuseFailAlloc_2734_, 4, v_l_2682_);
v___x_2732_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
lean_object* v___x_2733_; 
v___x_2733_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2733_, 0, v___x_2727_);
lean_ctor_set(v___x_2733_, 1, v_k_2722_);
lean_ctor_set(v___x_2733_, 2, v_v_2723_);
lean_ctor_set(v___x_2733_, 3, v___x_2730_);
lean_ctor_set(v___x_2733_, 4, v___x_2732_);
return v___x_2733_;
}
}
}
}
}
else
{
lean_object* v___x_2744_; lean_object* v___x_2745_; 
v___x_2744_ = lean_unsigned_to_nat(2u);
v___x_2745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2745_, 0, v___x_2744_);
lean_ctor_set(v___x_2745_, 1, v_k_2533_);
lean_ctor_set(v___x_2745_, 2, v_v_2534_);
lean_ctor_set(v___x_2745_, 3, v_l_2535_);
lean_ctor_set(v___x_2745_, 4, v_r_2716_);
return v___x_2745_;
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2536_))
{
lean_object* v_l_2746_; 
v_l_2746_ = lean_ctor_get(v_r_2536_, 3);
lean_inc(v_l_2746_);
if (!lean_is_scalar(v_l_2746_))
{
lean_object* v_r_2747_; 
v_r_2747_ = lean_ctor_get(v_r_2536_, 4);
lean_inc(v_r_2747_);
if (!lean_is_scalar(v_r_2747_))
{
lean_object* v_size_2748_; lean_object* v_k_2749_; lean_object* v_v_2750_; lean_object* v___x_2752_; uint8_t v_isShared_2753_; uint8_t v_isSharedCheck_2762_; 
v_size_2748_ = lean_ctor_get(v_r_2536_, 0);
v_k_2749_ = lean_ctor_get(v_r_2536_, 1);
v_v_2750_ = lean_ctor_get(v_r_2536_, 2);
v_isSharedCheck_2762_ = !lean_is_exclusive(v_r_2536_);
if (v_isSharedCheck_2762_ == 0)
{
lean_object* v_unused_2763_; lean_object* v_unused_2764_; 
v_unused_2763_ = lean_ctor_get(v_r_2536_, 4);
lean_dec(v_unused_2763_);
v_unused_2764_ = lean_ctor_get(v_r_2536_, 3);
lean_dec(v_unused_2764_);
v___x_2752_ = v_r_2536_;
v_isShared_2753_ = v_isSharedCheck_2762_;
goto v_resetjp_2751_;
}
else
{
lean_inc(v_v_2750_);
lean_inc(v_k_2749_);
lean_inc(v_size_2748_);
lean_dec(v_r_2536_);
v___x_2752_ = lean_box(0);
v_isShared_2753_ = v_isSharedCheck_2762_;
goto v_resetjp_2751_;
}
v_resetjp_2751_:
{
lean_object* v_size_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2759_; 
v_size_2754_ = lean_ctor_get(v_l_2746_, 0);
v___x_2755_ = lean_unsigned_to_nat(1u);
v___x_2756_ = lean_nat_add(v___x_2755_, v_size_2748_);
lean_dec(v_size_2748_);
v___x_2757_ = lean_nat_add(v___x_2755_, v_size_2754_);
if (v_isShared_2753_ == 0)
{
lean_ctor_set(v___x_2752_, 4, v_l_2746_);
lean_ctor_set(v___x_2752_, 3, v_l_2535_);
lean_ctor_set(v___x_2752_, 2, v_v_2534_);
lean_ctor_set(v___x_2752_, 1, v_k_2533_);
lean_ctor_set(v___x_2752_, 0, v___x_2757_);
v___x_2759_ = v___x_2752_;
goto v_reusejp_2758_;
}
else
{
lean_object* v_reuseFailAlloc_2761_; 
v_reuseFailAlloc_2761_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2761_, 0, v___x_2757_);
lean_ctor_set(v_reuseFailAlloc_2761_, 1, v_k_2533_);
lean_ctor_set(v_reuseFailAlloc_2761_, 2, v_v_2534_);
lean_ctor_set(v_reuseFailAlloc_2761_, 3, v_l_2535_);
lean_ctor_set(v_reuseFailAlloc_2761_, 4, v_l_2746_);
v___x_2759_ = v_reuseFailAlloc_2761_;
goto v_reusejp_2758_;
}
v_reusejp_2758_:
{
lean_object* v___x_2760_; 
v___x_2760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2760_, 0, v___x_2756_);
lean_ctor_set(v___x_2760_, 1, v_k_2749_);
lean_ctor_set(v___x_2760_, 2, v_v_2750_);
lean_ctor_set(v___x_2760_, 3, v___x_2759_);
lean_ctor_set(v___x_2760_, 4, v_r_2747_);
return v___x_2760_;
}
}
}
else
{
lean_object* v_k_2765_; lean_object* v_v_2766_; lean_object* v___x_2768_; uint8_t v_isShared_2769_; uint8_t v_isSharedCheck_2788_; 
v_k_2765_ = lean_ctor_get(v_r_2536_, 1);
v_v_2766_ = lean_ctor_get(v_r_2536_, 2);
v_isSharedCheck_2788_ = !lean_is_exclusive(v_r_2536_);
if (v_isSharedCheck_2788_ == 0)
{
lean_object* v_unused_2789_; lean_object* v_unused_2790_; lean_object* v_unused_2791_; 
v_unused_2789_ = lean_ctor_get(v_r_2536_, 4);
lean_dec(v_unused_2789_);
v_unused_2790_ = lean_ctor_get(v_r_2536_, 3);
lean_dec(v_unused_2790_);
v_unused_2791_ = lean_ctor_get(v_r_2536_, 0);
lean_dec(v_unused_2791_);
v___x_2768_ = v_r_2536_;
v_isShared_2769_ = v_isSharedCheck_2788_;
goto v_resetjp_2767_;
}
else
{
lean_inc(v_v_2766_);
lean_inc(v_k_2765_);
lean_dec(v_r_2536_);
v___x_2768_ = lean_box(0);
v_isShared_2769_ = v_isSharedCheck_2788_;
goto v_resetjp_2767_;
}
v_resetjp_2767_:
{
lean_object* v_k_2770_; lean_object* v_v_2771_; lean_object* v___x_2773_; uint8_t v_isShared_2774_; uint8_t v_isSharedCheck_2784_; 
v_k_2770_ = lean_ctor_get(v_l_2746_, 1);
v_v_2771_ = lean_ctor_get(v_l_2746_, 2);
v_isSharedCheck_2784_ = !lean_is_exclusive(v_l_2746_);
if (v_isSharedCheck_2784_ == 0)
{
lean_object* v_unused_2785_; lean_object* v_unused_2786_; lean_object* v_unused_2787_; 
v_unused_2785_ = lean_ctor_get(v_l_2746_, 4);
lean_dec(v_unused_2785_);
v_unused_2786_ = lean_ctor_get(v_l_2746_, 3);
lean_dec(v_unused_2786_);
v_unused_2787_ = lean_ctor_get(v_l_2746_, 0);
lean_dec(v_unused_2787_);
v___x_2773_ = v_l_2746_;
v_isShared_2774_ = v_isSharedCheck_2784_;
goto v_resetjp_2772_;
}
else
{
lean_inc(v_v_2771_);
lean_inc(v_k_2770_);
lean_dec(v_l_2746_);
v___x_2773_ = lean_box(0);
v_isShared_2774_ = v_isSharedCheck_2784_;
goto v_resetjp_2772_;
}
v_resetjp_2772_:
{
lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2778_; 
v___x_2775_ = lean_unsigned_to_nat(3u);
v___x_2776_ = lean_unsigned_to_nat(1u);
if (v_isShared_2774_ == 0)
{
lean_ctor_set(v___x_2773_, 4, v_r_2747_);
lean_ctor_set(v___x_2773_, 3, v_r_2747_);
lean_ctor_set(v___x_2773_, 2, v_v_2534_);
lean_ctor_set(v___x_2773_, 1, v_k_2533_);
lean_ctor_set(v___x_2773_, 0, v___x_2776_);
v___x_2778_ = v___x_2773_;
goto v_reusejp_2777_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v___x_2776_);
lean_ctor_set(v_reuseFailAlloc_2783_, 1, v_k_2533_);
lean_ctor_set(v_reuseFailAlloc_2783_, 2, v_v_2534_);
lean_ctor_set(v_reuseFailAlloc_2783_, 3, v_r_2747_);
lean_ctor_set(v_reuseFailAlloc_2783_, 4, v_r_2747_);
v___x_2778_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2777_;
}
v_reusejp_2777_:
{
lean_object* v___x_2780_; 
if (v_isShared_2769_ == 0)
{
lean_ctor_set(v___x_2768_, 3, v_r_2747_);
lean_ctor_set(v___x_2768_, 0, v___x_2776_);
v___x_2780_ = v___x_2768_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2782_; 
v_reuseFailAlloc_2782_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2782_, 0, v___x_2776_);
lean_ctor_set(v_reuseFailAlloc_2782_, 1, v_k_2765_);
lean_ctor_set(v_reuseFailAlloc_2782_, 2, v_v_2766_);
lean_ctor_set(v_reuseFailAlloc_2782_, 3, v_r_2747_);
lean_ctor_set(v_reuseFailAlloc_2782_, 4, v_r_2747_);
v___x_2780_ = v_reuseFailAlloc_2782_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
lean_object* v___x_2781_; 
v___x_2781_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2781_, 0, v___x_2775_);
lean_ctor_set(v___x_2781_, 1, v_k_2770_);
lean_ctor_set(v___x_2781_, 2, v_v_2771_);
lean_ctor_set(v___x_2781_, 3, v___x_2778_);
lean_ctor_set(v___x_2781_, 4, v___x_2780_);
return v___x_2781_;
}
}
}
}
}
}
else
{
lean_object* v_r_2792_; 
v_r_2792_ = lean_ctor_get(v_r_2536_, 4);
lean_inc(v_r_2792_);
if (!lean_is_scalar(v_r_2792_))
{
lean_object* v_k_2793_; lean_object* v_v_2794_; lean_object* v___x_2796_; uint8_t v_isShared_2797_; uint8_t v_isSharedCheck_2804_; 
v_k_2793_ = lean_ctor_get(v_r_2536_, 1);
v_v_2794_ = lean_ctor_get(v_r_2536_, 2);
v_isSharedCheck_2804_ = !lean_is_exclusive(v_r_2536_);
if (v_isSharedCheck_2804_ == 0)
{
lean_object* v_unused_2805_; lean_object* v_unused_2806_; lean_object* v_unused_2807_; 
v_unused_2805_ = lean_ctor_get(v_r_2536_, 4);
lean_dec(v_unused_2805_);
v_unused_2806_ = lean_ctor_get(v_r_2536_, 3);
lean_dec(v_unused_2806_);
v_unused_2807_ = lean_ctor_get(v_r_2536_, 0);
lean_dec(v_unused_2807_);
v___x_2796_ = v_r_2536_;
v_isShared_2797_ = v_isSharedCheck_2804_;
goto v_resetjp_2795_;
}
else
{
lean_inc(v_v_2794_);
lean_inc(v_k_2793_);
lean_dec(v_r_2536_);
v___x_2796_ = lean_box(0);
v_isShared_2797_ = v_isSharedCheck_2804_;
goto v_resetjp_2795_;
}
v_resetjp_2795_:
{
lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2801_; 
v___x_2798_ = lean_unsigned_to_nat(3u);
v___x_2799_ = lean_unsigned_to_nat(1u);
if (v_isShared_2797_ == 0)
{
lean_ctor_set(v___x_2796_, 4, v_l_2746_);
lean_ctor_set(v___x_2796_, 2, v_v_2534_);
lean_ctor_set(v___x_2796_, 1, v_k_2533_);
lean_ctor_set(v___x_2796_, 0, v___x_2799_);
v___x_2801_ = v___x_2796_;
goto v_reusejp_2800_;
}
else
{
lean_object* v_reuseFailAlloc_2803_; 
v_reuseFailAlloc_2803_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2803_, 0, v___x_2799_);
lean_ctor_set(v_reuseFailAlloc_2803_, 1, v_k_2533_);
lean_ctor_set(v_reuseFailAlloc_2803_, 2, v_v_2534_);
lean_ctor_set(v_reuseFailAlloc_2803_, 3, v_l_2746_);
lean_ctor_set(v_reuseFailAlloc_2803_, 4, v_l_2746_);
v___x_2801_ = v_reuseFailAlloc_2803_;
goto v_reusejp_2800_;
}
v_reusejp_2800_:
{
lean_object* v___x_2802_; 
v___x_2802_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2802_, 0, v___x_2798_);
lean_ctor_set(v___x_2802_, 1, v_k_2793_);
lean_ctor_set(v___x_2802_, 2, v_v_2794_);
lean_ctor_set(v___x_2802_, 3, v___x_2801_);
lean_ctor_set(v___x_2802_, 4, v_r_2792_);
return v___x_2802_;
}
}
}
else
{
lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2808_ = lean_unsigned_to_nat(2u);
v___x_2809_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2809_, 0, v___x_2808_);
lean_ctor_set(v___x_2809_, 1, v_k_2533_);
lean_ctor_set(v___x_2809_, 2, v_v_2534_);
lean_ctor_set(v___x_2809_, 3, v_r_2792_);
lean_ctor_set(v___x_2809_, 4, v_r_2536_);
return v___x_2809_;
}
}
}
else
{
lean_object* v___x_2810_; lean_object* v___x_2811_; 
v___x_2810_ = lean_unsigned_to_nat(1u);
v___x_2811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2811_, 0, v___x_2810_);
lean_ctor_set(v___x_2811_, 1, v_k_2533_);
lean_ctor_set(v___x_2811_, 2, v_v_2534_);
lean_ctor_set(v___x_2811_, 3, v_r_2536_);
lean_ctor_set(v___x_2811_, 4, v_r_2536_);
return v___x_2811_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance_x21(lean_object* v_00_u03b1_2812_, lean_object* v_00_u03b2_2813_, lean_object* v_k_2814_, lean_object* v_v_2815_, lean_object* v_l_2816_, lean_object* v_r_2817_){
_start:
{
lean_object* v___x_2818_; 
v___x_2818_ = l_Std_DTreeMap_Internal_Impl_balance_x21___redArg(v_k_2814_, v_v_2815_, v_l_2816_, v_r_2817_);
return v___x_2818_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_bin___redArg(lean_object* v_k_2819_, lean_object* v_v_2820_, lean_object* v_l_2821_, lean_object* v_r_2822_){
_start:
{
lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v___y_2829_; 
if (!lean_is_scalar(v_l_2821_))
{
lean_object* v_size_2834_; 
v_size_2834_ = lean_ctor_get(v_l_2821_, 0);
lean_inc(v_size_2834_);
v___y_2829_ = v_size_2834_;
goto v___jp_2828_;
}
else
{
lean_object* v___x_2835_; 
v___x_2835_ = lean_unsigned_to_nat(0u);
v___y_2829_ = v___x_2835_;
goto v___jp_2828_;
}
v___jp_2823_:
{
lean_object* v___x_2826_; lean_object* v___x_2827_; 
v___x_2826_ = lean_nat_add(v___y_2824_, v___y_2825_);
lean_dec(v___y_2825_);
lean_dec(v___y_2824_);
v___x_2827_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2827_, 0, v___x_2826_);
lean_ctor_set(v___x_2827_, 1, v_k_2819_);
lean_ctor_set(v___x_2827_, 2, v_v_2820_);
lean_ctor_set(v___x_2827_, 3, v_l_2821_);
lean_ctor_set(v___x_2827_, 4, v_r_2822_);
return v___x_2827_;
}
v___jp_2828_:
{
lean_object* v___x_2830_; lean_object* v___x_2831_; 
v___x_2830_ = lean_unsigned_to_nat(1u);
v___x_2831_ = lean_nat_add(v___y_2829_, v___x_2830_);
lean_dec(v___y_2829_);
if (!lean_is_scalar(v_r_2822_))
{
lean_object* v_size_2832_; 
v_size_2832_ = lean_ctor_get(v_r_2822_, 0);
lean_inc(v_size_2832_);
v___y_2824_ = v___x_2831_;
v___y_2825_ = v_size_2832_;
goto v___jp_2823_;
}
else
{
lean_object* v___x_2833_; 
v___x_2833_ = lean_unsigned_to_nat(0u);
v___y_2824_ = v___x_2831_;
v___y_2825_ = v___x_2833_;
goto v___jp_2823_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_bin(lean_object* v_00_u03b1_2836_, lean_object* v_00_u03b2_2837_, lean_object* v_k_2838_, lean_object* v_v_2839_, lean_object* v_l_2840_, lean_object* v_r_2841_){
_start:
{
lean_object* v___x_2842_; 
v___x_2842_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_k_2838_, v_v_2839_, v_l_2840_, v_r_2841_);
return v___x_2842_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_singleL___redArg(lean_object* v_k_2843_, lean_object* v_v_2844_, lean_object* v_l_2845_, lean_object* v_rk_2846_, lean_object* v_rv_2847_, lean_object* v_rl_2848_, lean_object* v_rr_2849_){
_start:
{
lean_object* v___x_2850_; lean_object* v___x_2851_; 
v___x_2850_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_k_2843_, v_v_2844_, v_l_2845_, v_rl_2848_);
v___x_2851_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_rk_2846_, v_rv_2847_, v___x_2850_, v_rr_2849_);
return v___x_2851_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_singleL(lean_object* v_00_u03b1_2852_, lean_object* v_00_u03b2_2853_, lean_object* v_k_2854_, lean_object* v_v_2855_, lean_object* v_l_2856_, lean_object* v_rk_2857_, lean_object* v_rv_2858_, lean_object* v_rl_2859_, lean_object* v_rr_2860_){
_start:
{
lean_object* v___x_2861_; 
v___x_2861_ = l_Std_DTreeMap_Internal_Impl_singleL___redArg(v_k_2854_, v_v_2855_, v_l_2856_, v_rk_2857_, v_rv_2858_, v_rl_2859_, v_rr_2860_);
return v___x_2861_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_singleR___redArg(lean_object* v_k_2862_, lean_object* v_v_2863_, lean_object* v_lk_2864_, lean_object* v_lv_2865_, lean_object* v_ll_2866_, lean_object* v_lr_2867_, lean_object* v_r_2868_){
_start:
{
lean_object* v___x_2869_; lean_object* v___x_2870_; 
v___x_2869_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_k_2862_, v_v_2863_, v_lr_2867_, v_r_2868_);
v___x_2870_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_lk_2864_, v_lv_2865_, v_ll_2866_, v___x_2869_);
return v___x_2870_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_singleR(lean_object* v_00_u03b1_2871_, lean_object* v_00_u03b2_2872_, lean_object* v_k_2873_, lean_object* v_v_2874_, lean_object* v_lk_2875_, lean_object* v_lv_2876_, lean_object* v_ll_2877_, lean_object* v_lr_2878_, lean_object* v_r_2879_){
_start:
{
lean_object* v___x_2880_; 
v___x_2880_ = l_Std_DTreeMap_Internal_Impl_singleR___redArg(v_k_2873_, v_v_2874_, v_lk_2875_, v_lv_2876_, v_ll_2877_, v_lr_2878_, v_r_2879_);
return v___x_2880_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_doubleL___redArg(lean_object* v_k_2881_, lean_object* v_v_2882_, lean_object* v_l_2883_, lean_object* v_rk_2884_, lean_object* v_rv_2885_, lean_object* v_rlk_2886_, lean_object* v_rlv_2887_, lean_object* v_rll_2888_, lean_object* v_rlr_2889_, lean_object* v_rr_2890_){
_start:
{
lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; 
v___x_2891_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_k_2881_, v_v_2882_, v_l_2883_, v_rll_2888_);
v___x_2892_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_rk_2884_, v_rv_2885_, v_rlr_2889_, v_rr_2890_);
v___x_2893_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_rlk_2886_, v_rlv_2887_, v___x_2891_, v___x_2892_);
return v___x_2893_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_doubleL(lean_object* v_00_u03b1_2894_, lean_object* v_00_u03b2_2895_, lean_object* v_k_2896_, lean_object* v_v_2897_, lean_object* v_l_2898_, lean_object* v_rk_2899_, lean_object* v_rv_2900_, lean_object* v_rlk_2901_, lean_object* v_rlv_2902_, lean_object* v_rll_2903_, lean_object* v_rlr_2904_, lean_object* v_rr_2905_){
_start:
{
lean_object* v___x_2906_; 
v___x_2906_ = l_Std_DTreeMap_Internal_Impl_doubleL___redArg(v_k_2896_, v_v_2897_, v_l_2898_, v_rk_2899_, v_rv_2900_, v_rlk_2901_, v_rlv_2902_, v_rll_2903_, v_rlr_2904_, v_rr_2905_);
return v___x_2906_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_doubleR___redArg(lean_object* v_k_2907_, lean_object* v_v_2908_, lean_object* v_lk_2909_, lean_object* v_lv_2910_, lean_object* v_ll_2911_, lean_object* v_lrk_2912_, lean_object* v_lrv_2913_, lean_object* v_lrl_2914_, lean_object* v_lrr_2915_, lean_object* v_r_2916_){
_start:
{
lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; 
v___x_2917_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_lk_2909_, v_lv_2910_, v_ll_2911_, v_lrl_2914_);
v___x_2918_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_k_2907_, v_v_2908_, v_lrr_2915_, v_r_2916_);
v___x_2919_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_lrk_2912_, v_lrv_2913_, v___x_2917_, v___x_2918_);
return v___x_2919_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_doubleR(lean_object* v_00_u03b1_2920_, lean_object* v_00_u03b2_2921_, lean_object* v_k_2922_, lean_object* v_v_2923_, lean_object* v_lk_2924_, lean_object* v_lv_2925_, lean_object* v_ll_2926_, lean_object* v_lrk_2927_, lean_object* v_lrv_2928_, lean_object* v_lrl_2929_, lean_object* v_lrr_2930_, lean_object* v_r_2931_){
_start:
{
lean_object* v___x_2932_; 
v___x_2932_ = l_Std_DTreeMap_Internal_Impl_doubleR___redArg(v_k_2922_, v_v_2923_, v_lk_2924_, v_lv_2925_, v_ll_2926_, v_lrk_2927_, v_lrv_2928_, v_lrl_2929_, v_lrr_2930_, v_r_2931_);
return v___x_2932_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_rotateL___redArg(lean_object* v_k_2933_, lean_object* v_v_2934_, lean_object* v_l_2935_, lean_object* v_rk_2936_, lean_object* v_rv_2937_, lean_object* v_rl_2938_, lean_object* v_rr_2939_){
_start:
{
lean_object* v___y_2941_; lean_object* v___y_2942_; lean_object* v___y_2943_; lean_object* v___y_2954_; 
if (!lean_is_scalar(v_rl_2938_))
{
lean_object* v_size_2958_; 
v_size_2958_ = lean_ctor_get(v_rl_2938_, 0);
lean_inc(v_size_2958_);
v___y_2954_ = v_size_2958_;
goto v___jp_2953_;
}
else
{
lean_object* v___x_2959_; 
v___x_2959_ = lean_unsigned_to_nat(0u);
v___y_2954_ = v___x_2959_;
goto v___jp_2953_;
}
v___jp_2940_:
{
lean_object* v___x_2944_; uint8_t v___x_2945_; 
v___x_2944_ = lean_nat_mul(v___y_2941_, v___y_2943_);
lean_dec(v___y_2943_);
v___x_2945_ = lean_nat_dec_lt(v___y_2942_, v___x_2944_);
lean_dec(v___x_2944_);
lean_dec(v___y_2942_);
if (v___x_2945_ == 0)
{
if (!lean_is_scalar(v_rl_2938_))
{
lean_object* v_k_2946_; lean_object* v_v_2947_; lean_object* v_l_2948_; lean_object* v_r_2949_; lean_object* v___x_2950_; 
v_k_2946_ = lean_ctor_get(v_rl_2938_, 1);
lean_inc(v_k_2946_);
v_v_2947_ = lean_ctor_get(v_rl_2938_, 2);
lean_inc(v_v_2947_);
v_l_2948_ = lean_ctor_get(v_rl_2938_, 3);
lean_inc(v_l_2948_);
v_r_2949_ = lean_ctor_get(v_rl_2938_, 4);
lean_inc(v_r_2949_);
lean_dec_ref_known(v_rl_2938_, 5);
v___x_2950_ = l_Std_DTreeMap_Internal_Impl_doubleL___redArg(v_k_2933_, v_v_2934_, v_l_2935_, v_rk_2936_, v_rv_2937_, v_k_2946_, v_v_2947_, v_l_2948_, v_r_2949_, v_rr_2939_);
return v___x_2950_;
}
else
{
lean_object* v___x_2951_; 
v___x_2951_ = l_Std_DTreeMap_Internal_Impl_singleL___redArg(v_k_2933_, v_v_2934_, v_l_2935_, v_rk_2936_, v_rv_2937_, v_rl_2938_, v_rr_2939_);
return v___x_2951_;
}
}
else
{
lean_object* v___x_2952_; 
v___x_2952_ = l_Std_DTreeMap_Internal_Impl_singleL___redArg(v_k_2933_, v_v_2934_, v_l_2935_, v_rk_2936_, v_rv_2937_, v_rl_2938_, v_rr_2939_);
return v___x_2952_;
}
}
v___jp_2953_:
{
lean_object* v___x_2955_; 
v___x_2955_ = lean_unsigned_to_nat(2u);
if (!lean_is_scalar(v_rr_2939_))
{
lean_object* v_size_2956_; 
v_size_2956_ = lean_ctor_get(v_rr_2939_, 0);
lean_inc(v_size_2956_);
v___y_2941_ = v___x_2955_;
v___y_2942_ = v___y_2954_;
v___y_2943_ = v_size_2956_;
goto v___jp_2940_;
}
else
{
lean_object* v___x_2957_; 
v___x_2957_ = lean_unsigned_to_nat(0u);
v___y_2941_ = v___x_2955_;
v___y_2942_ = v___y_2954_;
v___y_2943_ = v___x_2957_;
goto v___jp_2940_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_rotateL(lean_object* v_00_u03b1_2960_, lean_object* v_00_u03b2_2961_, lean_object* v_k_2962_, lean_object* v_v_2963_, lean_object* v_l_2964_, lean_object* v_rk_2965_, lean_object* v_rv_2966_, lean_object* v_rl_2967_, lean_object* v_rr_2968_){
_start:
{
lean_object* v___x_2969_; 
v___x_2969_ = l_Std_DTreeMap_Internal_Impl_rotateL___redArg(v_k_2962_, v_v_2963_, v_l_2964_, v_rk_2965_, v_rv_2966_, v_rl_2967_, v_rr_2968_);
return v___x_2969_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_rotateR___redArg(lean_object* v_k_2970_, lean_object* v_v_2971_, lean_object* v_lk_2972_, lean_object* v_lv_2973_, lean_object* v_ll_2974_, lean_object* v_lr_2975_, lean_object* v_r_2976_){
_start:
{
lean_object* v___y_2978_; lean_object* v___y_2979_; lean_object* v___y_2980_; lean_object* v___y_2991_; 
if (!lean_is_scalar(v_lr_2975_))
{
lean_object* v_size_2995_; 
v_size_2995_ = lean_ctor_get(v_lr_2975_, 0);
lean_inc(v_size_2995_);
v___y_2991_ = v_size_2995_;
goto v___jp_2990_;
}
else
{
lean_object* v___x_2996_; 
v___x_2996_ = lean_unsigned_to_nat(0u);
v___y_2991_ = v___x_2996_;
goto v___jp_2990_;
}
v___jp_2977_:
{
lean_object* v___x_2981_; uint8_t v___x_2982_; 
v___x_2981_ = lean_nat_mul(v___y_2979_, v___y_2980_);
lean_dec(v___y_2980_);
v___x_2982_ = lean_nat_dec_lt(v___y_2978_, v___x_2981_);
lean_dec(v___x_2981_);
lean_dec(v___y_2978_);
if (v___x_2982_ == 0)
{
if (!lean_is_scalar(v_lr_2975_))
{
lean_object* v_k_2983_; lean_object* v_v_2984_; lean_object* v_l_2985_; lean_object* v_r_2986_; lean_object* v___x_2987_; 
v_k_2983_ = lean_ctor_get(v_lr_2975_, 1);
lean_inc(v_k_2983_);
v_v_2984_ = lean_ctor_get(v_lr_2975_, 2);
lean_inc(v_v_2984_);
v_l_2985_ = lean_ctor_get(v_lr_2975_, 3);
lean_inc(v_l_2985_);
v_r_2986_ = lean_ctor_get(v_lr_2975_, 4);
lean_inc(v_r_2986_);
lean_dec_ref_known(v_lr_2975_, 5);
v___x_2987_ = l_Std_DTreeMap_Internal_Impl_doubleR___redArg(v_k_2970_, v_v_2971_, v_lk_2972_, v_lv_2973_, v_ll_2974_, v_k_2983_, v_v_2984_, v_l_2985_, v_r_2986_, v_r_2976_);
return v___x_2987_;
}
else
{
lean_object* v___x_2988_; 
v___x_2988_ = l_Std_DTreeMap_Internal_Impl_singleR___redArg(v_k_2970_, v_v_2971_, v_lk_2972_, v_lv_2973_, v_ll_2974_, v_lr_2975_, v_r_2976_);
return v___x_2988_;
}
}
else
{
lean_object* v___x_2989_; 
v___x_2989_ = l_Std_DTreeMap_Internal_Impl_singleR___redArg(v_k_2970_, v_v_2971_, v_lk_2972_, v_lv_2973_, v_ll_2974_, v_lr_2975_, v_r_2976_);
return v___x_2989_;
}
}
v___jp_2990_:
{
lean_object* v___x_2992_; 
v___x_2992_ = lean_unsigned_to_nat(2u);
if (!lean_is_scalar(v_ll_2974_))
{
lean_object* v_size_2993_; 
v_size_2993_ = lean_ctor_get(v_ll_2974_, 0);
lean_inc(v_size_2993_);
v___y_2978_ = v___y_2991_;
v___y_2979_ = v___x_2992_;
v___y_2980_ = v_size_2993_;
goto v___jp_2977_;
}
else
{
lean_object* v___x_2994_; 
v___x_2994_ = lean_unsigned_to_nat(0u);
v___y_2978_ = v___y_2991_;
v___y_2979_ = v___x_2992_;
v___y_2980_ = v___x_2994_;
goto v___jp_2977_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_rotateR(lean_object* v_00_u03b1_2997_, lean_object* v_00_u03b2_2998_, lean_object* v_k_2999_, lean_object* v_v_3000_, lean_object* v_lk_3001_, lean_object* v_lv_3002_, lean_object* v_ll_3003_, lean_object* v_lr_3004_, lean_object* v_r_3005_){
_start:
{
lean_object* v___x_3006_; 
v___x_3006_ = l_Std_DTreeMap_Internal_Impl_rotateR___redArg(v_k_2999_, v_v_3000_, v_lk_3001_, v_lv_3002_, v_ll_3003_, v_lr_3004_, v_r_3005_);
return v___x_3006_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance_u2098___redArg(lean_object* v_k_3007_, lean_object* v_v_3008_, lean_object* v_l_3009_, lean_object* v_r_3010_){
_start:
{
lean_object* v___y_3012_; lean_object* v___y_3013_; lean_object* v___y_3035_; 
if (!lean_is_scalar(v_l_3009_))
{
lean_object* v_size_3038_; 
v_size_3038_ = lean_ctor_get(v_l_3009_, 0);
lean_inc(v_size_3038_);
v___y_3035_ = v_size_3038_;
goto v___jp_3034_;
}
else
{
lean_object* v___x_3039_; 
v___x_3039_ = lean_unsigned_to_nat(0u);
v___y_3035_ = v___x_3039_;
goto v___jp_3034_;
}
v___jp_3011_:
{
lean_object* v___x_3014_; lean_object* v___x_3015_; uint8_t v___x_3016_; 
v___x_3014_ = lean_nat_add(v___y_3012_, v___y_3013_);
v___x_3015_ = lean_unsigned_to_nat(1u);
v___x_3016_ = lean_nat_dec_le(v___x_3014_, v___x_3015_);
lean_dec(v___x_3014_);
if (v___x_3016_ == 0)
{
lean_object* v___x_3017_; lean_object* v___x_3018_; uint8_t v___x_3019_; 
v___x_3017_ = lean_unsigned_to_nat(3u);
v___x_3018_ = lean_nat_mul(v___x_3017_, v___y_3012_);
v___x_3019_ = lean_nat_dec_lt(v___x_3018_, v___y_3013_);
lean_dec(v___x_3018_);
if (v___x_3019_ == 0)
{
lean_object* v___x_3020_; uint8_t v___x_3021_; 
v___x_3020_ = lean_nat_mul(v___x_3017_, v___y_3013_);
lean_dec(v___y_3013_);
v___x_3021_ = lean_nat_dec_lt(v___x_3020_, v___y_3012_);
lean_dec(v___y_3012_);
lean_dec(v___x_3020_);
if (v___x_3021_ == 0)
{
lean_object* v___x_3022_; 
v___x_3022_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_k_3007_, v_v_3008_, v_l_3009_, v_r_3010_);
return v___x_3022_;
}
else
{
lean_object* v_k_3023_; lean_object* v_v_3024_; lean_object* v_l_3025_; lean_object* v_r_3026_; lean_object* v___x_3027_; 
v_k_3023_ = lean_ctor_get(v_l_3009_, 1);
lean_inc(v_k_3023_);
v_v_3024_ = lean_ctor_get(v_l_3009_, 2);
lean_inc(v_v_3024_);
v_l_3025_ = lean_ctor_get(v_l_3009_, 3);
lean_inc(v_l_3025_);
v_r_3026_ = lean_ctor_get(v_l_3009_, 4);
lean_inc(v_r_3026_);
lean_dec(v_l_3009_);
v___x_3027_ = l_Std_DTreeMap_Internal_Impl_rotateR___redArg(v_k_3007_, v_v_3008_, v_k_3023_, v_v_3024_, v_l_3025_, v_r_3026_, v_r_3010_);
return v___x_3027_;
}
}
else
{
lean_object* v_k_3028_; lean_object* v_v_3029_; lean_object* v_l_3030_; lean_object* v_r_3031_; lean_object* v___x_3032_; 
lean_dec(v___y_3013_);
lean_dec(v___y_3012_);
v_k_3028_ = lean_ctor_get(v_r_3010_, 1);
lean_inc(v_k_3028_);
v_v_3029_ = lean_ctor_get(v_r_3010_, 2);
lean_inc(v_v_3029_);
v_l_3030_ = lean_ctor_get(v_r_3010_, 3);
lean_inc(v_l_3030_);
v_r_3031_ = lean_ctor_get(v_r_3010_, 4);
lean_inc(v_r_3031_);
lean_dec(v_r_3010_);
v___x_3032_ = l_Std_DTreeMap_Internal_Impl_rotateL___redArg(v_k_3007_, v_v_3008_, v_l_3009_, v_k_3028_, v_v_3029_, v_l_3030_, v_r_3031_);
return v___x_3032_;
}
}
else
{
lean_object* v___x_3033_; 
lean_dec(v___y_3013_);
lean_dec(v___y_3012_);
v___x_3033_ = l_Std_DTreeMap_Internal_Impl_bin___redArg(v_k_3007_, v_v_3008_, v_l_3009_, v_r_3010_);
return v___x_3033_;
}
}
v___jp_3034_:
{
if (!lean_is_scalar(v_r_3010_))
{
lean_object* v_size_3036_; 
v_size_3036_ = lean_ctor_get(v_r_3010_, 0);
lean_inc(v_size_3036_);
v___y_3012_ = v___y_3035_;
v___y_3013_ = v_size_3036_;
goto v___jp_3011_;
}
else
{
lean_object* v___x_3037_; 
v___x_3037_ = lean_unsigned_to_nat(0u);
v___y_3012_ = v___y_3035_;
v___y_3013_ = v___x_3037_;
goto v___jp_3011_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_balance_u2098(lean_object* v_00_u03b1_3040_, lean_object* v_00_u03b2_3041_, lean_object* v_k_3042_, lean_object* v_v_3043_, lean_object* v_l_3044_, lean_object* v_r_3045_){
_start:
{
lean_object* v___x_3046_; 
v___x_3046_ = l_Std_DTreeMap_Internal_Impl_balance_u2098___redArg(v_k_3042_, v_v_3043_, v_l_3044_, v_r_3045_);
return v___x_3046_;
}
}
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DTreeMap_Internal_Balanced(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_DTreeMap_Internal_Balancing(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DTreeMap_Internal_Balanced(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_DTreeMap_Internal_Balancing(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Std_Data_DTreeMap_Internal_Balanced(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Simproc(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_DTreeMap_Internal_Balancing(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DTreeMap_Internal_Balanced(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DTreeMap_Internal_Balancing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_DTreeMap_Internal_Balancing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_DTreeMap_Internal_Balancing(builtin);
}
#ifdef __cplusplus
}
#endif
