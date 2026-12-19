// Lean compiler output
// Module: Init.Data.Array.Basic
// Imports: public import Init.Control.Do public import Init.GetElem public import Init.Data.List.ToArrayImpl import all Init.Data.List.ToArrayImpl public import Init.Data.Array.Set import all Init.Data.Array.Set public import Init.WF meta import Init.MetaTypes import Init.WFTactics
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Array_appendCore___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_repr(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Std_Format_joinSep___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
static const lean_string_object l_term_x23_x5b___x2c_x5d___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term#[_,]"};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__0 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__0_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 119, 178, 128, 145, 112, 206, 247)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__1 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__1_value;
static const lean_string_object l_term_x23_x5b___x2c_x5d___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__2 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__2_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__2_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__3 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__3_value;
static const lean_string_object l_term_x23_x5b___x2c_x5d___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__4 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__4_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__4_value)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__5 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__5_value;
static const lean_string_object l_term_x23_x5b___x2c_x5d___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "withoutPosition"};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__6 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__6_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__6_value),LEAN_SCALAR_PTR_LITERAL(69, 6, 27, 142, 141, 165, 41, 16)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__7 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__7_value;
static const lean_string_object l_term_x23_x5b___x2c_x5d___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__8 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__8_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__8_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__9 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__9_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__10 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__10_value;
static const lean_string_object l_term_x23_x5b___x2c_x5d___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__11 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__11_value;
static const lean_string_object l_term_x23_x5b___x2c_x5d___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__12 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__12_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__12_value)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__13 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__13_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 10}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__10_value),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__11_value),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__13_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__14 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__14_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__7_value),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__14_value)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__15 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__15_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__3_value),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__5_value),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__15_value)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__16 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__16_value;
static const lean_string_object l_term_x23_x5b___x2c_x5d___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__17 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__17_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__17_value)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__18 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__18_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__3_value),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__16_value),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__18_value)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__19 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__19_value;
static const lean_ctor_object l_term_x23_x5b___x2c_x5d___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__1_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__19_value)}};
static const lean_object* l_term_x23_x5b___x2c_x5d___closed__20 = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__20_value;
LEAN_EXPORT const lean_object* l_term_x23_x5b___x2c_x5d = (const lean_object*)&l_term_x23_x5b___x2c_x5d___closed__20_value;
static const lean_string_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__0 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__0_value;
static const lean_string_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__1 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__1_value;
static const lean_string_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__2 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__2_value;
static const lean_string_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__3 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__3_value;
static const lean_ctor_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__4_value_aux_0),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__4_value_aux_1),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__4_value_aux_2),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__4 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__4_value;
static const lean_string_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "List.toArray"};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__5 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__5_value;
static lean_once_cell_t l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__6;
static const lean_string_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__7 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__7_value;
static const lean_string_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "toArray"};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__8 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__8_value;
static const lean_ctor_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__9_value_aux_0),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(225, 54, 189, 64, 249, 49, 198, 116)}};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__9 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__9_value;
static const lean_ctor_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__10 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__10_value;
static const lean_ctor_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__11 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__11_value;
static const lean_string_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__12 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__12_value;
static const lean_ctor_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__12_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__13 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__13_value;
static const lean_string_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "term[_]"};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__14 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__14_value;
static const lean_ctor_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(86, 147, 168, 74, 195, 98, 232, 161)}};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__15 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__15_value;
static const lean_string_object l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__16 = (const lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__16_value;
static lean_once_cell_t l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__17;
LEAN_EXPORT lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__List_toArrayAux_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__List_toArrayAux_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instMembership___redArg();
LEAN_EXPORT lean_object* l_Array_instMembership___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_instMembership(lean_object*);
size_t lean_array_size(lean_object*);
LEAN_EXPORT lean_object* l_Array_usize___boxed(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Array_uget___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Array_ugetBorrowed___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Array_uset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
LEAN_EXPORT lean_object* l_Array_pop___boxed(lean_object*, lean_object*);
lean_object* lean_array_mark_linear(lean_object*);
LEAN_EXPORT lean_object* l_Array_markLinear___boxed(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_propagateMark___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_replicate___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Array_swap___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Array_swap___auto__1___closed__0 = (const lean_object*)&l_Array_swap___auto__1___closed__0_value;
static const lean_string_object l_Array_swap___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Array_swap___auto__1___closed__1 = (const lean_object*)&l_Array_swap___auto__1___closed__1_value;
static const lean_ctor_object l_Array_swap___auto__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Array_swap___auto__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_swap___auto__1___closed__2_value_aux_0),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Array_swap___auto__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_swap___auto__1___closed__2_value_aux_1),((lean_object*)&l_Array_swap___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Array_swap___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_swap___auto__1___closed__2_value_aux_2),((lean_object*)&l_Array_swap___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Array_swap___auto__1___closed__2 = (const lean_object*)&l_Array_swap___auto__1___closed__2_value;
static const lean_array_object l_Array_swap___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_swap___auto__1___closed__3 = (const lean_object*)&l_Array_swap___auto__1___closed__3_value;
static const lean_string_object l_Array_swap___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Array_swap___auto__1___closed__4 = (const lean_object*)&l_Array_swap___auto__1___closed__4_value;
static const lean_ctor_object l_Array_swap___auto__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Array_swap___auto__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_swap___auto__1___closed__5_value_aux_0),((lean_object*)&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Array_swap___auto__1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_swap___auto__1___closed__5_value_aux_1),((lean_object*)&l_Array_swap___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Array_swap___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_swap___auto__1___closed__5_value_aux_2),((lean_object*)&l_Array_swap___auto__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Array_swap___auto__1___closed__5 = (const lean_object*)&l_Array_swap___auto__1___closed__5_value;
static const lean_string_object l_Array_swap___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "tacticGet_elem_tactic"};
static const lean_object* l_Array_swap___auto__1___closed__6 = (const lean_object*)&l_Array_swap___auto__1___closed__6_value;
static const lean_ctor_object l_Array_swap___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_swap___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(141, 31, 109, 153, 11, 229, 201, 51)}};
static const lean_object* l_Array_swap___auto__1___closed__7 = (const lean_object*)&l_Array_swap___auto__1___closed__7_value;
static const lean_string_object l_Array_swap___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "get_elem_tactic"};
static const lean_object* l_Array_swap___auto__1___closed__8 = (const lean_object*)&l_Array_swap___auto__1___closed__8_value;
static lean_once_cell_t l_Array_swap___auto__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_swap___auto__1___closed__9;
static lean_once_cell_t l_Array_swap___auto__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_swap___auto__1___closed__10;
static lean_once_cell_t l_Array_swap___auto__1___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_swap___auto__1___closed__11;
static lean_once_cell_t l_Array_swap___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_swap___auto__1___closed__12;
static lean_once_cell_t l_Array_swap___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_swap___auto__1___closed__13;
static lean_once_cell_t l_Array_swap___auto__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_swap___auto__1___closed__14;
static lean_once_cell_t l_Array_swap___auto__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_swap___auto__1___closed__15;
static lean_once_cell_t l_Array_swap___auto__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_swap___auto__1___closed__16;
static lean_once_cell_t l_Array_swap___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_swap___auto__1___closed__17;
LEAN_EXPORT lean_object* l_Array_swap___auto__1;
LEAN_EXPORT lean_object* l_Array_swap___auto__3;
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_swap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_swap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_swapIfInBounds___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Array_instGetElemUSizeLtNatToNatSize___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___closed__0 = (const lean_object*)&l_Array_instGetElemUSizeLtNatToNatSize___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg();
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize(lean_object*);
static const lean_array_object l_Array_instEmptyCollection___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_instEmptyCollection___redArg___closed__0 = (const lean_object*)&l_Array_instEmptyCollection___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l_Array_instEmptyCollection___redArg___boxed(lean_object*);
static lean_once_cell_t l_Array_instEmptyCollection___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_instEmptyCollection___closed__0;
LEAN_EXPORT lean_object* l_Array_instEmptyCollection(lean_object*);
LEAN_EXPORT lean_object* l_Array_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Array_instInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Array_instInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_instInhabited___closed__0;
LEAN_EXPORT lean_object* l_Array_instInhabited(lean_object*);
LEAN_EXPORT uint8_t l_Array_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Array_isEmpty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEmpty___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqv___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqv___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqv(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_instBEq___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instBEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instBEq___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_instBEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_ofFn_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_ofFn_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_ofFn_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_ofFn_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_ofFn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_ofFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_range___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Array_range___lam__0___boxed(lean_object*);
static const lean_closure_object l_Array_range___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_range___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_range___closed__0 = (const lean_object*)&l_Array_range___closed__0_value;
LEAN_EXPORT lean_object* l_Array_range(lean_object*);
LEAN_EXPORT lean_object* l_Array_range_x27___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_range_x27___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_range_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_singleton___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_singleton(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_back_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_back_x21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_back_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_back_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_back___auto__1;
LEAN_EXPORT lean_object* l_Array_back___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_back___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_back(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_back___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_back_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_back_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_back_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_back_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_swapAt___auto__1;
LEAN_EXPORT lean_object* l_Array_swapAt___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_swapAt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_swapAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_swapAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Array_swapAt_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Init.Data.Array.Basic"};
static const lean_object* l_Array_swapAt_x21___redArg___closed__0 = (const lean_object*)&l_Array_swapAt_x21___redArg___closed__0_value;
static const lean_string_object l_Array_swapAt_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Array.swapAt!"};
static const lean_object* l_Array_swapAt_x21___redArg___closed__1 = (const lean_object*)&l_Array_swapAt_x21___redArg___closed__1_value;
static const lean_string_object l_Array_swapAt_x21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "index "};
static const lean_object* l_Array_swapAt_x21___redArg___closed__2 = (const lean_object*)&l_Array_swapAt_x21___redArg___closed__2_value;
static const lean_string_object l_Array_swapAt_x21___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = " out of bounds"};
static const lean_object* l_Array_swapAt_x21___redArg___closed__3 = (const lean_object*)&l_Array_swapAt_x21___redArg___closed__3_value;
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_swapAt_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_swapAt_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_shrink___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_shrink___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_shrink(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_shrink___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_take___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_take___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_take(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_take___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_drop___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_drop___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_drop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_drop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modify___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modify___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modify(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modify___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modifyOp(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_modifyOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0(lean_object*, size_t, lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0(size_t, lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldlM_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldlM_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldrM_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldrM_fold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0(size_t, lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapMUnsafe___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapMUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0(size_t, lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapIdxM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_firstM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_firstM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__2(lean_object*, lean_object*);
static const lean_ctor_object l_Array_findSomeM_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Array_findSomeM_x3f___redArg___closed__0 = (const lean_object*)&l_Array_findSomeM_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__2(lean_object*, lean_object*);
static const lean_ctor_object l_Array_findIdxM_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Array_findIdxM_x3f___redArg___closed__0 = (const lean_object*)&l_Array_findIdxM_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0(size_t, lean_object*, lean_object*, lean_object*, size_t, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_anyMUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Array_anyM_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1(lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_allM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_allM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_allM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_allM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findRevM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_instForMOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forRevM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forRevM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_forRevM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldl___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Array_foldl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_foldl___redArg___closed__0 = (const lean_object*)&l_Array_foldl___redArg___closed__0_value;
static const lean_closure_object l_Array_foldl___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_foldl___redArg___closed__1 = (const lean_object*)&l_Array_foldl___redArg___closed__1_value;
static const lean_closure_object l_Array_foldl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_foldl___redArg___closed__2 = (const lean_object*)&l_Array_foldl___redArg___closed__2_value;
static const lean_closure_object l_Array_foldl___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_foldl___redArg___closed__3 = (const lean_object*)&l_Array_foldl___redArg___closed__3_value;
static const lean_closure_object l_Array_foldl___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_foldl___redArg___closed__4 = (const lean_object*)&l_Array_foldl___redArg___closed__4_value;
static const lean_closure_object l_Array_foldl___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_foldl___redArg___closed__5 = (const lean_object*)&l_Array_foldl___redArg___closed__5_value;
static const lean_closure_object l_Array_foldl___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_foldl___redArg___closed__6 = (const lean_object*)&l_Array_foldl___redArg___closed__6_value;
static const lean_ctor_object l_Array_foldl___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_foldl___redArg___closed__0_value),((lean_object*)&l_Array_foldl___redArg___closed__1_value)}};
static const lean_object* l_Array_foldl___redArg___closed__7 = (const lean_object*)&l_Array_foldl___redArg___closed__7_value;
static const lean_ctor_object l_Array_foldl___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_foldl___redArg___closed__7_value),((lean_object*)&l_Array_foldl___redArg___closed__2_value),((lean_object*)&l_Array_foldl___redArg___closed__3_value),((lean_object*)&l_Array_foldl___redArg___closed__4_value),((lean_object*)&l_Array_foldl___redArg___closed__5_value)}};
static const lean_object* l_Array_foldl___redArg___closed__8 = (const lean_object*)&l_Array_foldl___redArg___closed__8_value;
static const lean_ctor_object l_Array_foldl___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_foldl___redArg___closed__8_value),((lean_object*)&l_Array_foldl___redArg___closed__6_value)}};
static const lean_object* l_Array_foldl___redArg___closed__9 = (const lean_object*)&l_Array_foldl___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Array_foldl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_foldr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_sum___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_sum___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_sum(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_prod___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_prod(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_countP___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_countP(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_count___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_count(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_map___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_map(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Array_instFunctor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_instFunctor___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_instFunctor___closed__0 = (const lean_object*)&l_Array_instFunctor___closed__0_value;
static const lean_closure_object l_Array_instFunctor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_map, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_instFunctor___closed__1 = (const lean_object*)&l_Array_instFunctor___closed__1_value;
static const lean_ctor_object l_Array_instFunctor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_instFunctor___closed__1_value),((lean_object*)&l_Array_instFunctor___closed__0_value)}};
static const lean_object* l_Array_instFunctor___closed__2 = (const lean_object*)&l_Array_instFunctor___closed__2_value;
LEAN_EXPORT const lean_object* l_Array_instFunctor = (const lean_object*)&l_Array_instFunctor___closed__2_value;
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapFinIdx(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapIdx(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipIdx(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipIdx___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_find_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSome_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Array_findSome_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Array.findSome!"};
static const lean_object* l_Array_findSome_x21___redArg___closed__0 = (const lean_object*)&l_Array_findSome_x21___redArg___closed__0_value;
static const lean_string_object l_Array_findSome_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "failed to find element"};
static const lean_object* l_Array_findSome_x21___redArg___closed__1 = (const lean_object*)&l_Array_findSome_x21___redArg___closed__1_value;
static lean_once_cell_t l_Array_findSome_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_findSome_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSome_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSome_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findRev_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_idxOf___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_any___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_any___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_any___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_any___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_all___redArg___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Array_all___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_all___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_all___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_all(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_elem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_elem___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_elem(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_elem___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* lean_array_to_list_impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Array_toListAppend___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_toListAppend___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_toListAppend___redArg___closed__0 = (const lean_object*)&l_Array_toListAppend___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_toListAppend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_append___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_append___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_append(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_append___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Array_instAppend___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_append___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Array_instAppend___redArg___closed__0 = (const lean_object*)&l_Array_instAppend___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_instAppend___redArg();
LEAN_EXPORT lean_object* l_Array_instAppend___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_instAppend(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_appendList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_appendList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Array_instHAppendList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_appendList, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Array_instHAppendList___redArg___closed__0 = (const lean_object*)&l_Array_instHAppendList___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg();
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_instHAppendList(lean_object*);
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_flatMapM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_flatMap___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_flatMap___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_flatMap(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Array_flatten___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_append___redArg___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_flatten___redArg___closed__0 = (const lean_object*)&l_Array_flatten___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_flatten___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_flatten(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_reverse_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_reverse_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_reverse___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_reverse(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filter___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filter___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filter___redArg___closed__0 = (const lean_object*)&l_Array_filter___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Array_filterRevM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_reverse, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Array_filterRevM___redArg___closed__0 = (const lean_object*)&l_Array_filterRevM___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterRevM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterRevM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMap___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMap___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_getMax_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_partition___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Array_partition___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_filter___redArg___closed__0_value),((lean_object*)&l_Array_filter___redArg___closed__0_value)}};
static const lean_object* l_Array_partition___redArg___closed__0 = (const lean_object*)&l_Array_partition___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_partition___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_partition(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_popWhile___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_popWhile(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_takeWhile(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_takeWhile___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_eraseIdx___auto__1;
LEAN_EXPORT lean_object* l_Array_eraseIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_eraseIdx(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Array_eraseIdx_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Array.eraseIdx!"};
static const lean_object* l_Array_eraseIdx_x21___redArg___closed__0 = (const lean_object*)&l_Array_eraseIdx_x21___redArg___closed__0_value;
static const lean_string_object l_Array_eraseIdx_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "invalid index"};
static const lean_object* l_Array_eraseIdx_x21___redArg___closed__1 = (const lean_object*)&l_Array_eraseIdx_x21___redArg___closed__1_value;
static lean_once_cell_t l_Array_eraseIdx_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_eraseIdx_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_erase___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_erase(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_eraseP___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_eraseP(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdx___auto__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Array_insertIdx_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Array.insertIdx!"};
static const lean_object* l_Array_insertIdx_x21___redArg___closed__0 = (const lean_object*)&l_Array_insertIdx_x21___redArg___closed__0_value;
static lean_once_cell_t l_Array_insertIdx_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_insertIdx_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdx_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isPrefixOf___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isPrefixOf___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isPrefixOf(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isPrefixOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWith___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_zip___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_zip___redArg___closed__0 = (const lean_object*)&l_Array_zip___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zip___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zip(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zip___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_unzip___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_unzip___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_unzip(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_unzip___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_replace___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_replace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instLT___redArg();
LEAN_EXPORT lean_object* l_Array_instLT___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_instLT(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instLE___redArg();
LEAN_EXPORT lean_object* l_Array_instLE___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_instLE(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_leftpad___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_leftpad___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_leftpad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_leftpad___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_rightpad___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_rightpad___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_rightpad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_rightpad___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Array_reduceOption___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_reduceOption___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_reduceOption___redArg___closed__0 = (const lean_object*)&l_Array_reduceOption___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_reduceOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_eraseReps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_allDiff___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_allDiff___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_allDiff(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_allDiff___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_getEvenElems(lean_object*, lean_object*);
static const lean_ctor_object l_Array_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__11_value)}};
static const lean_object* l_Array_repr___redArg___closed__0 = (const lean_object*)&l_Array_repr___redArg___closed__0_value;
static const lean_ctor_object l_Array_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Array_repr___redArg___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Array_repr___redArg___closed__1 = (const lean_object*)&l_Array_repr___redArg___closed__1_value;
static lean_once_cell_t l_Array_repr___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___redArg___closed__2;
static lean_once_cell_t l_Array_repr___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___redArg___closed__3;
static const lean_ctor_object l_Array_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__4_value)}};
static const lean_object* l_Array_repr___redArg___closed__4 = (const lean_object*)&l_Array_repr___redArg___closed__4_value;
static const lean_ctor_object l_Array_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_term_x23_x5b___x2c_x5d___closed__17_value)}};
static const lean_object* l_Array_repr___redArg___closed__5 = (const lean_object*)&l_Array_repr___redArg___closed__5_value;
static const lean_string_object l_Array_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___redArg___closed__6 = (const lean_object*)&l_Array_repr___redArg___closed__6_value;
static const lean_ctor_object l_Array_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___redArg___closed__6_value)}};
static const lean_object* l_Array_repr___redArg___closed__7 = (const lean_object*)&l_Array_repr___redArg___closed__7_value;
LEAN_EXPORT lean_object* l_Array_repr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_instRepr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_instRepr(lean_object*, lean_object*);
static lean_object* _init_l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__6(void){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_57_ = ((lean_object*)(l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__5));
v___x_58_ = l_String_toRawSubstring_x27(v___x_57_);
return v___x_58_;
}
}
static lean_object* _init_l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__17(void){
_start:
{
lean_object* v___x_77_; 
v___x_77_ = l_Array_mkArray0___redArg();
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1(lean_object* v_x_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v___x_81_; uint8_t v___x_82_; 
v___x_81_ = ((lean_object*)(l_term_x23_x5b___x2c_x5d___closed__1));
lean_inc(v_x_78_);
v___x_82_ = l_Lean_Syntax_isOfKind(v_x_78_, v___x_81_);
if (v___x_82_ == 0)
{
lean_object* v___x_83_; lean_object* v___x_84_; 
lean_dec(v_x_78_);
v___x_83_ = lean_box(1);
v___x_84_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
lean_ctor_set(v___x_84_, 1, v_a_80_);
return v___x_84_;
}
else
{
lean_object* v_quotContext_85_; lean_object* v_currMacroScope_86_; lean_object* v_ref_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v_quotContext_85_ = lean_ctor_get(v_a_79_, 1);
v_currMacroScope_86_ = lean_ctor_get(v_a_79_, 2);
v_ref_87_ = lean_ctor_get(v_a_79_, 5);
v___x_88_ = lean_unsigned_to_nat(1u);
v___x_89_ = l_Lean_Syntax_getArg(v_x_78_, v___x_88_);
lean_dec(v_x_78_);
v___x_90_ = l_Lean_Syntax_getArgs(v___x_89_);
lean_dec(v___x_89_);
v___x_91_ = 0;
v___x_92_ = l_Lean_SourceInfo_fromRef(v_ref_87_, v___x_91_);
v___x_93_ = ((lean_object*)(l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__4));
v___x_94_ = lean_obj_once(&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__6, &l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__6_once, _init_l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__6);
v___x_95_ = ((lean_object*)(l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__9));
lean_inc(v_currMacroScope_86_);
lean_inc(v_quotContext_85_);
v___x_96_ = l_Lean_addMacroScope(v_quotContext_85_, v___x_95_, v_currMacroScope_86_);
v___x_97_ = ((lean_object*)(l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__11));
lean_inc_n(v___x_92_, 6);
v___x_98_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_98_, 0, v___x_92_);
lean_ctor_set(v___x_98_, 1, v___x_94_);
lean_ctor_set(v___x_98_, 2, v___x_96_);
lean_ctor_set(v___x_98_, 3, v___x_97_);
v___x_99_ = ((lean_object*)(l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__13));
v___x_100_ = ((lean_object*)(l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__15));
v___x_101_ = ((lean_object*)(l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__16));
v___x_102_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_102_, 0, v___x_92_);
lean_ctor_set(v___x_102_, 1, v___x_101_);
v___x_103_ = lean_obj_once(&l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__17, &l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__17_once, _init_l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__17);
v___x_104_ = l_Array_appendCore___redArg(v___x_103_, v___x_90_);
lean_dec_ref(v___x_90_);
v___x_105_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_105_, 0, v___x_92_);
lean_ctor_set(v___x_105_, 1, v___x_99_);
lean_ctor_set(v___x_105_, 2, v___x_104_);
v___x_106_ = ((lean_object*)(l_term_x23_x5b___x2c_x5d___closed__17));
v___x_107_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_107_, 0, v___x_92_);
lean_ctor_set(v___x_107_, 1, v___x_106_);
v___x_108_ = l_Lean_Syntax_node3(v___x_92_, v___x_100_, v___x_102_, v___x_105_, v___x_107_);
v___x_109_ = l_Lean_Syntax_node1(v___x_92_, v___x_99_, v___x_108_);
v___x_110_ = l_Lean_Syntax_node2(v___x_92_, v___x_93_, v___x_98_, v___x_109_);
v___x_111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
lean_ctor_set(v___x_111_, 1, v_a_80_);
return v___x_111_;
}
}
}
LEAN_EXPORT lean_object* l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___boxed(lean_object* v_x_112_, lean_object* v_a_113_, lean_object* v_a_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1(v_x_112_, v_a_113_, v_a_114_);
lean_dec_ref(v_a_113_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__List_toArrayAux_match__1_splitter___redArg(lean_object* v_x_116_, lean_object* v_x_117_, lean_object* v_h__1_118_, lean_object* v_h__2_119_){
_start:
{
if (lean_obj_tag(v_x_116_) == 0)
{
lean_object* v___x_120_; 
lean_dec(v_h__2_119_);
v___x_120_ = lean_apply_1(v_h__1_118_, v_x_117_);
return v___x_120_;
}
else
{
lean_object* v_head_121_; lean_object* v_tail_122_; lean_object* v___x_123_; 
lean_dec(v_h__1_118_);
v_head_121_ = lean_ctor_get(v_x_116_, 0);
lean_inc(v_head_121_);
v_tail_122_ = lean_ctor_get(v_x_116_, 1);
lean_inc(v_tail_122_);
lean_dec_ref_known(v_x_116_, 2);
v___x_123_ = lean_apply_3(v_h__2_119_, v_head_121_, v_tail_122_, v_x_117_);
return v___x_123_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__List_toArrayAux_match__1_splitter(lean_object* v_00_u03b1_124_, lean_object* v_motive_125_, lean_object* v_x_126_, lean_object* v_x_127_, lean_object* v_h__1_128_, lean_object* v_h__2_129_){
_start:
{
if (lean_obj_tag(v_x_126_) == 0)
{
lean_object* v___x_130_; 
lean_dec(v_h__2_129_);
v___x_130_ = lean_apply_1(v_h__1_128_, v_x_127_);
return v___x_130_;
}
else
{
lean_object* v_head_131_; lean_object* v_tail_132_; lean_object* v___x_133_; 
lean_dec(v_h__1_128_);
v_head_131_ = lean_ctor_get(v_x_126_, 0);
lean_inc(v_head_131_);
v_tail_132_ = lean_ctor_get(v_x_126_, 1);
lean_inc(v_tail_132_);
lean_dec_ref_known(v_x_126_, 2);
v___x_133_ = lean_apply_3(v_h__2_129_, v_head_131_, v_tail_132_, v_x_127_);
return v___x_133_;
}
}
}
LEAN_EXPORT lean_object* l_Array_instMembership___redArg(){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = lean_box(0);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Array_instMembership___redArg___boxed(lean_object* v___dummy_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_Array_instMembership___redArg();
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_Array_instMembership(lean_object* v_00_u03b1_138_){
_start:
{
lean_object* v___x_139_; 
v___x_139_ = lean_box(0);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Array_usize___boxed(lean_object* v_00_u03b1_142_, lean_object* v_xs_143_){
_start:
{
size_t v_res_144_; lean_object* v_r_145_; 
v_res_144_ = lean_array_size(v_xs_143_);
lean_dec_ref(v_xs_143_);
v_r_145_ = lean_box_usize(v_res_144_);
return v_r_145_;
}
}
LEAN_EXPORT lean_object* l_Array_uget___boxed(lean_object* v_00_u03b1_150_, lean_object* v_xs_151_, lean_object* v_i_152_, lean_object* v_h_153_){
_start:
{
size_t v_i_boxed_154_; lean_object* v_res_155_; 
v_i_boxed_154_ = lean_unbox_usize(v_i_152_);
lean_dec(v_i_152_);
v_res_155_ = lean_array_uget(v_xs_151_, v_i_boxed_154_);
lean_dec_ref(v_xs_151_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Array_ugetBorrowed___boxed(lean_object* v_00_u03b1_160_, lean_object* v_xs_161_, lean_object* v_i_162_, lean_object* v_h_163_){
_start:
{
size_t v_i_boxed_164_; lean_object* v_res_165_; 
v_i_boxed_164_ = lean_unbox_usize(v_i_162_);
lean_dec(v_i_162_);
v_res_165_ = lean_array_uget_borrowed(v_xs_161_, v_i_boxed_164_);
lean_dec_ref(v_xs_161_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l_Array_uset___boxed(lean_object* v_00_u03b1_171_, lean_object* v_xs_172_, lean_object* v_i_173_, lean_object* v_v_174_, lean_object* v_h_175_){
_start:
{
size_t v_i_boxed_176_; lean_object* v_res_177_; 
v_i_boxed_176_ = lean_unbox_usize(v_i_173_);
lean_dec(v_i_173_);
v_res_177_ = lean_array_uset(v_xs_172_, v_i_boxed_176_, v_v_174_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Array_pop___boxed(lean_object* v_00_u03b1_180_, lean_object* v_xs_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = lean_array_pop(v_xs_181_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_Array_markLinear___boxed(lean_object* v_00_u03b1_185_, lean_object* v_xs_186_){
_start:
{
lean_object* v_res_187_; 
v_res_187_ = lean_array_mark_linear(v_xs_186_);
return v_res_187_;
}
}
LEAN_EXPORT lean_object* l_Array_propagateMark___boxed(lean_object* v_00_u03b1_192_, lean_object* v_00_u03b2_193_, lean_object* v_xs_194_, lean_object* v_ys_195_){
_start:
{
lean_object* v_res_196_; 
v_res_196_ = lean_array_propagate_mark(v_xs_194_, v_ys_195_);
lean_dec_ref(v_xs_194_);
return v_res_196_;
}
}
LEAN_EXPORT lean_object* l_Array_replicate___boxed(lean_object* v_00_u03b1_200_, lean_object* v_n_201_, lean_object* v_v_202_){
_start:
{
lean_object* v_res_203_; 
v_res_203_ = lean_mk_array(v_n_201_, v_v_202_);
return v_res_203_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__9(void){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_223_ = ((lean_object*)(l_Array_swap___auto__1___closed__8));
v___x_224_ = l_Lean_mkAtom(v___x_223_);
return v___x_224_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__10(void){
_start:
{
lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_225_ = lean_obj_once(&l_Array_swap___auto__1___closed__9, &l_Array_swap___auto__1___closed__9_once, _init_l_Array_swap___auto__1___closed__9);
v___x_226_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_227_ = lean_array_push(v___x_226_, v___x_225_);
return v___x_227_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__11(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_228_ = lean_obj_once(&l_Array_swap___auto__1___closed__10, &l_Array_swap___auto__1___closed__10_once, _init_l_Array_swap___auto__1___closed__10);
v___x_229_ = ((lean_object*)(l_Array_swap___auto__1___closed__7));
v___x_230_ = lean_box(2);
v___x_231_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_231_, 0, v___x_230_);
lean_ctor_set(v___x_231_, 1, v___x_229_);
lean_ctor_set(v___x_231_, 2, v___x_228_);
return v___x_231_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__12(void){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_232_ = lean_obj_once(&l_Array_swap___auto__1___closed__11, &l_Array_swap___auto__1___closed__11_once, _init_l_Array_swap___auto__1___closed__11);
v___x_233_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_234_ = lean_array_push(v___x_233_, v___x_232_);
return v___x_234_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__13(void){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_235_ = lean_obj_once(&l_Array_swap___auto__1___closed__12, &l_Array_swap___auto__1___closed__12_once, _init_l_Array_swap___auto__1___closed__12);
v___x_236_ = ((lean_object*)(l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__13));
v___x_237_ = lean_box(2);
v___x_238_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
lean_ctor_set(v___x_238_, 1, v___x_236_);
lean_ctor_set(v___x_238_, 2, v___x_235_);
return v___x_238_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__14(void){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_239_ = lean_obj_once(&l_Array_swap___auto__1___closed__13, &l_Array_swap___auto__1___closed__13_once, _init_l_Array_swap___auto__1___closed__13);
v___x_240_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_241_ = lean_array_push(v___x_240_, v___x_239_);
return v___x_241_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__15(void){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_242_ = lean_obj_once(&l_Array_swap___auto__1___closed__14, &l_Array_swap___auto__1___closed__14_once, _init_l_Array_swap___auto__1___closed__14);
v___x_243_ = ((lean_object*)(l_Array_swap___auto__1___closed__5));
v___x_244_ = lean_box(2);
v___x_245_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
lean_ctor_set(v___x_245_, 1, v___x_243_);
lean_ctor_set(v___x_245_, 2, v___x_242_);
return v___x_245_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__16(void){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_246_ = lean_obj_once(&l_Array_swap___auto__1___closed__15, &l_Array_swap___auto__1___closed__15_once, _init_l_Array_swap___auto__1___closed__15);
v___x_247_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_248_ = lean_array_push(v___x_247_, v___x_246_);
return v___x_248_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__17(void){
_start:
{
lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_249_ = lean_obj_once(&l_Array_swap___auto__1___closed__16, &l_Array_swap___auto__1___closed__16_once, _init_l_Array_swap___auto__1___closed__16);
v___x_250_ = ((lean_object*)(l_Array_swap___auto__1___closed__2));
v___x_251_ = lean_box(2);
v___x_252_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_252_, 0, v___x_251_);
lean_ctor_set(v___x_252_, 1, v___x_250_);
lean_ctor_set(v___x_252_, 2, v___x_249_);
return v___x_252_;
}
}
static lean_object* _init_l_Array_swap___auto__1(void){
_start:
{
lean_object* v___x_253_; 
v___x_253_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_253_;
}
}
static lean_object* _init_l_Array_swap___auto__3(void){
_start:
{
lean_object* v___x_254_; 
v___x_254_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l_Array_swap___boxed(lean_object* v_00_u03b1_261_, lean_object* v_xs_262_, lean_object* v_i_263_, lean_object* v_j_264_, lean_object* v_hi_265_, lean_object* v_hj_266_){
_start:
{
lean_object* v_res_267_; 
v_res_267_ = lean_array_fswap(v_xs_262_, v_i_263_, v_j_264_);
lean_dec(v_j_264_);
lean_dec(v_i_263_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_Array_swapIfInBounds___boxed(lean_object* v_00_u03b1_272_, lean_object* v_xs_273_, lean_object* v_i_274_, lean_object* v_j_275_){
_start:
{
lean_object* v_res_276_; 
v_res_276_ = lean_array_swap(v_xs_273_, v_i_274_, v_j_275_);
lean_dec(v_j_275_);
lean_dec(v_i_274_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0(lean_object* v_xs_277_, size_t v_i_278_, lean_object* v_h_279_){
_start:
{
lean_object* v___x_280_; 
v___x_280_ = lean_array_uget_borrowed(v_xs_277_, v_i_278_);
lean_inc(v___x_280_);
return v___x_280_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0___boxed(lean_object* v_xs_281_, lean_object* v_i_282_, lean_object* v_h_283_){
_start:
{
size_t v_i_boxed_284_; lean_object* v_res_285_; 
v_i_boxed_284_ = lean_unbox_usize(v_i_282_);
lean_dec(v_i_282_);
v_res_285_ = l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0(v_xs_281_, v_i_boxed_284_, v_h_283_);
lean_dec_ref(v_xs_281_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg(){
_start:
{
lean_object* v___f_288_; 
v___f_288_ = ((lean_object*)(l_Array_instGetElemUSizeLtNatToNatSize___redArg___closed__0));
return v___f_288_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___boxed(lean_object* v___dummy_289_){
_start:
{
lean_object* v_res_290_; 
v_res_290_ = l_Array_instGetElemUSizeLtNatToNatSize___redArg();
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize(lean_object* v_00_u03b1_291_){
_start:
{
lean_object* v___f_292_; 
v___f_292_ = ((lean_object*)(l_Array_instGetElemUSizeLtNatToNatSize___redArg___closed__0));
return v___f_292_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_296_; 
v___x_296_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection___redArg___boxed(lean_object* v___dummy_297_){
_start:
{
lean_object* v_res_298_; 
v_res_298_ = l_Array_instEmptyCollection___redArg();
return v_res_298_;
}
}
static lean_object* _init_l_Array_instEmptyCollection___closed__0(void){
_start:
{
lean_object* v___x_299_; 
v___x_299_ = l_Array_instEmptyCollection___redArg();
return v___x_299_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection(lean_object* v_00_u03b1_300_){
_start:
{
lean_object* v___x_301_; 
v___x_301_ = lean_obj_once(&l_Array_instEmptyCollection___closed__0, &l_Array_instEmptyCollection___closed__0_once, _init_l_Array_instEmptyCollection___closed__0);
return v___x_301_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited___redArg(){
_start:
{
lean_object* v___x_303_; 
v___x_303_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited___redArg___boxed(lean_object* v___dummy_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l_Array_instInhabited___redArg();
return v_res_305_;
}
}
static lean_object* _init_l_Array_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_306_; 
v___x_306_ = l_Array_instInhabited___redArg();
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited(lean_object* v_00_u03b1_307_){
_start:
{
lean_object* v___x_308_; 
v___x_308_ = lean_obj_once(&l_Array_instInhabited___closed__0, &l_Array_instInhabited___closed__0_once, _init_l_Array_instInhabited___closed__0);
return v___x_308_;
}
}
LEAN_EXPORT uint8_t l_Array_isEmpty___redArg(lean_object* v_xs_309_){
_start:
{
lean_object* v___x_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_310_ = lean_array_get_size(v_xs_309_);
v___x_311_ = lean_unsigned_to_nat(0u);
v___x_312_ = lean_nat_dec_eq(v___x_310_, v___x_311_);
return v___x_312_;
}
}
LEAN_EXPORT lean_object* l_Array_isEmpty___redArg___boxed(lean_object* v_xs_313_){
_start:
{
uint8_t v_res_314_; lean_object* v_r_315_; 
v_res_314_ = l_Array_isEmpty___redArg(v_xs_313_);
lean_dec_ref(v_xs_313_);
v_r_315_ = lean_box(v_res_314_);
return v_r_315_;
}
}
LEAN_EXPORT uint8_t l_Array_isEmpty(lean_object* v_00_u03b1_316_, lean_object* v_xs_317_){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_318_ = lean_array_get_size(v_xs_317_);
v___x_319_ = lean_unsigned_to_nat(0u);
v___x_320_ = lean_nat_dec_eq(v___x_318_, v___x_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Array_isEmpty___boxed(lean_object* v_00_u03b1_321_, lean_object* v_xs_322_){
_start:
{
uint8_t v_res_323_; lean_object* v_r_324_; 
v_res_323_ = l_Array_isEmpty(v_00_u03b1_321_, v_xs_322_);
lean_dec_ref(v_xs_322_);
v_r_324_ = lean_box(v_res_323_);
return v_r_324_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___redArg(lean_object* v_xs_325_, lean_object* v_ys_326_, lean_object* v_p_327_, lean_object* v_x_328_){
_start:
{
lean_object* v_zero_329_; uint8_t v_isZero_330_; 
v_zero_329_ = lean_unsigned_to_nat(0u);
v_isZero_330_ = lean_nat_dec_eq(v_x_328_, v_zero_329_);
if (v_isZero_330_ == 1)
{
lean_dec(v_x_328_);
lean_dec_ref(v_p_327_);
return v_isZero_330_;
}
else
{
lean_object* v_one_331_; lean_object* v_n_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v___x_336_; 
v_one_331_ = lean_unsigned_to_nat(1u);
v_n_332_ = lean_nat_sub(v_x_328_, v_one_331_);
lean_dec(v_x_328_);
v___x_333_ = lean_array_fget_borrowed(v_xs_325_, v_n_332_);
v___x_334_ = lean_array_fget_borrowed(v_ys_326_, v_n_332_);
lean_inc_ref(v_p_327_);
lean_inc(v___x_334_);
lean_inc(v___x_333_);
v___x_335_ = lean_apply_2(v_p_327_, v___x_333_, v___x_334_);
v___x_336_ = lean_unbox(v___x_335_);
if (v___x_336_ == 0)
{
uint8_t v___x_337_; 
lean_dec(v_n_332_);
lean_dec_ref(v_p_327_);
v___x_337_ = lean_unbox(v___x_335_);
return v___x_337_;
}
else
{
v_x_328_ = v_n_332_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___redArg___boxed(lean_object* v_xs_339_, lean_object* v_ys_340_, lean_object* v_p_341_, lean_object* v_x_342_){
_start:
{
uint8_t v_res_343_; lean_object* v_r_344_; 
v_res_343_ = l_Array_isEqvAux___redArg(v_xs_339_, v_ys_340_, v_p_341_, v_x_342_);
lean_dec_ref(v_ys_340_);
lean_dec_ref(v_xs_339_);
v_r_344_ = lean_box(v_res_343_);
return v_r_344_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux(lean_object* v_00_u03b1_345_, lean_object* v_xs_346_, lean_object* v_ys_347_, lean_object* v_hsz_348_, lean_object* v_p_349_, lean_object* v_x_350_, lean_object* v_x_351_){
_start:
{
uint8_t v___x_352_; 
v___x_352_ = l_Array_isEqvAux___redArg(v_xs_346_, v_ys_347_, v_p_349_, v_x_350_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___boxed(lean_object* v_00_u03b1_353_, lean_object* v_xs_354_, lean_object* v_ys_355_, lean_object* v_hsz_356_, lean_object* v_p_357_, lean_object* v_x_358_, lean_object* v_x_359_){
_start:
{
uint8_t v_res_360_; lean_object* v_r_361_; 
v_res_360_ = l_Array_isEqvAux(v_00_u03b1_353_, v_xs_354_, v_ys_355_, v_hsz_356_, v_p_357_, v_x_358_, v_x_359_);
lean_dec_ref(v_ys_355_);
lean_dec_ref(v_xs_354_);
v_r_361_ = lean_box(v_res_360_);
return v_r_361_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqv___redArg(lean_object* v_xs_362_, lean_object* v_ys_363_, lean_object* v_p_364_){
_start:
{
lean_object* v___x_365_; lean_object* v___x_366_; uint8_t v___x_367_; 
v___x_365_ = lean_array_get_size(v_xs_362_);
v___x_366_ = lean_array_get_size(v_ys_363_);
v___x_367_ = lean_nat_dec_eq(v___x_365_, v___x_366_);
if (v___x_367_ == 0)
{
lean_dec_ref(v_p_364_);
return v___x_367_;
}
else
{
uint8_t v___x_368_; 
v___x_368_ = l_Array_isEqvAux___redArg(v_xs_362_, v_ys_363_, v_p_364_, v___x_365_);
return v___x_368_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqv___redArg___boxed(lean_object* v_xs_369_, lean_object* v_ys_370_, lean_object* v_p_371_){
_start:
{
uint8_t v_res_372_; lean_object* v_r_373_; 
v_res_372_ = l_Array_isEqv___redArg(v_xs_369_, v_ys_370_, v_p_371_);
lean_dec_ref(v_ys_370_);
lean_dec_ref(v_xs_369_);
v_r_373_ = lean_box(v_res_372_);
return v_r_373_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqv(lean_object* v_00_u03b1_374_, lean_object* v_xs_375_, lean_object* v_ys_376_, lean_object* v_p_377_){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; uint8_t v___x_380_; 
v___x_378_ = lean_array_get_size(v_xs_375_);
v___x_379_ = lean_array_get_size(v_ys_376_);
v___x_380_ = lean_nat_dec_eq(v___x_378_, v___x_379_);
if (v___x_380_ == 0)
{
lean_dec_ref(v_p_377_);
return v___x_380_;
}
else
{
uint8_t v___x_381_; 
v___x_381_ = l_Array_isEqvAux___redArg(v_xs_375_, v_ys_376_, v_p_377_, v___x_378_);
return v___x_381_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqv___boxed(lean_object* v_00_u03b1_382_, lean_object* v_xs_383_, lean_object* v_ys_384_, lean_object* v_p_385_){
_start:
{
uint8_t v_res_386_; lean_object* v_r_387_; 
v_res_386_ = l_Array_isEqv(v_00_u03b1_382_, v_xs_383_, v_ys_384_, v_p_385_);
lean_dec_ref(v_ys_384_);
lean_dec_ref(v_xs_383_);
v_r_387_ = lean_box(v_res_386_);
return v_r_387_;
}
}
LEAN_EXPORT uint8_t l_Array_instBEq___redArg___lam__0(lean_object* v_inst_388_, lean_object* v_xs_389_, lean_object* v_ys_390_){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; uint8_t v___x_393_; 
v___x_391_ = lean_array_get_size(v_xs_389_);
v___x_392_ = lean_array_get_size(v_ys_390_);
v___x_393_ = lean_nat_dec_eq(v___x_391_, v___x_392_);
if (v___x_393_ == 0)
{
lean_dec_ref(v_inst_388_);
return v___x_393_;
}
else
{
uint8_t v___x_394_; 
v___x_394_ = l_Array_isEqvAux___redArg(v_xs_389_, v_ys_390_, v_inst_388_, v___x_391_);
return v___x_394_;
}
}
}
LEAN_EXPORT lean_object* l_Array_instBEq___redArg___lam__0___boxed(lean_object* v_inst_395_, lean_object* v_xs_396_, lean_object* v_ys_397_){
_start:
{
uint8_t v_res_398_; lean_object* v_r_399_; 
v_res_398_ = l_Array_instBEq___redArg___lam__0(v_inst_395_, v_xs_396_, v_ys_397_);
lean_dec_ref(v_ys_397_);
lean_dec_ref(v_xs_396_);
v_r_399_ = lean_box(v_res_398_);
return v_r_399_;
}
}
LEAN_EXPORT lean_object* l_Array_instBEq___redArg(lean_object* v_inst_400_){
_start:
{
lean_object* v___f_401_; 
v___f_401_ = lean_alloc_closure((void*)(l_Array_instBEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_401_, 0, v_inst_400_);
return v___f_401_;
}
}
LEAN_EXPORT lean_object* l_Array_instBEq(lean_object* v_00_u03b1_402_, lean_object* v_inst_403_){
_start:
{
lean_object* v___f_404_; 
v___f_404_ = lean_alloc_closure((void*)(l_Array_instBEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_404_, 0, v_inst_403_);
return v___f_404_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___redArg(lean_object* v_n_405_, lean_object* v_f_406_, lean_object* v_acc_407_, lean_object* v_i_408_){
_start:
{
lean_object* v_zero_409_; uint8_t v_isZero_410_; 
v_zero_409_ = lean_unsigned_to_nat(0u);
v_isZero_410_ = lean_nat_dec_eq(v_i_408_, v_zero_409_);
if (v_isZero_410_ == 1)
{
lean_dec(v_i_408_);
lean_dec(v_f_406_);
return v_acc_407_;
}
else
{
lean_object* v_one_411_; lean_object* v_n_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v_one_411_ = lean_unsigned_to_nat(1u);
v_n_412_ = lean_nat_sub(v_i_408_, v_one_411_);
lean_dec(v_i_408_);
v___x_413_ = lean_nat_sub(v_n_405_, v_n_412_);
v___x_414_ = lean_nat_sub(v___x_413_, v_one_411_);
lean_dec(v___x_413_);
lean_inc(v_f_406_);
v___x_415_ = lean_apply_1(v_f_406_, v___x_414_);
v___x_416_ = lean_array_push(v_acc_407_, v___x_415_);
v_acc_407_ = v___x_416_;
v_i_408_ = v_n_412_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___redArg___boxed(lean_object* v_n_418_, lean_object* v_f_419_, lean_object* v_acc_420_, lean_object* v_i_421_){
_start:
{
lean_object* v_res_422_; 
v_res_422_ = l_Array_ofFn_go___redArg(v_n_418_, v_f_419_, v_acc_420_, v_i_421_);
lean_dec(v_n_418_);
return v_res_422_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go(lean_object* v_00_u03b1_423_, lean_object* v_n_424_, lean_object* v_f_425_, lean_object* v_acc_426_, lean_object* v_i_427_, lean_object* v_a_428_){
_start:
{
lean_object* v___x_429_; 
v___x_429_ = l_Array_ofFn_go___redArg(v_n_424_, v_f_425_, v_acc_426_, v_i_427_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___boxed(lean_object* v_00_u03b1_430_, lean_object* v_n_431_, lean_object* v_f_432_, lean_object* v_acc_433_, lean_object* v_i_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Array_ofFn_go(v_00_u03b1_430_, v_n_431_, v_f_432_, v_acc_433_, v_i_434_, v_a_435_);
lean_dec(v_n_431_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn___redArg(lean_object* v_n_437_, lean_object* v_f_438_){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_439_ = lean_mk_empty_array_with_capacity(v_n_437_);
lean_inc(v_n_437_);
v___x_440_ = l_Array_ofFn_go___redArg(v_n_437_, v_f_438_, v___x_439_, v_n_437_);
lean_dec(v_n_437_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn(lean_object* v_00_u03b1_441_, lean_object* v_n_442_, lean_object* v_f_443_){
_start:
{
lean_object* v___x_444_; 
v___x_444_ = l_Array_ofFn___redArg(v_n_442_, v_f_443_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_Array_range___lam__0(lean_object* v_i_445_){
_start:
{
lean_inc(v_i_445_);
return v_i_445_;
}
}
LEAN_EXPORT lean_object* l_Array_range___lam__0___boxed(lean_object* v_i_446_){
_start:
{
lean_object* v_res_447_; 
v_res_447_ = l_Array_range___lam__0(v_i_446_);
lean_dec(v_i_446_);
return v_res_447_;
}
}
LEAN_EXPORT lean_object* l_Array_range(lean_object* v_n_449_){
_start:
{
lean_object* v___f_450_; lean_object* v___x_451_; 
v___f_450_ = ((lean_object*)(l_Array_range___closed__0));
v___x_451_ = l_Array_ofFn___redArg(v_n_449_, v___f_450_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27___lam__0(lean_object* v_step_452_, lean_object* v_start_453_, lean_object* v_i_454_){
_start:
{
lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_455_ = lean_nat_mul(v_step_452_, v_i_454_);
v___x_456_ = lean_nat_add(v_start_453_, v___x_455_);
lean_dec(v___x_455_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27___lam__0___boxed(lean_object* v_step_457_, lean_object* v_start_458_, lean_object* v_i_459_){
_start:
{
lean_object* v_res_460_; 
v_res_460_ = l_Array_range_x27___lam__0(v_step_457_, v_start_458_, v_i_459_);
lean_dec(v_i_459_);
lean_dec(v_start_458_);
lean_dec(v_step_457_);
return v_res_460_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27(lean_object* v_start_461_, lean_object* v_size_462_, lean_object* v_step_463_){
_start:
{
lean_object* v___f_464_; lean_object* v___x_465_; 
v___f_464_ = lean_alloc_closure((void*)(l_Array_range_x27___lam__0___boxed), 3, 2);
lean_closure_set(v___f_464_, 0, v_step_463_);
lean_closure_set(v___f_464_, 1, v_start_461_);
v___x_465_ = l_Array_ofFn___redArg(v_size_462_, v___f_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Array_singleton___redArg(lean_object* v_v_466_){
_start:
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_467_ = lean_unsigned_to_nat(1u);
v___x_468_ = lean_mk_empty_array_with_capacity(v___x_467_);
v___x_469_ = lean_array_push(v___x_468_, v_v_466_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_Array_singleton(lean_object* v_00_u03b1_470_, lean_object* v_v_471_){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_472_ = lean_unsigned_to_nat(1u);
v___x_473_ = lean_mk_empty_array_with_capacity(v___x_472_);
v___x_474_ = lean_array_push(v___x_473_, v_v_471_);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___redArg(lean_object* v_inst_475_, lean_object* v_xs_476_){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_477_ = lean_array_get_size(v_xs_476_);
v___x_478_ = lean_unsigned_to_nat(1u);
v___x_479_ = lean_nat_sub(v___x_477_, v___x_478_);
v___x_480_ = lean_array_get_borrowed(v_inst_475_, v_xs_476_, v___x_479_);
lean_dec(v___x_479_);
lean_inc(v___x_480_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___redArg___boxed(lean_object* v_inst_481_, lean_object* v_xs_482_){
_start:
{
lean_object* v_res_483_; 
v_res_483_ = l_Array_back_x21___redArg(v_inst_481_, v_xs_482_);
lean_dec_ref(v_xs_482_);
lean_dec(v_inst_481_);
return v_res_483_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21(lean_object* v_00_u03b1_484_, lean_object* v_inst_485_, lean_object* v_xs_486_){
_start:
{
lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_487_ = lean_array_get_size(v_xs_486_);
v___x_488_ = lean_unsigned_to_nat(1u);
v___x_489_ = lean_nat_sub(v___x_487_, v___x_488_);
v___x_490_ = lean_array_get_borrowed(v_inst_485_, v_xs_486_, v___x_489_);
lean_dec(v___x_489_);
lean_inc(v___x_490_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___boxed(lean_object* v_00_u03b1_491_, lean_object* v_inst_492_, lean_object* v_xs_493_){
_start:
{
lean_object* v_res_494_; 
v_res_494_ = l_Array_back_x21(v_00_u03b1_491_, v_inst_492_, v_xs_493_);
lean_dec_ref(v_xs_493_);
lean_dec(v_inst_492_);
return v_res_494_;
}
}
static lean_object* _init_l_Array_back___auto__1(void){
_start:
{
lean_object* v___x_495_; 
v___x_495_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_Array_back___redArg(lean_object* v_xs_496_){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_497_ = lean_array_get_size(v_xs_496_);
v___x_498_ = lean_unsigned_to_nat(1u);
v___x_499_ = lean_nat_sub(v___x_497_, v___x_498_);
v___x_500_ = lean_array_fget_borrowed(v_xs_496_, v___x_499_);
lean_dec(v___x_499_);
lean_inc(v___x_500_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_Array_back___redArg___boxed(lean_object* v_xs_501_){
_start:
{
lean_object* v_res_502_; 
v_res_502_ = l_Array_back___redArg(v_xs_501_);
lean_dec_ref(v_xs_501_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l_Array_back(lean_object* v_00_u03b1_503_, lean_object* v_xs_504_, lean_object* v_h_505_){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_506_ = lean_array_get_size(v_xs_504_);
v___x_507_ = lean_unsigned_to_nat(1u);
v___x_508_ = lean_nat_sub(v___x_506_, v___x_507_);
v___x_509_ = lean_array_fget_borrowed(v_xs_504_, v___x_508_);
lean_dec(v___x_508_);
lean_inc(v___x_509_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l_Array_back___boxed(lean_object* v_00_u03b1_510_, lean_object* v_xs_511_, lean_object* v_h_512_){
_start:
{
lean_object* v_res_513_; 
v_res_513_ = l_Array_back(v_00_u03b1_510_, v_xs_511_, v_h_512_);
lean_dec_ref(v_xs_511_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___redArg(lean_object* v_xs_514_){
_start:
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; uint8_t v___x_518_; 
v___x_515_ = lean_array_get_size(v_xs_514_);
v___x_516_ = lean_unsigned_to_nat(1u);
v___x_517_ = lean_nat_sub(v___x_515_, v___x_516_);
v___x_518_ = lean_nat_dec_lt(v___x_517_, v___x_515_);
if (v___x_518_ == 0)
{
lean_object* v___x_519_; 
lean_dec(v___x_517_);
v___x_519_ = lean_box(0);
return v___x_519_;
}
else
{
lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_520_ = lean_array_fget_borrowed(v_xs_514_, v___x_517_);
lean_dec(v___x_517_);
lean_inc(v___x_520_);
v___x_521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_521_, 0, v___x_520_);
return v___x_521_;
}
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___redArg___boxed(lean_object* v_xs_522_){
_start:
{
lean_object* v_res_523_; 
v_res_523_ = l_Array_back_x3f___redArg(v_xs_522_);
lean_dec_ref(v_xs_522_);
return v_res_523_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f(lean_object* v_00_u03b1_524_, lean_object* v_xs_525_){
_start:
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; uint8_t v___x_529_; 
v___x_526_ = lean_array_get_size(v_xs_525_);
v___x_527_ = lean_unsigned_to_nat(1u);
v___x_528_ = lean_nat_sub(v___x_526_, v___x_527_);
v___x_529_ = lean_nat_dec_lt(v___x_528_, v___x_526_);
if (v___x_529_ == 0)
{
lean_object* v___x_530_; 
lean_dec(v___x_528_);
v___x_530_ = lean_box(0);
return v___x_530_;
}
else
{
lean_object* v___x_531_; lean_object* v___x_532_; 
v___x_531_ = lean_array_fget_borrowed(v_xs_525_, v___x_528_);
lean_dec(v___x_528_);
lean_inc(v___x_531_);
v___x_532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_532_, 0, v___x_531_);
return v___x_532_;
}
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___boxed(lean_object* v_00_u03b1_533_, lean_object* v_xs_534_){
_start:
{
lean_object* v_res_535_; 
v_res_535_ = l_Array_back_x3f(v_00_u03b1_533_, v_xs_534_);
lean_dec_ref(v_xs_534_);
return v_res_535_;
}
}
static lean_object* _init_l_Array_swapAt___auto__1(void){
_start:
{
lean_object* v___x_536_; 
v___x_536_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___redArg(lean_object* v_xs_537_, lean_object* v_i_538_, lean_object* v_v_539_){
_start:
{
lean_object* v_e_540_; lean_object* v_xs_x27_541_; lean_object* v___x_542_; 
v_e_540_ = lean_array_fget(v_xs_537_, v_i_538_);
v_xs_x27_541_ = lean_array_fset(v_xs_537_, v_i_538_, v_v_539_);
v___x_542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_542_, 0, v_e_540_);
lean_ctor_set(v___x_542_, 1, v_xs_x27_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___redArg___boxed(lean_object* v_xs_543_, lean_object* v_i_544_, lean_object* v_v_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l_Array_swapAt___redArg(v_xs_543_, v_i_544_, v_v_545_);
lean_dec(v_i_544_);
return v_res_546_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt(lean_object* v_00_u03b1_547_, lean_object* v_xs_548_, lean_object* v_i_549_, lean_object* v_v_550_, lean_object* v_hi_551_){
_start:
{
lean_object* v_e_552_; lean_object* v_xs_x27_553_; lean_object* v___x_554_; 
v_e_552_ = lean_array_fget(v_xs_548_, v_i_549_);
v_xs_x27_553_ = lean_array_fset(v_xs_548_, v_i_549_, v_v_550_);
v___x_554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_554_, 0, v_e_552_);
lean_ctor_set(v___x_554_, 1, v_xs_x27_553_);
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___boxed(lean_object* v_00_u03b1_555_, lean_object* v_xs_556_, lean_object* v_i_557_, lean_object* v_v_558_, lean_object* v_hi_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l_Array_swapAt(v_00_u03b1_555_, v_xs_556_, v_i_557_, v_v_558_, v_hi_559_);
lean_dec(v_i_557_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg(lean_object* v_xs_565_, lean_object* v_i_566_, lean_object* v_v_567_){
_start:
{
lean_object* v___x_568_; uint8_t v___x_569_; 
v___x_568_ = lean_array_get_size(v_xs_565_);
v___x_569_ = lean_nat_dec_lt(v_i_566_, v___x_568_);
if (v___x_569_ == 0)
{
lean_object* v_this_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
v_this_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_570_, 0, v_v_567_);
lean_ctor_set(v_this_570_, 1, v_xs_565_);
v___x_571_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_572_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__1));
v___x_573_ = lean_unsigned_to_nat(463u);
v___x_574_ = lean_unsigned_to_nat(4u);
v___x_575_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__2));
v___x_576_ = l_Nat_reprFast(v_i_566_);
v___x_577_ = lean_string_append(v___x_575_, v___x_576_);
lean_dec_ref(v___x_576_);
v___x_578_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__3));
v___x_579_ = lean_string_append(v___x_577_, v___x_578_);
v___x_580_ = l_mkPanicMessageWithDecl(v___x_571_, v___x_572_, v___x_573_, v___x_574_, v___x_579_);
lean_dec_ref(v___x_579_);
v___x_581_ = l_panic___redArg(v_this_570_, v___x_580_);
lean_dec_ref_known(v_this_570_, 2);
return v___x_581_;
}
else
{
lean_object* v_e_582_; lean_object* v_xs_x27_583_; lean_object* v___x_584_; 
v_e_582_ = lean_array_fget(v_xs_565_, v_i_566_);
v_xs_x27_583_ = lean_array_fset(v_xs_565_, v_i_566_, v_v_567_);
v___x_584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_584_, 0, v_e_582_);
lean_ctor_set(v___x_584_, 1, v_xs_x27_583_);
return v___x_584_;
}
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg___boxed(lean_object* v_xs_585_, lean_object* v_i_586_, lean_object* v_v_587_){
_start:
{
lean_object* v_res_588_; 
v_res_588_ = l_Array_swapAt_x21___redArg(v_xs_585_, v_i_586_, v_v_587_);
lean_dec(v_i_586_);
return v_res_588_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21(lean_object* v_00_u03b1_589_, lean_object* v_xs_590_, lean_object* v_i_591_, lean_object* v_v_592_){
_start:
{
lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_593_ = lean_array_get_size(v_xs_590_);
v___x_594_ = lean_nat_dec_lt(v_i_591_, v___x_593_);
if (v___x_594_ == 0)
{
lean_object* v_this_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v_this_595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_595_, 0, v_v_592_);
lean_ctor_set(v_this_595_, 1, v_xs_590_);
v___x_596_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_597_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__1));
v___x_598_ = lean_unsigned_to_nat(463u);
v___x_599_ = lean_unsigned_to_nat(4u);
v___x_600_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__2));
v___x_601_ = l_Nat_reprFast(v_i_591_);
v___x_602_ = lean_string_append(v___x_600_, v___x_601_);
lean_dec_ref(v___x_601_);
v___x_603_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__3));
v___x_604_ = lean_string_append(v___x_602_, v___x_603_);
v___x_605_ = l_mkPanicMessageWithDecl(v___x_596_, v___x_597_, v___x_598_, v___x_599_, v___x_604_);
lean_dec_ref(v___x_604_);
v___x_606_ = l_panic___redArg(v_this_595_, v___x_605_);
lean_dec_ref_known(v_this_595_, 2);
return v___x_606_;
}
else
{
lean_object* v_e_607_; lean_object* v_xs_x27_608_; lean_object* v___x_609_; 
v_e_607_ = lean_array_fget(v_xs_590_, v_i_591_);
v_xs_x27_608_ = lean_array_fset(v_xs_590_, v_i_591_, v_v_592_);
v___x_609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_609_, 0, v_e_607_);
lean_ctor_set(v___x_609_, 1, v_xs_x27_608_);
return v___x_609_;
}
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___boxed(lean_object* v_00_u03b1_610_, lean_object* v_xs_611_, lean_object* v_i_612_, lean_object* v_v_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_Array_swapAt_x21(v_00_u03b1_610_, v_xs_611_, v_i_612_, v_v_613_);
lean_dec(v_i_612_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(lean_object* v_x_615_, lean_object* v_x_616_){
_start:
{
lean_object* v_zero_617_; uint8_t v_isZero_618_; 
v_zero_617_ = lean_unsigned_to_nat(0u);
v_isZero_618_ = lean_nat_dec_eq(v_x_615_, v_zero_617_);
if (v_isZero_618_ == 1)
{
lean_dec(v_x_615_);
return v_x_616_;
}
else
{
lean_object* v_one_619_; lean_object* v_n_620_; lean_object* v___x_621_; 
v_one_619_ = lean_unsigned_to_nat(1u);
v_n_620_ = lean_nat_sub(v_x_615_, v_one_619_);
lean_dec(v_x_615_);
v___x_621_ = lean_array_pop(v_x_616_);
v_x_615_ = v_n_620_;
v_x_616_ = v___x_621_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop(lean_object* v_00_u03b1_623_, lean_object* v_x_624_, lean_object* v_x_625_){
_start:
{
lean_object* v___x_626_; 
v___x_626_ = l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(v_x_624_, v_x_625_);
return v___x_626_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___redArg(lean_object* v_xs_627_, lean_object* v_n_628_){
_start:
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_629_ = lean_array_get_size(v_xs_627_);
v___x_630_ = lean_nat_sub(v___x_629_, v_n_628_);
v___x_631_ = l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(v___x_630_, v_xs_627_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___redArg___boxed(lean_object* v_xs_632_, lean_object* v_n_633_){
_start:
{
lean_object* v_res_634_; 
v_res_634_ = l_Array_shrink___redArg(v_xs_632_, v_n_633_);
lean_dec(v_n_633_);
return v_res_634_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink(lean_object* v_00_u03b1_635_, lean_object* v_xs_636_, lean_object* v_n_637_){
_start:
{
lean_object* v___x_638_; 
v___x_638_ = l_Array_shrink___redArg(v_xs_636_, v_n_637_);
return v___x_638_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___boxed(lean_object* v_00_u03b1_639_, lean_object* v_xs_640_, lean_object* v_n_641_){
_start:
{
lean_object* v_res_642_; 
v_res_642_ = l_Array_shrink(v_00_u03b1_639_, v_xs_640_, v_n_641_);
lean_dec(v_n_641_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l_Array_take___redArg(lean_object* v_xs_643_, lean_object* v_i_644_){
_start:
{
lean_object* v___x_645_; lean_object* v___x_646_; 
v___x_645_ = lean_unsigned_to_nat(0u);
v___x_646_ = l_Array_extract___redArg(v_xs_643_, v___x_645_, v_i_644_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_Array_take___redArg___boxed(lean_object* v_xs_647_, lean_object* v_i_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l_Array_take___redArg(v_xs_647_, v_i_648_);
lean_dec_ref(v_xs_647_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_Array_take(lean_object* v_00_u03b1_650_, lean_object* v_xs_651_, lean_object* v_i_652_){
_start:
{
lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_653_ = lean_unsigned_to_nat(0u);
v___x_654_ = l_Array_extract___redArg(v_xs_651_, v___x_653_, v_i_652_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l_Array_take___boxed(lean_object* v_00_u03b1_655_, lean_object* v_xs_656_, lean_object* v_i_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l_Array_take(v_00_u03b1_655_, v_xs_656_, v_i_657_);
lean_dec_ref(v_xs_656_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___redArg(lean_object* v_xs_659_, lean_object* v_i_660_){
_start:
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = lean_array_get_size(v_xs_659_);
v___x_662_ = l_Array_extract___redArg(v_xs_659_, v_i_660_, v___x_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___redArg___boxed(lean_object* v_xs_663_, lean_object* v_i_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l_Array_drop___redArg(v_xs_663_, v_i_664_);
lean_dec_ref(v_xs_663_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Array_drop(lean_object* v_00_u03b1_666_, lean_object* v_xs_667_, lean_object* v_i_668_){
_start:
{
lean_object* v___x_669_; lean_object* v___x_670_; 
v___x_669_ = lean_array_get_size(v_xs_667_);
v___x_670_ = l_Array_extract___redArg(v_xs_667_, v_i_668_, v___x_669_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___boxed(lean_object* v_00_u03b1_671_, lean_object* v_xs_672_, lean_object* v_i_673_){
_start:
{
lean_object* v_res_674_; 
v_res_674_ = l_Array_drop(v_00_u03b1_671_, v_xs_672_, v_i_673_);
lean_dec_ref(v_xs_672_);
return v_res_674_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0(lean_object* v_xs_x27_675_, lean_object* v_i_676_, lean_object* v_toPure_677_, lean_object* v_v_678_){
_start:
{
lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_679_ = lean_array_fset(v_xs_x27_675_, v_i_676_, v_v_678_);
v___x_680_ = lean_apply_2(v_toPure_677_, lean_box(0), v___x_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0___boxed(lean_object* v_xs_x27_681_, lean_object* v_i_682_, lean_object* v_toPure_683_, lean_object* v_v_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l_Array_modifyMUnsafe___redArg___lam__0(v_xs_x27_681_, v_i_682_, v_toPure_683_, v_v_684_);
lean_dec(v_i_682_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg(lean_object* v_inst_686_, lean_object* v_xs_687_, lean_object* v_i_688_, lean_object* v_f_689_){
_start:
{
lean_object* v_toApplicative_690_; lean_object* v_toBind_691_; lean_object* v_toPure_692_; lean_object* v___x_693_; uint8_t v___x_694_; 
v_toApplicative_690_ = lean_ctor_get(v_inst_686_, 0);
lean_inc_ref(v_toApplicative_690_);
v_toBind_691_ = lean_ctor_get(v_inst_686_, 1);
lean_inc(v_toBind_691_);
lean_dec_ref(v_inst_686_);
v_toPure_692_ = lean_ctor_get(v_toApplicative_690_, 1);
lean_inc(v_toPure_692_);
lean_dec_ref(v_toApplicative_690_);
v___x_693_ = lean_array_get_size(v_xs_687_);
v___x_694_ = lean_nat_dec_lt(v_i_688_, v___x_693_);
if (v___x_694_ == 0)
{
lean_object* v___x_695_; 
lean_dec(v_toBind_691_);
lean_dec(v_f_689_);
lean_dec(v_i_688_);
v___x_695_ = lean_apply_2(v_toPure_692_, lean_box(0), v_xs_687_);
return v___x_695_;
}
else
{
lean_object* v_v_696_; lean_object* v___x_697_; lean_object* v_xs_x27_698_; lean_object* v___f_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
v_v_696_ = lean_array_fget(v_xs_687_, v_i_688_);
v___x_697_ = lean_box(0);
v_xs_x27_698_ = lean_array_fset(v_xs_687_, v_i_688_, v___x_697_);
v___f_699_ = lean_alloc_closure((void*)(l_Array_modifyMUnsafe___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_699_, 0, v_xs_x27_698_);
lean_closure_set(v___f_699_, 1, v_i_688_);
lean_closure_set(v___f_699_, 2, v_toPure_692_);
v___x_700_ = lean_apply_1(v_f_689_, v_v_696_);
v___x_701_ = lean_apply_4(v_toBind_691_, lean_box(0), lean_box(0), v___x_700_, v___f_699_);
return v___x_701_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe(lean_object* v_00_u03b1_702_, lean_object* v_m_703_, lean_object* v_inst_704_, lean_object* v_xs_705_, lean_object* v_i_706_, lean_object* v_f_707_){
_start:
{
lean_object* v_toApplicative_708_; lean_object* v_toBind_709_; lean_object* v_toPure_710_; lean_object* v___x_711_; uint8_t v___x_712_; 
v_toApplicative_708_ = lean_ctor_get(v_inst_704_, 0);
lean_inc_ref(v_toApplicative_708_);
v_toBind_709_ = lean_ctor_get(v_inst_704_, 1);
lean_inc(v_toBind_709_);
lean_dec_ref(v_inst_704_);
v_toPure_710_ = lean_ctor_get(v_toApplicative_708_, 1);
lean_inc(v_toPure_710_);
lean_dec_ref(v_toApplicative_708_);
v___x_711_ = lean_array_get_size(v_xs_705_);
v___x_712_ = lean_nat_dec_lt(v_i_706_, v___x_711_);
if (v___x_712_ == 0)
{
lean_object* v___x_713_; 
lean_dec(v_toBind_709_);
lean_dec(v_f_707_);
lean_dec(v_i_706_);
v___x_713_ = lean_apply_2(v_toPure_710_, lean_box(0), v_xs_705_);
return v___x_713_;
}
else
{
lean_object* v_v_714_; lean_object* v___x_715_; lean_object* v_xs_x27_716_; lean_object* v___f_717_; lean_object* v___x_718_; lean_object* v___x_719_; 
v_v_714_ = lean_array_fget(v_xs_705_, v_i_706_);
v___x_715_ = lean_box(0);
v_xs_x27_716_ = lean_array_fset(v_xs_705_, v_i_706_, v___x_715_);
v___f_717_ = lean_alloc_closure((void*)(l_Array_modifyMUnsafe___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_717_, 0, v_xs_x27_716_);
lean_closure_set(v___f_717_, 1, v_i_706_);
lean_closure_set(v___f_717_, 2, v_toPure_710_);
v___x_718_ = lean_apply_1(v_f_707_, v_v_714_);
v___x_719_ = lean_apply_4(v_toBind_709_, lean_box(0), lean_box(0), v___x_718_, v___f_717_);
return v___x_719_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___redArg(lean_object* v_xs_720_, lean_object* v_i_721_, lean_object* v_f_722_){
_start:
{
lean_object* v___x_723_; uint8_t v___x_724_; 
v___x_723_ = lean_array_get_size(v_xs_720_);
v___x_724_ = lean_nat_dec_lt(v_i_721_, v___x_723_);
if (v___x_724_ == 0)
{
lean_dec(v_f_722_);
return v_xs_720_;
}
else
{
lean_object* v_v_725_; lean_object* v___x_726_; lean_object* v_xs_x27_727_; lean_object* v___x_728_; lean_object* v___x_729_; 
v_v_725_ = lean_array_fget(v_xs_720_, v_i_721_);
v___x_726_ = lean_box(0);
v_xs_x27_727_ = lean_array_fset(v_xs_720_, v_i_721_, v___x_726_);
v___x_728_ = lean_apply_1(v_f_722_, v_v_725_);
v___x_729_ = lean_array_fset(v_xs_x27_727_, v_i_721_, v___x_728_);
return v___x_729_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___redArg___boxed(lean_object* v_xs_730_, lean_object* v_i_731_, lean_object* v_f_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l_Array_modify___redArg(v_xs_730_, v_i_731_, v_f_732_);
lean_dec(v_i_731_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l_Array_modify(lean_object* v_00_u03b1_734_, lean_object* v_xs_735_, lean_object* v_i_736_, lean_object* v_f_737_){
_start:
{
lean_object* v___x_738_; uint8_t v___x_739_; 
v___x_738_ = lean_array_get_size(v_xs_735_);
v___x_739_ = lean_nat_dec_lt(v_i_736_, v___x_738_);
if (v___x_739_ == 0)
{
lean_dec(v_f_737_);
return v_xs_735_;
}
else
{
lean_object* v_v_740_; lean_object* v___x_741_; lean_object* v_xs_x27_742_; lean_object* v___x_743_; lean_object* v___x_744_; 
v_v_740_ = lean_array_fget(v_xs_735_, v_i_736_);
v___x_741_ = lean_box(0);
v_xs_x27_742_ = lean_array_fset(v_xs_735_, v_i_736_, v___x_741_);
v___x_743_ = lean_apply_1(v_f_737_, v_v_740_);
v___x_744_ = lean_array_fset(v_xs_x27_742_, v_i_736_, v___x_743_);
return v___x_744_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___boxed(lean_object* v_00_u03b1_745_, lean_object* v_xs_746_, lean_object* v_i_747_, lean_object* v_f_748_){
_start:
{
lean_object* v_res_749_; 
v_res_749_ = l_Array_modify(v_00_u03b1_745_, v_xs_746_, v_i_747_, v_f_748_);
lean_dec(v_i_747_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg(lean_object* v_xs_750_, lean_object* v_idx_751_, lean_object* v_f_752_){
_start:
{
lean_object* v___x_753_; uint8_t v___x_754_; 
v___x_753_ = lean_array_get_size(v_xs_750_);
v___x_754_ = lean_nat_dec_lt(v_idx_751_, v___x_753_);
if (v___x_754_ == 0)
{
lean_dec(v_f_752_);
return v_xs_750_;
}
else
{
lean_object* v_v_755_; lean_object* v___x_756_; lean_object* v_xs_x27_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v_v_755_ = lean_array_fget(v_xs_750_, v_idx_751_);
v___x_756_ = lean_box(0);
v_xs_x27_757_ = lean_array_fset(v_xs_750_, v_idx_751_, v___x_756_);
v___x_758_ = lean_apply_1(v_f_752_, v_v_755_);
v___x_759_ = lean_array_fset(v_xs_x27_757_, v_idx_751_, v___x_758_);
return v___x_759_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg___boxed(lean_object* v_xs_760_, lean_object* v_idx_761_, lean_object* v_f_762_){
_start:
{
lean_object* v_res_763_; 
v_res_763_ = l_Array_modifyOp___redArg(v_xs_760_, v_idx_761_, v_f_762_);
lean_dec(v_idx_761_);
return v_res_763_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp(lean_object* v_00_u03b1_764_, lean_object* v_xs_765_, lean_object* v_idx_766_, lean_object* v_f_767_){
_start:
{
lean_object* v___x_768_; uint8_t v___x_769_; 
v___x_768_ = lean_array_get_size(v_xs_765_);
v___x_769_ = lean_nat_dec_lt(v_idx_766_, v___x_768_);
if (v___x_769_ == 0)
{
lean_dec(v_f_767_);
return v_xs_765_;
}
else
{
lean_object* v_v_770_; lean_object* v___x_771_; lean_object* v_xs_x27_772_; lean_object* v___x_773_; lean_object* v___x_774_; 
v_v_770_ = lean_array_fget(v_xs_765_, v_idx_766_);
v___x_771_ = lean_box(0);
v_xs_x27_772_ = lean_array_fset(v_xs_765_, v_idx_766_, v___x_771_);
v___x_773_ = lean_apply_1(v_f_767_, v_v_770_);
v___x_774_ = lean_array_fset(v_xs_x27_772_, v_idx_766_, v___x_773_);
return v___x_774_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___boxed(lean_object* v_00_u03b1_775_, lean_object* v_xs_776_, lean_object* v_idx_777_, lean_object* v_f_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l_Array_modifyOp(v_00_u03b1_775_, v_xs_776_, v_idx_777_, v_f_778_);
lean_dec(v_idx_777_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0___boxed(lean_object* v_toPure_780_, lean_object* v_i_781_, lean_object* v_inst_782_, lean_object* v_as_783_, lean_object* v_f_784_, lean_object* v_sz_785_, lean_object* v_____do__lift_786_){
_start:
{
size_t v_i_boxed_787_; size_t v_sz_boxed_788_; lean_object* v_res_789_; 
v_i_boxed_787_ = lean_unbox_usize(v_i_781_);
lean_dec(v_i_781_);
v_sz_boxed_788_ = lean_unbox_usize(v_sz_785_);
lean_dec(v_sz_785_);
v_res_789_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0(v_toPure_780_, v_i_boxed_787_, v_inst_782_, v_as_783_, v_f_784_, v_sz_boxed_788_, v_____do__lift_786_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(lean_object* v_inst_790_, lean_object* v_as_791_, lean_object* v_f_792_, size_t v_sz_793_, size_t v_i_794_, lean_object* v_b_795_){
_start:
{
lean_object* v_toApplicative_796_; lean_object* v_toBind_797_; lean_object* v_toPure_798_; uint8_t v___x_799_; 
v_toApplicative_796_ = lean_ctor_get(v_inst_790_, 0);
v_toBind_797_ = lean_ctor_get(v_inst_790_, 1);
lean_inc(v_toBind_797_);
v_toPure_798_ = lean_ctor_get(v_toApplicative_796_, 1);
lean_inc(v_toPure_798_);
v___x_799_ = lean_usize_dec_lt(v_i_794_, v_sz_793_);
if (v___x_799_ == 0)
{
lean_object* v___x_800_; 
lean_dec(v_toBind_797_);
lean_dec(v_f_792_);
lean_dec_ref(v_as_791_);
lean_dec_ref(v_inst_790_);
v___x_800_ = lean_apply_2(v_toPure_798_, lean_box(0), v_b_795_);
return v___x_800_;
}
else
{
lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___f_803_; lean_object* v_a_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_801_ = lean_box_usize(v_i_794_);
v___x_802_ = lean_box_usize(v_sz_793_);
lean_inc(v_f_792_);
lean_inc_ref(v_as_791_);
v___f_803_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_803_, 0, v_toPure_798_);
lean_closure_set(v___f_803_, 1, v___x_801_);
lean_closure_set(v___f_803_, 2, v_inst_790_);
lean_closure_set(v___f_803_, 3, v_as_791_);
lean_closure_set(v___f_803_, 4, v_f_792_);
lean_closure_set(v___f_803_, 5, v___x_802_);
v_a_804_ = lean_array_uget(v_as_791_, v_i_794_);
lean_dec_ref(v_as_791_);
v___x_805_ = lean_apply_3(v_f_792_, v_a_804_, lean_box(0), v_b_795_);
v___x_806_ = lean_apply_4(v_toBind_797_, lean_box(0), lean_box(0), v___x_805_, v___f_803_);
return v___x_806_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0(lean_object* v_toPure_807_, size_t v_i_808_, lean_object* v_inst_809_, lean_object* v_as_810_, lean_object* v_f_811_, size_t v_sz_812_, lean_object* v_____do__lift_813_){
_start:
{
if (lean_obj_tag(v_____do__lift_813_) == 0)
{
lean_object* v_a_814_; lean_object* v___x_815_; 
lean_dec(v_f_811_);
lean_dec_ref(v_as_810_);
lean_dec_ref(v_inst_809_);
v_a_814_ = lean_ctor_get(v_____do__lift_813_, 0);
lean_inc(v_a_814_);
lean_dec_ref_known(v_____do__lift_813_, 1);
v___x_815_ = lean_apply_2(v_toPure_807_, lean_box(0), v_a_814_);
return v___x_815_;
}
else
{
lean_object* v_a_816_; size_t v___x_817_; size_t v___x_818_; lean_object* v___x_819_; 
lean_dec(v_toPure_807_);
v_a_816_ = lean_ctor_get(v_____do__lift_813_, 0);
lean_inc(v_a_816_);
lean_dec_ref_known(v_____do__lift_813_, 1);
v___x_817_ = ((size_t)1ULL);
v___x_818_ = lean_usize_add(v_i_808_, v___x_817_);
v___x_819_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_809_, v_as_810_, v_f_811_, v_sz_812_, v___x_818_, v_a_816_);
return v___x_819_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___boxed(lean_object* v_inst_820_, lean_object* v_as_821_, lean_object* v_f_822_, lean_object* v_sz_823_, lean_object* v_i_824_, lean_object* v_b_825_){
_start:
{
size_t v_sz_boxed_826_; size_t v_i_boxed_827_; lean_object* v_res_828_; 
v_sz_boxed_826_ = lean_unbox_usize(v_sz_823_);
lean_dec(v_sz_823_);
v_i_boxed_827_ = lean_unbox_usize(v_i_824_);
lean_dec(v_i_824_);
v_res_828_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_820_, v_as_821_, v_f_822_, v_sz_boxed_826_, v_i_boxed_827_, v_b_825_);
return v_res_828_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object* v_00_u03b1_829_, lean_object* v_00_u03b2_830_, lean_object* v_m_831_, lean_object* v_inst_832_, lean_object* v_as_833_, lean_object* v_f_834_, size_t v_sz_835_, size_t v_i_836_, lean_object* v_b_837_){
_start:
{
lean_object* v___x_838_; 
v___x_838_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_832_, v_as_833_, v_f_834_, v_sz_835_, v_i_836_, v_b_837_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___boxed(lean_object* v_00_u03b1_839_, lean_object* v_00_u03b2_840_, lean_object* v_m_841_, lean_object* v_inst_842_, lean_object* v_as_843_, lean_object* v_f_844_, lean_object* v_sz_845_, lean_object* v_i_846_, lean_object* v_b_847_){
_start:
{
size_t v_sz_boxed_848_; size_t v_i_boxed_849_; lean_object* v_res_850_; 
v_sz_boxed_848_ = lean_unbox_usize(v_sz_845_);
lean_dec(v_sz_845_);
v_i_boxed_849_ = lean_unbox_usize(v_i_846_);
lean_dec(v_i_846_);
v_res_850_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(v_00_u03b1_839_, v_00_u03b2_840_, v_m_841_, v_inst_842_, v_as_843_, v_f_844_, v_sz_boxed_848_, v_i_boxed_849_, v_b_847_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe___redArg(lean_object* v_inst_851_, lean_object* v_as_852_, lean_object* v_b_853_, lean_object* v_f_854_){
_start:
{
size_t v_sz_855_; size_t v___x_856_; lean_object* v___x_857_; 
v_sz_855_ = lean_array_size(v_as_852_);
v___x_856_ = ((size_t)0ULL);
v___x_857_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_851_, v_as_852_, v_f_854_, v_sz_855_, v___x_856_, v_b_853_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe(lean_object* v_00_u03b1_858_, lean_object* v_00_u03b2_859_, lean_object* v_m_860_, lean_object* v_inst_861_, lean_object* v_as_862_, lean_object* v_b_863_, lean_object* v_f_864_){
_start:
{
size_t v_sz_865_; size_t v___x_866_; lean_object* v___x_867_; 
v_sz_865_ = lean_array_size(v_as_862_);
v___x_866_ = ((size_t)0ULL);
v___x_867_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_861_, v_as_862_, v_f_864_, v_sz_865_, v___x_866_, v_b_863_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0___boxed(lean_object* v_toPure_868_, lean_object* v_inst_869_, lean_object* v_as_870_, lean_object* v_f_871_, lean_object* v_n_872_, lean_object* v_____do__lift_873_){
_start:
{
lean_object* v_res_874_; 
v_res_874_ = l_Array_forIn_x27_loop___redArg___lam__0(v_toPure_868_, v_inst_869_, v_as_870_, v_f_871_, v_n_872_, v_____do__lift_873_);
lean_dec(v_n_872_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg(lean_object* v_inst_875_, lean_object* v_as_876_, lean_object* v_f_877_, lean_object* v_i_878_, lean_object* v_b_879_){
_start:
{
lean_object* v_toApplicative_880_; lean_object* v_toBind_881_; lean_object* v_toPure_882_; lean_object* v_zero_883_; uint8_t v_isZero_884_; 
v_toApplicative_880_ = lean_ctor_get(v_inst_875_, 0);
v_toBind_881_ = lean_ctor_get(v_inst_875_, 1);
lean_inc(v_toBind_881_);
v_toPure_882_ = lean_ctor_get(v_toApplicative_880_, 1);
lean_inc(v_toPure_882_);
v_zero_883_ = lean_unsigned_to_nat(0u);
v_isZero_884_ = lean_nat_dec_eq(v_i_878_, v_zero_883_);
if (v_isZero_884_ == 1)
{
lean_object* v___x_885_; 
lean_dec(v_toBind_881_);
lean_dec(v_f_877_);
lean_dec_ref(v_as_876_);
lean_dec_ref(v_inst_875_);
v___x_885_ = lean_apply_2(v_toPure_882_, lean_box(0), v_b_879_);
return v___x_885_;
}
else
{
lean_object* v_one_886_; lean_object* v_n_887_; lean_object* v___f_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; 
v_one_886_ = lean_unsigned_to_nat(1u);
v_n_887_ = lean_nat_sub(v_i_878_, v_one_886_);
lean_inc(v_n_887_);
lean_inc(v_f_877_);
lean_inc_ref(v_as_876_);
v___f_888_ = lean_alloc_closure((void*)(l_Array_forIn_x27_loop___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_888_, 0, v_toPure_882_);
lean_closure_set(v___f_888_, 1, v_inst_875_);
lean_closure_set(v___f_888_, 2, v_as_876_);
lean_closure_set(v___f_888_, 3, v_f_877_);
lean_closure_set(v___f_888_, 4, v_n_887_);
v___x_889_ = lean_array_get_size(v_as_876_);
v___x_890_ = lean_nat_sub(v___x_889_, v_one_886_);
v___x_891_ = lean_nat_sub(v___x_890_, v_n_887_);
lean_dec(v_n_887_);
lean_dec(v___x_890_);
v___x_892_ = lean_array_fget(v_as_876_, v___x_891_);
lean_dec(v___x_891_);
lean_dec_ref(v_as_876_);
v___x_893_ = lean_apply_3(v_f_877_, v___x_892_, lean_box(0), v_b_879_);
v___x_894_ = lean_apply_4(v_toBind_881_, lean_box(0), lean_box(0), v___x_893_, v___f_888_);
return v___x_894_;
}
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0(lean_object* v_toPure_895_, lean_object* v_inst_896_, lean_object* v_as_897_, lean_object* v_f_898_, lean_object* v_n_899_, lean_object* v_____do__lift_900_){
_start:
{
if (lean_obj_tag(v_____do__lift_900_) == 0)
{
lean_object* v_a_901_; lean_object* v___x_902_; 
lean_dec(v_f_898_);
lean_dec_ref(v_as_897_);
lean_dec_ref(v_inst_896_);
v_a_901_ = lean_ctor_get(v_____do__lift_900_, 0);
lean_inc(v_a_901_);
lean_dec_ref_known(v_____do__lift_900_, 1);
v___x_902_ = lean_apply_2(v_toPure_895_, lean_box(0), v_a_901_);
return v___x_902_;
}
else
{
lean_object* v_a_903_; lean_object* v___x_904_; 
lean_dec(v_toPure_895_);
v_a_903_ = lean_ctor_get(v_____do__lift_900_, 0);
lean_inc(v_a_903_);
lean_dec_ref_known(v_____do__lift_900_, 1);
v___x_904_ = l_Array_forIn_x27_loop___redArg(v_inst_896_, v_as_897_, v_f_898_, v_n_899_, v_a_903_);
return v___x_904_;
}
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___boxed(lean_object* v_inst_905_, lean_object* v_as_906_, lean_object* v_f_907_, lean_object* v_i_908_, lean_object* v_b_909_){
_start:
{
lean_object* v_res_910_; 
v_res_910_ = l_Array_forIn_x27_loop___redArg(v_inst_905_, v_as_906_, v_f_907_, v_i_908_, v_b_909_);
lean_dec(v_i_908_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop(lean_object* v_00_u03b1_911_, lean_object* v_00_u03b2_912_, lean_object* v_m_913_, lean_object* v_inst_914_, lean_object* v_as_915_, lean_object* v_f_916_, lean_object* v_i_917_, lean_object* v_h_918_, lean_object* v_b_919_){
_start:
{
lean_object* v___x_920_; 
v___x_920_ = l_Array_forIn_x27_loop___redArg(v_inst_914_, v_as_915_, v_f_916_, v_i_917_, v_b_919_);
return v___x_920_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___boxed(lean_object* v_00_u03b1_921_, lean_object* v_00_u03b2_922_, lean_object* v_m_923_, lean_object* v_inst_924_, lean_object* v_as_925_, lean_object* v_f_926_, lean_object* v_i_927_, lean_object* v_h_928_, lean_object* v_b_929_){
_start:
{
lean_object* v_res_930_; 
v_res_930_ = l_Array_forIn_x27_loop(v_00_u03b1_921_, v_00_u03b2_922_, v_m_923_, v_inst_924_, v_as_925_, v_f_926_, v_i_927_, v_h_928_, v_b_929_);
lean_dec(v_i_927_);
return v_res_930_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0(lean_object* v_inst_931_, lean_object* v_00_u03b2_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_){
_start:
{
size_t v_sz_936_; size_t v___x_937_; lean_object* v___x_938_; 
v_sz_936_ = lean_array_size(v___y_933_);
v___x_937_ = ((size_t)0ULL);
v___x_938_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_931_, v___y_933_, v___y_935_, v_sz_936_, v___x_937_, v___y_934_);
return v___x_938_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg(lean_object* v_inst_939_){
_start:
{
lean_object* v___f_940_; 
v___f_940_ = lean_alloc_closure((void*)(l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 5, 1);
lean_closure_set(v___f_940_, 0, v_inst_939_);
return v___f_940_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad(lean_object* v_00_u03b1_941_, lean_object* v_m_942_, lean_object* v_inst_943_){
_start:
{
lean_object* v___f_944_; 
v___f_944_ = lean_alloc_closure((void*)(l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 5, 1);
lean_closure_set(v___f_944_, 0, v_inst_943_);
return v___f_944_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0___boxed(lean_object* v_i_945_, lean_object* v_inst_946_, lean_object* v_f_947_, lean_object* v_as_948_, lean_object* v_stop_949_, lean_object* v_____do__lift_950_){
_start:
{
size_t v_i_boxed_951_; size_t v_stop_boxed_952_; lean_object* v_res_953_; 
v_i_boxed_951_ = lean_unbox_usize(v_i_945_);
lean_dec(v_i_945_);
v_stop_boxed_952_ = lean_unbox_usize(v_stop_949_);
lean_dec(v_stop_949_);
v_res_953_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0(v_i_boxed_951_, v_inst_946_, v_f_947_, v_as_948_, v_stop_boxed_952_, v_____do__lift_950_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(lean_object* v_inst_954_, lean_object* v_f_955_, lean_object* v_as_956_, size_t v_i_957_, size_t v_stop_958_, lean_object* v_b_959_){
_start:
{
lean_object* v_toApplicative_960_; lean_object* v_toBind_961_; lean_object* v_toPure_962_; uint8_t v___x_963_; 
v_toApplicative_960_ = lean_ctor_get(v_inst_954_, 0);
v_toBind_961_ = lean_ctor_get(v_inst_954_, 1);
lean_inc(v_toBind_961_);
v_toPure_962_ = lean_ctor_get(v_toApplicative_960_, 1);
v___x_963_ = lean_usize_dec_eq(v_i_957_, v_stop_958_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___f_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_964_ = lean_box_usize(v_i_957_);
v___x_965_ = lean_box_usize(v_stop_958_);
lean_inc_ref(v_as_956_);
lean_inc(v_f_955_);
v___f_966_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_966_, 0, v___x_964_);
lean_closure_set(v___f_966_, 1, v_inst_954_);
lean_closure_set(v___f_966_, 2, v_f_955_);
lean_closure_set(v___f_966_, 3, v_as_956_);
lean_closure_set(v___f_966_, 4, v___x_965_);
v___x_967_ = lean_array_uget(v_as_956_, v_i_957_);
lean_dec_ref(v_as_956_);
v___x_968_ = lean_apply_2(v_f_955_, v_b_959_, v___x_967_);
v___x_969_ = lean_apply_4(v_toBind_961_, lean_box(0), lean_box(0), v___x_968_, v___f_966_);
return v___x_969_;
}
else
{
lean_object* v___x_970_; 
lean_inc(v_toPure_962_);
lean_dec(v_toBind_961_);
lean_dec_ref(v_as_956_);
lean_dec(v_f_955_);
lean_dec_ref(v_inst_954_);
v___x_970_ = lean_apply_2(v_toPure_962_, lean_box(0), v_b_959_);
return v___x_970_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0(size_t v_i_971_, lean_object* v_inst_972_, lean_object* v_f_973_, lean_object* v_as_974_, size_t v_stop_975_, lean_object* v_____do__lift_976_){
_start:
{
size_t v___x_977_; size_t v___x_978_; lean_object* v___x_979_; 
v___x_977_ = ((size_t)1ULL);
v___x_978_ = lean_usize_add(v_i_971_, v___x_977_);
v___x_979_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_972_, v_f_973_, v_as_974_, v___x_978_, v_stop_975_, v_____do__lift_976_);
return v___x_979_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___boxed(lean_object* v_inst_980_, lean_object* v_f_981_, lean_object* v_as_982_, lean_object* v_i_983_, lean_object* v_stop_984_, lean_object* v_b_985_){
_start:
{
size_t v_i_boxed_986_; size_t v_stop_boxed_987_; lean_object* v_res_988_; 
v_i_boxed_986_ = lean_unbox_usize(v_i_983_);
lean_dec(v_i_983_);
v_stop_boxed_987_ = lean_unbox_usize(v_stop_984_);
lean_dec(v_stop_984_);
v_res_988_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_980_, v_f_981_, v_as_982_, v_i_boxed_986_, v_stop_boxed_987_, v_b_985_);
return v_res_988_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object* v_00_u03b1_989_, lean_object* v_00_u03b2_990_, lean_object* v_m_991_, lean_object* v_inst_992_, lean_object* v_f_993_, lean_object* v_as_994_, size_t v_i_995_, size_t v_stop_996_, lean_object* v_b_997_){
_start:
{
lean_object* v___x_998_; 
v___x_998_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_992_, v_f_993_, v_as_994_, v_i_995_, v_stop_996_, v_b_997_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___boxed(lean_object* v_00_u03b1_999_, lean_object* v_00_u03b2_1000_, lean_object* v_m_1001_, lean_object* v_inst_1002_, lean_object* v_f_1003_, lean_object* v_as_1004_, lean_object* v_i_1005_, lean_object* v_stop_1006_, lean_object* v_b_1007_){
_start:
{
size_t v_i_boxed_1008_; size_t v_stop_boxed_1009_; lean_object* v_res_1010_; 
v_i_boxed_1008_ = lean_unbox_usize(v_i_1005_);
lean_dec(v_i_1005_);
v_stop_boxed_1009_ = lean_unbox_usize(v_stop_1006_);
lean_dec(v_stop_1006_);
v_res_1010_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(v_00_u03b1_999_, v_00_u03b2_1000_, v_m_1001_, v_inst_1002_, v_f_1003_, v_as_1004_, v_i_boxed_1008_, v_stop_boxed_1009_, v_b_1007_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg(lean_object* v_inst_1011_, lean_object* v_f_1012_, lean_object* v_init_1013_, lean_object* v_as_1014_, lean_object* v_start_1015_, lean_object* v_stop_1016_){
_start:
{
lean_object* v_toApplicative_1017_; lean_object* v_toPure_1018_; uint8_t v___x_1019_; 
v_toApplicative_1017_ = lean_ctor_get(v_inst_1011_, 0);
v_toPure_1018_ = lean_ctor_get(v_toApplicative_1017_, 1);
v___x_1019_ = lean_nat_dec_lt(v_start_1015_, v_stop_1016_);
if (v___x_1019_ == 0)
{
lean_object* v___x_1020_; 
lean_inc(v_toPure_1018_);
lean_dec_ref(v_as_1014_);
lean_dec(v_f_1012_);
lean_dec_ref(v_inst_1011_);
v___x_1020_ = lean_apply_2(v_toPure_1018_, lean_box(0), v_init_1013_);
return v___x_1020_;
}
else
{
lean_object* v___x_1021_; uint8_t v___x_1022_; 
v___x_1021_ = lean_array_get_size(v_as_1014_);
v___x_1022_ = lean_nat_dec_le(v_stop_1016_, v___x_1021_);
if (v___x_1022_ == 0)
{
uint8_t v___x_1023_; 
v___x_1023_ = lean_nat_dec_lt(v_start_1015_, v___x_1021_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; 
lean_inc(v_toPure_1018_);
lean_dec_ref(v_as_1014_);
lean_dec(v_f_1012_);
lean_dec_ref(v_inst_1011_);
v___x_1024_ = lean_apply_2(v_toPure_1018_, lean_box(0), v_init_1013_);
return v___x_1024_;
}
else
{
size_t v___x_1025_; size_t v___x_1026_; lean_object* v___x_1027_; 
v___x_1025_ = lean_usize_of_nat(v_start_1015_);
v___x_1026_ = lean_usize_of_nat(v___x_1021_);
v___x_1027_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1011_, v_f_1012_, v_as_1014_, v___x_1025_, v___x_1026_, v_init_1013_);
return v___x_1027_;
}
}
else
{
size_t v___x_1028_; size_t v___x_1029_; lean_object* v___x_1030_; 
v___x_1028_ = lean_usize_of_nat(v_start_1015_);
v___x_1029_ = lean_usize_of_nat(v_stop_1016_);
v___x_1030_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1011_, v_f_1012_, v_as_1014_, v___x_1028_, v___x_1029_, v_init_1013_);
return v___x_1030_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg___boxed(lean_object* v_inst_1031_, lean_object* v_f_1032_, lean_object* v_init_1033_, lean_object* v_as_1034_, lean_object* v_start_1035_, lean_object* v_stop_1036_){
_start:
{
lean_object* v_res_1037_; 
v_res_1037_ = l_Array_foldlMUnsafe___redArg(v_inst_1031_, v_f_1032_, v_init_1033_, v_as_1034_, v_start_1035_, v_stop_1036_);
lean_dec(v_stop_1036_);
lean_dec(v_start_1035_);
return v_res_1037_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe(lean_object* v_00_u03b1_1038_, lean_object* v_00_u03b2_1039_, lean_object* v_m_1040_, lean_object* v_inst_1041_, lean_object* v_f_1042_, lean_object* v_init_1043_, lean_object* v_as_1044_, lean_object* v_start_1045_, lean_object* v_stop_1046_){
_start:
{
lean_object* v_toApplicative_1047_; lean_object* v_toPure_1048_; uint8_t v___x_1049_; 
v_toApplicative_1047_ = lean_ctor_get(v_inst_1041_, 0);
v_toPure_1048_ = lean_ctor_get(v_toApplicative_1047_, 1);
v___x_1049_ = lean_nat_dec_lt(v_start_1045_, v_stop_1046_);
if (v___x_1049_ == 0)
{
lean_object* v___x_1050_; 
lean_inc(v_toPure_1048_);
lean_dec_ref(v_as_1044_);
lean_dec(v_f_1042_);
lean_dec_ref(v_inst_1041_);
v___x_1050_ = lean_apply_2(v_toPure_1048_, lean_box(0), v_init_1043_);
return v___x_1050_;
}
else
{
lean_object* v___x_1051_; uint8_t v___x_1052_; 
v___x_1051_ = lean_array_get_size(v_as_1044_);
v___x_1052_ = lean_nat_dec_le(v_stop_1046_, v___x_1051_);
if (v___x_1052_ == 0)
{
uint8_t v___x_1053_; 
v___x_1053_ = lean_nat_dec_lt(v_start_1045_, v___x_1051_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; 
lean_inc(v_toPure_1048_);
lean_dec_ref(v_as_1044_);
lean_dec(v_f_1042_);
lean_dec_ref(v_inst_1041_);
v___x_1054_ = lean_apply_2(v_toPure_1048_, lean_box(0), v_init_1043_);
return v___x_1054_;
}
else
{
size_t v___x_1055_; size_t v___x_1056_; lean_object* v___x_1057_; 
v___x_1055_ = lean_usize_of_nat(v_start_1045_);
v___x_1056_ = lean_usize_of_nat(v___x_1051_);
v___x_1057_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1041_, v_f_1042_, v_as_1044_, v___x_1055_, v___x_1056_, v_init_1043_);
return v___x_1057_;
}
}
else
{
size_t v___x_1058_; size_t v___x_1059_; lean_object* v___x_1060_; 
v___x_1058_ = lean_usize_of_nat(v_start_1045_);
v___x_1059_ = lean_usize_of_nat(v_stop_1046_);
v___x_1060_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1041_, v_f_1042_, v_as_1044_, v___x_1058_, v___x_1059_, v_init_1043_);
return v___x_1060_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___boxed(lean_object* v_00_u03b1_1061_, lean_object* v_00_u03b2_1062_, lean_object* v_m_1063_, lean_object* v_inst_1064_, lean_object* v_f_1065_, lean_object* v_init_1066_, lean_object* v_as_1067_, lean_object* v_start_1068_, lean_object* v_stop_1069_){
_start:
{
lean_object* v_res_1070_; 
v_res_1070_ = l_Array_foldlMUnsafe(v_00_u03b1_1061_, v_00_u03b2_1062_, v_m_1063_, v_inst_1064_, v_f_1065_, v_init_1066_, v_as_1067_, v_start_1068_, v_stop_1069_);
lean_dec(v_stop_1069_);
lean_dec(v_start_1068_);
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0___boxed(lean_object* v_j_1071_, lean_object* v_inst_1072_, lean_object* v_f_1073_, lean_object* v_as_1074_, lean_object* v_stop_1075_, lean_object* v_n_1076_, lean_object* v_____do__lift_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Array_foldlM_loop___redArg___lam__0(v_j_1071_, v_inst_1072_, v_f_1073_, v_as_1074_, v_stop_1075_, v_n_1076_, v_____do__lift_1077_);
lean_dec(v_n_1076_);
lean_dec(v_j_1071_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg(lean_object* v_inst_1079_, lean_object* v_f_1080_, lean_object* v_as_1081_, lean_object* v_stop_1082_, lean_object* v_i_1083_, lean_object* v_j_1084_, lean_object* v_b_1085_){
_start:
{
lean_object* v_toApplicative_1086_; lean_object* v_toBind_1087_; lean_object* v_toPure_1088_; uint8_t v___x_1089_; 
v_toApplicative_1086_ = lean_ctor_get(v_inst_1079_, 0);
v_toBind_1087_ = lean_ctor_get(v_inst_1079_, 1);
lean_inc(v_toBind_1087_);
v_toPure_1088_ = lean_ctor_get(v_toApplicative_1086_, 1);
v___x_1089_ = lean_nat_dec_lt(v_j_1084_, v_stop_1082_);
if (v___x_1089_ == 0)
{
lean_object* v___x_1090_; 
lean_inc(v_toPure_1088_);
lean_dec(v_toBind_1087_);
lean_dec(v_j_1084_);
lean_dec(v_stop_1082_);
lean_dec_ref(v_as_1081_);
lean_dec(v_f_1080_);
lean_dec_ref(v_inst_1079_);
v___x_1090_ = lean_apply_2(v_toPure_1088_, lean_box(0), v_b_1085_);
return v___x_1090_;
}
else
{
lean_object* v_zero_1091_; uint8_t v_isZero_1092_; 
v_zero_1091_ = lean_unsigned_to_nat(0u);
v_isZero_1092_ = lean_nat_dec_eq(v_i_1083_, v_zero_1091_);
if (v_isZero_1092_ == 1)
{
lean_object* v___x_1093_; 
lean_inc(v_toPure_1088_);
lean_dec(v_toBind_1087_);
lean_dec(v_j_1084_);
lean_dec(v_stop_1082_);
lean_dec_ref(v_as_1081_);
lean_dec(v_f_1080_);
lean_dec_ref(v_inst_1079_);
v___x_1093_ = lean_apply_2(v_toPure_1088_, lean_box(0), v_b_1085_);
return v___x_1093_;
}
else
{
lean_object* v_one_1094_; lean_object* v_n_1095_; lean_object* v___f_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; 
v_one_1094_ = lean_unsigned_to_nat(1u);
v_n_1095_ = lean_nat_sub(v_i_1083_, v_one_1094_);
lean_inc_ref(v_as_1081_);
lean_inc(v_f_1080_);
lean_inc(v_j_1084_);
v___f_1096_ = lean_alloc_closure((void*)(l_Array_foldlM_loop___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1096_, 0, v_j_1084_);
lean_closure_set(v___f_1096_, 1, v_inst_1079_);
lean_closure_set(v___f_1096_, 2, v_f_1080_);
lean_closure_set(v___f_1096_, 3, v_as_1081_);
lean_closure_set(v___f_1096_, 4, v_stop_1082_);
lean_closure_set(v___f_1096_, 5, v_n_1095_);
v___x_1097_ = lean_array_fget(v_as_1081_, v_j_1084_);
lean_dec(v_j_1084_);
lean_dec_ref(v_as_1081_);
v___x_1098_ = lean_apply_2(v_f_1080_, v_b_1085_, v___x_1097_);
v___x_1099_ = lean_apply_4(v_toBind_1087_, lean_box(0), lean_box(0), v___x_1098_, v___f_1096_);
return v___x_1099_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0(lean_object* v_j_1100_, lean_object* v_inst_1101_, lean_object* v_f_1102_, lean_object* v_as_1103_, lean_object* v_stop_1104_, lean_object* v_n_1105_, lean_object* v_____do__lift_1106_){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1107_ = lean_unsigned_to_nat(1u);
v___x_1108_ = lean_nat_add(v_j_1100_, v___x_1107_);
v___x_1109_ = l_Array_foldlM_loop___redArg(v_inst_1101_, v_f_1102_, v_as_1103_, v_stop_1104_, v_n_1105_, v___x_1108_, v_____do__lift_1106_);
return v___x_1109_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___boxed(lean_object* v_inst_1110_, lean_object* v_f_1111_, lean_object* v_as_1112_, lean_object* v_stop_1113_, lean_object* v_i_1114_, lean_object* v_j_1115_, lean_object* v_b_1116_){
_start:
{
lean_object* v_res_1117_; 
v_res_1117_ = l_Array_foldlM_loop___redArg(v_inst_1110_, v_f_1111_, v_as_1112_, v_stop_1113_, v_i_1114_, v_j_1115_, v_b_1116_);
lean_dec(v_i_1114_);
return v_res_1117_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop(lean_object* v_00_u03b1_1118_, lean_object* v_00_u03b2_1119_, lean_object* v_m_1120_, lean_object* v_inst_1121_, lean_object* v_f_1122_, lean_object* v_as_1123_, lean_object* v_stop_1124_, lean_object* v_h_1125_, lean_object* v_i_1126_, lean_object* v_j_1127_, lean_object* v_b_1128_){
_start:
{
lean_object* v___x_1129_; 
v___x_1129_ = l_Array_foldlM_loop___redArg(v_inst_1121_, v_f_1122_, v_as_1123_, v_stop_1124_, v_i_1126_, v_j_1127_, v_b_1128_);
return v___x_1129_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___boxed(lean_object* v_00_u03b1_1130_, lean_object* v_00_u03b2_1131_, lean_object* v_m_1132_, lean_object* v_inst_1133_, lean_object* v_f_1134_, lean_object* v_as_1135_, lean_object* v_stop_1136_, lean_object* v_h_1137_, lean_object* v_i_1138_, lean_object* v_j_1139_, lean_object* v_b_1140_){
_start:
{
lean_object* v_res_1141_; 
v_res_1141_ = l_Array_foldlM_loop(v_00_u03b1_1130_, v_00_u03b2_1131_, v_m_1132_, v_inst_1133_, v_f_1134_, v_as_1135_, v_stop_1136_, v_h_1137_, v_i_1138_, v_j_1139_, v_b_1140_);
lean_dec(v_i_1138_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0___boxed(lean_object* v_inst_1142_, lean_object* v_f_1143_, lean_object* v_as_1144_, lean_object* v___x_1145_, lean_object* v_stop_1146_, lean_object* v_____do__lift_1147_){
_start:
{
size_t v___x_63__boxed_1148_; size_t v_stop_boxed_1149_; lean_object* v_res_1150_; 
v___x_63__boxed_1148_ = lean_unbox_usize(v___x_1145_);
lean_dec(v___x_1145_);
v_stop_boxed_1149_ = lean_unbox_usize(v_stop_1146_);
lean_dec(v_stop_1146_);
v_res_1150_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0(v_inst_1142_, v_f_1143_, v_as_1144_, v___x_63__boxed_1148_, v_stop_boxed_1149_, v_____do__lift_1147_);
return v_res_1150_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(lean_object* v_inst_1151_, lean_object* v_f_1152_, lean_object* v_as_1153_, size_t v_i_1154_, size_t v_stop_1155_, lean_object* v_b_1156_){
_start:
{
lean_object* v_toApplicative_1157_; lean_object* v_toBind_1158_; lean_object* v_toPure_1159_; uint8_t v___x_1160_; 
v_toApplicative_1157_ = lean_ctor_get(v_inst_1151_, 0);
v_toBind_1158_ = lean_ctor_get(v_inst_1151_, 1);
lean_inc(v_toBind_1158_);
v_toPure_1159_ = lean_ctor_get(v_toApplicative_1157_, 1);
v___x_1160_ = lean_usize_dec_eq(v_i_1154_, v_stop_1155_);
if (v___x_1160_ == 0)
{
size_t v___x_1161_; size_t v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___f_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1161_ = ((size_t)1ULL);
v___x_1162_ = lean_usize_sub(v_i_1154_, v___x_1161_);
v___x_1163_ = lean_box_usize(v___x_1162_);
v___x_1164_ = lean_box_usize(v_stop_1155_);
lean_inc_ref(v_as_1153_);
lean_inc(v_f_1152_);
v___f_1165_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1165_, 0, v_inst_1151_);
lean_closure_set(v___f_1165_, 1, v_f_1152_);
lean_closure_set(v___f_1165_, 2, v_as_1153_);
lean_closure_set(v___f_1165_, 3, v___x_1163_);
lean_closure_set(v___f_1165_, 4, v___x_1164_);
v___x_1166_ = lean_array_uget(v_as_1153_, v___x_1162_);
lean_dec_ref(v_as_1153_);
v___x_1167_ = lean_apply_2(v_f_1152_, v___x_1166_, v_b_1156_);
v___x_1168_ = lean_apply_4(v_toBind_1158_, lean_box(0), lean_box(0), v___x_1167_, v___f_1165_);
return v___x_1168_;
}
else
{
lean_object* v___x_1169_; 
lean_inc(v_toPure_1159_);
lean_dec(v_toBind_1158_);
lean_dec_ref(v_as_1153_);
lean_dec(v_f_1152_);
lean_dec_ref(v_inst_1151_);
v___x_1169_ = lean_apply_2(v_toPure_1159_, lean_box(0), v_b_1156_);
return v___x_1169_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0(lean_object* v_inst_1170_, lean_object* v_f_1171_, lean_object* v_as_1172_, size_t v___x_1173_, size_t v_stop_1174_, lean_object* v_____do__lift_1175_){
_start:
{
lean_object* v___x_1176_; 
v___x_1176_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1170_, v_f_1171_, v_as_1172_, v___x_1173_, v_stop_1174_, v_____do__lift_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___boxed(lean_object* v_inst_1177_, lean_object* v_f_1178_, lean_object* v_as_1179_, lean_object* v_i_1180_, lean_object* v_stop_1181_, lean_object* v_b_1182_){
_start:
{
size_t v_i_boxed_1183_; size_t v_stop_boxed_1184_; lean_object* v_res_1185_; 
v_i_boxed_1183_ = lean_unbox_usize(v_i_1180_);
lean_dec(v_i_1180_);
v_stop_boxed_1184_ = lean_unbox_usize(v_stop_1181_);
lean_dec(v_stop_1181_);
v_res_1185_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1177_, v_f_1178_, v_as_1179_, v_i_boxed_1183_, v_stop_boxed_1184_, v_b_1182_);
return v_res_1185_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object* v_00_u03b1_1186_, lean_object* v_00_u03b2_1187_, lean_object* v_m_1188_, lean_object* v_inst_1189_, lean_object* v_f_1190_, lean_object* v_as_1191_, size_t v_i_1192_, size_t v_stop_1193_, lean_object* v_b_1194_){
_start:
{
lean_object* v___x_1195_; 
v___x_1195_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1189_, v_f_1190_, v_as_1191_, v_i_1192_, v_stop_1193_, v_b_1194_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___boxed(lean_object* v_00_u03b1_1196_, lean_object* v_00_u03b2_1197_, lean_object* v_m_1198_, lean_object* v_inst_1199_, lean_object* v_f_1200_, lean_object* v_as_1201_, lean_object* v_i_1202_, lean_object* v_stop_1203_, lean_object* v_b_1204_){
_start:
{
size_t v_i_boxed_1205_; size_t v_stop_boxed_1206_; lean_object* v_res_1207_; 
v_i_boxed_1205_ = lean_unbox_usize(v_i_1202_);
lean_dec(v_i_1202_);
v_stop_boxed_1206_ = lean_unbox_usize(v_stop_1203_);
lean_dec(v_stop_1203_);
v_res_1207_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(v_00_u03b1_1196_, v_00_u03b2_1197_, v_m_1198_, v_inst_1199_, v_f_1200_, v_as_1201_, v_i_boxed_1205_, v_stop_boxed_1206_, v_b_1204_);
return v_res_1207_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg(lean_object* v_inst_1208_, lean_object* v_f_1209_, lean_object* v_init_1210_, lean_object* v_as_1211_, lean_object* v_start_1212_, lean_object* v_stop_1213_){
_start:
{
lean_object* v_toApplicative_1214_; lean_object* v_toPure_1215_; lean_object* v___x_1216_; uint8_t v___x_1217_; 
v_toApplicative_1214_ = lean_ctor_get(v_inst_1208_, 0);
v_toPure_1215_ = lean_ctor_get(v_toApplicative_1214_, 1);
v___x_1216_ = lean_array_get_size(v_as_1211_);
v___x_1217_ = lean_nat_dec_le(v_start_1212_, v___x_1216_);
if (v___x_1217_ == 0)
{
uint8_t v___x_1218_; 
v___x_1218_ = lean_nat_dec_lt(v_stop_1213_, v___x_1216_);
if (v___x_1218_ == 0)
{
lean_object* v___x_1219_; 
lean_inc(v_toPure_1215_);
lean_dec_ref(v_as_1211_);
lean_dec(v_f_1209_);
lean_dec_ref(v_inst_1208_);
v___x_1219_ = lean_apply_2(v_toPure_1215_, lean_box(0), v_init_1210_);
return v___x_1219_;
}
else
{
size_t v___x_1220_; size_t v___x_1221_; lean_object* v___x_1222_; 
v___x_1220_ = lean_usize_of_nat(v___x_1216_);
v___x_1221_ = lean_usize_of_nat(v_stop_1213_);
v___x_1222_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1208_, v_f_1209_, v_as_1211_, v___x_1220_, v___x_1221_, v_init_1210_);
return v___x_1222_;
}
}
else
{
uint8_t v___x_1223_; 
v___x_1223_ = lean_nat_dec_lt(v_stop_1213_, v_start_1212_);
if (v___x_1223_ == 0)
{
lean_object* v___x_1224_; 
lean_inc(v_toPure_1215_);
lean_dec_ref(v_as_1211_);
lean_dec(v_f_1209_);
lean_dec_ref(v_inst_1208_);
v___x_1224_ = lean_apply_2(v_toPure_1215_, lean_box(0), v_init_1210_);
return v___x_1224_;
}
else
{
size_t v___x_1225_; size_t v___x_1226_; lean_object* v___x_1227_; 
v___x_1225_ = lean_usize_of_nat(v_start_1212_);
v___x_1226_ = lean_usize_of_nat(v_stop_1213_);
v___x_1227_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1208_, v_f_1209_, v_as_1211_, v___x_1225_, v___x_1226_, v_init_1210_);
return v___x_1227_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg___boxed(lean_object* v_inst_1228_, lean_object* v_f_1229_, lean_object* v_init_1230_, lean_object* v_as_1231_, lean_object* v_start_1232_, lean_object* v_stop_1233_){
_start:
{
lean_object* v_res_1234_; 
v_res_1234_ = l_Array_foldrMUnsafe___redArg(v_inst_1228_, v_f_1229_, v_init_1230_, v_as_1231_, v_start_1232_, v_stop_1233_);
lean_dec(v_stop_1233_);
lean_dec(v_start_1232_);
return v_res_1234_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe(lean_object* v_00_u03b1_1235_, lean_object* v_00_u03b2_1236_, lean_object* v_m_1237_, lean_object* v_inst_1238_, lean_object* v_f_1239_, lean_object* v_init_1240_, lean_object* v_as_1241_, lean_object* v_start_1242_, lean_object* v_stop_1243_){
_start:
{
lean_object* v_toApplicative_1244_; lean_object* v_toPure_1245_; lean_object* v___x_1246_; uint8_t v___x_1247_; 
v_toApplicative_1244_ = lean_ctor_get(v_inst_1238_, 0);
v_toPure_1245_ = lean_ctor_get(v_toApplicative_1244_, 1);
v___x_1246_ = lean_array_get_size(v_as_1241_);
v___x_1247_ = lean_nat_dec_le(v_start_1242_, v___x_1246_);
if (v___x_1247_ == 0)
{
uint8_t v___x_1248_; 
v___x_1248_ = lean_nat_dec_lt(v_stop_1243_, v___x_1246_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1249_; 
lean_inc(v_toPure_1245_);
lean_dec_ref(v_as_1241_);
lean_dec(v_f_1239_);
lean_dec_ref(v_inst_1238_);
v___x_1249_ = lean_apply_2(v_toPure_1245_, lean_box(0), v_init_1240_);
return v___x_1249_;
}
else
{
size_t v___x_1250_; size_t v___x_1251_; lean_object* v___x_1252_; 
v___x_1250_ = lean_usize_of_nat(v___x_1246_);
v___x_1251_ = lean_usize_of_nat(v_stop_1243_);
v___x_1252_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1238_, v_f_1239_, v_as_1241_, v___x_1250_, v___x_1251_, v_init_1240_);
return v___x_1252_;
}
}
else
{
uint8_t v___x_1253_; 
v___x_1253_ = lean_nat_dec_lt(v_stop_1243_, v_start_1242_);
if (v___x_1253_ == 0)
{
lean_object* v___x_1254_; 
lean_inc(v_toPure_1245_);
lean_dec_ref(v_as_1241_);
lean_dec(v_f_1239_);
lean_dec_ref(v_inst_1238_);
v___x_1254_ = lean_apply_2(v_toPure_1245_, lean_box(0), v_init_1240_);
return v___x_1254_;
}
else
{
size_t v___x_1255_; size_t v___x_1256_; lean_object* v___x_1257_; 
v___x_1255_ = lean_usize_of_nat(v_start_1242_);
v___x_1256_ = lean_usize_of_nat(v_stop_1243_);
v___x_1257_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1238_, v_f_1239_, v_as_1241_, v___x_1255_, v___x_1256_, v_init_1240_);
return v___x_1257_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___boxed(lean_object* v_00_u03b1_1258_, lean_object* v_00_u03b2_1259_, lean_object* v_m_1260_, lean_object* v_inst_1261_, lean_object* v_f_1262_, lean_object* v_init_1263_, lean_object* v_as_1264_, lean_object* v_start_1265_, lean_object* v_stop_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_Array_foldrMUnsafe(v_00_u03b1_1258_, v_00_u03b2_1259_, v_m_1260_, v_inst_1261_, v_f_1262_, v_init_1263_, v_as_1264_, v_start_1265_, v_stop_1266_);
lean_dec(v_stop_1266_);
lean_dec(v_start_1265_);
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0___boxed(lean_object* v_inst_1268_, lean_object* v_f_1269_, lean_object* v_as_1270_, lean_object* v_stop_1271_, lean_object* v_n_1272_, lean_object* v_____do__lift_1273_){
_start:
{
lean_object* v_res_1274_; 
v_res_1274_ = l_Array_foldrM_fold___redArg___lam__0(v_inst_1268_, v_f_1269_, v_as_1270_, v_stop_1271_, v_n_1272_, v_____do__lift_1273_);
lean_dec(v_n_1272_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg(lean_object* v_inst_1275_, lean_object* v_f_1276_, lean_object* v_as_1277_, lean_object* v_stop_1278_, lean_object* v_i_1279_, lean_object* v_b_1280_){
_start:
{
lean_object* v_toApplicative_1281_; lean_object* v_toBind_1282_; lean_object* v_toPure_1283_; uint8_t v___x_1284_; 
v_toApplicative_1281_ = lean_ctor_get(v_inst_1275_, 0);
v_toBind_1282_ = lean_ctor_get(v_inst_1275_, 1);
lean_inc(v_toBind_1282_);
v_toPure_1283_ = lean_ctor_get(v_toApplicative_1281_, 1);
v___x_1284_ = lean_nat_dec_eq(v_i_1279_, v_stop_1278_);
if (v___x_1284_ == 0)
{
lean_object* v_zero_1285_; uint8_t v_isZero_1286_; 
v_zero_1285_ = lean_unsigned_to_nat(0u);
v_isZero_1286_ = lean_nat_dec_eq(v_i_1279_, v_zero_1285_);
if (v_isZero_1286_ == 1)
{
lean_object* v___x_1287_; 
lean_inc(v_toPure_1283_);
lean_dec(v_toBind_1282_);
lean_dec(v_stop_1278_);
lean_dec_ref(v_as_1277_);
lean_dec(v_f_1276_);
lean_dec_ref(v_inst_1275_);
v___x_1287_ = lean_apply_2(v_toPure_1283_, lean_box(0), v_b_1280_);
return v___x_1287_;
}
else
{
lean_object* v_one_1288_; lean_object* v_n_1289_; lean_object* v___f_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; 
v_one_1288_ = lean_unsigned_to_nat(1u);
v_n_1289_ = lean_nat_sub(v_i_1279_, v_one_1288_);
lean_inc(v_n_1289_);
lean_inc_ref(v_as_1277_);
lean_inc(v_f_1276_);
v___f_1290_ = lean_alloc_closure((void*)(l_Array_foldrM_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1290_, 0, v_inst_1275_);
lean_closure_set(v___f_1290_, 1, v_f_1276_);
lean_closure_set(v___f_1290_, 2, v_as_1277_);
lean_closure_set(v___f_1290_, 3, v_stop_1278_);
lean_closure_set(v___f_1290_, 4, v_n_1289_);
v___x_1291_ = lean_array_fget(v_as_1277_, v_n_1289_);
lean_dec(v_n_1289_);
lean_dec_ref(v_as_1277_);
v___x_1292_ = lean_apply_2(v_f_1276_, v___x_1291_, v_b_1280_);
v___x_1293_ = lean_apply_4(v_toBind_1282_, lean_box(0), lean_box(0), v___x_1292_, v___f_1290_);
return v___x_1293_;
}
}
else
{
lean_object* v___x_1294_; 
lean_inc(v_toPure_1283_);
lean_dec(v_toBind_1282_);
lean_dec(v_stop_1278_);
lean_dec_ref(v_as_1277_);
lean_dec(v_f_1276_);
lean_dec_ref(v_inst_1275_);
v___x_1294_ = lean_apply_2(v_toPure_1283_, lean_box(0), v_b_1280_);
return v___x_1294_;
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0(lean_object* v_inst_1295_, lean_object* v_f_1296_, lean_object* v_as_1297_, lean_object* v_stop_1298_, lean_object* v_n_1299_, lean_object* v_____do__lift_1300_){
_start:
{
lean_object* v___x_1301_; 
v___x_1301_ = l_Array_foldrM_fold___redArg(v_inst_1295_, v_f_1296_, v_as_1297_, v_stop_1298_, v_n_1299_, v_____do__lift_1300_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___boxed(lean_object* v_inst_1302_, lean_object* v_f_1303_, lean_object* v_as_1304_, lean_object* v_stop_1305_, lean_object* v_i_1306_, lean_object* v_b_1307_){
_start:
{
lean_object* v_res_1308_; 
v_res_1308_ = l_Array_foldrM_fold___redArg(v_inst_1302_, v_f_1303_, v_as_1304_, v_stop_1305_, v_i_1306_, v_b_1307_);
lean_dec(v_i_1306_);
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold(lean_object* v_00_u03b1_1309_, lean_object* v_00_u03b2_1310_, lean_object* v_m_1311_, lean_object* v_inst_1312_, lean_object* v_f_1313_, lean_object* v_as_1314_, lean_object* v_stop_1315_, lean_object* v_i_1316_, lean_object* v_h_1317_, lean_object* v_b_1318_){
_start:
{
lean_object* v___x_1319_; 
v___x_1319_ = l_Array_foldrM_fold___redArg(v_inst_1312_, v_f_1313_, v_as_1314_, v_stop_1315_, v_i_1316_, v_b_1318_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___boxed(lean_object* v_00_u03b1_1320_, lean_object* v_00_u03b2_1321_, lean_object* v_m_1322_, lean_object* v_inst_1323_, lean_object* v_f_1324_, lean_object* v_as_1325_, lean_object* v_stop_1326_, lean_object* v_i_1327_, lean_object* v_h_1328_, lean_object* v_b_1329_){
_start:
{
lean_object* v_res_1330_; 
v_res_1330_ = l_Array_foldrM_fold(v_00_u03b1_1320_, v_00_u03b2_1321_, v_m_1322_, v_inst_1323_, v_f_1324_, v_as_1325_, v_stop_1326_, v_i_1327_, v_h_1328_, v_b_1329_);
lean_dec(v_i_1327_);
return v_res_1330_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0___boxed(lean_object* v_i_1331_, lean_object* v_bs_x27_1332_, lean_object* v_inst_1333_, lean_object* v_f_1334_, lean_object* v_sz_1335_, lean_object* v_vNew_1336_){
_start:
{
size_t v_i_boxed_1337_; size_t v_sz_boxed_1338_; lean_object* v_res_1339_; 
v_i_boxed_1337_ = lean_unbox_usize(v_i_1331_);
lean_dec(v_i_1331_);
v_sz_boxed_1338_ = lean_unbox_usize(v_sz_1335_);
lean_dec(v_sz_1335_);
v_res_1339_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0(v_i_boxed_1337_, v_bs_x27_1332_, v_inst_1333_, v_f_1334_, v_sz_boxed_1338_, v_vNew_1336_);
return v_res_1339_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(lean_object* v_inst_1340_, lean_object* v_f_1341_, size_t v_sz_1342_, size_t v_i_1343_, lean_object* v_bs_1344_){
_start:
{
lean_object* v_toApplicative_1345_; lean_object* v_toBind_1346_; lean_object* v_toPure_1347_; uint8_t v___x_1348_; 
v_toApplicative_1345_ = lean_ctor_get(v_inst_1340_, 0);
v_toBind_1346_ = lean_ctor_get(v_inst_1340_, 1);
lean_inc(v_toBind_1346_);
v_toPure_1347_ = lean_ctor_get(v_toApplicative_1345_, 1);
v___x_1348_ = lean_usize_dec_lt(v_i_1343_, v_sz_1342_);
if (v___x_1348_ == 0)
{
lean_object* v___x_1349_; 
lean_inc(v_toPure_1347_);
lean_dec(v_toBind_1346_);
lean_dec(v_f_1341_);
lean_dec_ref(v_inst_1340_);
v___x_1349_ = lean_apply_2(v_toPure_1347_, lean_box(0), v_bs_1344_);
return v___x_1349_;
}
else
{
lean_object* v_v_1350_; lean_object* v___x_1351_; lean_object* v_bs_x27_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___f_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; 
v_v_1350_ = lean_array_uget(v_bs_1344_, v_i_1343_);
v___x_1351_ = lean_unsigned_to_nat(0u);
v_bs_x27_1352_ = lean_array_uset(v_bs_1344_, v_i_1343_, v___x_1351_);
v___x_1353_ = lean_box_usize(v_i_1343_);
v___x_1354_ = lean_box_usize(v_sz_1342_);
lean_inc(v_f_1341_);
v___f_1355_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1355_, 0, v___x_1353_);
lean_closure_set(v___f_1355_, 1, v_bs_x27_1352_);
lean_closure_set(v___f_1355_, 2, v_inst_1340_);
lean_closure_set(v___f_1355_, 3, v_f_1341_);
lean_closure_set(v___f_1355_, 4, v___x_1354_);
v___x_1356_ = lean_apply_1(v_f_1341_, v_v_1350_);
v___x_1357_ = lean_apply_4(v_toBind_1346_, lean_box(0), lean_box(0), v___x_1356_, v___f_1355_);
return v___x_1357_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0(size_t v_i_1358_, lean_object* v_bs_x27_1359_, lean_object* v_inst_1360_, lean_object* v_f_1361_, size_t v_sz_1362_, lean_object* v_vNew_1363_){
_start:
{
size_t v___x_1364_; size_t v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; 
v___x_1364_ = ((size_t)1ULL);
v___x_1365_ = lean_usize_add(v_i_1358_, v___x_1364_);
v___x_1366_ = lean_array_uset(v_bs_x27_1359_, v_i_1358_, v_vNew_1363_);
v___x_1367_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1360_, v_f_1361_, v_sz_1362_, v___x_1365_, v___x_1366_);
return v___x_1367_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___boxed(lean_object* v_inst_1368_, lean_object* v_f_1369_, lean_object* v_sz_1370_, lean_object* v_i_1371_, lean_object* v_bs_1372_){
_start:
{
size_t v_sz_boxed_1373_; size_t v_i_boxed_1374_; lean_object* v_res_1375_; 
v_sz_boxed_1373_ = lean_unbox_usize(v_sz_1370_);
lean_dec(v_sz_1370_);
v_i_boxed_1374_ = lean_unbox_usize(v_i_1371_);
lean_dec(v_i_1371_);
v_res_1375_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1368_, v_f_1369_, v_sz_boxed_1373_, v_i_boxed_1374_, v_bs_1372_);
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object* v_00_u03b1_1376_, lean_object* v_00_u03b2_1377_, lean_object* v_m_1378_, lean_object* v_inst_1379_, lean_object* v_f_1380_, size_t v_sz_1381_, size_t v_i_1382_, lean_object* v_bs_1383_){
_start:
{
lean_object* v___x_1384_; 
v___x_1384_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1379_, v_f_1380_, v_sz_1381_, v_i_1382_, v_bs_1383_);
return v___x_1384_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___boxed(lean_object* v_00_u03b1_1385_, lean_object* v_00_u03b2_1386_, lean_object* v_m_1387_, lean_object* v_inst_1388_, lean_object* v_f_1389_, lean_object* v_sz_1390_, lean_object* v_i_1391_, lean_object* v_bs_1392_){
_start:
{
size_t v_sz_boxed_1393_; size_t v_i_boxed_1394_; lean_object* v_res_1395_; 
v_sz_boxed_1393_ = lean_unbox_usize(v_sz_1390_);
lean_dec(v_sz_1390_);
v_i_boxed_1394_ = lean_unbox_usize(v_i_1391_);
lean_dec(v_i_1391_);
v_res_1395_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(v_00_u03b1_1385_, v_00_u03b2_1386_, v_m_1387_, v_inst_1388_, v_f_1389_, v_sz_boxed_1393_, v_i_boxed_1394_, v_bs_1392_);
return v_res_1395_;
}
}
LEAN_EXPORT lean_object* l_Array_mapMUnsafe___redArg(lean_object* v_inst_1396_, lean_object* v_f_1397_, lean_object* v_as_1398_){
_start:
{
size_t v_sz_1399_; size_t v___x_1400_; lean_object* v___x_1401_; 
v_sz_1399_ = lean_array_size(v_as_1398_);
v___x_1400_ = ((size_t)0ULL);
v___x_1401_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1396_, v_f_1397_, v_sz_1399_, v___x_1400_, v_as_1398_);
return v___x_1401_;
}
}
LEAN_EXPORT lean_object* l_Array_mapMUnsafe(lean_object* v_00_u03b1_1402_, lean_object* v_00_u03b2_1403_, lean_object* v_m_1404_, lean_object* v_inst_1405_, lean_object* v_f_1406_, lean_object* v_as_1407_){
_start:
{
size_t v_sz_1408_; size_t v___x_1409_; lean_object* v___x_1410_; 
v_sz_1408_ = lean_array_size(v_as_1407_);
v___x_1409_ = ((size_t)0ULL);
v___x_1410_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1405_, v_f_1406_, v_sz_1408_, v___x_1409_, v_as_1407_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0___boxed(lean_object* v_i_1411_, lean_object* v_bs_1412_, lean_object* v_inst_1413_, lean_object* v_f_1414_, lean_object* v_as_1415_, lean_object* v_____do__lift_1416_){
_start:
{
lean_object* v_res_1417_; 
v_res_1417_ = l_Array_mapM_map___redArg___lam__0(v_i_1411_, v_bs_1412_, v_inst_1413_, v_f_1414_, v_as_1415_, v_____do__lift_1416_);
lean_dec(v_i_1411_);
return v_res_1417_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg(lean_object* v_inst_1418_, lean_object* v_f_1419_, lean_object* v_as_1420_, lean_object* v_i_1421_, lean_object* v_bs_1422_){
_start:
{
lean_object* v_toApplicative_1423_; lean_object* v_toBind_1424_; lean_object* v_toPure_1425_; lean_object* v___x_1426_; uint8_t v___x_1427_; 
v_toApplicative_1423_ = lean_ctor_get(v_inst_1418_, 0);
v_toBind_1424_ = lean_ctor_get(v_inst_1418_, 1);
lean_inc(v_toBind_1424_);
v_toPure_1425_ = lean_ctor_get(v_toApplicative_1423_, 1);
v___x_1426_ = lean_array_get_size(v_as_1420_);
v___x_1427_ = lean_nat_dec_lt(v_i_1421_, v___x_1426_);
if (v___x_1427_ == 0)
{
lean_object* v___x_1428_; 
lean_inc(v_toPure_1425_);
lean_dec(v_toBind_1424_);
lean_dec(v_i_1421_);
lean_dec_ref(v_as_1420_);
lean_dec(v_f_1419_);
lean_dec_ref(v_inst_1418_);
v___x_1428_ = lean_apply_2(v_toPure_1425_, lean_box(0), v_bs_1422_);
return v___x_1428_;
}
else
{
lean_object* v___f_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; 
lean_inc_ref(v_as_1420_);
lean_inc(v_f_1419_);
lean_inc(v_i_1421_);
v___f_1429_ = lean_alloc_closure((void*)(l_Array_mapM_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1429_, 0, v_i_1421_);
lean_closure_set(v___f_1429_, 1, v_bs_1422_);
lean_closure_set(v___f_1429_, 2, v_inst_1418_);
lean_closure_set(v___f_1429_, 3, v_f_1419_);
lean_closure_set(v___f_1429_, 4, v_as_1420_);
v___x_1430_ = lean_array_fget(v_as_1420_, v_i_1421_);
lean_dec(v_i_1421_);
lean_dec_ref(v_as_1420_);
v___x_1431_ = lean_apply_1(v_f_1419_, v___x_1430_);
v___x_1432_ = lean_apply_4(v_toBind_1424_, lean_box(0), lean_box(0), v___x_1431_, v___f_1429_);
return v___x_1432_;
}
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0(lean_object* v_i_1433_, lean_object* v_bs_1434_, lean_object* v_inst_1435_, lean_object* v_f_1436_, lean_object* v_as_1437_, lean_object* v_____do__lift_1438_){
_start:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___x_1439_ = lean_unsigned_to_nat(1u);
v___x_1440_ = lean_nat_add(v_i_1433_, v___x_1439_);
v___x_1441_ = lean_array_push(v_bs_1434_, v_____do__lift_1438_);
v___x_1442_ = l_Array_mapM_map___redArg(v_inst_1435_, v_f_1436_, v_as_1437_, v___x_1440_, v___x_1441_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map(lean_object* v_00_u03b1_1443_, lean_object* v_00_u03b2_1444_, lean_object* v_m_1445_, lean_object* v_inst_1446_, lean_object* v_f_1447_, lean_object* v_as_1448_, lean_object* v_i_1449_, lean_object* v_bs_1450_){
_start:
{
lean_object* v___x_1451_; 
v___x_1451_ = l_Array_mapM_map___redArg(v_inst_1446_, v_f_1447_, v_as_1448_, v_i_1449_, v_bs_1450_);
return v___x_1451_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0___boxed(lean_object* v_i_1452_, lean_object* v_bs_x27_1453_, lean_object* v_inst_1454_, lean_object* v_f_1455_, lean_object* v_sz_1456_, lean_object* v_vNew_1457_){
_start:
{
size_t v_i_boxed_1458_; size_t v_sz_boxed_1459_; lean_object* v_res_1460_; 
v_i_boxed_1458_ = lean_unbox_usize(v_i_1452_);
lean_dec(v_i_1452_);
v_sz_boxed_1459_ = lean_unbox_usize(v_sz_1456_);
lean_dec(v_sz_1456_);
v_res_1460_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0(v_i_boxed_1458_, v_bs_x27_1453_, v_inst_1454_, v_f_1455_, v_sz_boxed_1459_, v_vNew_1457_);
return v_res_1460_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(lean_object* v_inst_1461_, lean_object* v_f_1462_, size_t v_sz_1463_, size_t v_i_1464_, lean_object* v_bs_1465_){
_start:
{
lean_object* v_toApplicative_1466_; lean_object* v_toBind_1467_; lean_object* v_toPure_1468_; uint8_t v___x_1469_; 
v_toApplicative_1466_ = lean_ctor_get(v_inst_1461_, 0);
v_toBind_1467_ = lean_ctor_get(v_inst_1461_, 1);
lean_inc(v_toBind_1467_);
v_toPure_1468_ = lean_ctor_get(v_toApplicative_1466_, 1);
v___x_1469_ = lean_usize_dec_lt(v_i_1464_, v_sz_1463_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; 
lean_inc(v_toPure_1468_);
lean_dec(v_toBind_1467_);
lean_dec(v_f_1462_);
lean_dec_ref(v_inst_1461_);
v___x_1470_ = lean_apply_2(v_toPure_1468_, lean_box(0), v_bs_1465_);
return v___x_1470_;
}
else
{
lean_object* v_v_1471_; lean_object* v___x_1472_; lean_object* v_bs_x27_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___f_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; 
v_v_1471_ = lean_array_uget(v_bs_1465_, v_i_1464_);
v___x_1472_ = lean_unsigned_to_nat(0u);
v_bs_x27_1473_ = lean_array_uset(v_bs_1465_, v_i_1464_, v___x_1472_);
v___x_1474_ = lean_box_usize(v_i_1464_);
v___x_1475_ = lean_box_usize(v_sz_1463_);
lean_inc(v_f_1462_);
v___f_1476_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1476_, 0, v___x_1474_);
lean_closure_set(v___f_1476_, 1, v_bs_x27_1473_);
lean_closure_set(v___f_1476_, 2, v_inst_1461_);
lean_closure_set(v___f_1476_, 3, v_f_1462_);
lean_closure_set(v___f_1476_, 4, v___x_1475_);
v___x_1477_ = lean_usize_to_nat(v_i_1464_);
v___x_1478_ = lean_apply_3(v_f_1462_, v___x_1477_, v_v_1471_, lean_box(0));
v___x_1479_ = lean_apply_4(v_toBind_1467_, lean_box(0), lean_box(0), v___x_1478_, v___f_1476_);
return v___x_1479_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0(size_t v_i_1480_, lean_object* v_bs_x27_1481_, lean_object* v_inst_1482_, lean_object* v_f_1483_, size_t v_sz_1484_, lean_object* v_vNew_1485_){
_start:
{
size_t v___x_1486_; size_t v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1486_ = ((size_t)1ULL);
v___x_1487_ = lean_usize_add(v_i_1480_, v___x_1486_);
v___x_1488_ = lean_array_uset(v_bs_x27_1481_, v_i_1480_, v_vNew_1485_);
v___x_1489_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1482_, v_f_1483_, v_sz_1484_, v___x_1487_, v___x_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___boxed(lean_object* v_inst_1490_, lean_object* v_f_1491_, lean_object* v_sz_1492_, lean_object* v_i_1493_, lean_object* v_bs_1494_){
_start:
{
size_t v_sz_boxed_1495_; size_t v_i_boxed_1496_; lean_object* v_res_1497_; 
v_sz_boxed_1495_ = lean_unbox_usize(v_sz_1492_);
lean_dec(v_sz_1492_);
v_i_boxed_1496_ = lean_unbox_usize(v_i_1493_);
lean_dec(v_i_1493_);
v_res_1497_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1490_, v_f_1491_, v_sz_boxed_1495_, v_i_boxed_1496_, v_bs_1494_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_object* v_00_u03b1_1498_, lean_object* v_00_u03b2_1499_, lean_object* v_m_1500_, lean_object* v_inst_1501_, lean_object* v_as_1502_, lean_object* v_f_1503_, size_t v_sz_1504_, size_t v_i_1505_, lean_object* v_bs_1506_){
_start:
{
lean_object* v___x_1507_; 
v___x_1507_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1501_, v_f_1503_, v_sz_1504_, v_i_1505_, v_bs_1506_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___boxed(lean_object* v_00_u03b1_1508_, lean_object* v_00_u03b2_1509_, lean_object* v_m_1510_, lean_object* v_inst_1511_, lean_object* v_as_1512_, lean_object* v_f_1513_, lean_object* v_sz_1514_, lean_object* v_i_1515_, lean_object* v_bs_1516_){
_start:
{
size_t v_sz_boxed_1517_; size_t v_i_boxed_1518_; lean_object* v_res_1519_; 
v_sz_boxed_1517_ = lean_unbox_usize(v_sz_1514_);
lean_dec(v_sz_1514_);
v_i_boxed_1518_ = lean_unbox_usize(v_i_1515_);
lean_dec(v_i_1515_);
v_res_1519_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(v_00_u03b1_1508_, v_00_u03b2_1509_, v_m_1510_, v_inst_1511_, v_as_1512_, v_f_1513_, v_sz_boxed_1517_, v_i_boxed_1518_, v_bs_1516_);
lean_dec_ref(v_as_1512_);
return v_res_1519_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe___redArg(lean_object* v_inst_1520_, lean_object* v_as_1521_, lean_object* v_f_1522_){
_start:
{
size_t v_sz_1523_; size_t v___x_1524_; lean_object* v___x_1525_; 
v_sz_1523_ = lean_array_size(v_as_1521_);
v___x_1524_ = ((size_t)0ULL);
v___x_1525_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1520_, v_f_1522_, v_sz_1523_, v___x_1524_, v_as_1521_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe(lean_object* v_00_u03b1_1526_, lean_object* v_00_u03b2_1527_, lean_object* v_m_1528_, lean_object* v_inst_1529_, lean_object* v_as_1530_, lean_object* v_f_1531_){
_start:
{
size_t v_sz_1532_; size_t v___x_1533_; lean_object* v___x_1534_; 
v_sz_1532_ = lean_array_size(v_as_1530_);
v___x_1533_ = ((size_t)0ULL);
v___x_1534_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1529_, v_f_1531_, v_sz_1532_, v___x_1533_, v_as_1530_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0___boxed(lean_object* v_j_1535_, lean_object* v_bs_1536_, lean_object* v_inst_1537_, lean_object* v_as_1538_, lean_object* v_f_1539_, lean_object* v_n_1540_, lean_object* v_____do__lift_1541_){
_start:
{
lean_object* v_res_1542_; 
v_res_1542_ = l_Array_mapFinIdxM_map___redArg___lam__0(v_j_1535_, v_bs_1536_, v_inst_1537_, v_as_1538_, v_f_1539_, v_n_1540_, v_____do__lift_1541_);
lean_dec(v_n_1540_);
lean_dec(v_j_1535_);
return v_res_1542_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg(lean_object* v_inst_1543_, lean_object* v_as_1544_, lean_object* v_f_1545_, lean_object* v_i_1546_, lean_object* v_j_1547_, lean_object* v_bs_1548_){
_start:
{
lean_object* v_toApplicative_1549_; lean_object* v_toBind_1550_; lean_object* v_toPure_1551_; lean_object* v_zero_1552_; uint8_t v_isZero_1553_; 
v_toApplicative_1549_ = lean_ctor_get(v_inst_1543_, 0);
v_toBind_1550_ = lean_ctor_get(v_inst_1543_, 1);
lean_inc(v_toBind_1550_);
v_toPure_1551_ = lean_ctor_get(v_toApplicative_1549_, 1);
v_zero_1552_ = lean_unsigned_to_nat(0u);
v_isZero_1553_ = lean_nat_dec_eq(v_i_1546_, v_zero_1552_);
if (v_isZero_1553_ == 1)
{
lean_object* v___x_1554_; 
lean_inc(v_toPure_1551_);
lean_dec(v_toBind_1550_);
lean_dec(v_j_1547_);
lean_dec(v_f_1545_);
lean_dec_ref(v_as_1544_);
lean_dec_ref(v_inst_1543_);
v___x_1554_ = lean_apply_2(v_toPure_1551_, lean_box(0), v_bs_1548_);
return v___x_1554_;
}
else
{
lean_object* v_one_1555_; lean_object* v_n_1556_; lean_object* v___f_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; 
v_one_1555_ = lean_unsigned_to_nat(1u);
v_n_1556_ = lean_nat_sub(v_i_1546_, v_one_1555_);
lean_inc(v_f_1545_);
lean_inc_ref(v_as_1544_);
lean_inc(v_j_1547_);
v___f_1557_ = lean_alloc_closure((void*)(l_Array_mapFinIdxM_map___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1557_, 0, v_j_1547_);
lean_closure_set(v___f_1557_, 1, v_bs_1548_);
lean_closure_set(v___f_1557_, 2, v_inst_1543_);
lean_closure_set(v___f_1557_, 3, v_as_1544_);
lean_closure_set(v___f_1557_, 4, v_f_1545_);
lean_closure_set(v___f_1557_, 5, v_n_1556_);
v___x_1558_ = lean_array_fget(v_as_1544_, v_j_1547_);
lean_dec_ref(v_as_1544_);
v___x_1559_ = lean_apply_3(v_f_1545_, v_j_1547_, v___x_1558_, lean_box(0));
v___x_1560_ = lean_apply_4(v_toBind_1550_, lean_box(0), lean_box(0), v___x_1559_, v___f_1557_);
return v___x_1560_;
}
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0(lean_object* v_j_1561_, lean_object* v_bs_1562_, lean_object* v_inst_1563_, lean_object* v_as_1564_, lean_object* v_f_1565_, lean_object* v_n_1566_, lean_object* v_____do__lift_1567_){
_start:
{
lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; 
v___x_1568_ = lean_unsigned_to_nat(1u);
v___x_1569_ = lean_nat_add(v_j_1561_, v___x_1568_);
v___x_1570_ = lean_array_push(v_bs_1562_, v_____do__lift_1567_);
v___x_1571_ = l_Array_mapFinIdxM_map___redArg(v_inst_1563_, v_as_1564_, v_f_1565_, v_n_1566_, v___x_1569_, v___x_1570_);
return v___x_1571_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___boxed(lean_object* v_inst_1572_, lean_object* v_as_1573_, lean_object* v_f_1574_, lean_object* v_i_1575_, lean_object* v_j_1576_, lean_object* v_bs_1577_){
_start:
{
lean_object* v_res_1578_; 
v_res_1578_ = l_Array_mapFinIdxM_map___redArg(v_inst_1572_, v_as_1573_, v_f_1574_, v_i_1575_, v_j_1576_, v_bs_1577_);
lean_dec(v_i_1575_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map(lean_object* v_00_u03b1_1579_, lean_object* v_00_u03b2_1580_, lean_object* v_m_1581_, lean_object* v_inst_1582_, lean_object* v_as_1583_, lean_object* v_f_1584_, lean_object* v_i_1585_, lean_object* v_j_1586_, lean_object* v_inv_1587_, lean_object* v_bs_1588_){
_start:
{
lean_object* v___x_1589_; 
v___x_1589_ = l_Array_mapFinIdxM_map___redArg(v_inst_1582_, v_as_1583_, v_f_1584_, v_i_1585_, v_j_1586_, v_bs_1588_);
return v___x_1589_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___boxed(lean_object* v_00_u03b1_1590_, lean_object* v_00_u03b2_1591_, lean_object* v_m_1592_, lean_object* v_inst_1593_, lean_object* v_as_1594_, lean_object* v_f_1595_, lean_object* v_i_1596_, lean_object* v_j_1597_, lean_object* v_inv_1598_, lean_object* v_bs_1599_){
_start:
{
lean_object* v_res_1600_; 
v_res_1600_ = l_Array_mapFinIdxM_map(v_00_u03b1_1590_, v_00_u03b2_1591_, v_m_1592_, v_inst_1593_, v_as_1594_, v_f_1595_, v_i_1596_, v_j_1597_, v_inv_1598_, v_bs_1599_);
lean_dec(v_i_1596_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg___lam__0(lean_object* v_f_1601_, lean_object* v_i_1602_, lean_object* v_a_1603_, lean_object* v_x_1604_){
_start:
{
lean_object* v___x_1605_; 
v___x_1605_ = lean_apply_2(v_f_1601_, v_i_1602_, v_a_1603_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg(lean_object* v_inst_1606_, lean_object* v_f_1607_, lean_object* v_as_1608_){
_start:
{
lean_object* v___f_1609_; size_t v_sz_1610_; size_t v___x_1611_; lean_object* v___x_1612_; 
v___f_1609_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1609_, 0, v_f_1607_);
v_sz_1610_ = lean_array_size(v_as_1608_);
v___x_1611_ = ((size_t)0ULL);
v___x_1612_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1606_, v___f_1609_, v_sz_1610_, v___x_1611_, v_as_1608_);
return v___x_1612_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM(lean_object* v_00_u03b1_1613_, lean_object* v_00_u03b2_1614_, lean_object* v_m_1615_, lean_object* v_inst_1616_, lean_object* v_f_1617_, lean_object* v_as_1618_){
_start:
{
lean_object* v___f_1619_; size_t v_sz_1620_; size_t v___x_1621_; lean_object* v___x_1622_; 
v___f_1619_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1619_, 0, v_f_1617_);
v_sz_1620_ = lean_array_size(v_as_1618_);
v___x_1621_ = ((size_t)0ULL);
v___x_1622_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1616_, v___f_1619_, v_sz_1620_, v___x_1621_, v_as_1618_);
return v___x_1622_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0___boxed(lean_object* v_i_1623_, lean_object* v_inst_1624_, lean_object* v_f_1625_, lean_object* v_as_1626_, lean_object* v_x_1627_){
_start:
{
lean_object* v_res_1628_; 
v_res_1628_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0(v_i_1623_, v_inst_1624_, v_f_1625_, v_as_1626_, v_x_1627_);
lean_dec(v_i_1623_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(lean_object* v_inst_1629_, lean_object* v_f_1630_, lean_object* v_as_1631_, lean_object* v_i_1632_){
_start:
{
lean_object* v___x_1633_; uint8_t v___x_1634_; 
v___x_1633_ = lean_array_get_size(v_as_1631_);
v___x_1634_ = lean_nat_dec_lt(v_i_1632_, v___x_1633_);
if (v___x_1634_ == 0)
{
lean_object* v_failure_1635_; lean_object* v___x_1636_; 
lean_dec(v_i_1632_);
lean_dec_ref(v_as_1631_);
lean_dec(v_f_1630_);
v_failure_1635_ = lean_ctor_get(v_inst_1629_, 1);
lean_inc(v_failure_1635_);
lean_dec_ref(v_inst_1629_);
v___x_1636_ = lean_apply_1(v_failure_1635_, lean_box(0));
return v___x_1636_;
}
else
{
lean_object* v_orElse_1637_; lean_object* v___f_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v_orElse_1637_ = lean_ctor_get(v_inst_1629_, 2);
lean_inc(v_orElse_1637_);
lean_inc_ref(v_as_1631_);
lean_inc(v_f_1630_);
lean_inc(v_i_1632_);
v___f_1638_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1638_, 0, v_i_1632_);
lean_closure_set(v___f_1638_, 1, v_inst_1629_);
lean_closure_set(v___f_1638_, 2, v_f_1630_);
lean_closure_set(v___f_1638_, 3, v_as_1631_);
v___x_1639_ = lean_array_fget(v_as_1631_, v_i_1632_);
lean_dec(v_i_1632_);
lean_dec_ref(v_as_1631_);
v___x_1640_ = lean_apply_1(v_f_1630_, v___x_1639_);
v___x_1641_ = lean_apply_3(v_orElse_1637_, lean_box(0), v___x_1640_, v___f_1638_);
return v___x_1641_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0(lean_object* v_i_1642_, lean_object* v_inst_1643_, lean_object* v_f_1644_, lean_object* v_as_1645_, lean_object* v_x_1646_){
_start:
{
lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; 
v___x_1647_ = lean_unsigned_to_nat(1u);
v___x_1648_ = lean_nat_add(v_i_1642_, v___x_1647_);
v___x_1649_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1643_, v_f_1644_, v_as_1645_, v___x_1648_);
return v___x_1649_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_object* v_00_u03b2_1650_, lean_object* v_00_u03b1_1651_, lean_object* v_m_1652_, lean_object* v_inst_1653_, lean_object* v_f_1654_, lean_object* v_as_1655_, lean_object* v_i_1656_){
_start:
{
lean_object* v___x_1657_; 
v___x_1657_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1653_, v_f_1654_, v_as_1655_, v_i_1656_);
return v___x_1657_;
}
}
LEAN_EXPORT lean_object* l_Array_firstM___redArg(lean_object* v_inst_1658_, lean_object* v_f_1659_, lean_object* v_as_1660_){
_start:
{
lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1661_ = lean_unsigned_to_nat(0u);
v___x_1662_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1658_, v_f_1659_, v_as_1660_, v___x_1661_);
return v___x_1662_;
}
}
LEAN_EXPORT lean_object* l_Array_firstM(lean_object* v_00_u03b2_1663_, lean_object* v_00_u03b1_1664_, lean_object* v_m_1665_, lean_object* v_inst_1666_, lean_object* v_f_1667_, lean_object* v_as_1668_){
_start:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1669_ = lean_unsigned_to_nat(0u);
v___x_1670_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1666_, v_f_1667_, v_as_1668_, v___x_1669_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__0(lean_object* v___x_1671_, lean_object* v_toPure_1672_, lean_object* v___x_1673_, lean_object* v_____do__lift_1674_){
_start:
{
if (lean_obj_tag(v_____do__lift_1674_) == 0)
{
lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1675_, 0, v___x_1671_);
v___x_1676_ = lean_apply_2(v_toPure_1672_, lean_box(0), v___x_1675_);
return v___x_1676_;
}
else
{
lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
lean_dec_ref(v___x_1671_);
v___x_1677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1677_, 0, v_____do__lift_1674_);
v___x_1678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1677_);
lean_ctor_set(v___x_1678_, 1, v___x_1673_);
v___x_1679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1679_, 0, v___x_1678_);
v___x_1680_ = lean_apply_2(v_toPure_1672_, lean_box(0), v___x_1679_);
return v___x_1680_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1(lean_object* v_f_1681_, lean_object* v_toBind_1682_, lean_object* v___f_1683_, lean_object* v_a_1684_, lean_object* v_x_1685_, lean_object* v___y_1686_){
_start:
{
lean_object* v___x_1687_; lean_object* v___x_1688_; 
v___x_1687_ = lean_apply_1(v_f_1681_, v_a_1684_);
v___x_1688_ = lean_apply_4(v_toBind_1682_, lean_box(0), lean_box(0), v___x_1687_, v___f_1683_);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1___boxed(lean_object* v_f_1689_, lean_object* v_toBind_1690_, lean_object* v___f_1691_, lean_object* v_a_1692_, lean_object* v_x_1693_, lean_object* v___y_1694_){
_start:
{
lean_object* v_res_1695_; 
v_res_1695_ = l_Array_findSomeM_x3f___redArg___lam__1(v_f_1689_, v_toBind_1690_, v___f_1691_, v_a_1692_, v_x_1693_, v___y_1694_);
lean_dec_ref(v___y_1694_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__2(lean_object* v_toPure_1696_, lean_object* v_____s_1697_){
_start:
{
lean_object* v_fst_1698_; 
v_fst_1698_ = lean_ctor_get(v_____s_1697_, 0);
lean_inc(v_fst_1698_);
lean_dec_ref(v_____s_1697_);
if (lean_obj_tag(v_fst_1698_) == 0)
{
lean_object* v___x_1699_; lean_object* v___x_1700_; 
v___x_1699_ = lean_box(0);
v___x_1700_ = lean_apply_2(v_toPure_1696_, lean_box(0), v___x_1699_);
return v___x_1700_;
}
else
{
lean_object* v_val_1701_; lean_object* v___x_1702_; 
v_val_1701_ = lean_ctor_get(v_fst_1698_, 0);
lean_inc(v_val_1701_);
lean_dec_ref_known(v_fst_1698_, 1);
v___x_1702_ = lean_apply_2(v_toPure_1696_, lean_box(0), v_val_1701_);
return v___x_1702_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg(lean_object* v_inst_1706_, lean_object* v_f_1707_, lean_object* v_as_1708_){
_start:
{
lean_object* v_toApplicative_1709_; lean_object* v_toBind_1710_; lean_object* v_toPure_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___f_1714_; lean_object* v___f_1715_; lean_object* v___f_1716_; size_t v_sz_1717_; size_t v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v_toApplicative_1709_ = lean_ctor_get(v_inst_1706_, 0);
v_toBind_1710_ = lean_ctor_get(v_inst_1706_, 1);
lean_inc_n(v_toBind_1710_, 2);
v_toPure_1711_ = lean_ctor_get(v_toApplicative_1709_, 1);
v___x_1712_ = lean_box(0);
v___x_1713_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1711_, 2);
v___f_1714_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1714_, 0, v___x_1713_);
lean_closure_set(v___f_1714_, 1, v_toPure_1711_);
lean_closure_set(v___f_1714_, 2, v___x_1712_);
v___f_1715_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1715_, 0, v_f_1707_);
lean_closure_set(v___f_1715_, 1, v_toBind_1710_);
lean_closure_set(v___f_1715_, 2, v___f_1714_);
v___f_1716_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1716_, 0, v_toPure_1711_);
v_sz_1717_ = lean_array_size(v_as_1708_);
v___x_1718_ = ((size_t)0ULL);
v___x_1719_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1706_, v_as_1708_, v___f_1715_, v_sz_1717_, v___x_1718_, v___x_1713_);
v___x_1720_ = lean_apply_4(v_toBind_1710_, lean_box(0), lean_box(0), v___x_1719_, v___f_1716_);
return v___x_1720_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f(lean_object* v_00_u03b1_1721_, lean_object* v_00_u03b2_1722_, lean_object* v_m_1723_, lean_object* v_inst_1724_, lean_object* v_f_1725_, lean_object* v_as_1726_){
_start:
{
lean_object* v_toApplicative_1727_; lean_object* v_toBind_1728_; lean_object* v_toPure_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___f_1732_; lean_object* v___f_1733_; lean_object* v___f_1734_; size_t v_sz_1735_; size_t v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; 
v_toApplicative_1727_ = lean_ctor_get(v_inst_1724_, 0);
v_toBind_1728_ = lean_ctor_get(v_inst_1724_, 1);
lean_inc_n(v_toBind_1728_, 2);
v_toPure_1729_ = lean_ctor_get(v_toApplicative_1727_, 1);
v___x_1730_ = lean_box(0);
v___x_1731_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1729_, 2);
v___f_1732_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1732_, 0, v___x_1731_);
lean_closure_set(v___f_1732_, 1, v_toPure_1729_);
lean_closure_set(v___f_1732_, 2, v___x_1730_);
v___f_1733_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1733_, 0, v_f_1725_);
lean_closure_set(v___f_1733_, 1, v_toBind_1728_);
lean_closure_set(v___f_1733_, 2, v___f_1732_);
v___f_1734_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1734_, 0, v_toPure_1729_);
v_sz_1735_ = lean_array_size(v_as_1726_);
v___x_1736_ = ((size_t)0ULL);
v___x_1737_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1724_, v_as_1726_, v___f_1733_, v_sz_1735_, v___x_1736_, v___x_1731_);
v___x_1738_ = lean_apply_4(v_toBind_1728_, lean_box(0), lean_box(0), v___x_1737_, v___f_1734_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0(lean_object* v___x_1739_, lean_object* v_toPure_1740_, lean_object* v_a_1741_, lean_object* v___x_1742_, uint8_t v_____do__lift_1743_){
_start:
{
if (v_____do__lift_1743_ == 0)
{
lean_object* v___x_1744_; lean_object* v___x_1745_; 
lean_dec(v_a_1741_);
v___x_1744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1739_);
v___x_1745_ = lean_apply_2(v_toPure_1740_, lean_box(0), v___x_1744_);
return v___x_1745_;
}
else
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
lean_dec_ref(v___x_1739_);
v___x_1746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1746_, 0, v_a_1741_);
v___x_1747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1747_, 0, v___x_1746_);
v___x_1748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1747_);
lean_ctor_set(v___x_1748_, 1, v___x_1742_);
v___x_1749_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1748_);
v___x_1750_ = lean_apply_2(v_toPure_1740_, lean_box(0), v___x_1749_);
return v___x_1750_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0___boxed(lean_object* v___x_1751_, lean_object* v_toPure_1752_, lean_object* v_a_1753_, lean_object* v___x_1754_, lean_object* v_____do__lift_1755_){
_start:
{
uint8_t v_____do__lift_184__boxed_1756_; lean_object* v_res_1757_; 
v_____do__lift_184__boxed_1756_ = lean_unbox(v_____do__lift_1755_);
v_res_1757_ = l_Array_findM_x3f___redArg___lam__0(v___x_1751_, v_toPure_1752_, v_a_1753_, v___x_1754_, v_____do__lift_184__boxed_1756_);
return v_res_1757_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1(lean_object* v___x_1758_, lean_object* v_toPure_1759_, lean_object* v___x_1760_, lean_object* v_p_1761_, lean_object* v_toBind_1762_, lean_object* v_a_1763_, lean_object* v_x_1764_, lean_object* v___y_1765_){
_start:
{
lean_object* v___f_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; 
lean_inc(v_a_1763_);
v___f_1766_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1766_, 0, v___x_1758_);
lean_closure_set(v___f_1766_, 1, v_toPure_1759_);
lean_closure_set(v___f_1766_, 2, v_a_1763_);
lean_closure_set(v___f_1766_, 3, v___x_1760_);
v___x_1767_ = lean_apply_1(v_p_1761_, v_a_1763_);
v___x_1768_ = lean_apply_4(v_toBind_1762_, lean_box(0), lean_box(0), v___x_1767_, v___f_1766_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1___boxed(lean_object* v___x_1769_, lean_object* v_toPure_1770_, lean_object* v___x_1771_, lean_object* v_p_1772_, lean_object* v_toBind_1773_, lean_object* v_a_1774_, lean_object* v_x_1775_, lean_object* v___y_1776_){
_start:
{
lean_object* v_res_1777_; 
v_res_1777_ = l_Array_findM_x3f___redArg___lam__1(v___x_1769_, v_toPure_1770_, v___x_1771_, v_p_1772_, v_toBind_1773_, v_a_1774_, v_x_1775_, v___y_1776_);
lean_dec_ref(v___y_1776_);
return v_res_1777_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg(lean_object* v_inst_1778_, lean_object* v_p_1779_, lean_object* v_as_1780_){
_start:
{
lean_object* v_toApplicative_1781_; lean_object* v_toBind_1782_; lean_object* v_toPure_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___f_1786_; lean_object* v___f_1787_; size_t v_sz_1788_; size_t v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
v_toApplicative_1781_ = lean_ctor_get(v_inst_1778_, 0);
v_toBind_1782_ = lean_ctor_get(v_inst_1778_, 1);
lean_inc_n(v_toBind_1782_, 2);
v_toPure_1783_ = lean_ctor_get(v_toApplicative_1781_, 1);
v___x_1784_ = lean_box(0);
v___x_1785_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1783_, 2);
v___f_1786_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1786_, 0, v___x_1785_);
lean_closure_set(v___f_1786_, 1, v_toPure_1783_);
lean_closure_set(v___f_1786_, 2, v___x_1784_);
lean_closure_set(v___f_1786_, 3, v_p_1779_);
lean_closure_set(v___f_1786_, 4, v_toBind_1782_);
v___f_1787_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1787_, 0, v_toPure_1783_);
v_sz_1788_ = lean_array_size(v_as_1780_);
v___x_1789_ = ((size_t)0ULL);
v___x_1790_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1778_, v_as_1780_, v___f_1786_, v_sz_1788_, v___x_1789_, v___x_1785_);
v___x_1791_ = lean_apply_4(v_toBind_1782_, lean_box(0), lean_box(0), v___x_1790_, v___f_1787_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f(lean_object* v_m_1792_, lean_object* v_00_u03b1_1793_, lean_object* v_inst_1794_, lean_object* v_p_1795_, lean_object* v_as_1796_){
_start:
{
lean_object* v_toApplicative_1797_; lean_object* v_toBind_1798_; lean_object* v_toPure_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___f_1802_; lean_object* v___f_1803_; size_t v_sz_1804_; size_t v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; 
v_toApplicative_1797_ = lean_ctor_get(v_inst_1794_, 0);
v_toBind_1798_ = lean_ctor_get(v_inst_1794_, 1);
lean_inc_n(v_toBind_1798_, 2);
v_toPure_1799_ = lean_ctor_get(v_toApplicative_1797_, 1);
v___x_1800_ = lean_box(0);
v___x_1801_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1799_, 2);
v___f_1802_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1802_, 0, v___x_1801_);
lean_closure_set(v___f_1802_, 1, v_toPure_1799_);
lean_closure_set(v___f_1802_, 2, v___x_1800_);
lean_closure_set(v___f_1802_, 3, v_p_1795_);
lean_closure_set(v___f_1802_, 4, v_toBind_1798_);
v___f_1803_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1803_, 0, v_toPure_1799_);
v_sz_1804_ = lean_array_size(v_as_1796_);
v___x_1805_ = ((size_t)0ULL);
v___x_1806_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1794_, v_as_1796_, v___f_1802_, v_sz_1804_, v___x_1805_, v___x_1801_);
v___x_1807_ = lean_apply_4(v_toBind_1798_, lean_box(0), lean_box(0), v___x_1806_, v___f_1803_);
return v___x_1807_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0(lean_object* v_snd_1808_, lean_object* v___x_1809_, lean_object* v_toPure_1810_, uint8_t v_____do__lift_1811_){
_start:
{
if (v_____do__lift_1811_ == 0)
{
lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; 
v___x_1812_ = lean_unsigned_to_nat(1u);
v___x_1813_ = lean_nat_add(v_snd_1808_, v___x_1812_);
lean_dec(v_snd_1808_);
v___x_1814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1814_, 0, v___x_1809_);
lean_ctor_set(v___x_1814_, 1, v___x_1813_);
v___x_1815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1815_, 0, v___x_1814_);
v___x_1816_ = lean_apply_2(v_toPure_1810_, lean_box(0), v___x_1815_);
return v___x_1816_;
}
else
{
lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; 
lean_dec(v___x_1809_);
lean_inc(v_snd_1808_);
v___x_1817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1817_, 0, v_snd_1808_);
v___x_1818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1818_, 0, v___x_1817_);
v___x_1819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1818_);
lean_ctor_set(v___x_1819_, 1, v_snd_1808_);
v___x_1820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1820_, 0, v___x_1819_);
v___x_1821_ = lean_apply_2(v_toPure_1810_, lean_box(0), v___x_1820_);
return v___x_1821_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0___boxed(lean_object* v_snd_1822_, lean_object* v___x_1823_, lean_object* v_toPure_1824_, lean_object* v_____do__lift_1825_){
_start:
{
uint8_t v_____do__lift_215__boxed_1826_; lean_object* v_res_1827_; 
v_____do__lift_215__boxed_1826_ = lean_unbox(v_____do__lift_1825_);
v_res_1827_ = l_Array_findIdxM_x3f___redArg___lam__0(v_snd_1822_, v___x_1823_, v_toPure_1824_, v_____do__lift_215__boxed_1826_);
return v_res_1827_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__1(lean_object* v___x_1828_, lean_object* v_toPure_1829_, lean_object* v_p_1830_, lean_object* v_toBind_1831_, lean_object* v_a_1832_, lean_object* v_x_1833_, lean_object* v___y_1834_){
_start:
{
lean_object* v_snd_1835_; lean_object* v___f_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; 
v_snd_1835_ = lean_ctor_get(v___y_1834_, 1);
lean_inc(v_snd_1835_);
lean_dec_ref(v___y_1834_);
v___f_1836_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1836_, 0, v_snd_1835_);
lean_closure_set(v___f_1836_, 1, v___x_1828_);
lean_closure_set(v___f_1836_, 2, v_toPure_1829_);
v___x_1837_ = lean_apply_1(v_p_1830_, v_a_1832_);
v___x_1838_ = lean_apply_4(v_toBind_1831_, lean_box(0), lean_box(0), v___x_1837_, v___f_1836_);
return v___x_1838_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__2(lean_object* v_toPure_1839_, lean_object* v_____s_1840_){
_start:
{
lean_object* v_fst_1841_; 
v_fst_1841_ = lean_ctor_get(v_____s_1840_, 0);
lean_inc(v_fst_1841_);
lean_dec_ref(v_____s_1840_);
if (lean_obj_tag(v_fst_1841_) == 0)
{
lean_object* v___x_1842_; lean_object* v___x_1843_; 
v___x_1842_ = lean_box(0);
v___x_1843_ = lean_apply_2(v_toPure_1839_, lean_box(0), v___x_1842_);
return v___x_1843_;
}
else
{
lean_object* v_val_1844_; lean_object* v___x_1845_; 
v_val_1844_ = lean_ctor_get(v_fst_1841_, 0);
lean_inc(v_val_1844_);
lean_dec_ref_known(v_fst_1841_, 1);
v___x_1845_ = lean_apply_2(v_toPure_1839_, lean_box(0), v_val_1844_);
return v___x_1845_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg(lean_object* v_inst_1849_, lean_object* v_p_1850_, lean_object* v_as_1851_){
_start:
{
lean_object* v_toApplicative_1852_; lean_object* v_toBind_1853_; lean_object* v_toPure_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___f_1857_; lean_object* v___f_1858_; size_t v_sz_1859_; size_t v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; 
v_toApplicative_1852_ = lean_ctor_get(v_inst_1849_, 0);
v_toBind_1853_ = lean_ctor_get(v_inst_1849_, 1);
lean_inc_n(v_toBind_1853_, 2);
v_toPure_1854_ = lean_ctor_get(v_toApplicative_1852_, 1);
v___x_1855_ = lean_box(0);
v___x_1856_ = ((lean_object*)(l_Array_findIdxM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1854_, 2);
v___f_1857_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__1), 7, 4);
lean_closure_set(v___f_1857_, 0, v___x_1855_);
lean_closure_set(v___f_1857_, 1, v_toPure_1854_);
lean_closure_set(v___f_1857_, 2, v_p_1850_);
lean_closure_set(v___f_1857_, 3, v_toBind_1853_);
v___f_1858_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1858_, 0, v_toPure_1854_);
v_sz_1859_ = lean_array_size(v_as_1851_);
v___x_1860_ = ((size_t)0ULL);
v___x_1861_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1849_, v_as_1851_, v___f_1857_, v_sz_1859_, v___x_1860_, v___x_1856_);
v___x_1862_ = lean_apply_4(v_toBind_1853_, lean_box(0), lean_box(0), v___x_1861_, v___f_1858_);
return v___x_1862_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f(lean_object* v_00_u03b1_1863_, lean_object* v_m_1864_, lean_object* v_inst_1865_, lean_object* v_p_1866_, lean_object* v_as_1867_){
_start:
{
lean_object* v_toApplicative_1868_; lean_object* v_toBind_1869_; lean_object* v_toPure_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___f_1873_; lean_object* v___f_1874_; size_t v_sz_1875_; size_t v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v_toApplicative_1868_ = lean_ctor_get(v_inst_1865_, 0);
v_toBind_1869_ = lean_ctor_get(v_inst_1865_, 1);
lean_inc_n(v_toBind_1869_, 2);
v_toPure_1870_ = lean_ctor_get(v_toApplicative_1868_, 1);
v___x_1871_ = lean_box(0);
v___x_1872_ = ((lean_object*)(l_Array_findIdxM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1870_, 2);
v___f_1873_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__1), 7, 4);
lean_closure_set(v___f_1873_, 0, v___x_1871_);
lean_closure_set(v___f_1873_, 1, v_toPure_1870_);
lean_closure_set(v___f_1873_, 2, v_p_1866_);
lean_closure_set(v___f_1873_, 3, v_toBind_1869_);
v___f_1874_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1874_, 0, v_toPure_1870_);
v_sz_1875_ = lean_array_size(v_as_1867_);
v___x_1876_ = ((size_t)0ULL);
v___x_1877_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1865_, v_as_1867_, v___f_1873_, v_sz_1875_, v___x_1876_, v___x_1872_);
v___x_1878_ = lean_apply_4(v_toBind_1869_, lean_box(0), lean_box(0), v___x_1877_, v___f_1874_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0___boxed(lean_object* v_i_1879_, lean_object* v_inst_1880_, lean_object* v_p_1881_, lean_object* v_as_1882_, lean_object* v_stop_1883_, lean_object* v_toPure_1884_, lean_object* v___x_1885_, lean_object* v_____do__lift_1886_){
_start:
{
size_t v_i_boxed_1887_; size_t v_stop_boxed_1888_; uint8_t v___x_78__boxed_1889_; uint8_t v_____do__lift_79__boxed_1890_; lean_object* v_res_1891_; 
v_i_boxed_1887_ = lean_unbox_usize(v_i_1879_);
lean_dec(v_i_1879_);
v_stop_boxed_1888_ = lean_unbox_usize(v_stop_1883_);
lean_dec(v_stop_1883_);
v___x_78__boxed_1889_ = lean_unbox(v___x_1885_);
v_____do__lift_79__boxed_1890_ = lean_unbox(v_____do__lift_1886_);
v_res_1891_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0(v_i_boxed_1887_, v_inst_1880_, v_p_1881_, v_as_1882_, v_stop_boxed_1888_, v_toPure_1884_, v___x_78__boxed_1889_, v_____do__lift_79__boxed_1890_);
return v_res_1891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(lean_object* v_inst_1892_, lean_object* v_p_1893_, lean_object* v_as_1894_, size_t v_i_1895_, size_t v_stop_1896_){
_start:
{
lean_object* v_toApplicative_1897_; lean_object* v_toBind_1898_; lean_object* v_toPure_1899_; uint8_t v___x_1900_; 
v_toApplicative_1897_ = lean_ctor_get(v_inst_1892_, 0);
v_toBind_1898_ = lean_ctor_get(v_inst_1892_, 1);
lean_inc(v_toBind_1898_);
v_toPure_1899_ = lean_ctor_get(v_toApplicative_1897_, 1);
lean_inc(v_toPure_1899_);
v___x_1900_ = lean_usize_dec_eq(v_i_1895_, v_stop_1896_);
if (v___x_1900_ == 0)
{
uint8_t v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___f_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; 
v___x_1901_ = 1;
v___x_1902_ = lean_box_usize(v_i_1895_);
v___x_1903_ = lean_box_usize(v_stop_1896_);
v___x_1904_ = lean_box(v___x_1901_);
lean_inc_ref(v_as_1894_);
lean_inc(v_p_1893_);
v___f_1905_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_1905_, 0, v___x_1902_);
lean_closure_set(v___f_1905_, 1, v_inst_1892_);
lean_closure_set(v___f_1905_, 2, v_p_1893_);
lean_closure_set(v___f_1905_, 3, v_as_1894_);
lean_closure_set(v___f_1905_, 4, v___x_1903_);
lean_closure_set(v___f_1905_, 5, v_toPure_1899_);
lean_closure_set(v___f_1905_, 6, v___x_1904_);
v___x_1906_ = lean_array_uget(v_as_1894_, v_i_1895_);
lean_dec_ref(v_as_1894_);
v___x_1907_ = lean_apply_1(v_p_1893_, v___x_1906_);
v___x_1908_ = lean_apply_4(v_toBind_1898_, lean_box(0), lean_box(0), v___x_1907_, v___f_1905_);
return v___x_1908_;
}
else
{
uint8_t v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; 
lean_dec(v_toBind_1898_);
lean_dec_ref(v_as_1894_);
lean_dec(v_p_1893_);
lean_dec_ref(v_inst_1892_);
v___x_1909_ = 0;
v___x_1910_ = lean_box(v___x_1909_);
v___x_1911_ = lean_apply_2(v_toPure_1899_, lean_box(0), v___x_1910_);
return v___x_1911_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0(size_t v_i_1912_, lean_object* v_inst_1913_, lean_object* v_p_1914_, lean_object* v_as_1915_, size_t v_stop_1916_, lean_object* v_toPure_1917_, uint8_t v___x_1918_, uint8_t v_____do__lift_1919_){
_start:
{
if (v_____do__lift_1919_ == 0)
{
size_t v___x_1920_; size_t v___x_1921_; lean_object* v___x_1922_; 
lean_dec(v_toPure_1917_);
v___x_1920_ = ((size_t)1ULL);
v___x_1921_ = lean_usize_add(v_i_1912_, v___x_1920_);
v___x_1922_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1913_, v_p_1914_, v_as_1915_, v___x_1921_, v_stop_1916_);
return v___x_1922_;
}
else
{
lean_object* v___x_1923_; lean_object* v___x_1924_; 
lean_dec_ref(v_as_1915_);
lean_dec(v_p_1914_);
lean_dec_ref(v_inst_1913_);
v___x_1923_ = lean_box(v___x_1918_);
v___x_1924_ = lean_apply_2(v_toPure_1917_, lean_box(0), v___x_1923_);
return v___x_1924_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___boxed(lean_object* v_inst_1925_, lean_object* v_p_1926_, lean_object* v_as_1927_, lean_object* v_i_1928_, lean_object* v_stop_1929_){
_start:
{
size_t v_i_boxed_1930_; size_t v_stop_boxed_1931_; lean_object* v_res_1932_; 
v_i_boxed_1930_ = lean_unbox_usize(v_i_1928_);
lean_dec(v_i_1928_);
v_stop_boxed_1931_ = lean_unbox_usize(v_stop_1929_);
lean_dec(v_stop_1929_);
v_res_1932_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1925_, v_p_1926_, v_as_1927_, v_i_boxed_1930_, v_stop_boxed_1931_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object* v_00_u03b1_1933_, lean_object* v_m_1934_, lean_object* v_inst_1935_, lean_object* v_p_1936_, lean_object* v_as_1937_, size_t v_i_1938_, size_t v_stop_1939_){
_start:
{
lean_object* v___x_1940_; 
v___x_1940_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1935_, v_p_1936_, v_as_1937_, v_i_1938_, v_stop_1939_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___boxed(lean_object* v_00_u03b1_1941_, lean_object* v_m_1942_, lean_object* v_inst_1943_, lean_object* v_p_1944_, lean_object* v_as_1945_, lean_object* v_i_1946_, lean_object* v_stop_1947_){
_start:
{
size_t v_i_boxed_1948_; size_t v_stop_boxed_1949_; lean_object* v_res_1950_; 
v_i_boxed_1948_ = lean_unbox_usize(v_i_1946_);
lean_dec(v_i_1946_);
v_stop_boxed_1949_ = lean_unbox_usize(v_stop_1947_);
lean_dec(v_stop_1947_);
v_res_1950_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(v_00_u03b1_1941_, v_m_1942_, v_inst_1943_, v_p_1944_, v_as_1945_, v_i_boxed_1948_, v_stop_boxed_1949_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg(lean_object* v_inst_1951_, lean_object* v_p_1952_, lean_object* v_as_1953_, lean_object* v_start_1954_, lean_object* v_stop_1955_){
_start:
{
lean_object* v_toApplicative_1956_; lean_object* v_toPure_1957_; lean_object* v___y_1959_; uint8_t v___x_1966_; 
v_toApplicative_1956_ = lean_ctor_get(v_inst_1951_, 0);
v_toPure_1957_ = lean_ctor_get(v_toApplicative_1956_, 1);
v___x_1966_ = lean_nat_dec_lt(v_start_1954_, v_stop_1955_);
if (v___x_1966_ == 0)
{
lean_object* v___x_1967_; lean_object* v___x_1968_; 
lean_inc(v_toPure_1957_);
lean_dec(v_stop_1955_);
lean_dec_ref(v_as_1953_);
lean_dec(v_p_1952_);
lean_dec_ref(v_inst_1951_);
v___x_1967_ = lean_box(v___x_1966_);
v___x_1968_ = lean_apply_2(v_toPure_1957_, lean_box(0), v___x_1967_);
return v___x_1968_;
}
else
{
lean_object* v___x_1969_; uint8_t v___x_1970_; 
v___x_1969_ = lean_array_get_size(v_as_1953_);
v___x_1970_ = lean_nat_dec_le(v_stop_1955_, v___x_1969_);
if (v___x_1970_ == 0)
{
lean_dec(v_stop_1955_);
v___y_1959_ = v___x_1969_;
goto v___jp_1958_;
}
else
{
v___y_1959_ = v_stop_1955_;
goto v___jp_1958_;
}
}
v___jp_1958_:
{
uint8_t v___x_1960_; 
v___x_1960_ = lean_nat_dec_lt(v_start_1954_, v___y_1959_);
if (v___x_1960_ == 0)
{
lean_object* v___x_1961_; lean_object* v___x_1962_; 
lean_inc(v_toPure_1957_);
lean_dec(v___y_1959_);
lean_dec_ref(v_as_1953_);
lean_dec(v_p_1952_);
lean_dec_ref(v_inst_1951_);
v___x_1961_ = lean_box(v___x_1960_);
v___x_1962_ = lean_apply_2(v_toPure_1957_, lean_box(0), v___x_1961_);
return v___x_1962_;
}
else
{
size_t v___x_1963_; size_t v___x_1964_; lean_object* v___x_1965_; 
v___x_1963_ = lean_usize_of_nat(v_start_1954_);
v___x_1964_ = lean_usize_of_nat(v___y_1959_);
lean_dec(v___y_1959_);
v___x_1965_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1951_, v_p_1952_, v_as_1953_, v___x_1963_, v___x_1964_);
return v___x_1965_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg___boxed(lean_object* v_inst_1971_, lean_object* v_p_1972_, lean_object* v_as_1973_, lean_object* v_start_1974_, lean_object* v_stop_1975_){
_start:
{
lean_object* v_res_1976_; 
v_res_1976_ = l_Array_anyMUnsafe___redArg(v_inst_1971_, v_p_1972_, v_as_1973_, v_start_1974_, v_stop_1975_);
lean_dec(v_start_1974_);
return v_res_1976_;
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe(lean_object* v_00_u03b1_1977_, lean_object* v_m_1978_, lean_object* v_inst_1979_, lean_object* v_p_1980_, lean_object* v_as_1981_, lean_object* v_start_1982_, lean_object* v_stop_1983_){
_start:
{
lean_object* v_toApplicative_1984_; lean_object* v_toPure_1985_; lean_object* v___y_1987_; uint8_t v___x_1994_; 
v_toApplicative_1984_ = lean_ctor_get(v_inst_1979_, 0);
v_toPure_1985_ = lean_ctor_get(v_toApplicative_1984_, 1);
v___x_1994_ = lean_nat_dec_lt(v_start_1982_, v_stop_1983_);
if (v___x_1994_ == 0)
{
lean_object* v___x_1995_; lean_object* v___x_1996_; 
lean_inc(v_toPure_1985_);
lean_dec(v_stop_1983_);
lean_dec_ref(v_as_1981_);
lean_dec(v_p_1980_);
lean_dec_ref(v_inst_1979_);
v___x_1995_ = lean_box(v___x_1994_);
v___x_1996_ = lean_apply_2(v_toPure_1985_, lean_box(0), v___x_1995_);
return v___x_1996_;
}
else
{
lean_object* v___x_1997_; uint8_t v___x_1998_; 
v___x_1997_ = lean_array_get_size(v_as_1981_);
v___x_1998_ = lean_nat_dec_le(v_stop_1983_, v___x_1997_);
if (v___x_1998_ == 0)
{
lean_dec(v_stop_1983_);
v___y_1987_ = v___x_1997_;
goto v___jp_1986_;
}
else
{
v___y_1987_ = v_stop_1983_;
goto v___jp_1986_;
}
}
v___jp_1986_:
{
uint8_t v___x_1988_; 
v___x_1988_ = lean_nat_dec_lt(v_start_1982_, v___y_1987_);
if (v___x_1988_ == 0)
{
lean_object* v___x_1989_; lean_object* v___x_1990_; 
lean_inc(v_toPure_1985_);
lean_dec(v___y_1987_);
lean_dec_ref(v_as_1981_);
lean_dec(v_p_1980_);
lean_dec_ref(v_inst_1979_);
v___x_1989_ = lean_box(v___x_1988_);
v___x_1990_ = lean_apply_2(v_toPure_1985_, lean_box(0), v___x_1989_);
return v___x_1990_;
}
else
{
size_t v___x_1991_; size_t v___x_1992_; lean_object* v___x_1993_; 
v___x_1991_ = lean_usize_of_nat(v_start_1982_);
v___x_1992_ = lean_usize_of_nat(v___y_1987_);
lean_dec(v___y_1987_);
v___x_1993_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1979_, v_p_1980_, v_as_1981_, v___x_1991_, v___x_1992_);
return v___x_1993_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___boxed(lean_object* v_00_u03b1_1999_, lean_object* v_m_2000_, lean_object* v_inst_2001_, lean_object* v_p_2002_, lean_object* v_as_2003_, lean_object* v_start_2004_, lean_object* v_stop_2005_){
_start:
{
lean_object* v_res_2006_; 
v_res_2006_ = l_Array_anyMUnsafe(v_00_u03b1_1999_, v_m_2000_, v_inst_2001_, v_p_2002_, v_as_2003_, v_start_2004_, v_stop_2005_);
lean_dec(v_start_2004_);
return v_res_2006_;
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0___boxed(lean_object* v_j_2007_, lean_object* v_inst_2008_, lean_object* v_p_2009_, lean_object* v_as_2010_, lean_object* v_stop_2011_, lean_object* v_toPure_2012_, lean_object* v___x_2013_, lean_object* v_____do__lift_2014_){
_start:
{
uint8_t v___x_63__boxed_2015_; uint8_t v_____do__lift_64__boxed_2016_; lean_object* v_res_2017_; 
v___x_63__boxed_2015_ = lean_unbox(v___x_2013_);
v_____do__lift_64__boxed_2016_ = lean_unbox(v_____do__lift_2014_);
v_res_2017_ = l_Array_anyM_loop___redArg___lam__0(v_j_2007_, v_inst_2008_, v_p_2009_, v_as_2010_, v_stop_2011_, v_toPure_2012_, v___x_63__boxed_2015_, v_____do__lift_64__boxed_2016_);
lean_dec(v_j_2007_);
return v_res_2017_;
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg(lean_object* v_inst_2018_, lean_object* v_p_2019_, lean_object* v_as_2020_, lean_object* v_stop_2021_, lean_object* v_j_2022_){
_start:
{
lean_object* v_toApplicative_2023_; lean_object* v_toBind_2024_; lean_object* v_toPure_2025_; uint8_t v___x_2026_; 
v_toApplicative_2023_ = lean_ctor_get(v_inst_2018_, 0);
v_toBind_2024_ = lean_ctor_get(v_inst_2018_, 1);
lean_inc(v_toBind_2024_);
v_toPure_2025_ = lean_ctor_get(v_toApplicative_2023_, 1);
lean_inc(v_toPure_2025_);
v___x_2026_ = lean_nat_dec_lt(v_j_2022_, v_stop_2021_);
if (v___x_2026_ == 0)
{
lean_object* v___x_2027_; lean_object* v___x_2028_; 
lean_dec(v_toBind_2024_);
lean_dec(v_j_2022_);
lean_dec(v_stop_2021_);
lean_dec_ref(v_as_2020_);
lean_dec(v_p_2019_);
lean_dec_ref(v_inst_2018_);
v___x_2027_ = lean_box(v___x_2026_);
v___x_2028_ = lean_apply_2(v_toPure_2025_, lean_box(0), v___x_2027_);
return v___x_2028_;
}
else
{
lean_object* v___x_2029_; lean_object* v___f_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; 
v___x_2029_ = lean_box(v___x_2026_);
lean_inc_ref(v_as_2020_);
lean_inc(v_p_2019_);
lean_inc(v_j_2022_);
v___f_2030_ = lean_alloc_closure((void*)(l_Array_anyM_loop___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_2030_, 0, v_j_2022_);
lean_closure_set(v___f_2030_, 1, v_inst_2018_);
lean_closure_set(v___f_2030_, 2, v_p_2019_);
lean_closure_set(v___f_2030_, 3, v_as_2020_);
lean_closure_set(v___f_2030_, 4, v_stop_2021_);
lean_closure_set(v___f_2030_, 5, v_toPure_2025_);
lean_closure_set(v___f_2030_, 6, v___x_2029_);
v___x_2031_ = lean_array_fget(v_as_2020_, v_j_2022_);
lean_dec(v_j_2022_);
lean_dec_ref(v_as_2020_);
v___x_2032_ = lean_apply_1(v_p_2019_, v___x_2031_);
v___x_2033_ = lean_apply_4(v_toBind_2024_, lean_box(0), lean_box(0), v___x_2032_, v___f_2030_);
return v___x_2033_;
}
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0(lean_object* v_j_2034_, lean_object* v_inst_2035_, lean_object* v_p_2036_, lean_object* v_as_2037_, lean_object* v_stop_2038_, lean_object* v_toPure_2039_, uint8_t v___x_2040_, uint8_t v_____do__lift_2041_){
_start:
{
if (v_____do__lift_2041_ == 0)
{
lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
lean_dec(v_toPure_2039_);
v___x_2042_ = lean_unsigned_to_nat(1u);
v___x_2043_ = lean_nat_add(v_j_2034_, v___x_2042_);
v___x_2044_ = l_Array_anyM_loop___redArg(v_inst_2035_, v_p_2036_, v_as_2037_, v_stop_2038_, v___x_2043_);
return v___x_2044_;
}
else
{
lean_object* v___x_2045_; lean_object* v___x_2046_; 
lean_dec(v_stop_2038_);
lean_dec_ref(v_as_2037_);
lean_dec(v_p_2036_);
lean_dec_ref(v_inst_2035_);
v___x_2045_ = lean_box(v___x_2040_);
v___x_2046_ = lean_apply_2(v_toPure_2039_, lean_box(0), v___x_2045_);
return v___x_2046_;
}
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop(lean_object* v_00_u03b1_2047_, lean_object* v_m_2048_, lean_object* v_inst_2049_, lean_object* v_p_2050_, lean_object* v_as_2051_, lean_object* v_stop_2052_, lean_object* v_h_2053_, lean_object* v_j_2054_){
_start:
{
lean_object* v___x_2055_; 
v___x_2055_ = l_Array_anyM_loop___redArg(v_inst_2049_, v_p_2050_, v_as_2051_, v_stop_2052_, v_j_2054_);
return v___x_2055_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0(lean_object* v_toPure_2056_, uint8_t v_____do__lift_2057_){
_start:
{
if (v_____do__lift_2057_ == 0)
{
uint8_t v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; 
v___x_2058_ = 1;
v___x_2059_ = lean_box(v___x_2058_);
v___x_2060_ = lean_apply_2(v_toPure_2056_, lean_box(0), v___x_2059_);
return v___x_2060_;
}
else
{
uint8_t v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2061_ = 0;
v___x_2062_ = lean_box(v___x_2061_);
v___x_2063_ = lean_apply_2(v_toPure_2056_, lean_box(0), v___x_2062_);
return v___x_2063_;
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0___boxed(lean_object* v_toPure_2064_, lean_object* v_____do__lift_2065_){
_start:
{
uint8_t v_____do__lift_117__boxed_2066_; lean_object* v_res_2067_; 
v_____do__lift_117__boxed_2066_ = lean_unbox(v_____do__lift_2065_);
v_res_2067_ = l_Array_allM___redArg___lam__0(v_toPure_2064_, v_____do__lift_117__boxed_2066_);
return v_res_2067_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1(lean_object* v_toPure_2068_, uint8_t v___x_2069_, uint8_t v_____do__lift_2070_){
_start:
{
if (v_____do__lift_2070_ == 0)
{
lean_object* v___x_2071_; lean_object* v___x_2072_; 
v___x_2071_ = lean_box(v___x_2069_);
v___x_2072_ = lean_apply_2(v_toPure_2068_, lean_box(0), v___x_2071_);
return v___x_2072_;
}
else
{
uint8_t v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2073_ = 0;
v___x_2074_ = lean_box(v___x_2073_);
v___x_2075_ = lean_apply_2(v_toPure_2068_, lean_box(0), v___x_2074_);
return v___x_2075_;
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1___boxed(lean_object* v_toPure_2076_, lean_object* v___x_2077_, lean_object* v_____do__lift_2078_){
_start:
{
uint8_t v___x_132__boxed_2079_; uint8_t v_____do__lift_133__boxed_2080_; lean_object* v_res_2081_; 
v___x_132__boxed_2079_ = lean_unbox(v___x_2077_);
v_____do__lift_133__boxed_2080_ = lean_unbox(v_____do__lift_2078_);
v_res_2081_ = l_Array_allM___redArg___lam__1(v_toPure_2076_, v___x_132__boxed_2079_, v_____do__lift_133__boxed_2080_);
return v_res_2081_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__2(lean_object* v_p_2082_, lean_object* v_toBind_2083_, lean_object* v___f_2084_, lean_object* v_v_2085_){
_start:
{
lean_object* v___x_2086_; lean_object* v___x_2087_; 
v___x_2086_ = lean_apply_1(v_p_2082_, v_v_2085_);
v___x_2087_ = lean_apply_4(v_toBind_2083_, lean_box(0), lean_box(0), v___x_2086_, v___f_2084_);
return v___x_2087_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg(lean_object* v_inst_2088_, lean_object* v_p_2089_, lean_object* v_as_2090_, lean_object* v_start_2091_, lean_object* v_stop_2092_){
_start:
{
lean_object* v_toApplicative_2093_; lean_object* v_toBind_2094_; lean_object* v_toPure_2095_; lean_object* v___f_2096_; uint8_t v___x_2097_; 
v_toApplicative_2093_ = lean_ctor_get(v_inst_2088_, 0);
v_toBind_2094_ = lean_ctor_get(v_inst_2088_, 1);
lean_inc(v_toBind_2094_);
v_toPure_2095_ = lean_ctor_get(v_toApplicative_2093_, 1);
lean_inc(v_toPure_2095_);
v___f_2096_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2096_, 0, v_toPure_2095_);
v___x_2097_ = lean_nat_dec_lt(v_start_2091_, v_stop_2092_);
if (v___x_2097_ == 0)
{
lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; 
lean_inc(v_toPure_2095_);
lean_dec(v_stop_2092_);
lean_dec_ref(v_as_2090_);
lean_dec(v_p_2089_);
lean_dec_ref(v_inst_2088_);
v___x_2098_ = lean_box(v___x_2097_);
v___x_2099_ = lean_apply_2(v_toPure_2095_, lean_box(0), v___x_2098_);
v___x_2100_ = lean_apply_4(v_toBind_2094_, lean_box(0), lean_box(0), v___x_2099_, v___f_2096_);
return v___x_2100_;
}
else
{
lean_object* v___x_2101_; lean_object* v___f_2102_; lean_object* v___f_2103_; lean_object* v___y_2105_; lean_object* v___x_2114_; uint8_t v___x_2115_; 
v___x_2101_ = lean_box(v___x_2097_);
lean_inc(v_toPure_2095_);
v___f_2102_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2102_, 0, v_toPure_2095_);
lean_closure_set(v___f_2102_, 1, v___x_2101_);
lean_inc(v_toBind_2094_);
v___f_2103_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2103_, 0, v_p_2089_);
lean_closure_set(v___f_2103_, 1, v_toBind_2094_);
lean_closure_set(v___f_2103_, 2, v___f_2102_);
v___x_2114_ = lean_array_get_size(v_as_2090_);
v___x_2115_ = lean_nat_dec_le(v_stop_2092_, v___x_2114_);
if (v___x_2115_ == 0)
{
lean_dec(v_stop_2092_);
v___y_2105_ = v___x_2114_;
goto v___jp_2104_;
}
else
{
v___y_2105_ = v_stop_2092_;
goto v___jp_2104_;
}
v___jp_2104_:
{
uint8_t v___x_2106_; 
v___x_2106_ = lean_nat_dec_lt(v_start_2091_, v___y_2105_);
if (v___x_2106_ == 0)
{
lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; 
lean_inc(v_toPure_2095_);
lean_dec(v___y_2105_);
lean_dec_ref(v___f_2103_);
lean_dec_ref(v_as_2090_);
lean_dec_ref(v_inst_2088_);
v___x_2107_ = lean_box(v___x_2106_);
v___x_2108_ = lean_apply_2(v_toPure_2095_, lean_box(0), v___x_2107_);
v___x_2109_ = lean_apply_4(v_toBind_2094_, lean_box(0), lean_box(0), v___x_2108_, v___f_2096_);
return v___x_2109_;
}
else
{
size_t v___x_2110_; size_t v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; 
v___x_2110_ = lean_usize_of_nat(v_start_2091_);
v___x_2111_ = lean_usize_of_nat(v___y_2105_);
lean_dec(v___y_2105_);
v___x_2112_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_2088_, v___f_2103_, v_as_2090_, v___x_2110_, v___x_2111_);
v___x_2113_ = lean_apply_4(v_toBind_2094_, lean_box(0), lean_box(0), v___x_2112_, v___f_2096_);
return v___x_2113_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___boxed(lean_object* v_inst_2116_, lean_object* v_p_2117_, lean_object* v_as_2118_, lean_object* v_start_2119_, lean_object* v_stop_2120_){
_start:
{
lean_object* v_res_2121_; 
v_res_2121_ = l_Array_allM___redArg(v_inst_2116_, v_p_2117_, v_as_2118_, v_start_2119_, v_stop_2120_);
lean_dec(v_start_2119_);
return v_res_2121_;
}
}
LEAN_EXPORT lean_object* l_Array_allM(lean_object* v_00_u03b1_2122_, lean_object* v_m_2123_, lean_object* v_inst_2124_, lean_object* v_p_2125_, lean_object* v_as_2126_, lean_object* v_start_2127_, lean_object* v_stop_2128_){
_start:
{
lean_object* v_toApplicative_2129_; lean_object* v_toBind_2130_; lean_object* v_toPure_2131_; lean_object* v___f_2132_; uint8_t v___x_2133_; 
v_toApplicative_2129_ = lean_ctor_get(v_inst_2124_, 0);
v_toBind_2130_ = lean_ctor_get(v_inst_2124_, 1);
lean_inc(v_toBind_2130_);
v_toPure_2131_ = lean_ctor_get(v_toApplicative_2129_, 1);
lean_inc(v_toPure_2131_);
v___f_2132_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2132_, 0, v_toPure_2131_);
v___x_2133_ = lean_nat_dec_lt(v_start_2127_, v_stop_2128_);
if (v___x_2133_ == 0)
{
lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; 
lean_inc(v_toPure_2131_);
lean_dec(v_stop_2128_);
lean_dec_ref(v_as_2126_);
lean_dec(v_p_2125_);
lean_dec_ref(v_inst_2124_);
v___x_2134_ = lean_box(v___x_2133_);
v___x_2135_ = lean_apply_2(v_toPure_2131_, lean_box(0), v___x_2134_);
v___x_2136_ = lean_apply_4(v_toBind_2130_, lean_box(0), lean_box(0), v___x_2135_, v___f_2132_);
return v___x_2136_;
}
else
{
lean_object* v___x_2137_; lean_object* v___f_2138_; lean_object* v___f_2139_; lean_object* v___y_2141_; lean_object* v___x_2150_; uint8_t v___x_2151_; 
v___x_2137_ = lean_box(v___x_2133_);
lean_inc(v_toPure_2131_);
v___f_2138_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2138_, 0, v_toPure_2131_);
lean_closure_set(v___f_2138_, 1, v___x_2137_);
lean_inc(v_toBind_2130_);
v___f_2139_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2139_, 0, v_p_2125_);
lean_closure_set(v___f_2139_, 1, v_toBind_2130_);
lean_closure_set(v___f_2139_, 2, v___f_2138_);
v___x_2150_ = lean_array_get_size(v_as_2126_);
v___x_2151_ = lean_nat_dec_le(v_stop_2128_, v___x_2150_);
if (v___x_2151_ == 0)
{
lean_dec(v_stop_2128_);
v___y_2141_ = v___x_2150_;
goto v___jp_2140_;
}
else
{
v___y_2141_ = v_stop_2128_;
goto v___jp_2140_;
}
v___jp_2140_:
{
uint8_t v___x_2142_; 
v___x_2142_ = lean_nat_dec_lt(v_start_2127_, v___y_2141_);
if (v___x_2142_ == 0)
{
lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; 
lean_inc(v_toPure_2131_);
lean_dec(v___y_2141_);
lean_dec_ref(v___f_2139_);
lean_dec_ref(v_as_2126_);
lean_dec_ref(v_inst_2124_);
v___x_2143_ = lean_box(v___x_2142_);
v___x_2144_ = lean_apply_2(v_toPure_2131_, lean_box(0), v___x_2143_);
v___x_2145_ = lean_apply_4(v_toBind_2130_, lean_box(0), lean_box(0), v___x_2144_, v___f_2132_);
return v___x_2145_;
}
else
{
size_t v___x_2146_; size_t v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; 
v___x_2146_ = lean_usize_of_nat(v_start_2127_);
v___x_2147_ = lean_usize_of_nat(v___y_2141_);
lean_dec(v___y_2141_);
v___x_2148_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_2124_, v___f_2139_, v_as_2126_, v___x_2146_, v___x_2147_);
v___x_2149_ = lean_apply_4(v_toBind_2130_, lean_box(0), lean_box(0), v___x_2148_, v___f_2132_);
return v___x_2149_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___boxed(lean_object* v_00_u03b1_2152_, lean_object* v_m_2153_, lean_object* v_inst_2154_, lean_object* v_p_2155_, lean_object* v_as_2156_, lean_object* v_start_2157_, lean_object* v_stop_2158_){
_start:
{
lean_object* v_res_2159_; 
v_res_2159_ = l_Array_allM(v_00_u03b1_2152_, v_m_2153_, v_inst_2154_, v_p_2155_, v_as_2156_, v_start_2157_, v_stop_2158_);
lean_dec(v_start_2157_);
return v_res_2159_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0___boxed(lean_object* v_inst_2160_, lean_object* v_f_2161_, lean_object* v_as_2162_, lean_object* v_n_2163_, lean_object* v_toPure_2164_, lean_object* v_r_2165_){
_start:
{
lean_object* v_res_2166_; 
v_res_2166_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0(v_inst_2160_, v_f_2161_, v_as_2162_, v_n_2163_, v_toPure_2164_, v_r_2165_);
lean_dec(v_n_2163_);
return v_res_2166_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(lean_object* v_inst_2167_, lean_object* v_f_2168_, lean_object* v_as_2169_, lean_object* v_i_2170_){
_start:
{
lean_object* v_toApplicative_2171_; lean_object* v_toBind_2172_; lean_object* v_toPure_2173_; lean_object* v_zero_2174_; uint8_t v_isZero_2175_; 
v_toApplicative_2171_ = lean_ctor_get(v_inst_2167_, 0);
v_toBind_2172_ = lean_ctor_get(v_inst_2167_, 1);
lean_inc(v_toBind_2172_);
v_toPure_2173_ = lean_ctor_get(v_toApplicative_2171_, 1);
lean_inc(v_toPure_2173_);
v_zero_2174_ = lean_unsigned_to_nat(0u);
v_isZero_2175_ = lean_nat_dec_eq(v_i_2170_, v_zero_2174_);
if (v_isZero_2175_ == 1)
{
lean_object* v___x_2176_; lean_object* v___x_2177_; 
lean_dec(v_toBind_2172_);
lean_dec_ref(v_as_2169_);
lean_dec(v_f_2168_);
lean_dec_ref(v_inst_2167_);
v___x_2176_ = lean_box(0);
v___x_2177_ = lean_apply_2(v_toPure_2173_, lean_box(0), v___x_2176_);
return v___x_2177_;
}
else
{
lean_object* v_one_2178_; lean_object* v_n_2179_; lean_object* v___f_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; 
v_one_2178_ = lean_unsigned_to_nat(1u);
v_n_2179_ = lean_nat_sub(v_i_2170_, v_one_2178_);
lean_inc(v_n_2179_);
lean_inc_ref(v_as_2169_);
lean_inc(v_f_2168_);
v___f_2180_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2180_, 0, v_inst_2167_);
lean_closure_set(v___f_2180_, 1, v_f_2168_);
lean_closure_set(v___f_2180_, 2, v_as_2169_);
lean_closure_set(v___f_2180_, 3, v_n_2179_);
lean_closure_set(v___f_2180_, 4, v_toPure_2173_);
v___x_2181_ = lean_array_fget(v_as_2169_, v_n_2179_);
lean_dec(v_n_2179_);
lean_dec_ref(v_as_2169_);
v___x_2182_ = lean_apply_1(v_f_2168_, v___x_2181_);
v___x_2183_ = lean_apply_4(v_toBind_2172_, lean_box(0), lean_box(0), v___x_2182_, v___f_2180_);
return v___x_2183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0(lean_object* v_inst_2184_, lean_object* v_f_2185_, lean_object* v_as_2186_, lean_object* v_n_2187_, lean_object* v_toPure_2188_, lean_object* v_r_2189_){
_start:
{
if (lean_obj_tag(v_r_2189_) == 0)
{
lean_object* v___x_2190_; 
lean_dec(v_toPure_2188_);
v___x_2190_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2184_, v_f_2185_, v_as_2186_, v_n_2187_);
return v___x_2190_;
}
else
{
lean_object* v___x_2191_; 
lean_dec_ref(v_as_2186_);
lean_dec(v_f_2185_);
lean_dec_ref(v_inst_2184_);
v___x_2191_ = lean_apply_2(v_toPure_2188_, lean_box(0), v_r_2189_);
return v___x_2191_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___boxed(lean_object* v_inst_2192_, lean_object* v_f_2193_, lean_object* v_as_2194_, lean_object* v_i_2195_){
_start:
{
lean_object* v_res_2196_; 
v_res_2196_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2192_, v_f_2193_, v_as_2194_, v_i_2195_);
lean_dec(v_i_2195_);
return v_res_2196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_object* v_00_u03b1_2197_, lean_object* v_00_u03b2_2198_, lean_object* v_m_2199_, lean_object* v_inst_2200_, lean_object* v_f_2201_, lean_object* v_as_2202_, lean_object* v_i_2203_, lean_object* v_a_2204_){
_start:
{
lean_object* v___x_2205_; 
v___x_2205_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2200_, v_f_2201_, v_as_2202_, v_i_2203_);
return v___x_2205_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___boxed(lean_object* v_00_u03b1_2206_, lean_object* v_00_u03b2_2207_, lean_object* v_m_2208_, lean_object* v_inst_2209_, lean_object* v_f_2210_, lean_object* v_as_2211_, lean_object* v_i_2212_, lean_object* v_a_2213_){
_start:
{
lean_object* v_res_2214_; 
v_res_2214_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(v_00_u03b1_2206_, v_00_u03b2_2207_, v_m_2208_, v_inst_2209_, v_f_2210_, v_as_2211_, v_i_2212_, v_a_2213_);
lean_dec(v_i_2212_);
return v_res_2214_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f___redArg(lean_object* v_inst_2215_, lean_object* v_f_2216_, lean_object* v_as_2217_){
_start:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___x_2218_ = lean_array_get_size(v_as_2217_);
v___x_2219_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2215_, v_f_2216_, v_as_2217_, v___x_2218_);
return v___x_2219_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f(lean_object* v_00_u03b1_2220_, lean_object* v_00_u03b2_2221_, lean_object* v_m_2222_, lean_object* v_inst_2223_, lean_object* v_f_2224_, lean_object* v_as_2225_){
_start:
{
lean_object* v___x_2226_; lean_object* v___x_2227_; 
v___x_2226_ = lean_array_get_size(v_as_2225_);
v___x_2227_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2223_, v_f_2224_, v_as_2225_, v___x_2226_);
return v___x_2227_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0(lean_object* v_toPure_2228_, lean_object* v_a_2229_, uint8_t v_____do__lift_2230_){
_start:
{
if (v_____do__lift_2230_ == 0)
{
lean_object* v___x_2231_; lean_object* v___x_2232_; 
lean_dec(v_a_2229_);
v___x_2231_ = lean_box(0);
v___x_2232_ = lean_apply_2(v_toPure_2228_, lean_box(0), v___x_2231_);
return v___x_2232_;
}
else
{
lean_object* v___x_2233_; lean_object* v___x_2234_; 
v___x_2233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2233_, 0, v_a_2229_);
v___x_2234_ = lean_apply_2(v_toPure_2228_, lean_box(0), v___x_2233_);
return v___x_2234_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0___boxed(lean_object* v_toPure_2235_, lean_object* v_a_2236_, lean_object* v_____do__lift_2237_){
_start:
{
uint8_t v_____do__lift_60__boxed_2238_; lean_object* v_res_2239_; 
v_____do__lift_60__boxed_2238_ = lean_unbox(v_____do__lift_2237_);
v_res_2239_ = l_Array_findRevM_x3f___redArg___lam__0(v_toPure_2235_, v_a_2236_, v_____do__lift_60__boxed_2238_);
return v_res_2239_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__1(lean_object* v_toPure_2240_, lean_object* v_p_2241_, lean_object* v_toBind_2242_, lean_object* v_a_2243_){
_start:
{
lean_object* v___f_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
lean_inc(v_a_2243_);
v___f_2244_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2244_, 0, v_toPure_2240_);
lean_closure_set(v___f_2244_, 1, v_a_2243_);
v___x_2245_ = lean_apply_1(v_p_2241_, v_a_2243_);
v___x_2246_ = lean_apply_4(v_toBind_2242_, lean_box(0), lean_box(0), v___x_2245_, v___f_2244_);
return v___x_2246_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg(lean_object* v_inst_2247_, lean_object* v_p_2248_, lean_object* v_as_2249_){
_start:
{
lean_object* v_toApplicative_2250_; lean_object* v_toBind_2251_; lean_object* v_toPure_2252_; lean_object* v___f_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
v_toApplicative_2250_ = lean_ctor_get(v_inst_2247_, 0);
v_toBind_2251_ = lean_ctor_get(v_inst_2247_, 1);
v_toPure_2252_ = lean_ctor_get(v_toApplicative_2250_, 1);
lean_inc(v_toBind_2251_);
lean_inc(v_toPure_2252_);
v___f_2253_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2253_, 0, v_toPure_2252_);
lean_closure_set(v___f_2253_, 1, v_p_2248_);
lean_closure_set(v___f_2253_, 2, v_toBind_2251_);
v___x_2254_ = lean_array_get_size(v_as_2249_);
v___x_2255_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2247_, v___f_2253_, v_as_2249_, v___x_2254_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f(lean_object* v_00_u03b1_2256_, lean_object* v_m_2257_, lean_object* v_inst_2258_, lean_object* v_p_2259_, lean_object* v_as_2260_){
_start:
{
lean_object* v_toApplicative_2261_; lean_object* v_toBind_2262_; lean_object* v_toPure_2263_; lean_object* v___f_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; 
v_toApplicative_2261_ = lean_ctor_get(v_inst_2258_, 0);
v_toBind_2262_ = lean_ctor_get(v_inst_2258_, 1);
v_toPure_2263_ = lean_ctor_get(v_toApplicative_2261_, 1);
lean_inc(v_toBind_2262_);
lean_inc(v_toPure_2263_);
v___f_2264_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2264_, 0, v_toPure_2263_);
lean_closure_set(v___f_2264_, 1, v_p_2259_);
lean_closure_set(v___f_2264_, 2, v_toBind_2262_);
v___x_2265_ = lean_array_get_size(v_as_2260_);
v___x_2266_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2258_, v___f_2264_, v_as_2260_, v___x_2265_);
return v___x_2266_;
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg___lam__0(lean_object* v_f_2267_, lean_object* v_x_2268_, lean_object* v___y_2269_){
_start:
{
lean_object* v___x_2270_; 
v___x_2270_ = lean_apply_1(v_f_2267_, v___y_2269_);
return v___x_2270_;
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg(lean_object* v_inst_2271_, lean_object* v_f_2272_, lean_object* v_as_2273_, lean_object* v_start_2274_, lean_object* v_stop_2275_){
_start:
{
lean_object* v_toApplicative_2276_; lean_object* v_toPure_2277_; lean_object* v___x_2278_; uint8_t v___x_2279_; 
v_toApplicative_2276_ = lean_ctor_get(v_inst_2271_, 0);
v_toPure_2277_ = lean_ctor_get(v_toApplicative_2276_, 1);
v___x_2278_ = lean_box(0);
v___x_2279_ = lean_nat_dec_lt(v_start_2274_, v_stop_2275_);
if (v___x_2279_ == 0)
{
lean_object* v___x_2280_; 
lean_inc(v_toPure_2277_);
lean_dec_ref(v_as_2273_);
lean_dec(v_f_2272_);
lean_dec_ref(v_inst_2271_);
v___x_2280_ = lean_apply_2(v_toPure_2277_, lean_box(0), v___x_2278_);
return v___x_2280_;
}
else
{
lean_object* v___f_2281_; lean_object* v___x_2282_; uint8_t v___x_2283_; 
v___f_2281_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2281_, 0, v_f_2272_);
v___x_2282_ = lean_array_get_size(v_as_2273_);
v___x_2283_ = lean_nat_dec_le(v_stop_2275_, v___x_2282_);
if (v___x_2283_ == 0)
{
uint8_t v___x_2284_; 
v___x_2284_ = lean_nat_dec_lt(v_start_2274_, v___x_2282_);
if (v___x_2284_ == 0)
{
lean_object* v___x_2285_; 
lean_inc(v_toPure_2277_);
lean_dec_ref(v___f_2281_);
lean_dec_ref(v_as_2273_);
lean_dec_ref(v_inst_2271_);
v___x_2285_ = lean_apply_2(v_toPure_2277_, lean_box(0), v___x_2278_);
return v___x_2285_;
}
else
{
size_t v___x_2286_; size_t v___x_2287_; lean_object* v___x_2288_; 
v___x_2286_ = lean_usize_of_nat(v_start_2274_);
v___x_2287_ = lean_usize_of_nat(v___x_2282_);
v___x_2288_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2271_, v___f_2281_, v_as_2273_, v___x_2286_, v___x_2287_, v___x_2278_);
return v___x_2288_;
}
}
else
{
size_t v___x_2289_; size_t v___x_2290_; lean_object* v___x_2291_; 
v___x_2289_ = lean_usize_of_nat(v_start_2274_);
v___x_2290_ = lean_usize_of_nat(v_stop_2275_);
v___x_2291_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2271_, v___f_2281_, v_as_2273_, v___x_2289_, v___x_2290_, v___x_2278_);
return v___x_2291_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg___boxed(lean_object* v_inst_2292_, lean_object* v_f_2293_, lean_object* v_as_2294_, lean_object* v_start_2295_, lean_object* v_stop_2296_){
_start:
{
lean_object* v_res_2297_; 
v_res_2297_ = l_Array_forM___redArg(v_inst_2292_, v_f_2293_, v_as_2294_, v_start_2295_, v_stop_2296_);
lean_dec(v_stop_2296_);
lean_dec(v_start_2295_);
return v_res_2297_;
}
}
LEAN_EXPORT lean_object* l_Array_forM(lean_object* v_00_u03b1_2298_, lean_object* v_m_2299_, lean_object* v_inst_2300_, lean_object* v_f_2301_, lean_object* v_as_2302_, lean_object* v_start_2303_, lean_object* v_stop_2304_){
_start:
{
lean_object* v_toApplicative_2305_; lean_object* v_toPure_2306_; lean_object* v___x_2307_; uint8_t v___x_2308_; 
v_toApplicative_2305_ = lean_ctor_get(v_inst_2300_, 0);
v_toPure_2306_ = lean_ctor_get(v_toApplicative_2305_, 1);
v___x_2307_ = lean_box(0);
v___x_2308_ = lean_nat_dec_lt(v_start_2303_, v_stop_2304_);
if (v___x_2308_ == 0)
{
lean_object* v___x_2309_; 
lean_inc(v_toPure_2306_);
lean_dec_ref(v_as_2302_);
lean_dec(v_f_2301_);
lean_dec_ref(v_inst_2300_);
v___x_2309_ = lean_apply_2(v_toPure_2306_, lean_box(0), v___x_2307_);
return v___x_2309_;
}
else
{
lean_object* v___f_2310_; lean_object* v___x_2311_; uint8_t v___x_2312_; 
v___f_2310_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2310_, 0, v_f_2301_);
v___x_2311_ = lean_array_get_size(v_as_2302_);
v___x_2312_ = lean_nat_dec_le(v_stop_2304_, v___x_2311_);
if (v___x_2312_ == 0)
{
uint8_t v___x_2313_; 
v___x_2313_ = lean_nat_dec_lt(v_start_2303_, v___x_2311_);
if (v___x_2313_ == 0)
{
lean_object* v___x_2314_; 
lean_inc(v_toPure_2306_);
lean_dec_ref(v___f_2310_);
lean_dec_ref(v_as_2302_);
lean_dec_ref(v_inst_2300_);
v___x_2314_ = lean_apply_2(v_toPure_2306_, lean_box(0), v___x_2307_);
return v___x_2314_;
}
else
{
size_t v___x_2315_; size_t v___x_2316_; lean_object* v___x_2317_; 
v___x_2315_ = lean_usize_of_nat(v_start_2303_);
v___x_2316_ = lean_usize_of_nat(v___x_2311_);
v___x_2317_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2300_, v___f_2310_, v_as_2302_, v___x_2315_, v___x_2316_, v___x_2307_);
return v___x_2317_;
}
}
else
{
size_t v___x_2318_; size_t v___x_2319_; lean_object* v___x_2320_; 
v___x_2318_ = lean_usize_of_nat(v_start_2303_);
v___x_2319_ = lean_usize_of_nat(v_stop_2304_);
v___x_2320_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2300_, v___f_2310_, v_as_2302_, v___x_2318_, v___x_2319_, v___x_2307_);
return v___x_2320_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forM___boxed(lean_object* v_00_u03b1_2321_, lean_object* v_m_2322_, lean_object* v_inst_2323_, lean_object* v_f_2324_, lean_object* v_as_2325_, lean_object* v_start_2326_, lean_object* v_stop_2327_){
_start:
{
lean_object* v_res_2328_; 
v_res_2328_ = l_Array_forM(v_00_u03b1_2321_, v_m_2322_, v_inst_2323_, v_f_2324_, v_as_2325_, v_start_2326_, v_stop_2327_);
lean_dec(v_stop_2327_);
lean_dec(v_start_2326_);
return v_res_2328_;
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg___lam__1(lean_object* v_inst_2329_, lean_object* v_xs_2330_, lean_object* v_f_2331_){
_start:
{
lean_object* v_toApplicative_2332_; lean_object* v_toPure_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; uint8_t v___x_2337_; 
v_toApplicative_2332_ = lean_ctor_get(v_inst_2329_, 0);
v_toPure_2333_ = lean_ctor_get(v_toApplicative_2332_, 1);
v___x_2334_ = lean_unsigned_to_nat(0u);
v___x_2335_ = lean_array_get_size(v_xs_2330_);
v___x_2336_ = lean_box(0);
v___x_2337_ = lean_nat_dec_lt(v___x_2334_, v___x_2335_);
if (v___x_2337_ == 0)
{
lean_object* v___x_2338_; 
lean_inc(v_toPure_2333_);
lean_dec(v_f_2331_);
lean_dec_ref(v_xs_2330_);
lean_dec_ref(v_inst_2329_);
v___x_2338_ = lean_apply_2(v_toPure_2333_, lean_box(0), v___x_2336_);
return v___x_2338_;
}
else
{
lean_object* v___f_2339_; size_t v___x_2340_; size_t v___x_2341_; lean_object* v___x_2342_; 
v___f_2339_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2339_, 0, v_f_2331_);
v___x_2340_ = ((size_t)0ULL);
v___x_2341_ = lean_usize_of_nat(v___x_2335_);
v___x_2342_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2329_, v___f_2339_, v_xs_2330_, v___x_2340_, v___x_2341_, v___x_2336_);
return v___x_2342_;
}
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg(lean_object* v_inst_2343_){
_start:
{
lean_object* v___f_2344_; 
v___f_2344_ = lean_alloc_closure((void*)(l_Array_instForMOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2344_, 0, v_inst_2343_);
return v___f_2344_;
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad(lean_object* v_00_u03b1_2345_, lean_object* v_m_2346_, lean_object* v_inst_2347_){
_start:
{
lean_object* v___f_2348_; 
v___f_2348_ = lean_alloc_closure((void*)(l_Array_instForMOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2348_, 0, v_inst_2347_);
return v___f_2348_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___lam__0(lean_object* v_f_2349_, lean_object* v_a_2350_, lean_object* v_x_2351_){
_start:
{
lean_object* v___x_2352_; 
v___x_2352_ = lean_apply_1(v_f_2349_, v_a_2350_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg(lean_object* v_inst_2353_, lean_object* v_f_2354_, lean_object* v_as_2355_, lean_object* v_start_2356_, lean_object* v_stop_2357_){
_start:
{
lean_object* v_toApplicative_2358_; lean_object* v_toPure_2359_; lean_object* v___f_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; uint8_t v___x_2363_; 
v_toApplicative_2358_ = lean_ctor_get(v_inst_2353_, 0);
v_toPure_2359_ = lean_ctor_get(v_toApplicative_2358_, 1);
v___f_2360_ = lean_alloc_closure((void*)(l_Array_forRevM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2360_, 0, v_f_2354_);
v___x_2361_ = lean_box(0);
v___x_2362_ = lean_array_get_size(v_as_2355_);
v___x_2363_ = lean_nat_dec_le(v_start_2356_, v___x_2362_);
if (v___x_2363_ == 0)
{
uint8_t v___x_2364_; 
v___x_2364_ = lean_nat_dec_lt(v_stop_2357_, v___x_2362_);
if (v___x_2364_ == 0)
{
lean_object* v___x_2365_; 
lean_inc(v_toPure_2359_);
lean_dec_ref(v___f_2360_);
lean_dec_ref(v_as_2355_);
lean_dec_ref(v_inst_2353_);
v___x_2365_ = lean_apply_2(v_toPure_2359_, lean_box(0), v___x_2361_);
return v___x_2365_;
}
else
{
size_t v___x_2366_; size_t v___x_2367_; lean_object* v___x_2368_; 
v___x_2366_ = lean_usize_of_nat(v___x_2362_);
v___x_2367_ = lean_usize_of_nat(v_stop_2357_);
v___x_2368_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2353_, v___f_2360_, v_as_2355_, v___x_2366_, v___x_2367_, v___x_2361_);
return v___x_2368_;
}
}
else
{
uint8_t v___x_2369_; 
v___x_2369_ = lean_nat_dec_lt(v_stop_2357_, v_start_2356_);
if (v___x_2369_ == 0)
{
lean_object* v___x_2370_; 
lean_inc(v_toPure_2359_);
lean_dec_ref(v___f_2360_);
lean_dec_ref(v_as_2355_);
lean_dec_ref(v_inst_2353_);
v___x_2370_ = lean_apply_2(v_toPure_2359_, lean_box(0), v___x_2361_);
return v___x_2370_;
}
else
{
size_t v___x_2371_; size_t v___x_2372_; lean_object* v___x_2373_; 
v___x_2371_ = lean_usize_of_nat(v_start_2356_);
v___x_2372_ = lean_usize_of_nat(v_stop_2357_);
v___x_2373_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2353_, v___f_2360_, v_as_2355_, v___x_2371_, v___x_2372_, v___x_2361_);
return v___x_2373_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___boxed(lean_object* v_inst_2374_, lean_object* v_f_2375_, lean_object* v_as_2376_, lean_object* v_start_2377_, lean_object* v_stop_2378_){
_start:
{
lean_object* v_res_2379_; 
v_res_2379_ = l_Array_forRevM___redArg(v_inst_2374_, v_f_2375_, v_as_2376_, v_start_2377_, v_stop_2378_);
lean_dec(v_stop_2378_);
lean_dec(v_start_2377_);
return v_res_2379_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM(lean_object* v_00_u03b1_2380_, lean_object* v_m_2381_, lean_object* v_inst_2382_, lean_object* v_f_2383_, lean_object* v_as_2384_, lean_object* v_start_2385_, lean_object* v_stop_2386_){
_start:
{
lean_object* v_toApplicative_2387_; lean_object* v_toPure_2388_; lean_object* v___f_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; uint8_t v___x_2392_; 
v_toApplicative_2387_ = lean_ctor_get(v_inst_2382_, 0);
v_toPure_2388_ = lean_ctor_get(v_toApplicative_2387_, 1);
v___f_2389_ = lean_alloc_closure((void*)(l_Array_forRevM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2389_, 0, v_f_2383_);
v___x_2390_ = lean_box(0);
v___x_2391_ = lean_array_get_size(v_as_2384_);
v___x_2392_ = lean_nat_dec_le(v_start_2385_, v___x_2391_);
if (v___x_2392_ == 0)
{
uint8_t v___x_2393_; 
v___x_2393_ = lean_nat_dec_lt(v_stop_2386_, v___x_2391_);
if (v___x_2393_ == 0)
{
lean_object* v___x_2394_; 
lean_inc(v_toPure_2388_);
lean_dec_ref(v___f_2389_);
lean_dec_ref(v_as_2384_);
lean_dec_ref(v_inst_2382_);
v___x_2394_ = lean_apply_2(v_toPure_2388_, lean_box(0), v___x_2390_);
return v___x_2394_;
}
else
{
size_t v___x_2395_; size_t v___x_2396_; lean_object* v___x_2397_; 
v___x_2395_ = lean_usize_of_nat(v___x_2391_);
v___x_2396_ = lean_usize_of_nat(v_stop_2386_);
v___x_2397_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2382_, v___f_2389_, v_as_2384_, v___x_2395_, v___x_2396_, v___x_2390_);
return v___x_2397_;
}
}
else
{
uint8_t v___x_2398_; 
v___x_2398_ = lean_nat_dec_lt(v_stop_2386_, v_start_2385_);
if (v___x_2398_ == 0)
{
lean_object* v___x_2399_; 
lean_inc(v_toPure_2388_);
lean_dec_ref(v___f_2389_);
lean_dec_ref(v_as_2384_);
lean_dec_ref(v_inst_2382_);
v___x_2399_ = lean_apply_2(v_toPure_2388_, lean_box(0), v___x_2390_);
return v___x_2399_;
}
else
{
size_t v___x_2400_; size_t v___x_2401_; lean_object* v___x_2402_; 
v___x_2400_ = lean_usize_of_nat(v_start_2385_);
v___x_2401_ = lean_usize_of_nat(v_stop_2386_);
v___x_2402_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2382_, v___f_2389_, v_as_2384_, v___x_2400_, v___x_2401_, v___x_2390_);
return v___x_2402_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___boxed(lean_object* v_00_u03b1_2403_, lean_object* v_m_2404_, lean_object* v_inst_2405_, lean_object* v_f_2406_, lean_object* v_as_2407_, lean_object* v_start_2408_, lean_object* v_stop_2409_){
_start:
{
lean_object* v_res_2410_; 
v_res_2410_ = l_Array_forRevM(v_00_u03b1_2403_, v_m_2404_, v_inst_2405_, v_f_2406_, v_as_2407_, v_start_2408_, v_stop_2409_);
lean_dec(v_stop_2409_);
lean_dec(v_start_2408_);
return v_res_2410_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg___lam__0(lean_object* v_f_2411_, lean_object* v_x1_2412_, lean_object* v_x2_2413_){
_start:
{
lean_object* v___x_2414_; 
v___x_2414_ = lean_apply_2(v_f_2411_, v_x1_2412_, v_x2_2413_);
return v___x_2414_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg(lean_object* v_f_2434_, lean_object* v_init_2435_, lean_object* v_as_2436_, lean_object* v_start_2437_, lean_object* v_stop_2438_){
_start:
{
lean_object* v___x_2439_; uint8_t v___x_2440_; 
v___x_2439_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2440_ = lean_nat_dec_lt(v_start_2437_, v_stop_2438_);
if (v___x_2440_ == 0)
{
lean_dec_ref(v_as_2436_);
lean_dec(v_f_2434_);
return v_init_2435_;
}
else
{
lean_object* v___f_2441_; lean_object* v___x_2442_; uint8_t v___x_2443_; 
v___f_2441_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2441_, 0, v_f_2434_);
v___x_2442_ = lean_array_get_size(v_as_2436_);
v___x_2443_ = lean_nat_dec_le(v_stop_2438_, v___x_2442_);
if (v___x_2443_ == 0)
{
uint8_t v___x_2444_; 
v___x_2444_ = lean_nat_dec_lt(v_start_2437_, v___x_2442_);
if (v___x_2444_ == 0)
{
lean_dec_ref(v___f_2441_);
lean_dec_ref(v_as_2436_);
return v_init_2435_;
}
else
{
size_t v___x_2445_; size_t v___x_2446_; lean_object* v___x_2447_; 
v___x_2445_ = lean_usize_of_nat(v_start_2437_);
v___x_2446_ = lean_usize_of_nat(v___x_2442_);
v___x_2447_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2439_, v___f_2441_, v_as_2436_, v___x_2445_, v___x_2446_, v_init_2435_);
return v___x_2447_;
}
}
else
{
size_t v___x_2448_; size_t v___x_2449_; lean_object* v___x_2450_; 
v___x_2448_ = lean_usize_of_nat(v_start_2437_);
v___x_2449_ = lean_usize_of_nat(v_stop_2438_);
v___x_2450_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2439_, v___f_2441_, v_as_2436_, v___x_2448_, v___x_2449_, v_init_2435_);
return v___x_2450_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg___boxed(lean_object* v_f_2451_, lean_object* v_init_2452_, lean_object* v_as_2453_, lean_object* v_start_2454_, lean_object* v_stop_2455_){
_start:
{
lean_object* v_res_2456_; 
v_res_2456_ = l_Array_foldl___redArg(v_f_2451_, v_init_2452_, v_as_2453_, v_start_2454_, v_stop_2455_);
lean_dec(v_stop_2455_);
lean_dec(v_start_2454_);
return v_res_2456_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl(lean_object* v_00_u03b1_2457_, lean_object* v_00_u03b2_2458_, lean_object* v_f_2459_, lean_object* v_init_2460_, lean_object* v_as_2461_, lean_object* v_start_2462_, lean_object* v_stop_2463_){
_start:
{
lean_object* v___x_2464_; uint8_t v___x_2465_; 
v___x_2464_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2465_ = lean_nat_dec_lt(v_start_2462_, v_stop_2463_);
if (v___x_2465_ == 0)
{
lean_dec_ref(v_as_2461_);
lean_dec(v_f_2459_);
return v_init_2460_;
}
else
{
lean_object* v___f_2466_; lean_object* v___x_2467_; uint8_t v___x_2468_; 
v___f_2466_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2466_, 0, v_f_2459_);
v___x_2467_ = lean_array_get_size(v_as_2461_);
v___x_2468_ = lean_nat_dec_le(v_stop_2463_, v___x_2467_);
if (v___x_2468_ == 0)
{
uint8_t v___x_2469_; 
v___x_2469_ = lean_nat_dec_lt(v_start_2462_, v___x_2467_);
if (v___x_2469_ == 0)
{
lean_dec_ref(v___f_2466_);
lean_dec_ref(v_as_2461_);
return v_init_2460_;
}
else
{
size_t v___x_2470_; size_t v___x_2471_; lean_object* v___x_2472_; 
v___x_2470_ = lean_usize_of_nat(v_start_2462_);
v___x_2471_ = lean_usize_of_nat(v___x_2467_);
v___x_2472_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2464_, v___f_2466_, v_as_2461_, v___x_2470_, v___x_2471_, v_init_2460_);
return v___x_2472_;
}
}
else
{
size_t v___x_2473_; size_t v___x_2474_; lean_object* v___x_2475_; 
v___x_2473_ = lean_usize_of_nat(v_start_2462_);
v___x_2474_ = lean_usize_of_nat(v_stop_2463_);
v___x_2475_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2464_, v___f_2466_, v_as_2461_, v___x_2473_, v___x_2474_, v_init_2460_);
return v___x_2475_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldl___boxed(lean_object* v_00_u03b1_2476_, lean_object* v_00_u03b2_2477_, lean_object* v_f_2478_, lean_object* v_init_2479_, lean_object* v_as_2480_, lean_object* v_start_2481_, lean_object* v_stop_2482_){
_start:
{
lean_object* v_res_2483_; 
v_res_2483_ = l_Array_foldl(v_00_u03b1_2476_, v_00_u03b2_2477_, v_f_2478_, v_init_2479_, v_as_2480_, v_start_2481_, v_stop_2482_);
lean_dec(v_stop_2482_);
lean_dec(v_start_2481_);
return v_res_2483_;
}
}
LEAN_EXPORT lean_object* l_Array_foldr___redArg(lean_object* v_f_2484_, lean_object* v_init_2485_, lean_object* v_as_2486_, lean_object* v_start_2487_, lean_object* v_stop_2488_){
_start:
{
lean_object* v___f_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; uint8_t v___x_2492_; 
v___f_2489_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2489_, 0, v_f_2484_);
v___x_2490_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2491_ = lean_array_get_size(v_as_2486_);
v___x_2492_ = lean_nat_dec_le(v_start_2487_, v___x_2491_);
if (v___x_2492_ == 0)
{
uint8_t v___x_2493_; 
v___x_2493_ = lean_nat_dec_lt(v_stop_2488_, v___x_2491_);
if (v___x_2493_ == 0)
{
lean_dec_ref(v___f_2489_);
lean_dec_ref(v_as_2486_);
return v_init_2485_;
}
else
{
size_t v___x_2494_; size_t v___x_2495_; lean_object* v___x_2496_; 
v___x_2494_ = lean_usize_of_nat(v___x_2491_);
v___x_2495_ = lean_usize_of_nat(v_stop_2488_);
v___x_2496_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2490_, v___f_2489_, v_as_2486_, v___x_2494_, v___x_2495_, v_init_2485_);
return v___x_2496_;
}
}
else
{
uint8_t v___x_2497_; 
v___x_2497_ = lean_nat_dec_lt(v_stop_2488_, v_start_2487_);
if (v___x_2497_ == 0)
{
lean_dec_ref(v___f_2489_);
lean_dec_ref(v_as_2486_);
return v_init_2485_;
}
else
{
size_t v___x_2498_; size_t v___x_2499_; lean_object* v___x_2500_; 
v___x_2498_ = lean_usize_of_nat(v_start_2487_);
v___x_2499_ = lean_usize_of_nat(v_stop_2488_);
v___x_2500_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2490_, v___f_2489_, v_as_2486_, v___x_2498_, v___x_2499_, v_init_2485_);
return v___x_2500_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldr___redArg___boxed(lean_object* v_f_2501_, lean_object* v_init_2502_, lean_object* v_as_2503_, lean_object* v_start_2504_, lean_object* v_stop_2505_){
_start:
{
lean_object* v_res_2506_; 
v_res_2506_ = l_Array_foldr___redArg(v_f_2501_, v_init_2502_, v_as_2503_, v_start_2504_, v_stop_2505_);
lean_dec(v_stop_2505_);
lean_dec(v_start_2504_);
return v_res_2506_;
}
}
LEAN_EXPORT lean_object* l_Array_foldr(lean_object* v_00_u03b1_2507_, lean_object* v_00_u03b2_2508_, lean_object* v_f_2509_, lean_object* v_init_2510_, lean_object* v_as_2511_, lean_object* v_start_2512_, lean_object* v_stop_2513_){
_start:
{
lean_object* v___f_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; uint8_t v___x_2517_; 
v___f_2514_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2514_, 0, v_f_2509_);
v___x_2515_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2516_ = lean_array_get_size(v_as_2511_);
v___x_2517_ = lean_nat_dec_le(v_start_2512_, v___x_2516_);
if (v___x_2517_ == 0)
{
uint8_t v___x_2518_; 
v___x_2518_ = lean_nat_dec_lt(v_stop_2513_, v___x_2516_);
if (v___x_2518_ == 0)
{
lean_dec_ref(v___f_2514_);
lean_dec_ref(v_as_2511_);
return v_init_2510_;
}
else
{
size_t v___x_2519_; size_t v___x_2520_; lean_object* v___x_2521_; 
v___x_2519_ = lean_usize_of_nat(v___x_2516_);
v___x_2520_ = lean_usize_of_nat(v_stop_2513_);
v___x_2521_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2515_, v___f_2514_, v_as_2511_, v___x_2519_, v___x_2520_, v_init_2510_);
return v___x_2521_;
}
}
else
{
uint8_t v___x_2522_; 
v___x_2522_ = lean_nat_dec_lt(v_stop_2513_, v_start_2512_);
if (v___x_2522_ == 0)
{
lean_dec_ref(v___f_2514_);
lean_dec_ref(v_as_2511_);
return v_init_2510_;
}
else
{
size_t v___x_2523_; size_t v___x_2524_; lean_object* v___x_2525_; 
v___x_2523_ = lean_usize_of_nat(v_start_2512_);
v___x_2524_ = lean_usize_of_nat(v_stop_2513_);
v___x_2525_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2515_, v___f_2514_, v_as_2511_, v___x_2523_, v___x_2524_, v_init_2510_);
return v___x_2525_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldr___boxed(lean_object* v_00_u03b1_2526_, lean_object* v_00_u03b2_2527_, lean_object* v_f_2528_, lean_object* v_init_2529_, lean_object* v_as_2530_, lean_object* v_start_2531_, lean_object* v_stop_2532_){
_start:
{
lean_object* v_res_2533_; 
v_res_2533_ = l_Array_foldr(v_00_u03b1_2526_, v_00_u03b2_2527_, v_f_2528_, v_init_2529_, v_as_2530_, v_start_2531_, v_stop_2532_);
lean_dec(v_stop_2532_);
lean_dec(v_start_2531_);
return v_res_2533_;
}
}
LEAN_EXPORT lean_object* l_Array_sum___redArg___lam__0(lean_object* v_inst_2534_, lean_object* v_x1_2535_, lean_object* v_x2_2536_){
_start:
{
lean_object* v___x_2537_; 
v___x_2537_ = lean_apply_2(v_inst_2534_, v_x1_2535_, v_x2_2536_);
return v___x_2537_;
}
}
LEAN_EXPORT lean_object* l_Array_sum___redArg(lean_object* v_inst_2538_, lean_object* v_inst_2539_, lean_object* v_as_2540_){
_start:
{
lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; uint8_t v___x_2544_; 
v___x_2541_ = lean_array_get_size(v_as_2540_);
v___x_2542_ = lean_unsigned_to_nat(0u);
v___x_2543_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2544_ = lean_nat_dec_lt(v___x_2542_, v___x_2541_);
if (v___x_2544_ == 0)
{
lean_dec_ref(v_as_2540_);
lean_dec(v_inst_2538_);
return v_inst_2539_;
}
else
{
lean_object* v___f_2545_; size_t v___x_2546_; size_t v___x_2547_; lean_object* v___x_2548_; 
v___f_2545_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2545_, 0, v_inst_2538_);
v___x_2546_ = lean_usize_of_nat(v___x_2541_);
v___x_2547_ = ((size_t)0ULL);
v___x_2548_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2543_, v___f_2545_, v_as_2540_, v___x_2546_, v___x_2547_, v_inst_2539_);
return v___x_2548_;
}
}
}
LEAN_EXPORT lean_object* l_Array_sum(lean_object* v_00_u03b1_2549_, lean_object* v_inst_2550_, lean_object* v_inst_2551_, lean_object* v_as_2552_){
_start:
{
lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; uint8_t v___x_2556_; 
v___x_2553_ = lean_array_get_size(v_as_2552_);
v___x_2554_ = lean_unsigned_to_nat(0u);
v___x_2555_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2556_ = lean_nat_dec_lt(v___x_2554_, v___x_2553_);
if (v___x_2556_ == 0)
{
lean_dec_ref(v_as_2552_);
lean_dec(v_inst_2550_);
return v_inst_2551_;
}
else
{
lean_object* v___f_2557_; size_t v___x_2558_; size_t v___x_2559_; lean_object* v___x_2560_; 
v___f_2557_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2557_, 0, v_inst_2550_);
v___x_2558_ = lean_usize_of_nat(v___x_2553_);
v___x_2559_ = ((size_t)0ULL);
v___x_2560_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2555_, v___f_2557_, v_as_2552_, v___x_2558_, v___x_2559_, v_inst_2551_);
return v___x_2560_;
}
}
}
LEAN_EXPORT lean_object* l_Array_prod___redArg(lean_object* v_inst_2561_, lean_object* v_inst_2562_, lean_object* v_as_2563_){
_start:
{
lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; uint8_t v___x_2567_; 
v___x_2564_ = lean_array_get_size(v_as_2563_);
v___x_2565_ = lean_unsigned_to_nat(0u);
v___x_2566_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2567_ = lean_nat_dec_lt(v___x_2565_, v___x_2564_);
if (v___x_2567_ == 0)
{
lean_dec_ref(v_as_2563_);
lean_dec(v_inst_2561_);
return v_inst_2562_;
}
else
{
lean_object* v___f_2568_; size_t v___x_2569_; size_t v___x_2570_; lean_object* v___x_2571_; 
v___f_2568_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2568_, 0, v_inst_2561_);
v___x_2569_ = lean_usize_of_nat(v___x_2564_);
v___x_2570_ = ((size_t)0ULL);
v___x_2571_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2566_, v___f_2568_, v_as_2563_, v___x_2569_, v___x_2570_, v_inst_2562_);
return v___x_2571_;
}
}
}
LEAN_EXPORT lean_object* l_Array_prod(lean_object* v_00_u03b1_2572_, lean_object* v_inst_2573_, lean_object* v_inst_2574_, lean_object* v_as_2575_){
_start:
{
lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; uint8_t v___x_2579_; 
v___x_2576_ = lean_array_get_size(v_as_2575_);
v___x_2577_ = lean_unsigned_to_nat(0u);
v___x_2578_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2579_ = lean_nat_dec_lt(v___x_2577_, v___x_2576_);
if (v___x_2579_ == 0)
{
lean_dec_ref(v_as_2575_);
lean_dec(v_inst_2573_);
return v_inst_2574_;
}
else
{
lean_object* v___f_2580_; size_t v___x_2581_; size_t v___x_2582_; lean_object* v___x_2583_; 
v___f_2580_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2580_, 0, v_inst_2573_);
v___x_2581_ = lean_usize_of_nat(v___x_2576_);
v___x_2582_ = ((size_t)0ULL);
v___x_2583_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2578_, v___f_2580_, v_as_2575_, v___x_2581_, v___x_2582_, v_inst_2574_);
return v___x_2583_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0(lean_object* v_p_2584_, lean_object* v_x1_2585_, lean_object* v_x2_2586_){
_start:
{
lean_object* v___x_2587_; uint8_t v___x_2588_; 
v___x_2587_ = lean_apply_1(v_p_2584_, v_x1_2585_);
v___x_2588_ = lean_unbox(v___x_2587_);
if (v___x_2588_ == 0)
{
lean_inc(v_x2_2586_);
return v_x2_2586_;
}
else
{
lean_object* v___x_2589_; lean_object* v___x_2590_; 
v___x_2589_ = lean_unsigned_to_nat(1u);
v___x_2590_ = lean_nat_add(v_x2_2586_, v___x_2589_);
return v___x_2590_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0___boxed(lean_object* v_p_2591_, lean_object* v_x1_2592_, lean_object* v_x2_2593_){
_start:
{
lean_object* v_res_2594_; 
v_res_2594_ = l_Array_countP___redArg___lam__0(v_p_2591_, v_x1_2592_, v_x2_2593_);
lean_dec(v_x2_2593_);
return v_res_2594_;
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg(lean_object* v_p_2595_, lean_object* v_as_2596_){
_start:
{
lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; uint8_t v___x_2600_; 
v___x_2597_ = lean_unsigned_to_nat(0u);
v___x_2598_ = lean_array_get_size(v_as_2596_);
v___x_2599_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2600_ = lean_nat_dec_lt(v___x_2597_, v___x_2598_);
if (v___x_2600_ == 0)
{
lean_dec_ref(v_as_2596_);
lean_dec_ref(v_p_2595_);
return v___x_2597_;
}
else
{
lean_object* v___f_2601_; size_t v___x_2602_; size_t v___x_2603_; lean_object* v___x_2604_; 
v___f_2601_ = lean_alloc_closure((void*)(l_Array_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2601_, 0, v_p_2595_);
v___x_2602_ = lean_usize_of_nat(v___x_2598_);
v___x_2603_ = ((size_t)0ULL);
v___x_2604_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2599_, v___f_2601_, v_as_2596_, v___x_2602_, v___x_2603_, v___x_2597_);
return v___x_2604_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP(lean_object* v_00_u03b1_2605_, lean_object* v_p_2606_, lean_object* v_as_2607_){
_start:
{
lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; uint8_t v___x_2611_; 
v___x_2608_ = lean_unsigned_to_nat(0u);
v___x_2609_ = lean_array_get_size(v_as_2607_);
v___x_2610_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2611_ = lean_nat_dec_lt(v___x_2608_, v___x_2609_);
if (v___x_2611_ == 0)
{
lean_dec_ref(v_as_2607_);
lean_dec_ref(v_p_2606_);
return v___x_2608_;
}
else
{
lean_object* v___f_2612_; size_t v___x_2613_; size_t v___x_2614_; lean_object* v___x_2615_; 
v___f_2612_ = lean_alloc_closure((void*)(l_Array_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2612_, 0, v_p_2606_);
v___x_2613_ = lean_usize_of_nat(v___x_2609_);
v___x_2614_ = ((size_t)0ULL);
v___x_2615_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2610_, v___f_2612_, v_as_2607_, v___x_2613_, v___x_2614_, v___x_2608_);
return v___x_2615_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0(lean_object* v_inst_2616_, lean_object* v_a_2617_, lean_object* v_x1_2618_, lean_object* v_x2_2619_){
_start:
{
lean_object* v___x_2620_; uint8_t v___x_2621_; 
v___x_2620_ = lean_apply_2(v_inst_2616_, v_x1_2618_, v_a_2617_);
v___x_2621_ = lean_unbox(v___x_2620_);
if (v___x_2621_ == 0)
{
lean_inc(v_x2_2619_);
return v_x2_2619_;
}
else
{
lean_object* v___x_2622_; lean_object* v___x_2623_; 
v___x_2622_ = lean_unsigned_to_nat(1u);
v___x_2623_ = lean_nat_add(v_x2_2619_, v___x_2622_);
return v___x_2623_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0___boxed(lean_object* v_inst_2624_, lean_object* v_a_2625_, lean_object* v_x1_2626_, lean_object* v_x2_2627_){
_start:
{
lean_object* v_res_2628_; 
v_res_2628_ = l_Array_count___redArg___lam__0(v_inst_2624_, v_a_2625_, v_x1_2626_, v_x2_2627_);
lean_dec(v_x2_2627_);
return v_res_2628_;
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg(lean_object* v_inst_2629_, lean_object* v_a_2630_, lean_object* v_as_2631_){
_start:
{
lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; uint8_t v___x_2635_; 
v___x_2632_ = lean_unsigned_to_nat(0u);
v___x_2633_ = lean_array_get_size(v_as_2631_);
v___x_2634_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2635_ = lean_nat_dec_lt(v___x_2632_, v___x_2633_);
if (v___x_2635_ == 0)
{
lean_dec_ref(v_as_2631_);
lean_dec(v_a_2630_);
lean_dec_ref(v_inst_2629_);
return v___x_2632_;
}
else
{
lean_object* v___f_2636_; size_t v___x_2637_; size_t v___x_2638_; lean_object* v___x_2639_; 
v___f_2636_ = lean_alloc_closure((void*)(l_Array_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2636_, 0, v_inst_2629_);
lean_closure_set(v___f_2636_, 1, v_a_2630_);
v___x_2637_ = lean_usize_of_nat(v___x_2633_);
v___x_2638_ = ((size_t)0ULL);
v___x_2639_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2634_, v___f_2636_, v_as_2631_, v___x_2637_, v___x_2638_, v___x_2632_);
return v___x_2639_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count(lean_object* v_00_u03b1_2640_, lean_object* v_inst_2641_, lean_object* v_a_2642_, lean_object* v_as_2643_){
_start:
{
lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; uint8_t v___x_2647_; 
v___x_2644_ = lean_unsigned_to_nat(0u);
v___x_2645_ = lean_array_get_size(v_as_2643_);
v___x_2646_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2647_ = lean_nat_dec_lt(v___x_2644_, v___x_2645_);
if (v___x_2647_ == 0)
{
lean_dec_ref(v_as_2643_);
lean_dec(v_a_2642_);
lean_dec_ref(v_inst_2641_);
return v___x_2644_;
}
else
{
lean_object* v___f_2648_; size_t v___x_2649_; size_t v___x_2650_; lean_object* v___x_2651_; 
v___f_2648_ = lean_alloc_closure((void*)(l_Array_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2648_, 0, v_inst_2641_);
lean_closure_set(v___f_2648_, 1, v_a_2642_);
v___x_2649_ = lean_usize_of_nat(v___x_2645_);
v___x_2650_ = ((size_t)0ULL);
v___x_2651_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2646_, v___f_2648_, v_as_2643_, v___x_2649_, v___x_2650_, v___x_2644_);
return v___x_2651_;
}
}
}
LEAN_EXPORT lean_object* l_Array_map___redArg___lam__0(lean_object* v_f_2652_, lean_object* v_x_2653_){
_start:
{
lean_object* v___x_2654_; 
v___x_2654_ = lean_apply_1(v_f_2652_, v_x_2653_);
return v___x_2654_;
}
}
LEAN_EXPORT lean_object* l_Array_map___redArg(lean_object* v_f_2655_, lean_object* v_as_2656_){
_start:
{
lean_object* v___f_2657_; lean_object* v___x_2658_; size_t v_sz_2659_; size_t v___x_2660_; lean_object* v___x_2661_; 
v___f_2657_ = lean_alloc_closure((void*)(l_Array_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2657_, 0, v_f_2655_);
v___x_2658_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2659_ = lean_array_size(v_as_2656_);
v___x_2660_ = ((size_t)0ULL);
v___x_2661_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2658_, v___f_2657_, v_sz_2659_, v___x_2660_, v_as_2656_);
return v___x_2661_;
}
}
LEAN_EXPORT lean_object* l_Array_map(lean_object* v_00_u03b1_2662_, lean_object* v_00_u03b2_2663_, lean_object* v_f_2664_, lean_object* v_as_2665_){
_start:
{
lean_object* v___f_2666_; lean_object* v___x_2667_; size_t v_sz_2668_; size_t v___x_2669_; lean_object* v___x_2670_; 
v___f_2666_ = lean_alloc_closure((void*)(l_Array_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2666_, 0, v_f_2664_);
v___x_2667_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2668_ = lean_array_size(v_as_2665_);
v___x_2669_ = ((size_t)0ULL);
v___x_2670_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2667_, v___f_2666_, v_sz_2668_, v___x_2669_, v_as_2665_);
return v___x_2670_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0(lean_object* v___y_2671_, lean_object* v_x_2672_){
_start:
{
lean_inc(v___y_2671_);
return v___y_2671_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0___boxed(lean_object* v___y_2673_, lean_object* v_x_2674_){
_start:
{
lean_object* v_res_2675_; 
v_res_2675_ = l_Array_instFunctor___lam__0(v___y_2673_, v_x_2674_);
lean_dec(v_x_2674_);
lean_dec(v___y_2673_);
return v_res_2675_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__1(lean_object* v_00_u03b1_2676_, lean_object* v_00_u03b2_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_){
_start:
{
lean_object* v___f_2680_; lean_object* v___x_2681_; size_t v_sz_2682_; size_t v___x_2683_; lean_object* v___x_2684_; 
v___f_2680_ = lean_alloc_closure((void*)(l_Array_instFunctor___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2680_, 0, v___y_2678_);
v___x_2681_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2682_ = lean_array_size(v___y_2679_);
v___x_2683_ = ((size_t)0ULL);
v___x_2684_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2681_, v___f_2680_, v_sz_2682_, v___x_2683_, v___y_2679_);
return v___x_2684_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg___lam__0(lean_object* v_f_2691_, lean_object* v_x1_2692_, lean_object* v_x2_2693_, lean_object* v_x3_2694_){
_start:
{
lean_object* v___x_2695_; 
v___x_2695_ = lean_apply_3(v_f_2691_, v_x1_2692_, v_x2_2693_, lean_box(0));
return v___x_2695_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg(lean_object* v_as_2696_, lean_object* v_f_2697_){
_start:
{
lean_object* v___f_2698_; lean_object* v___x_2699_; size_t v_sz_2700_; size_t v___x_2701_; lean_object* v___x_2702_; 
v___f_2698_ = lean_alloc_closure((void*)(l_Array_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2698_, 0, v_f_2697_);
v___x_2699_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2700_ = lean_array_size(v_as_2696_);
v___x_2701_ = ((size_t)0ULL);
v___x_2702_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2699_, v___f_2698_, v_sz_2700_, v___x_2701_, v_as_2696_);
return v___x_2702_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx(lean_object* v_00_u03b1_2703_, lean_object* v_00_u03b2_2704_, lean_object* v_as_2705_, lean_object* v_f_2706_){
_start:
{
lean_object* v___f_2707_; lean_object* v___x_2708_; size_t v_sz_2709_; size_t v___x_2710_; lean_object* v___x_2711_; 
v___f_2707_ = lean_alloc_closure((void*)(l_Array_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2707_, 0, v_f_2706_);
v___x_2708_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2709_ = lean_array_size(v_as_2705_);
v___x_2710_ = ((size_t)0ULL);
v___x_2711_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2708_, v___f_2707_, v_sz_2709_, v___x_2710_, v_as_2705_);
return v___x_2711_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdx___redArg(lean_object* v_f_2712_, lean_object* v_as_2713_){
_start:
{
lean_object* v___f_2714_; lean_object* v___x_2715_; size_t v_sz_2716_; size_t v___x_2717_; lean_object* v___x_2718_; 
v___f_2714_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2714_, 0, v_f_2712_);
v___x_2715_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2716_ = lean_array_size(v_as_2713_);
v___x_2717_ = ((size_t)0ULL);
v___x_2718_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2715_, v___f_2714_, v_sz_2716_, v___x_2717_, v_as_2713_);
return v___x_2718_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdx(lean_object* v_00_u03b1_2719_, lean_object* v_00_u03b2_2720_, lean_object* v_f_2721_, lean_object* v_as_2722_){
_start:
{
lean_object* v___f_2723_; lean_object* v___x_2724_; size_t v_sz_2725_; size_t v___x_2726_; lean_object* v___x_2727_; 
v___f_2723_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2723_, 0, v_f_2721_);
v___x_2724_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2725_ = lean_array_size(v_as_2722_);
v___x_2726_ = ((size_t)0ULL);
v___x_2727_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2724_, v___f_2723_, v_sz_2725_, v___x_2726_, v_as_2722_);
return v___x_2727_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(lean_object* v_start_2728_, size_t v_sz_2729_, size_t v_i_2730_, lean_object* v_bs_2731_){
_start:
{
uint8_t v___x_2732_; 
v___x_2732_ = lean_usize_dec_lt(v_i_2730_, v_sz_2729_);
if (v___x_2732_ == 0)
{
return v_bs_2731_;
}
else
{
lean_object* v_v_2733_; lean_object* v___x_2734_; lean_object* v_bs_x27_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; size_t v___x_2739_; size_t v___x_2740_; lean_object* v___x_2741_; 
v_v_2733_ = lean_array_uget(v_bs_2731_, v_i_2730_);
v___x_2734_ = lean_unsigned_to_nat(0u);
v_bs_x27_2735_ = lean_array_uset(v_bs_2731_, v_i_2730_, v___x_2734_);
v___x_2736_ = lean_usize_to_nat(v_i_2730_);
v___x_2737_ = lean_nat_add(v_start_2728_, v___x_2736_);
lean_dec(v___x_2736_);
v___x_2738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2738_, 0, v_v_2733_);
lean_ctor_set(v___x_2738_, 1, v___x_2737_);
v___x_2739_ = ((size_t)1ULL);
v___x_2740_ = lean_usize_add(v_i_2730_, v___x_2739_);
v___x_2741_ = lean_array_uset(v_bs_x27_2735_, v_i_2730_, v___x_2738_);
v_i_2730_ = v___x_2740_;
v_bs_2731_ = v___x_2741_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg___boxed(lean_object* v_start_2743_, lean_object* v_sz_2744_, lean_object* v_i_2745_, lean_object* v_bs_2746_){
_start:
{
size_t v_sz_boxed_2747_; size_t v_i_boxed_2748_; lean_object* v_res_2749_; 
v_sz_boxed_2747_ = lean_unbox_usize(v_sz_2744_);
lean_dec(v_sz_2744_);
v_i_boxed_2748_ = lean_unbox_usize(v_i_2745_);
lean_dec(v_i_2745_);
v_res_2749_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2743_, v_sz_boxed_2747_, v_i_boxed_2748_, v_bs_2746_);
lean_dec(v_start_2743_);
return v_res_2749_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg(lean_object* v_xs_2750_, lean_object* v_start_2751_){
_start:
{
size_t v_sz_2752_; size_t v___x_2753_; lean_object* v___x_2754_; 
v_sz_2752_ = lean_array_size(v_xs_2750_);
v___x_2753_ = ((size_t)0ULL);
v___x_2754_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2751_, v_sz_2752_, v___x_2753_, v_xs_2750_);
return v___x_2754_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg___boxed(lean_object* v_xs_2755_, lean_object* v_start_2756_){
_start:
{
lean_object* v_res_2757_; 
v_res_2757_ = l_Array_zipIdx___redArg(v_xs_2755_, v_start_2756_);
lean_dec(v_start_2756_);
return v_res_2757_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx(lean_object* v_00_u03b1_2758_, lean_object* v_xs_2759_, lean_object* v_start_2760_){
_start:
{
lean_object* v___x_2761_; 
v___x_2761_ = l_Array_zipIdx___redArg(v_xs_2759_, v_start_2760_);
return v___x_2761_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___boxed(lean_object* v_00_u03b1_2762_, lean_object* v_xs_2763_, lean_object* v_start_2764_){
_start:
{
lean_object* v_res_2765_; 
v_res_2765_ = l_Array_zipIdx(v_00_u03b1_2762_, v_xs_2763_, v_start_2764_);
lean_dec(v_start_2764_);
return v_res_2765_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0(lean_object* v_00_u03b1_2766_, lean_object* v_start_2767_, lean_object* v_as_2768_, size_t v_sz_2769_, size_t v_i_2770_, lean_object* v_bs_2771_){
_start:
{
lean_object* v___x_2772_; 
v___x_2772_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2767_, v_sz_2769_, v_i_2770_, v_bs_2771_);
return v___x_2772_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___boxed(lean_object* v_00_u03b1_2773_, lean_object* v_start_2774_, lean_object* v_as_2775_, lean_object* v_sz_2776_, lean_object* v_i_2777_, lean_object* v_bs_2778_){
_start:
{
size_t v_sz_boxed_2779_; size_t v_i_boxed_2780_; lean_object* v_res_2781_; 
v_sz_boxed_2779_ = lean_unbox_usize(v_sz_2776_);
lean_dec(v_sz_2776_);
v_i_boxed_2780_ = lean_unbox_usize(v_i_2777_);
lean_dec(v_i_2777_);
v_res_2781_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0(v_00_u03b1_2773_, v_start_2774_, v_as_2775_, v_sz_boxed_2779_, v_i_boxed_2780_, v_bs_2778_);
lean_dec_ref(v_as_2775_);
lean_dec(v_start_2774_);
return v_res_2781_;
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0(lean_object* v_p_2782_, lean_object* v___x_2783_, lean_object* v___x_2784_, lean_object* v_a_2785_, lean_object* v_x_2786_, lean_object* v___y_2787_){
_start:
{
lean_object* v___x_2788_; uint8_t v___x_2789_; 
lean_inc(v_a_2785_);
v___x_2788_ = lean_apply_1(v_p_2782_, v_a_2785_);
v___x_2789_ = lean_unbox(v___x_2788_);
if (v___x_2789_ == 0)
{
lean_object* v___x_2790_; 
lean_dec(v_a_2785_);
v___x_2790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2790_, 0, v___x_2783_);
return v___x_2790_;
}
else
{
lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; 
lean_dec_ref(v___x_2783_);
v___x_2791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2791_, 0, v_a_2785_);
v___x_2792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2792_, 0, v___x_2791_);
v___x_2793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2793_, 0, v___x_2792_);
lean_ctor_set(v___x_2793_, 1, v___x_2784_);
v___x_2794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2794_, 0, v___x_2793_);
return v___x_2794_;
}
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0___boxed(lean_object* v_p_2795_, lean_object* v___x_2796_, lean_object* v___x_2797_, lean_object* v_a_2798_, lean_object* v_x_2799_, lean_object* v___y_2800_){
_start:
{
lean_object* v_res_2801_; 
v_res_2801_ = l_Array_find_x3f___redArg___lam__0(v_p_2795_, v___x_2796_, v___x_2797_, v_a_2798_, v_x_2799_, v___y_2800_);
lean_dec_ref(v___y_2800_);
return v_res_2801_;
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg(lean_object* v_p_2802_, lean_object* v_as_2803_){
_start:
{
lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___f_2808_; size_t v_sz_2809_; size_t v___x_2810_; lean_object* v___x_2811_; lean_object* v_fst_2812_; 
v___x_2804_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2805_ = lean_box(0);
v___x_2806_ = lean_box(0);
v___x_2807_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2808_ = lean_alloc_closure((void*)(l_Array_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2808_, 0, v_p_2802_);
lean_closure_set(v___f_2808_, 1, v___x_2807_);
lean_closure_set(v___f_2808_, 2, v___x_2806_);
v_sz_2809_ = lean_array_size(v_as_2803_);
v___x_2810_ = ((size_t)0ULL);
v___x_2811_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2804_, v_as_2803_, v___f_2808_, v_sz_2809_, v___x_2810_, v___x_2807_);
v_fst_2812_ = lean_ctor_get(v___x_2811_, 0);
lean_inc(v_fst_2812_);
lean_dec(v___x_2811_);
if (lean_obj_tag(v_fst_2812_) == 0)
{
return v___x_2805_;
}
else
{
lean_object* v_val_2813_; 
v_val_2813_ = lean_ctor_get(v_fst_2812_, 0);
lean_inc(v_val_2813_);
lean_dec_ref_known(v_fst_2812_, 1);
return v_val_2813_;
}
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f(lean_object* v_00_u03b1_2814_, lean_object* v_p_2815_, lean_object* v_as_2816_){
_start:
{
lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___f_2821_; size_t v_sz_2822_; size_t v___x_2823_; lean_object* v___x_2824_; lean_object* v_fst_2825_; 
v___x_2817_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2818_ = lean_box(0);
v___x_2819_ = lean_box(0);
v___x_2820_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2821_ = lean_alloc_closure((void*)(l_Array_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2821_, 0, v_p_2815_);
lean_closure_set(v___f_2821_, 1, v___x_2820_);
lean_closure_set(v___f_2821_, 2, v___x_2819_);
v_sz_2822_ = lean_array_size(v_as_2816_);
v___x_2823_ = ((size_t)0ULL);
v___x_2824_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2817_, v_as_2816_, v___f_2821_, v_sz_2822_, v___x_2823_, v___x_2820_);
v_fst_2825_ = lean_ctor_get(v___x_2824_, 0);
lean_inc(v_fst_2825_);
lean_dec(v___x_2824_);
if (lean_obj_tag(v_fst_2825_) == 0)
{
return v___x_2818_;
}
else
{
lean_object* v_val_2826_; 
v_val_2826_ = lean_ctor_get(v_fst_2825_, 0);
lean_inc(v_val_2826_);
lean_dec_ref_known(v_fst_2825_, 1);
return v_val_2826_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0(lean_object* v_f_2827_, lean_object* v___x_2828_, lean_object* v___x_2829_, lean_object* v_a_2830_, lean_object* v_x_2831_, lean_object* v___y_2832_){
_start:
{
lean_object* v___x_2833_; 
v___x_2833_ = lean_apply_1(v_f_2827_, v_a_2830_);
if (lean_obj_tag(v___x_2833_) == 0)
{
lean_object* v___x_2834_; 
v___x_2834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2834_, 0, v___x_2828_);
return v___x_2834_;
}
else
{
lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; 
lean_dec_ref(v___x_2828_);
v___x_2835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2835_, 0, v___x_2833_);
v___x_2836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2836_, 0, v___x_2835_);
lean_ctor_set(v___x_2836_, 1, v___x_2829_);
v___x_2837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2837_, 0, v___x_2836_);
return v___x_2837_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0___boxed(lean_object* v_f_2838_, lean_object* v___x_2839_, lean_object* v___x_2840_, lean_object* v_a_2841_, lean_object* v_x_2842_, lean_object* v___y_2843_){
_start:
{
lean_object* v_res_2844_; 
v_res_2844_ = l_Array_findSome_x3f___redArg___lam__0(v_f_2838_, v___x_2839_, v___x_2840_, v_a_2841_, v_x_2842_, v___y_2843_);
lean_dec_ref(v___y_2843_);
return v_res_2844_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg(lean_object* v_f_2845_, lean_object* v_as_2846_){
_start:
{
lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___f_2851_; size_t v_sz_2852_; size_t v___x_2853_; lean_object* v___x_2854_; lean_object* v_fst_2855_; 
v___x_2847_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2848_ = lean_box(0);
v___x_2849_ = lean_box(0);
v___x_2850_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2851_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2851_, 0, v_f_2845_);
lean_closure_set(v___f_2851_, 1, v___x_2850_);
lean_closure_set(v___f_2851_, 2, v___x_2849_);
v_sz_2852_ = lean_array_size(v_as_2846_);
v___x_2853_ = ((size_t)0ULL);
v___x_2854_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2847_, v_as_2846_, v___f_2851_, v_sz_2852_, v___x_2853_, v___x_2850_);
v_fst_2855_ = lean_ctor_get(v___x_2854_, 0);
lean_inc(v_fst_2855_);
lean_dec(v___x_2854_);
if (lean_obj_tag(v_fst_2855_) == 0)
{
return v___x_2848_;
}
else
{
lean_object* v_val_2856_; 
v_val_2856_ = lean_ctor_get(v_fst_2855_, 0);
lean_inc(v_val_2856_);
lean_dec_ref_known(v_fst_2855_, 1);
return v_val_2856_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f(lean_object* v_00_u03b1_2857_, lean_object* v_00_u03b2_2858_, lean_object* v_f_2859_, lean_object* v_as_2860_){
_start:
{
lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___f_2865_; size_t v_sz_2866_; size_t v___x_2867_; lean_object* v___x_2868_; lean_object* v_fst_2869_; 
v___x_2861_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2862_ = lean_box(0);
v___x_2863_ = lean_box(0);
v___x_2864_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2865_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2865_, 0, v_f_2859_);
lean_closure_set(v___f_2865_, 1, v___x_2864_);
lean_closure_set(v___f_2865_, 2, v___x_2863_);
v_sz_2866_ = lean_array_size(v_as_2860_);
v___x_2867_ = ((size_t)0ULL);
v___x_2868_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2861_, v_as_2860_, v___f_2865_, v_sz_2866_, v___x_2867_, v___x_2864_);
v_fst_2869_ = lean_ctor_get(v___x_2868_, 0);
lean_inc(v_fst_2869_);
lean_dec(v___x_2868_);
if (lean_obj_tag(v_fst_2869_) == 0)
{
return v___x_2862_;
}
else
{
lean_object* v_val_2870_; 
v_val_2870_ = lean_ctor_get(v_fst_2869_, 0);
lean_inc(v_val_2870_);
lean_dec_ref_known(v_fst_2869_, 1);
return v_val_2870_;
}
}
}
static lean_object* _init_l_Array_findSome_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; 
v___x_2873_ = ((lean_object*)(l_Array_findSome_x21___redArg___closed__1));
v___x_2874_ = lean_unsigned_to_nat(14u);
v___x_2875_ = lean_unsigned_to_nat(1286u);
v___x_2876_ = ((lean_object*)(l_Array_findSome_x21___redArg___closed__0));
v___x_2877_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_2878_ = l_mkPanicMessageWithDecl(v___x_2877_, v___x_2876_, v___x_2875_, v___x_2874_, v___x_2873_);
return v___x_2878_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg(lean_object* v_inst_2879_, lean_object* v_f_2880_, lean_object* v_xs_2881_){
_start:
{
lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___f_2888_; size_t v_sz_2889_; size_t v___x_2890_; lean_object* v___x_2891_; lean_object* v_fst_2892_; 
v___x_2885_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2886_ = lean_box(0);
v___x_2887_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2888_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2888_, 0, v_f_2880_);
lean_closure_set(v___f_2888_, 1, v___x_2887_);
lean_closure_set(v___f_2888_, 2, v___x_2886_);
v_sz_2889_ = lean_array_size(v_xs_2881_);
v___x_2890_ = ((size_t)0ULL);
v___x_2891_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2885_, v_xs_2881_, v___f_2888_, v_sz_2889_, v___x_2890_, v___x_2887_);
v_fst_2892_ = lean_ctor_get(v___x_2891_, 0);
lean_inc(v_fst_2892_);
lean_dec(v___x_2891_);
if (lean_obj_tag(v_fst_2892_) == 0)
{
goto v___jp_2882_;
}
else
{
lean_object* v_val_2893_; 
v_val_2893_ = lean_ctor_get(v_fst_2892_, 0);
lean_inc(v_val_2893_);
lean_dec_ref_known(v_fst_2892_, 1);
if (lean_obj_tag(v_val_2893_) == 0)
{
goto v___jp_2882_;
}
else
{
lean_object* v_val_2894_; 
v_val_2894_ = lean_ctor_get(v_val_2893_, 0);
lean_inc(v_val_2894_);
lean_dec_ref_known(v_val_2893_, 1);
return v_val_2894_;
}
}
v___jp_2882_:
{
lean_object* v___x_2883_; lean_object* v___x_2884_; 
v___x_2883_ = lean_obj_once(&l_Array_findSome_x21___redArg___closed__2, &l_Array_findSome_x21___redArg___closed__2_once, _init_l_Array_findSome_x21___redArg___closed__2);
v___x_2884_ = l_panic___redArg(v_inst_2879_, v___x_2883_);
return v___x_2884_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg___boxed(lean_object* v_inst_2895_, lean_object* v_f_2896_, lean_object* v_xs_2897_){
_start:
{
lean_object* v_res_2898_; 
v_res_2898_ = l_Array_findSome_x21___redArg(v_inst_2895_, v_f_2896_, v_xs_2897_);
lean_dec(v_inst_2895_);
return v_res_2898_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21(lean_object* v_00_u03b1_2899_, lean_object* v_00_u03b2_2900_, lean_object* v_inst_2901_, lean_object* v_f_2902_, lean_object* v_xs_2903_){
_start:
{
lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___f_2910_; size_t v_sz_2911_; size_t v___x_2912_; lean_object* v___x_2913_; lean_object* v_fst_2914_; 
v___x_2907_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2908_ = lean_box(0);
v___x_2909_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2910_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2910_, 0, v_f_2902_);
lean_closure_set(v___f_2910_, 1, v___x_2909_);
lean_closure_set(v___f_2910_, 2, v___x_2908_);
v_sz_2911_ = lean_array_size(v_xs_2903_);
v___x_2912_ = ((size_t)0ULL);
v___x_2913_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2907_, v_xs_2903_, v___f_2910_, v_sz_2911_, v___x_2912_, v___x_2909_);
v_fst_2914_ = lean_ctor_get(v___x_2913_, 0);
lean_inc(v_fst_2914_);
lean_dec(v___x_2913_);
if (lean_obj_tag(v_fst_2914_) == 0)
{
goto v___jp_2904_;
}
else
{
lean_object* v_val_2915_; 
v_val_2915_ = lean_ctor_get(v_fst_2914_, 0);
lean_inc(v_val_2915_);
lean_dec_ref_known(v_fst_2914_, 1);
if (lean_obj_tag(v_val_2915_) == 0)
{
goto v___jp_2904_;
}
else
{
lean_object* v_val_2916_; 
v_val_2916_ = lean_ctor_get(v_val_2915_, 0);
lean_inc(v_val_2916_);
lean_dec_ref_known(v_val_2915_, 1);
return v_val_2916_;
}
}
v___jp_2904_:
{
lean_object* v___x_2905_; lean_object* v___x_2906_; 
v___x_2905_ = lean_obj_once(&l_Array_findSome_x21___redArg___closed__2, &l_Array_findSome_x21___redArg___closed__2_once, _init_l_Array_findSome_x21___redArg___closed__2);
v___x_2906_ = l_panic___redArg(v_inst_2901_, v___x_2905_);
return v___x_2906_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___boxed(lean_object* v_00_u03b1_2917_, lean_object* v_00_u03b2_2918_, lean_object* v_inst_2919_, lean_object* v_f_2920_, lean_object* v_xs_2921_){
_start:
{
lean_object* v_res_2922_; 
v_res_2922_ = l_Array_findSome_x21(v_00_u03b1_2917_, v_00_u03b2_2918_, v_inst_2919_, v_f_2920_, v_xs_2921_);
lean_dec(v_inst_2919_);
return v_res_2922_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg___lam__0(lean_object* v_f_2923_, lean_object* v_x_2924_){
_start:
{
lean_object* v___x_2925_; 
v___x_2925_ = lean_apply_1(v_f_2923_, v_x_2924_);
return v___x_2925_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg(lean_object* v_f_2926_, lean_object* v_as_2927_){
_start:
{
lean_object* v___f_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; 
v___f_2928_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2928_, 0, v_f_2926_);
v___x_2929_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2930_ = lean_array_get_size(v_as_2927_);
v___x_2931_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2929_, v___f_2928_, v_as_2927_, v___x_2930_);
return v___x_2931_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f(lean_object* v_00_u03b1_2932_, lean_object* v_00_u03b2_2933_, lean_object* v_f_2934_, lean_object* v_as_2935_){
_start:
{
lean_object* v___f_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; 
v___f_2936_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2936_, 0, v_f_2934_);
v___x_2937_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2938_ = lean_array_get_size(v_as_2935_);
v___x_2939_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2937_, v___f_2936_, v_as_2935_, v___x_2938_);
return v___x_2939_;
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg___lam__0(lean_object* v_p_2940_, lean_object* v_a_2941_){
_start:
{
lean_object* v___x_2942_; uint8_t v___x_2943_; 
lean_inc(v_a_2941_);
v___x_2942_ = lean_apply_1(v_p_2940_, v_a_2941_);
v___x_2943_ = lean_unbox(v___x_2942_);
if (v___x_2943_ == 0)
{
lean_object* v___x_2944_; 
lean_dec(v_a_2941_);
v___x_2944_ = lean_box(0);
return v___x_2944_;
}
else
{
lean_object* v___x_2945_; 
v___x_2945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2945_, 0, v_a_2941_);
return v___x_2945_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg(lean_object* v_p_2946_, lean_object* v_as_2947_){
_start:
{
lean_object* v___f_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; 
v___f_2948_ = lean_alloc_closure((void*)(l_Array_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2948_, 0, v_p_2946_);
v___x_2949_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2950_ = lean_array_get_size(v_as_2947_);
v___x_2951_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2949_, v___f_2948_, v_as_2947_, v___x_2950_);
return v___x_2951_;
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f(lean_object* v_00_u03b1_2952_, lean_object* v_p_2953_, lean_object* v_as_2954_){
_start:
{
lean_object* v___f_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; 
v___f_2955_ = lean_alloc_closure((void*)(l_Array_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2955_, 0, v_p_2953_);
v___x_2956_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2957_ = lean_array_get_size(v_as_2954_);
v___x_2958_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2956_, v___f_2955_, v_as_2954_, v___x_2957_);
return v___x_2958_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg(lean_object* v_p_2959_, lean_object* v_as_2960_, lean_object* v_j_2961_){
_start:
{
lean_object* v___x_2962_; uint8_t v___x_2963_; 
v___x_2962_ = lean_array_get_size(v_as_2960_);
v___x_2963_ = lean_nat_dec_lt(v_j_2961_, v___x_2962_);
if (v___x_2963_ == 0)
{
lean_object* v___x_2964_; 
lean_dec(v_j_2961_);
lean_dec_ref(v_p_2959_);
v___x_2964_ = lean_box(0);
return v___x_2964_;
}
else
{
lean_object* v___x_2965_; lean_object* v___x_2966_; uint8_t v___x_2967_; 
v___x_2965_ = lean_array_fget_borrowed(v_as_2960_, v_j_2961_);
lean_inc_ref(v_p_2959_);
lean_inc(v___x_2965_);
v___x_2966_ = lean_apply_1(v_p_2959_, v___x_2965_);
v___x_2967_ = lean_unbox(v___x_2966_);
if (v___x_2967_ == 0)
{
lean_object* v___x_2968_; lean_object* v___x_2969_; 
v___x_2968_ = lean_unsigned_to_nat(1u);
v___x_2969_ = lean_nat_add(v_j_2961_, v___x_2968_);
lean_dec(v_j_2961_);
v_j_2961_ = v___x_2969_;
goto _start;
}
else
{
lean_object* v___x_2971_; 
lean_dec_ref(v_p_2959_);
v___x_2971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2971_, 0, v_j_2961_);
return v___x_2971_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg___boxed(lean_object* v_p_2972_, lean_object* v_as_2973_, lean_object* v_j_2974_){
_start:
{
lean_object* v_res_2975_; 
v_res_2975_ = l_Array_findIdx_x3f_loop___redArg(v_p_2972_, v_as_2973_, v_j_2974_);
lean_dec_ref(v_as_2973_);
return v_res_2975_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop(lean_object* v_00_u03b1_2976_, lean_object* v_p_2977_, lean_object* v_as_2978_, lean_object* v_j_2979_){
_start:
{
lean_object* v___x_2980_; 
v___x_2980_ = l_Array_findIdx_x3f_loop___redArg(v_p_2977_, v_as_2978_, v_j_2979_);
return v___x_2980_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___boxed(lean_object* v_00_u03b1_2981_, lean_object* v_p_2982_, lean_object* v_as_2983_, lean_object* v_j_2984_){
_start:
{
lean_object* v_res_2985_; 
v_res_2985_ = l_Array_findIdx_x3f_loop(v_00_u03b1_2981_, v_p_2982_, v_as_2983_, v_j_2984_);
lean_dec_ref(v_as_2983_);
return v_res_2985_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg(lean_object* v_p_2986_, lean_object* v_as_2987_){
_start:
{
lean_object* v___x_2988_; lean_object* v___x_2989_; 
v___x_2988_ = lean_unsigned_to_nat(0u);
v___x_2989_ = l_Array_findIdx_x3f_loop___redArg(v_p_2986_, v_as_2987_, v___x_2988_);
return v___x_2989_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg___boxed(lean_object* v_p_2990_, lean_object* v_as_2991_){
_start:
{
lean_object* v_res_2992_; 
v_res_2992_ = l_Array_findIdx_x3f___redArg(v_p_2990_, v_as_2991_);
lean_dec_ref(v_as_2991_);
return v_res_2992_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f(lean_object* v_00_u03b1_2993_, lean_object* v_p_2994_, lean_object* v_as_2995_){
_start:
{
lean_object* v___x_2996_; lean_object* v___x_2997_; 
v___x_2996_ = lean_unsigned_to_nat(0u);
v___x_2997_ = l_Array_findIdx_x3f_loop___redArg(v_p_2994_, v_as_2995_, v___x_2996_);
return v___x_2997_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___boxed(lean_object* v_00_u03b1_2998_, lean_object* v_p_2999_, lean_object* v_as_3000_){
_start:
{
lean_object* v_res_3001_; 
v_res_3001_ = l_Array_findIdx_x3f(v_00_u03b1_2998_, v_p_2999_, v_as_3000_);
lean_dec_ref(v_as_3000_);
return v_res_3001_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(lean_object* v_p_3002_, lean_object* v_as_3003_, lean_object* v_j_3004_){
_start:
{
lean_object* v___x_3005_; uint8_t v___x_3006_; 
v___x_3005_ = lean_array_get_size(v_as_3003_);
v___x_3006_ = lean_nat_dec_lt(v_j_3004_, v___x_3005_);
if (v___x_3006_ == 0)
{
lean_object* v___x_3007_; 
lean_dec(v_j_3004_);
lean_dec_ref(v_p_3002_);
v___x_3007_ = lean_box(0);
return v___x_3007_;
}
else
{
lean_object* v___x_3008_; lean_object* v___x_3009_; uint8_t v___x_3010_; 
v___x_3008_ = lean_array_fget_borrowed(v_as_3003_, v_j_3004_);
lean_inc_ref(v_p_3002_);
lean_inc(v___x_3008_);
v___x_3009_ = lean_apply_1(v_p_3002_, v___x_3008_);
v___x_3010_ = lean_unbox(v___x_3009_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; lean_object* v___x_3012_; 
v___x_3011_ = lean_unsigned_to_nat(1u);
v___x_3012_ = lean_nat_add(v_j_3004_, v___x_3011_);
lean_dec(v_j_3004_);
v_j_3004_ = v___x_3012_;
goto _start;
}
else
{
lean_object* v___x_3014_; 
lean_dec_ref(v_p_3002_);
v___x_3014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3014_, 0, v_j_3004_);
return v___x_3014_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg___boxed(lean_object* v_p_3015_, lean_object* v_as_3016_, lean_object* v_j_3017_){
_start:
{
lean_object* v_res_3018_; 
v_res_3018_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3015_, v_as_3016_, v_j_3017_);
lean_dec_ref(v_as_3016_);
return v_res_3018_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_object* v_00_u03b1_3019_, lean_object* v_p_3020_, lean_object* v_as_3021_, lean_object* v_j_3022_){
_start:
{
lean_object* v___x_3023_; 
v___x_3023_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3020_, v_as_3021_, v_j_3022_);
return v___x_3023_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___boxed(lean_object* v_00_u03b1_3024_, lean_object* v_p_3025_, lean_object* v_as_3026_, lean_object* v_j_3027_){
_start:
{
lean_object* v_res_3028_; 
v_res_3028_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(v_00_u03b1_3024_, v_p_3025_, v_as_3026_, v_j_3027_);
lean_dec_ref(v_as_3026_);
return v_res_3028_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg(lean_object* v_p_3029_, lean_object* v_as_3030_){
_start:
{
lean_object* v___x_3031_; lean_object* v___x_3032_; 
v___x_3031_ = lean_unsigned_to_nat(0u);
v___x_3032_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3029_, v_as_3030_, v___x_3031_);
return v___x_3032_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg___boxed(lean_object* v_p_3033_, lean_object* v_as_3034_){
_start:
{
lean_object* v_res_3035_; 
v_res_3035_ = l_Array_findFinIdx_x3f___redArg(v_p_3033_, v_as_3034_);
lean_dec_ref(v_as_3034_);
return v_res_3035_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f(lean_object* v_00_u03b1_3036_, lean_object* v_p_3037_, lean_object* v_as_3038_){
_start:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; 
v___x_3039_ = lean_unsigned_to_nat(0u);
v___x_3040_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3037_, v_as_3038_, v___x_3039_);
return v___x_3040_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___boxed(lean_object* v_00_u03b1_3041_, lean_object* v_p_3042_, lean_object* v_as_3043_){
_start:
{
lean_object* v_res_3044_; 
v_res_3044_ = l_Array_findFinIdx_x3f(v_00_u03b1_3041_, v_p_3042_, v_as_3043_);
lean_dec_ref(v_as_3043_);
return v_res_3044_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___redArg(lean_object* v_p_3045_, lean_object* v_as_3046_){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; 
v___x_3047_ = lean_unsigned_to_nat(0u);
v___x_3048_ = l_Array_findIdx_x3f_loop___redArg(v_p_3045_, v_as_3046_, v___x_3047_);
if (lean_obj_tag(v___x_3048_) == 0)
{
lean_object* v___x_3049_; 
v___x_3049_ = lean_array_get_size(v_as_3046_);
return v___x_3049_;
}
else
{
lean_object* v_val_3050_; 
v_val_3050_ = lean_ctor_get(v___x_3048_, 0);
lean_inc(v_val_3050_);
lean_dec_ref_known(v___x_3048_, 1);
return v_val_3050_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___redArg___boxed(lean_object* v_p_3051_, lean_object* v_as_3052_){
_start:
{
lean_object* v_res_3053_; 
v_res_3053_ = l_Array_findIdx___redArg(v_p_3051_, v_as_3052_);
lean_dec_ref(v_as_3052_);
return v_res_3053_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx(lean_object* v_00_u03b1_3054_, lean_object* v_p_3055_, lean_object* v_as_3056_){
_start:
{
lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3057_ = lean_unsigned_to_nat(0u);
v___x_3058_ = l_Array_findIdx_x3f_loop___redArg(v_p_3055_, v_as_3056_, v___x_3057_);
if (lean_obj_tag(v___x_3058_) == 0)
{
lean_object* v___x_3059_; 
v___x_3059_ = lean_array_get_size(v_as_3056_);
return v___x_3059_;
}
else
{
lean_object* v_val_3060_; 
v_val_3060_ = lean_ctor_get(v___x_3058_, 0);
lean_inc(v_val_3060_);
lean_dec_ref_known(v___x_3058_, 1);
return v_val_3060_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___boxed(lean_object* v_00_u03b1_3061_, lean_object* v_p_3062_, lean_object* v_as_3063_){
_start:
{
lean_object* v_res_3064_; 
v_res_3064_ = l_Array_findIdx(v_00_u03b1_3061_, v_p_3062_, v_as_3063_);
lean_dec_ref(v_as_3063_);
return v_res_3064_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg(lean_object* v_inst_3065_, lean_object* v_xs_3066_, lean_object* v_v_3067_, lean_object* v_i_3068_){
_start:
{
lean_object* v___x_3069_; uint8_t v___x_3070_; 
v___x_3069_ = lean_array_get_size(v_xs_3066_);
v___x_3070_ = lean_nat_dec_lt(v_i_3068_, v___x_3069_);
if (v___x_3070_ == 0)
{
lean_object* v___x_3071_; 
lean_dec(v_i_3068_);
lean_dec(v_v_3067_);
lean_dec_ref(v_inst_3065_);
v___x_3071_ = lean_box(0);
return v___x_3071_;
}
else
{
lean_object* v___x_3072_; lean_object* v___x_3073_; uint8_t v___x_3074_; 
v___x_3072_ = lean_array_fget_borrowed(v_xs_3066_, v_i_3068_);
lean_inc_ref(v_inst_3065_);
lean_inc(v_v_3067_);
lean_inc(v___x_3072_);
v___x_3073_ = lean_apply_2(v_inst_3065_, v___x_3072_, v_v_3067_);
v___x_3074_ = lean_unbox(v___x_3073_);
if (v___x_3074_ == 0)
{
lean_object* v___x_3075_; lean_object* v___x_3076_; 
v___x_3075_ = lean_unsigned_to_nat(1u);
v___x_3076_ = lean_nat_add(v_i_3068_, v___x_3075_);
lean_dec(v_i_3068_);
v_i_3068_ = v___x_3076_;
goto _start;
}
else
{
lean_object* v___x_3078_; 
lean_dec(v_v_3067_);
lean_dec_ref(v_inst_3065_);
v___x_3078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3078_, 0, v_i_3068_);
return v___x_3078_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg___boxed(lean_object* v_inst_3079_, lean_object* v_xs_3080_, lean_object* v_v_3081_, lean_object* v_i_3082_){
_start:
{
lean_object* v_res_3083_; 
v_res_3083_ = l_Array_idxOfAux___redArg(v_inst_3079_, v_xs_3080_, v_v_3081_, v_i_3082_);
lean_dec_ref(v_xs_3080_);
return v_res_3083_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux(lean_object* v_00_u03b1_3084_, lean_object* v_inst_3085_, lean_object* v_xs_3086_, lean_object* v_v_3087_, lean_object* v_i_3088_){
_start:
{
lean_object* v___x_3089_; 
v___x_3089_ = l_Array_idxOfAux___redArg(v_inst_3085_, v_xs_3086_, v_v_3087_, v_i_3088_);
return v___x_3089_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___boxed(lean_object* v_00_u03b1_3090_, lean_object* v_inst_3091_, lean_object* v_xs_3092_, lean_object* v_v_3093_, lean_object* v_i_3094_){
_start:
{
lean_object* v_res_3095_; 
v_res_3095_ = l_Array_idxOfAux(v_00_u03b1_3090_, v_inst_3091_, v_xs_3092_, v_v_3093_, v_i_3094_);
lean_dec_ref(v_xs_3092_);
return v_res_3095_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg(lean_object* v_inst_3096_, lean_object* v_xs_3097_, lean_object* v_v_3098_){
_start:
{
lean_object* v___x_3099_; lean_object* v___x_3100_; 
v___x_3099_ = lean_unsigned_to_nat(0u);
v___x_3100_ = l_Array_idxOfAux___redArg(v_inst_3096_, v_xs_3097_, v_v_3098_, v___x_3099_);
return v___x_3100_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg___boxed(lean_object* v_inst_3101_, lean_object* v_xs_3102_, lean_object* v_v_3103_){
_start:
{
lean_object* v_res_3104_; 
v_res_3104_ = l_Array_finIdxOf_x3f___redArg(v_inst_3101_, v_xs_3102_, v_v_3103_);
lean_dec_ref(v_xs_3102_);
return v_res_3104_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f(lean_object* v_00_u03b1_3105_, lean_object* v_inst_3106_, lean_object* v_xs_3107_, lean_object* v_v_3108_){
_start:
{
lean_object* v___x_3109_; 
v___x_3109_ = l_Array_finIdxOf_x3f___redArg(v_inst_3106_, v_xs_3107_, v_v_3108_);
return v___x_3109_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___boxed(lean_object* v_00_u03b1_3110_, lean_object* v_inst_3111_, lean_object* v_xs_3112_, lean_object* v_v_3113_){
_start:
{
lean_object* v_res_3114_; 
v_res_3114_ = l_Array_finIdxOf_x3f(v_00_u03b1_3110_, v_inst_3111_, v_xs_3112_, v_v_3113_);
lean_dec_ref(v_xs_3112_);
return v_res_3114_;
}
}
LEAN_EXPORT uint8_t l_Array_idxOf___redArg___lam__0(lean_object* v_inst_3115_, lean_object* v_a_3116_, lean_object* v_x_3117_){
_start:
{
lean_object* v___x_3118_; uint8_t v___x_3119_; 
v___x_3118_ = lean_apply_2(v_inst_3115_, v_x_3117_, v_a_3116_);
v___x_3119_ = lean_unbox(v___x_3118_);
return v___x_3119_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___lam__0___boxed(lean_object* v_inst_3120_, lean_object* v_a_3121_, lean_object* v_x_3122_){
_start:
{
uint8_t v_res_3123_; lean_object* v_r_3124_; 
v_res_3123_ = l_Array_idxOf___redArg___lam__0(v_inst_3120_, v_a_3121_, v_x_3122_);
v_r_3124_ = lean_box(v_res_3123_);
return v_r_3124_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg(lean_object* v_inst_3125_, lean_object* v_a_3126_, lean_object* v_as_3127_){
_start:
{
lean_object* v___f_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; 
v___f_3128_ = lean_alloc_closure((void*)(l_Array_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3128_, 0, v_inst_3125_);
lean_closure_set(v___f_3128_, 1, v_a_3126_);
v___x_3129_ = lean_unsigned_to_nat(0u);
v___x_3130_ = l_Array_findIdx_x3f_loop___redArg(v___f_3128_, v_as_3127_, v___x_3129_);
if (lean_obj_tag(v___x_3130_) == 0)
{
lean_object* v___x_3131_; 
v___x_3131_ = lean_array_get_size(v_as_3127_);
return v___x_3131_;
}
else
{
lean_object* v_val_3132_; 
v_val_3132_ = lean_ctor_get(v___x_3130_, 0);
lean_inc(v_val_3132_);
lean_dec_ref_known(v___x_3130_, 1);
return v_val_3132_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___boxed(lean_object* v_inst_3133_, lean_object* v_a_3134_, lean_object* v_as_3135_){
_start:
{
lean_object* v_res_3136_; 
v_res_3136_ = l_Array_idxOf___redArg(v_inst_3133_, v_a_3134_, v_as_3135_);
lean_dec_ref(v_as_3135_);
return v_res_3136_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf(lean_object* v_00_u03b1_3137_, lean_object* v_inst_3138_, lean_object* v_a_3139_, lean_object* v_as_3140_){
_start:
{
lean_object* v___x_3141_; 
v___x_3141_ = l_Array_idxOf___redArg(v_inst_3138_, v_a_3139_, v_as_3140_);
return v___x_3141_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___boxed(lean_object* v_00_u03b1_3142_, lean_object* v_inst_3143_, lean_object* v_a_3144_, lean_object* v_as_3145_){
_start:
{
lean_object* v_res_3146_; 
v_res_3146_ = l_Array_idxOf(v_00_u03b1_3142_, v_inst_3143_, v_a_3144_, v_as_3145_);
lean_dec_ref(v_as_3145_);
return v_res_3146_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg(lean_object* v_inst_3147_, lean_object* v_xs_3148_, lean_object* v_v_3149_){
_start:
{
lean_object* v___x_3150_; 
v___x_3150_ = l_Array_finIdxOf_x3f___redArg(v_inst_3147_, v_xs_3148_, v_v_3149_);
if (lean_obj_tag(v___x_3150_) == 0)
{
lean_object* v___x_3151_; 
v___x_3151_ = lean_box(0);
return v___x_3151_;
}
else
{
lean_object* v_val_3152_; lean_object* v___x_3154_; uint8_t v_isShared_3155_; uint8_t v_isSharedCheck_3159_; 
v_val_3152_ = lean_ctor_get(v___x_3150_, 0);
v_isSharedCheck_3159_ = !lean_is_exclusive(v___x_3150_);
if (v_isSharedCheck_3159_ == 0)
{
v___x_3154_ = v___x_3150_;
v_isShared_3155_ = v_isSharedCheck_3159_;
goto v_resetjp_3153_;
}
else
{
lean_inc(v_val_3152_);
lean_dec(v___x_3150_);
v___x_3154_ = lean_box(0);
v_isShared_3155_ = v_isSharedCheck_3159_;
goto v_resetjp_3153_;
}
v_resetjp_3153_:
{
lean_object* v___x_3157_; 
if (v_isShared_3155_ == 0)
{
v___x_3157_ = v___x_3154_;
goto v_reusejp_3156_;
}
else
{
lean_object* v_reuseFailAlloc_3158_; 
v_reuseFailAlloc_3158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3158_, 0, v_val_3152_);
v___x_3157_ = v_reuseFailAlloc_3158_;
goto v_reusejp_3156_;
}
v_reusejp_3156_:
{
return v___x_3157_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg___boxed(lean_object* v_inst_3160_, lean_object* v_xs_3161_, lean_object* v_v_3162_){
_start:
{
lean_object* v_res_3163_; 
v_res_3163_ = l_Array_idxOf_x3f___redArg(v_inst_3160_, v_xs_3161_, v_v_3162_);
lean_dec_ref(v_xs_3161_);
return v_res_3163_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f(lean_object* v_00_u03b1_3164_, lean_object* v_inst_3165_, lean_object* v_xs_3166_, lean_object* v_v_3167_){
_start:
{
lean_object* v___x_3168_; 
v___x_3168_ = l_Array_idxOf_x3f___redArg(v_inst_3165_, v_xs_3166_, v_v_3167_);
return v___x_3168_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___boxed(lean_object* v_00_u03b1_3169_, lean_object* v_inst_3170_, lean_object* v_xs_3171_, lean_object* v_v_3172_){
_start:
{
lean_object* v_res_3173_; 
v_res_3173_ = l_Array_idxOf_x3f(v_00_u03b1_3169_, v_inst_3170_, v_xs_3171_, v_v_3172_);
lean_dec_ref(v_xs_3171_);
return v_res_3173_;
}
}
LEAN_EXPORT uint8_t l_Array_any___redArg___lam__0(lean_object* v_p_3174_, lean_object* v_x_3175_){
_start:
{
lean_object* v___x_3176_; uint8_t v___x_3177_; 
v___x_3176_ = lean_apply_1(v_p_3174_, v_x_3175_);
v___x_3177_ = lean_unbox(v___x_3176_);
return v___x_3177_;
}
}
LEAN_EXPORT lean_object* l_Array_any___redArg___lam__0___boxed(lean_object* v_p_3178_, lean_object* v_x_3179_){
_start:
{
uint8_t v_res_3180_; lean_object* v_r_3181_; 
v_res_3180_ = l_Array_any___redArg___lam__0(v_p_3178_, v_x_3179_);
v_r_3181_ = lean_box(v_res_3180_);
return v_r_3181_;
}
}
LEAN_EXPORT uint8_t l_Array_any___redArg(lean_object* v_as_3182_, lean_object* v_p_3183_, lean_object* v_start_3184_, lean_object* v_stop_3185_){
_start:
{
lean_object* v___x_3186_; uint8_t v___x_3187_; 
v___x_3186_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3187_ = lean_nat_dec_lt(v_start_3184_, v_stop_3185_);
if (v___x_3187_ == 0)
{
lean_dec(v_stop_3185_);
lean_dec_ref(v_p_3183_);
lean_dec_ref(v_as_3182_);
return v___x_3187_;
}
else
{
lean_object* v___f_3188_; lean_object* v___y_3190_; lean_object* v___x_3196_; uint8_t v___x_3197_; 
v___f_3188_ = lean_alloc_closure((void*)(l_Array_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3188_, 0, v_p_3183_);
v___x_3196_ = lean_array_get_size(v_as_3182_);
v___x_3197_ = lean_nat_dec_le(v_stop_3185_, v___x_3196_);
if (v___x_3197_ == 0)
{
lean_dec(v_stop_3185_);
v___y_3190_ = v___x_3196_;
goto v___jp_3189_;
}
else
{
v___y_3190_ = v_stop_3185_;
goto v___jp_3189_;
}
v___jp_3189_:
{
uint8_t v___x_3191_; 
v___x_3191_ = lean_nat_dec_lt(v_start_3184_, v___y_3190_);
if (v___x_3191_ == 0)
{
lean_dec(v___y_3190_);
lean_dec_ref(v___f_3188_);
lean_dec_ref(v_as_3182_);
return v___x_3191_;
}
else
{
size_t v___x_3192_; size_t v___x_3193_; lean_object* v___x_3194_; uint8_t v___x_3195_; 
v___x_3192_ = lean_usize_of_nat(v_start_3184_);
v___x_3193_ = lean_usize_of_nat(v___y_3190_);
lean_dec(v___y_3190_);
v___x_3194_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3186_, v___f_3188_, v_as_3182_, v___x_3192_, v___x_3193_);
v___x_3195_ = lean_unbox(v___x_3194_);
lean_dec(v___x_3194_);
return v___x_3195_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_any___redArg___boxed(lean_object* v_as_3198_, lean_object* v_p_3199_, lean_object* v_start_3200_, lean_object* v_stop_3201_){
_start:
{
uint8_t v_res_3202_; lean_object* v_r_3203_; 
v_res_3202_ = l_Array_any___redArg(v_as_3198_, v_p_3199_, v_start_3200_, v_stop_3201_);
lean_dec(v_start_3200_);
v_r_3203_ = lean_box(v_res_3202_);
return v_r_3203_;
}
}
LEAN_EXPORT uint8_t l_Array_any(lean_object* v_00_u03b1_3204_, lean_object* v_as_3205_, lean_object* v_p_3206_, lean_object* v_start_3207_, lean_object* v_stop_3208_){
_start:
{
lean_object* v___x_3209_; uint8_t v___x_3210_; 
v___x_3209_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3210_ = lean_nat_dec_lt(v_start_3207_, v_stop_3208_);
if (v___x_3210_ == 0)
{
lean_dec(v_stop_3208_);
lean_dec_ref(v_p_3206_);
lean_dec_ref(v_as_3205_);
return v___x_3210_;
}
else
{
lean_object* v___f_3211_; lean_object* v___y_3213_; lean_object* v___x_3219_; uint8_t v___x_3220_; 
v___f_3211_ = lean_alloc_closure((void*)(l_Array_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3211_, 0, v_p_3206_);
v___x_3219_ = lean_array_get_size(v_as_3205_);
v___x_3220_ = lean_nat_dec_le(v_stop_3208_, v___x_3219_);
if (v___x_3220_ == 0)
{
lean_dec(v_stop_3208_);
v___y_3213_ = v___x_3219_;
goto v___jp_3212_;
}
else
{
v___y_3213_ = v_stop_3208_;
goto v___jp_3212_;
}
v___jp_3212_:
{
uint8_t v___x_3214_; 
v___x_3214_ = lean_nat_dec_lt(v_start_3207_, v___y_3213_);
if (v___x_3214_ == 0)
{
lean_dec(v___y_3213_);
lean_dec_ref(v___f_3211_);
lean_dec_ref(v_as_3205_);
return v___x_3214_;
}
else
{
size_t v___x_3215_; size_t v___x_3216_; lean_object* v___x_3217_; uint8_t v___x_3218_; 
v___x_3215_ = lean_usize_of_nat(v_start_3207_);
v___x_3216_ = lean_usize_of_nat(v___y_3213_);
lean_dec(v___y_3213_);
v___x_3217_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3209_, v___f_3211_, v_as_3205_, v___x_3215_, v___x_3216_);
v___x_3218_ = lean_unbox(v___x_3217_);
lean_dec(v___x_3217_);
return v___x_3218_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_any___boxed(lean_object* v_00_u03b1_3221_, lean_object* v_as_3222_, lean_object* v_p_3223_, lean_object* v_start_3224_, lean_object* v_stop_3225_){
_start:
{
uint8_t v_res_3226_; lean_object* v_r_3227_; 
v_res_3226_ = l_Array_any(v_00_u03b1_3221_, v_as_3222_, v_p_3223_, v_start_3224_, v_stop_3225_);
lean_dec(v_start_3224_);
v_r_3227_ = lean_box(v_res_3226_);
return v_r_3227_;
}
}
LEAN_EXPORT uint8_t l_Array_all___redArg___lam__0(lean_object* v_p_3228_, uint8_t v___x_3229_, lean_object* v_v_3230_){
_start:
{
lean_object* v___x_3231_; uint8_t v___x_3232_; 
v___x_3231_ = lean_apply_1(v_p_3228_, v_v_3230_);
v___x_3232_ = lean_unbox(v___x_3231_);
if (v___x_3232_ == 0)
{
return v___x_3229_;
}
else
{
uint8_t v___x_3233_; 
v___x_3233_ = 0;
return v___x_3233_;
}
}
}
LEAN_EXPORT lean_object* l_Array_all___redArg___lam__0___boxed(lean_object* v_p_3234_, lean_object* v___x_3235_, lean_object* v_v_3236_){
_start:
{
uint8_t v___x_335__boxed_3237_; uint8_t v_res_3238_; lean_object* v_r_3239_; 
v___x_335__boxed_3237_ = lean_unbox(v___x_3235_);
v_res_3238_ = l_Array_all___redArg___lam__0(v_p_3234_, v___x_335__boxed_3237_, v_v_3236_);
v_r_3239_ = lean_box(v_res_3238_);
return v_r_3239_;
}
}
LEAN_EXPORT uint8_t l_Array_all___redArg(lean_object* v_as_3240_, lean_object* v_p_3241_, lean_object* v_start_3242_, lean_object* v_stop_3243_){
_start:
{
lean_object* v___x_3244_; uint8_t v___x_3245_; 
v___x_3244_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3245_ = lean_nat_dec_lt(v_start_3242_, v_stop_3243_);
if (v___x_3245_ == 0)
{
uint8_t v___x_3246_; 
lean_dec(v_stop_3243_);
lean_dec_ref(v_p_3241_);
lean_dec_ref(v_as_3240_);
v___x_3246_ = 1;
return v___x_3246_;
}
else
{
lean_object* v___x_3247_; lean_object* v___f_3248_; lean_object* v___y_3250_; lean_object* v___x_3257_; uint8_t v___x_3258_; 
v___x_3247_ = lean_box(v___x_3245_);
v___f_3248_ = lean_alloc_closure((void*)(l_Array_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3248_, 0, v_p_3241_);
lean_closure_set(v___f_3248_, 1, v___x_3247_);
v___x_3257_ = lean_array_get_size(v_as_3240_);
v___x_3258_ = lean_nat_dec_le(v_stop_3243_, v___x_3257_);
if (v___x_3258_ == 0)
{
lean_dec(v_stop_3243_);
v___y_3250_ = v___x_3257_;
goto v___jp_3249_;
}
else
{
v___y_3250_ = v_stop_3243_;
goto v___jp_3249_;
}
v___jp_3249_:
{
uint8_t v___x_3251_; 
v___x_3251_ = lean_nat_dec_lt(v_start_3242_, v___y_3250_);
if (v___x_3251_ == 0)
{
lean_dec(v___y_3250_);
lean_dec_ref(v___f_3248_);
lean_dec_ref(v_as_3240_);
return v___x_3245_;
}
else
{
size_t v___x_3252_; size_t v___x_3253_; lean_object* v___x_3254_; uint8_t v___x_3255_; 
v___x_3252_ = lean_usize_of_nat(v_start_3242_);
v___x_3253_ = lean_usize_of_nat(v___y_3250_);
lean_dec(v___y_3250_);
v___x_3254_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3244_, v___f_3248_, v_as_3240_, v___x_3252_, v___x_3253_);
v___x_3255_ = lean_unbox(v___x_3254_);
lean_dec(v___x_3254_);
if (v___x_3255_ == 0)
{
return v___x_3251_;
}
else
{
uint8_t v___x_3256_; 
v___x_3256_ = 0;
return v___x_3256_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_all___redArg___boxed(lean_object* v_as_3259_, lean_object* v_p_3260_, lean_object* v_start_3261_, lean_object* v_stop_3262_){
_start:
{
uint8_t v_res_3263_; lean_object* v_r_3264_; 
v_res_3263_ = l_Array_all___redArg(v_as_3259_, v_p_3260_, v_start_3261_, v_stop_3262_);
lean_dec(v_start_3261_);
v_r_3264_ = lean_box(v_res_3263_);
return v_r_3264_;
}
}
LEAN_EXPORT uint8_t l_Array_all(lean_object* v_00_u03b1_3265_, lean_object* v_as_3266_, lean_object* v_p_3267_, lean_object* v_start_3268_, lean_object* v_stop_3269_){
_start:
{
lean_object* v___x_3270_; uint8_t v___x_3271_; 
v___x_3270_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3271_ = lean_nat_dec_lt(v_start_3268_, v_stop_3269_);
if (v___x_3271_ == 0)
{
uint8_t v___x_3272_; 
lean_dec(v_stop_3269_);
lean_dec_ref(v_p_3267_);
lean_dec_ref(v_as_3266_);
v___x_3272_ = 1;
return v___x_3272_;
}
else
{
lean_object* v___x_3273_; lean_object* v___f_3274_; lean_object* v___y_3276_; lean_object* v___x_3283_; uint8_t v___x_3284_; 
v___x_3273_ = lean_box(v___x_3271_);
v___f_3274_ = lean_alloc_closure((void*)(l_Array_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3274_, 0, v_p_3267_);
lean_closure_set(v___f_3274_, 1, v___x_3273_);
v___x_3283_ = lean_array_get_size(v_as_3266_);
v___x_3284_ = lean_nat_dec_le(v_stop_3269_, v___x_3283_);
if (v___x_3284_ == 0)
{
lean_dec(v_stop_3269_);
v___y_3276_ = v___x_3283_;
goto v___jp_3275_;
}
else
{
v___y_3276_ = v_stop_3269_;
goto v___jp_3275_;
}
v___jp_3275_:
{
uint8_t v___x_3277_; 
v___x_3277_ = lean_nat_dec_lt(v_start_3268_, v___y_3276_);
if (v___x_3277_ == 0)
{
lean_dec(v___y_3276_);
lean_dec_ref(v___f_3274_);
lean_dec_ref(v_as_3266_);
return v___x_3271_;
}
else
{
size_t v___x_3278_; size_t v___x_3279_; lean_object* v___x_3280_; uint8_t v___x_3281_; 
v___x_3278_ = lean_usize_of_nat(v_start_3268_);
v___x_3279_ = lean_usize_of_nat(v___y_3276_);
lean_dec(v___y_3276_);
v___x_3280_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3270_, v___f_3274_, v_as_3266_, v___x_3278_, v___x_3279_);
v___x_3281_ = lean_unbox(v___x_3280_);
lean_dec(v___x_3280_);
if (v___x_3281_ == 0)
{
return v___x_3277_;
}
else
{
uint8_t v___x_3282_; 
v___x_3282_ = 0;
return v___x_3282_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_all___boxed(lean_object* v_00_u03b1_3285_, lean_object* v_as_3286_, lean_object* v_p_3287_, lean_object* v_start_3288_, lean_object* v_stop_3289_){
_start:
{
uint8_t v_res_3290_; lean_object* v_r_3291_; 
v_res_3290_ = l_Array_all(v_00_u03b1_3285_, v_as_3286_, v_p_3287_, v_start_3288_, v_stop_3289_);
lean_dec(v_start_3288_);
v_r_3291_ = lean_box(v_res_3290_);
return v_r_3291_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___redArg___lam__0(lean_object* v_inst_3292_, lean_object* v_a_3293_, lean_object* v_x_3294_){
_start:
{
lean_object* v___x_3295_; uint8_t v___x_3296_; 
v___x_3295_ = lean_apply_2(v_inst_3292_, v_a_3293_, v_x_3294_);
v___x_3296_ = lean_unbox(v___x_3295_);
return v___x_3296_;
}
}
LEAN_EXPORT lean_object* l_Array_contains___redArg___lam__0___boxed(lean_object* v_inst_3297_, lean_object* v_a_3298_, lean_object* v_x_3299_){
_start:
{
uint8_t v_res_3300_; lean_object* v_r_3301_; 
v_res_3300_ = l_Array_contains___redArg___lam__0(v_inst_3297_, v_a_3298_, v_x_3299_);
v_r_3301_ = lean_box(v_res_3300_);
return v_r_3301_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___redArg(lean_object* v_inst_3302_, lean_object* v_as_3303_, lean_object* v_a_3304_){
_start:
{
lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___x_3307_; uint8_t v___x_3308_; 
v___x_3305_ = lean_unsigned_to_nat(0u);
v___x_3306_ = lean_array_get_size(v_as_3303_);
v___x_3307_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3308_ = lean_nat_dec_lt(v___x_3305_, v___x_3306_);
if (v___x_3308_ == 0)
{
lean_dec(v_a_3304_);
lean_dec_ref(v_as_3303_);
lean_dec_ref(v_inst_3302_);
return v___x_3308_;
}
else
{
if (v___x_3308_ == 0)
{
lean_dec(v_a_3304_);
lean_dec_ref(v_as_3303_);
lean_dec_ref(v_inst_3302_);
return v___x_3308_;
}
else
{
lean_object* v___f_3309_; size_t v___x_3310_; size_t v___x_3311_; lean_object* v___x_3312_; uint8_t v___x_3313_; 
v___f_3309_ = lean_alloc_closure((void*)(l_Array_contains___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3309_, 0, v_inst_3302_);
lean_closure_set(v___f_3309_, 1, v_a_3304_);
v___x_3310_ = ((size_t)0ULL);
v___x_3311_ = lean_usize_of_nat(v___x_3306_);
v___x_3312_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3307_, v___f_3309_, v_as_3303_, v___x_3310_, v___x_3311_);
v___x_3313_ = lean_unbox(v___x_3312_);
lean_dec(v___x_3312_);
return v___x_3313_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___redArg___boxed(lean_object* v_inst_3314_, lean_object* v_as_3315_, lean_object* v_a_3316_){
_start:
{
uint8_t v_res_3317_; lean_object* v_r_3318_; 
v_res_3317_ = l_Array_contains___redArg(v_inst_3314_, v_as_3315_, v_a_3316_);
v_r_3318_ = lean_box(v_res_3317_);
return v_r_3318_;
}
}
LEAN_EXPORT uint8_t l_Array_contains(lean_object* v_00_u03b1_3319_, lean_object* v_inst_3320_, lean_object* v_as_3321_, lean_object* v_a_3322_){
_start:
{
uint8_t v___x_3323_; 
v___x_3323_ = l_Array_contains___redArg(v_inst_3320_, v_as_3321_, v_a_3322_);
return v___x_3323_;
}
}
LEAN_EXPORT lean_object* l_Array_contains___boxed(lean_object* v_00_u03b1_3324_, lean_object* v_inst_3325_, lean_object* v_as_3326_, lean_object* v_a_3327_){
_start:
{
uint8_t v_res_3328_; lean_object* v_r_3329_; 
v_res_3328_ = l_Array_contains(v_00_u03b1_3324_, v_inst_3325_, v_as_3326_, v_a_3327_);
v_r_3329_ = lean_box(v_res_3328_);
return v_r_3329_;
}
}
LEAN_EXPORT uint8_t l_Array_elem___redArg(lean_object* v_inst_3330_, lean_object* v_a_3331_, lean_object* v_as_3332_){
_start:
{
uint8_t v___x_3333_; 
v___x_3333_ = l_Array_contains___redArg(v_inst_3330_, v_as_3332_, v_a_3331_);
return v___x_3333_;
}
}
LEAN_EXPORT lean_object* l_Array_elem___redArg___boxed(lean_object* v_inst_3334_, lean_object* v_a_3335_, lean_object* v_as_3336_){
_start:
{
uint8_t v_res_3337_; lean_object* v_r_3338_; 
v_res_3337_ = l_Array_elem___redArg(v_inst_3334_, v_a_3335_, v_as_3336_);
v_r_3338_ = lean_box(v_res_3337_);
return v_r_3338_;
}
}
LEAN_EXPORT uint8_t l_Array_elem(lean_object* v_00_u03b1_3339_, lean_object* v_inst_3340_, lean_object* v_a_3341_, lean_object* v_as_3342_){
_start:
{
uint8_t v___x_3343_; 
v___x_3343_ = l_Array_contains___redArg(v_inst_3340_, v_as_3342_, v_a_3341_);
return v___x_3343_;
}
}
LEAN_EXPORT lean_object* l_Array_elem___boxed(lean_object* v_00_u03b1_3344_, lean_object* v_inst_3345_, lean_object* v_a_3346_, lean_object* v_as_3347_){
_start:
{
uint8_t v_res_3348_; lean_object* v_r_3349_; 
v_res_3348_ = l_Array_elem(v_00_u03b1_3344_, v_inst_3345_, v_a_3346_, v_as_3347_);
v_r_3349_ = lean_box(v_res_3348_);
return v_r_3349_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(lean_object* v_as_3350_, size_t v_i_3351_, size_t v_stop_3352_, lean_object* v_b_3353_){
_start:
{
uint8_t v___x_3354_; 
v___x_3354_ = lean_usize_dec_eq(v_i_3351_, v_stop_3352_);
if (v___x_3354_ == 0)
{
size_t v___x_3355_; size_t v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; 
v___x_3355_ = ((size_t)1ULL);
v___x_3356_ = lean_usize_sub(v_i_3351_, v___x_3355_);
v___x_3357_ = lean_array_uget_borrowed(v_as_3350_, v___x_3356_);
lean_inc(v___x_3357_);
v___x_3358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3358_, 0, v___x_3357_);
lean_ctor_set(v___x_3358_, 1, v_b_3353_);
v_i_3351_ = v___x_3356_;
v_b_3353_ = v___x_3358_;
goto _start;
}
else
{
return v_b_3353_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg___boxed(lean_object* v_as_3360_, lean_object* v_i_3361_, lean_object* v_stop_3362_, lean_object* v_b_3363_){
_start:
{
size_t v_i_boxed_3364_; size_t v_stop_boxed_3365_; lean_object* v_res_3366_; 
v_i_boxed_3364_ = lean_unbox_usize(v_i_3361_);
lean_dec(v_i_3361_);
v_stop_boxed_3365_ = lean_unbox_usize(v_stop_3362_);
lean_dec(v_stop_3362_);
v_res_3366_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3360_, v_i_boxed_3364_, v_stop_boxed_3365_, v_b_3363_);
lean_dec_ref(v_as_3360_);
return v_res_3366_;
}
}
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg(lean_object* v_as_3367_){
_start:
{
lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; uint8_t v___x_3371_; 
v___x_3368_ = lean_box(0);
v___x_3369_ = lean_array_get_size(v_as_3367_);
v___x_3370_ = lean_unsigned_to_nat(0u);
v___x_3371_ = lean_nat_dec_lt(v___x_3370_, v___x_3369_);
if (v___x_3371_ == 0)
{
return v___x_3368_;
}
else
{
size_t v___x_3372_; size_t v___x_3373_; lean_object* v___x_3374_; 
v___x_3372_ = lean_usize_of_nat(v___x_3369_);
v___x_3373_ = ((size_t)0ULL);
v___x_3374_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3367_, v___x_3372_, v___x_3373_, v___x_3368_);
return v___x_3374_;
}
}
}
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg___boxed(lean_object* v_as_3375_){
_start:
{
lean_object* v_res_3376_; 
v_res_3376_ = l_Array_toListImpl___redArg(v_as_3375_);
lean_dec_ref(v_as_3375_);
return v_res_3376_;
}
}
LEAN_EXPORT lean_object* lean_array_to_list_impl(lean_object* v_00_u03b1_3377_, lean_object* v_as_3378_){
_start:
{
lean_object* v___x_3379_; 
v___x_3379_ = l_Array_toListImpl___redArg(v_as_3378_);
lean_dec_ref(v_as_3378_);
return v___x_3379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0(lean_object* v_00_u03b1_3380_, lean_object* v_as_3381_, size_t v_i_3382_, size_t v_stop_3383_, lean_object* v_b_3384_){
_start:
{
lean_object* v___x_3385_; 
v___x_3385_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3381_, v_i_3382_, v_stop_3383_, v_b_3384_);
return v___x_3385_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___boxed(lean_object* v_00_u03b1_3386_, lean_object* v_as_3387_, lean_object* v_i_3388_, lean_object* v_stop_3389_, lean_object* v_b_3390_){
_start:
{
size_t v_i_boxed_3391_; size_t v_stop_boxed_3392_; lean_object* v_res_3393_; 
v_i_boxed_3391_ = lean_unbox_usize(v_i_3388_);
lean_dec(v_i_3388_);
v_stop_boxed_3392_ = lean_unbox_usize(v_stop_3389_);
lean_dec(v_stop_3389_);
v_res_3393_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0(v_00_u03b1_3386_, v_as_3387_, v_i_boxed_3391_, v_stop_boxed_3392_, v_b_3390_);
lean_dec_ref(v_as_3387_);
return v_res_3393_;
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg___lam__0(lean_object* v_x1_3394_, lean_object* v_x2_3395_){
_start:
{
lean_object* v___x_3396_; 
v___x_3396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3396_, 0, v_x1_3394_);
lean_ctor_set(v___x_3396_, 1, v_x2_3395_);
return v___x_3396_;
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg(lean_object* v_as_3398_, lean_object* v_l_3399_){
_start:
{
lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; uint8_t v___x_3403_; 
v___x_3400_ = lean_array_get_size(v_as_3398_);
v___x_3401_ = lean_unsigned_to_nat(0u);
v___x_3402_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3403_ = lean_nat_dec_lt(v___x_3401_, v___x_3400_);
if (v___x_3403_ == 0)
{
lean_dec_ref(v_as_3398_);
return v_l_3399_;
}
else
{
lean_object* v___f_3404_; size_t v___x_3405_; size_t v___x_3406_; lean_object* v___x_3407_; 
v___f_3404_ = ((lean_object*)(l_Array_toListAppend___redArg___closed__0));
v___x_3405_ = lean_usize_of_nat(v___x_3400_);
v___x_3406_ = ((size_t)0ULL);
v___x_3407_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_3402_, v___f_3404_, v_as_3398_, v___x_3405_, v___x_3406_, v_l_3399_);
return v___x_3407_;
}
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend(lean_object* v_00_u03b1_3408_, lean_object* v_as_3409_, lean_object* v_l_3410_){
_start:
{
lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; uint8_t v___x_3414_; 
v___x_3411_ = lean_array_get_size(v_as_3409_);
v___x_3412_ = lean_unsigned_to_nat(0u);
v___x_3413_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3414_ = lean_nat_dec_lt(v___x_3412_, v___x_3411_);
if (v___x_3414_ == 0)
{
lean_dec_ref(v_as_3409_);
return v_l_3410_;
}
else
{
lean_object* v___f_3415_; size_t v___x_3416_; size_t v___x_3417_; lean_object* v___x_3418_; 
v___f_3415_ = ((lean_object*)(l_Array_toListAppend___redArg___closed__0));
v___x_3416_ = lean_usize_of_nat(v___x_3411_);
v___x_3417_ = ((size_t)0ULL);
v___x_3418_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_3413_, v___f_3415_, v_as_3409_, v___x_3416_, v___x_3417_, v_l_3410_);
return v___x_3418_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(lean_object* v_as_3419_, size_t v_i_3420_, size_t v_stop_3421_, lean_object* v_b_3422_){
_start:
{
uint8_t v___x_3423_; 
v___x_3423_ = lean_usize_dec_eq(v_i_3420_, v_stop_3421_);
if (v___x_3423_ == 0)
{
lean_object* v___x_3424_; lean_object* v___x_3425_; size_t v___x_3426_; size_t v___x_3427_; 
v___x_3424_ = lean_array_uget_borrowed(v_as_3419_, v_i_3420_);
lean_inc(v___x_3424_);
v___x_3425_ = lean_array_push(v_b_3422_, v___x_3424_);
v___x_3426_ = ((size_t)1ULL);
v___x_3427_ = lean_usize_add(v_i_3420_, v___x_3426_);
v_i_3420_ = v___x_3427_;
v_b_3422_ = v___x_3425_;
goto _start;
}
else
{
return v_b_3422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg___boxed(lean_object* v_as_3429_, lean_object* v_i_3430_, lean_object* v_stop_3431_, lean_object* v_b_3432_){
_start:
{
size_t v_i_boxed_3433_; size_t v_stop_boxed_3434_; lean_object* v_res_3435_; 
v_i_boxed_3433_ = lean_unbox_usize(v_i_3430_);
lean_dec(v_i_3430_);
v_stop_boxed_3434_ = lean_unbox_usize(v_stop_3431_);
lean_dec(v_stop_3431_);
v_res_3435_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_as_3429_, v_i_boxed_3433_, v_stop_boxed_3434_, v_b_3432_);
lean_dec_ref(v_as_3429_);
return v_res_3435_;
}
}
LEAN_EXPORT lean_object* l_Array_append___redArg(lean_object* v_as_3436_, lean_object* v_bs_3437_){
_start:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; uint8_t v___x_3440_; 
v___x_3438_ = lean_unsigned_to_nat(0u);
v___x_3439_ = lean_array_get_size(v_bs_3437_);
v___x_3440_ = lean_nat_dec_lt(v___x_3438_, v___x_3439_);
if (v___x_3440_ == 0)
{
return v_as_3436_;
}
else
{
size_t v___x_3441_; size_t v___x_3442_; lean_object* v___x_3443_; 
v___x_3441_ = ((size_t)0ULL);
v___x_3442_ = lean_usize_of_nat(v___x_3439_);
v___x_3443_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_bs_3437_, v___x_3441_, v___x_3442_, v_as_3436_);
return v___x_3443_;
}
}
}
LEAN_EXPORT lean_object* l_Array_append___redArg___boxed(lean_object* v_as_3444_, lean_object* v_bs_3445_){
_start:
{
lean_object* v_res_3446_; 
v_res_3446_ = l_Array_append___redArg(v_as_3444_, v_bs_3445_);
lean_dec_ref(v_bs_3445_);
return v_res_3446_;
}
}
LEAN_EXPORT lean_object* l_Array_append(lean_object* v_00_u03b1_3447_, lean_object* v_as_3448_, lean_object* v_bs_3449_){
_start:
{
lean_object* v___x_3450_; 
v___x_3450_ = l_Array_append___redArg(v_as_3448_, v_bs_3449_);
return v___x_3450_;
}
}
LEAN_EXPORT lean_object* l_Array_append___boxed(lean_object* v_00_u03b1_3451_, lean_object* v_as_3452_, lean_object* v_bs_3453_){
_start:
{
lean_object* v_res_3454_; 
v_res_3454_ = l_Array_append(v_00_u03b1_3451_, v_as_3452_, v_bs_3453_);
lean_dec_ref(v_bs_3453_);
return v_res_3454_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0(lean_object* v_00_u03b1_3455_, lean_object* v_as_3456_, size_t v_i_3457_, size_t v_stop_3458_, lean_object* v_b_3459_){
_start:
{
lean_object* v___x_3460_; 
v___x_3460_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_as_3456_, v_i_3457_, v_stop_3458_, v_b_3459_);
return v___x_3460_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___boxed(lean_object* v_00_u03b1_3461_, lean_object* v_as_3462_, lean_object* v_i_3463_, lean_object* v_stop_3464_, lean_object* v_b_3465_){
_start:
{
size_t v_i_boxed_3466_; size_t v_stop_boxed_3467_; lean_object* v_res_3468_; 
v_i_boxed_3466_ = lean_unbox_usize(v_i_3463_);
lean_dec(v_i_3463_);
v_stop_boxed_3467_ = lean_unbox_usize(v_stop_3464_);
lean_dec(v_stop_3464_);
v_res_3468_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0(v_00_u03b1_3461_, v_as_3462_, v_i_boxed_3466_, v_stop_boxed_3467_, v_b_3465_);
lean_dec_ref(v_as_3462_);
return v_res_3468_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend___redArg(){
_start:
{
lean_object* v___x_3471_; 
v___x_3471_ = ((lean_object*)(l_Array_instAppend___redArg___closed__0));
return v___x_3471_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend___redArg___boxed(lean_object* v___dummy_3472_){
_start:
{
lean_object* v_res_3473_; 
v_res_3473_ = l_Array_instAppend___redArg();
return v_res_3473_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend(lean_object* v_00_u03b1_3474_){
_start:
{
lean_object* v___x_3475_; 
v___x_3475_ = ((lean_object*)(l_Array_instAppend___redArg___closed__0));
return v___x_3475_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object* v_x_3476_, lean_object* v_x_3477_){
_start:
{
if (lean_obj_tag(v_x_3477_) == 0)
{
return v_x_3476_;
}
else
{
lean_object* v_head_3478_; lean_object* v_tail_3479_; lean_object* v___x_3480_; 
v_head_3478_ = lean_ctor_get(v_x_3477_, 0);
lean_inc(v_head_3478_);
v_tail_3479_ = lean_ctor_get(v_x_3477_, 1);
lean_inc(v_tail_3479_);
lean_dec_ref_known(v_x_3477_, 2);
v___x_3480_ = lean_array_push(v_x_3476_, v_head_3478_);
v_x_3476_ = v___x_3480_;
v_x_3477_ = v_tail_3479_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_appendList___redArg(lean_object* v_as_3482_, lean_object* v_bs_3483_){
_start:
{
lean_object* v___x_3484_; 
v___x_3484_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_as_3482_, v_bs_3483_);
return v___x_3484_;
}
}
LEAN_EXPORT lean_object* l_Array_appendList(lean_object* v_00_u03b1_3485_, lean_object* v_as_3486_, lean_object* v_bs_3487_){
_start:
{
lean_object* v___x_3488_; 
v___x_3488_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_as_3486_, v_bs_3487_);
return v___x_3488_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0(lean_object* v_00_u03b1_3489_, lean_object* v_x_3490_, lean_object* v_x_3491_){
_start:
{
lean_object* v___x_3492_; 
v___x_3492_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_x_3490_, v_x_3491_);
return v___x_3492_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg(){
_start:
{
lean_object* v___x_3495_; 
v___x_3495_ = ((lean_object*)(l_Array_instHAppendList___redArg___closed__0));
return v___x_3495_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg___boxed(lean_object* v___dummy_3496_){
_start:
{
lean_object* v_res_3497_; 
v_res_3497_ = l_Array_instHAppendList___redArg();
return v_res_3497_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList(lean_object* v_00_u03b1_3498_){
_start:
{
lean_object* v___x_3499_; 
v___x_3499_ = ((lean_object*)(l_Array_instHAppendList___redArg___closed__0));
return v___x_3499_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0(lean_object* v_bs_3500_, lean_object* v_toPure_3501_, lean_object* v_____do__lift_3502_){
_start:
{
lean_object* v___x_3503_; lean_object* v___x_3504_; 
v___x_3503_ = l_Array_append___redArg(v_bs_3500_, v_____do__lift_3502_);
v___x_3504_ = lean_apply_2(v_toPure_3501_, lean_box(0), v___x_3503_);
return v___x_3504_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0___boxed(lean_object* v_bs_3505_, lean_object* v_toPure_3506_, lean_object* v_____do__lift_3507_){
_start:
{
lean_object* v_res_3508_; 
v_res_3508_ = l_Array_flatMapM___redArg___lam__0(v_bs_3505_, v_toPure_3506_, v_____do__lift_3507_);
lean_dec_ref(v_____do__lift_3507_);
return v_res_3508_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__1(lean_object* v_toPure_3509_, lean_object* v_f_3510_, lean_object* v_toBind_3511_, lean_object* v_bs_3512_, lean_object* v_a_3513_){
_start:
{
lean_object* v___f_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; 
v___f_3514_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3514_, 0, v_bs_3512_);
lean_closure_set(v___f_3514_, 1, v_toPure_3509_);
v___x_3515_ = lean_apply_1(v_f_3510_, v_a_3513_);
v___x_3516_ = lean_apply_4(v_toBind_3511_, lean_box(0), lean_box(0), v___x_3515_, v___f_3514_);
return v___x_3516_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg(lean_object* v_inst_3517_, lean_object* v_f_3518_, lean_object* v_as_3519_){
_start:
{
lean_object* v_toApplicative_3520_; lean_object* v_toBind_3521_; lean_object* v_toPure_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; lean_object* v___x_3525_; uint8_t v___x_3526_; 
v_toApplicative_3520_ = lean_ctor_get(v_inst_3517_, 0);
v_toBind_3521_ = lean_ctor_get(v_inst_3517_, 1);
v_toPure_3522_ = lean_ctor_get(v_toApplicative_3520_, 1);
v___x_3523_ = lean_unsigned_to_nat(0u);
v___x_3524_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3525_ = lean_array_get_size(v_as_3519_);
v___x_3526_ = lean_nat_dec_lt(v___x_3523_, v___x_3525_);
if (v___x_3526_ == 0)
{
lean_object* v___x_3527_; 
lean_inc(v_toPure_3522_);
lean_dec_ref(v_as_3519_);
lean_dec(v_f_3518_);
lean_dec_ref(v_inst_3517_);
v___x_3527_ = lean_apply_2(v_toPure_3522_, lean_box(0), v___x_3524_);
return v___x_3527_;
}
else
{
lean_object* v___f_3528_; size_t v___x_3529_; size_t v___x_3530_; lean_object* v___x_3531_; 
lean_inc(v_toBind_3521_);
lean_inc(v_toPure_3522_);
v___f_3528_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3528_, 0, v_toPure_3522_);
lean_closure_set(v___f_3528_, 1, v_f_3518_);
lean_closure_set(v___f_3528_, 2, v_toBind_3521_);
v___x_3529_ = ((size_t)0ULL);
v___x_3530_ = lean_usize_of_nat(v___x_3525_);
v___x_3531_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3517_, v___f_3528_, v_as_3519_, v___x_3529_, v___x_3530_, v___x_3524_);
return v___x_3531_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM(lean_object* v_00_u03b1_3532_, lean_object* v_m_3533_, lean_object* v_00_u03b2_3534_, lean_object* v_inst_3535_, lean_object* v_f_3536_, lean_object* v_as_3537_){
_start:
{
lean_object* v_toApplicative_3538_; lean_object* v_toBind_3539_; lean_object* v_toPure_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; uint8_t v___x_3544_; 
v_toApplicative_3538_ = lean_ctor_get(v_inst_3535_, 0);
v_toBind_3539_ = lean_ctor_get(v_inst_3535_, 1);
v_toPure_3540_ = lean_ctor_get(v_toApplicative_3538_, 1);
v___x_3541_ = lean_unsigned_to_nat(0u);
v___x_3542_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3543_ = lean_array_get_size(v_as_3537_);
v___x_3544_ = lean_nat_dec_lt(v___x_3541_, v___x_3543_);
if (v___x_3544_ == 0)
{
lean_object* v___x_3545_; 
lean_inc(v_toPure_3540_);
lean_dec_ref(v_as_3537_);
lean_dec(v_f_3536_);
lean_dec_ref(v_inst_3535_);
v___x_3545_ = lean_apply_2(v_toPure_3540_, lean_box(0), v___x_3542_);
return v___x_3545_;
}
else
{
lean_object* v___f_3546_; size_t v___x_3547_; size_t v___x_3548_; lean_object* v___x_3549_; 
lean_inc(v_toBind_3539_);
lean_inc(v_toPure_3540_);
v___f_3546_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3546_, 0, v_toPure_3540_);
lean_closure_set(v___f_3546_, 1, v_f_3536_);
lean_closure_set(v___f_3546_, 2, v_toBind_3539_);
v___x_3547_ = ((size_t)0ULL);
v___x_3548_ = lean_usize_of_nat(v___x_3543_);
v___x_3549_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3535_, v___f_3546_, v_as_3537_, v___x_3547_, v___x_3548_, v___x_3542_);
return v___x_3549_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMap___redArg___lam__0(lean_object* v_f_3550_, lean_object* v_x1_3551_, lean_object* v_x2_3552_){
_start:
{
lean_object* v___x_3553_; lean_object* v___x_3554_; 
v___x_3553_ = lean_apply_1(v_f_3550_, v_x2_3552_);
v___x_3554_ = l_Array_append___redArg(v_x1_3551_, v___x_3553_);
lean_dec_ref(v___x_3553_);
return v___x_3554_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMap___redArg(lean_object* v_f_3555_, lean_object* v_as_3556_){
_start:
{
lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; uint8_t v___x_3561_; 
v___x_3557_ = lean_unsigned_to_nat(0u);
v___x_3558_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3559_ = lean_array_get_size(v_as_3556_);
v___x_3560_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3561_ = lean_nat_dec_lt(v___x_3557_, v___x_3559_);
if (v___x_3561_ == 0)
{
lean_dec_ref(v_as_3556_);
lean_dec_ref(v_f_3555_);
return v___x_3558_;
}
else
{
lean_object* v___f_3562_; size_t v___x_3563_; size_t v___x_3564_; lean_object* v___x_3565_; 
v___f_3562_ = lean_alloc_closure((void*)(l_Array_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3562_, 0, v_f_3555_);
v___x_3563_ = ((size_t)0ULL);
v___x_3564_ = lean_usize_of_nat(v___x_3559_);
v___x_3565_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3560_, v___f_3562_, v_as_3556_, v___x_3563_, v___x_3564_, v___x_3558_);
return v___x_3565_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMap(lean_object* v_00_u03b1_3566_, lean_object* v_00_u03b2_3567_, lean_object* v_f_3568_, lean_object* v_as_3569_){
_start:
{
lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; uint8_t v___x_3574_; 
v___x_3570_ = lean_unsigned_to_nat(0u);
v___x_3571_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3572_ = lean_array_get_size(v_as_3569_);
v___x_3573_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3574_ = lean_nat_dec_lt(v___x_3570_, v___x_3572_);
if (v___x_3574_ == 0)
{
lean_dec_ref(v_as_3569_);
lean_dec_ref(v_f_3568_);
return v___x_3571_;
}
else
{
lean_object* v___f_3575_; size_t v___x_3576_; size_t v___x_3577_; lean_object* v___x_3578_; 
v___f_3575_ = lean_alloc_closure((void*)(l_Array_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3575_, 0, v_f_3568_);
v___x_3576_ = ((size_t)0ULL);
v___x_3577_ = lean_usize_of_nat(v___x_3572_);
v___x_3578_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3573_, v___f_3575_, v_as_3569_, v___x_3576_, v___x_3577_, v___x_3571_);
return v___x_3578_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatten___redArg(lean_object* v_xss_3580_){
_start:
{
lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; uint8_t v___x_3585_; 
v___x_3581_ = lean_unsigned_to_nat(0u);
v___x_3582_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3583_ = lean_array_get_size(v_xss_3580_);
v___x_3584_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3585_ = lean_nat_dec_lt(v___x_3581_, v___x_3583_);
if (v___x_3585_ == 0)
{
lean_dec_ref(v_xss_3580_);
return v___x_3582_;
}
else
{
lean_object* v___f_3586_; size_t v___x_3587_; size_t v___x_3588_; lean_object* v___x_3589_; 
v___f_3586_ = ((lean_object*)(l_Array_flatten___redArg___closed__0));
v___x_3587_ = ((size_t)0ULL);
v___x_3588_ = lean_usize_of_nat(v___x_3583_);
v___x_3589_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3584_, v___f_3586_, v_xss_3580_, v___x_3587_, v___x_3588_, v___x_3582_);
return v___x_3589_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatten(lean_object* v_00_u03b1_3590_, lean_object* v_xss_3591_){
_start:
{
lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; uint8_t v___x_3596_; 
v___x_3592_ = lean_unsigned_to_nat(0u);
v___x_3593_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3594_ = lean_array_get_size(v_xss_3591_);
v___x_3595_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3596_ = lean_nat_dec_lt(v___x_3592_, v___x_3594_);
if (v___x_3596_ == 0)
{
lean_dec_ref(v_xss_3591_);
return v___x_3593_;
}
else
{
lean_object* v___f_3597_; size_t v___x_3598_; size_t v___x_3599_; lean_object* v___x_3600_; 
v___f_3597_ = ((lean_object*)(l_Array_flatten___redArg___closed__0));
v___x_3598_ = ((size_t)0ULL);
v___x_3599_ = lean_usize_of_nat(v___x_3594_);
v___x_3600_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3595_, v___f_3597_, v_xss_3591_, v___x_3598_, v___x_3599_, v___x_3593_);
return v___x_3600_;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse_loop___redArg(lean_object* v_as_3601_, lean_object* v_i_3602_, lean_object* v_j_3603_){
_start:
{
uint8_t v___x_3604_; 
v___x_3604_ = lean_nat_dec_lt(v_i_3602_, v_j_3603_);
if (v___x_3604_ == 0)
{
lean_dec(v_j_3603_);
lean_dec(v_i_3602_);
return v_as_3601_;
}
else
{
lean_object* v_as_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; 
v_as_3605_ = lean_array_fswap(v_as_3601_, v_i_3602_, v_j_3603_);
v___x_3606_ = lean_unsigned_to_nat(1u);
v___x_3607_ = lean_nat_add(v_i_3602_, v___x_3606_);
lean_dec(v_i_3602_);
v___x_3608_ = lean_nat_sub(v_j_3603_, v___x_3606_);
lean_dec(v_j_3603_);
v_as_3601_ = v_as_3605_;
v_i_3602_ = v___x_3607_;
v_j_3603_ = v___x_3608_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse_loop(lean_object* v_00_u03b1_3610_, lean_object* v_as_3611_, lean_object* v_i_3612_, lean_object* v_j_3613_){
_start:
{
lean_object* v___x_3614_; 
v___x_3614_ = l_Array_reverse_loop___redArg(v_as_3611_, v_i_3612_, v_j_3613_);
return v___x_3614_;
}
}
LEAN_EXPORT lean_object* l_Array_reverse___redArg(lean_object* v_as_3615_){
_start:
{
lean_object* v___x_3616_; lean_object* v___x_3617_; uint8_t v___x_3618_; 
v___x_3616_ = lean_array_get_size(v_as_3615_);
v___x_3617_ = lean_unsigned_to_nat(1u);
v___x_3618_ = lean_nat_dec_le(v___x_3616_, v___x_3617_);
if (v___x_3618_ == 0)
{
lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; 
v___x_3619_ = lean_unsigned_to_nat(0u);
v___x_3620_ = lean_nat_sub(v___x_3616_, v___x_3617_);
v___x_3621_ = l_Array_reverse_loop___redArg(v_as_3615_, v___x_3619_, v___x_3620_);
return v___x_3621_;
}
else
{
return v_as_3615_;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse(lean_object* v_00_u03b1_3622_, lean_object* v_as_3623_){
_start:
{
lean_object* v___x_3624_; 
v___x_3624_ = l_Array_reverse___redArg(v_as_3623_);
return v___x_3624_;
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg___lam__0(lean_object* v_p_3625_, lean_object* v_x1_3626_, lean_object* v_x2_3627_){
_start:
{
lean_object* v___x_3628_; uint8_t v___x_3629_; 
lean_inc(v_x2_3627_);
v___x_3628_ = lean_apply_1(v_p_3625_, v_x2_3627_);
v___x_3629_ = lean_unbox(v___x_3628_);
if (v___x_3629_ == 0)
{
lean_dec(v_x2_3627_);
return v_x1_3626_;
}
else
{
lean_object* v___x_3630_; 
v___x_3630_ = lean_array_push(v_x1_3626_, v_x2_3627_);
return v___x_3630_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg(lean_object* v_p_3633_, lean_object* v_as_3634_, lean_object* v_start_3635_, lean_object* v_stop_3636_){
_start:
{
lean_object* v___x_3637_; lean_object* v___x_3638_; uint8_t v___x_3639_; 
v___x_3637_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3638_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3639_ = lean_nat_dec_lt(v_start_3635_, v_stop_3636_);
if (v___x_3639_ == 0)
{
lean_dec_ref(v_as_3634_);
lean_dec_ref(v_p_3633_);
return v___x_3637_;
}
else
{
lean_object* v___f_3640_; lean_object* v___x_3641_; uint8_t v___x_3642_; 
v___f_3640_ = lean_alloc_closure((void*)(l_Array_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3640_, 0, v_p_3633_);
v___x_3641_ = lean_array_get_size(v_as_3634_);
v___x_3642_ = lean_nat_dec_le(v_stop_3636_, v___x_3641_);
if (v___x_3642_ == 0)
{
uint8_t v___x_3643_; 
v___x_3643_ = lean_nat_dec_lt(v_start_3635_, v___x_3641_);
if (v___x_3643_ == 0)
{
lean_dec_ref(v___f_3640_);
lean_dec_ref(v_as_3634_);
return v___x_3637_;
}
else
{
size_t v___x_3644_; size_t v___x_3645_; lean_object* v___x_3646_; 
v___x_3644_ = lean_usize_of_nat(v_start_3635_);
v___x_3645_ = lean_usize_of_nat(v___x_3641_);
v___x_3646_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3638_, v___f_3640_, v_as_3634_, v___x_3644_, v___x_3645_, v___x_3637_);
return v___x_3646_;
}
}
else
{
size_t v___x_3647_; size_t v___x_3648_; lean_object* v___x_3649_; 
v___x_3647_ = lean_usize_of_nat(v_start_3635_);
v___x_3648_ = lean_usize_of_nat(v_stop_3636_);
v___x_3649_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3638_, v___f_3640_, v_as_3634_, v___x_3647_, v___x_3648_, v___x_3637_);
return v___x_3649_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg___boxed(lean_object* v_p_3650_, lean_object* v_as_3651_, lean_object* v_start_3652_, lean_object* v_stop_3653_){
_start:
{
lean_object* v_res_3654_; 
v_res_3654_ = l_Array_filter___redArg(v_p_3650_, v_as_3651_, v_start_3652_, v_stop_3653_);
lean_dec(v_stop_3653_);
lean_dec(v_start_3652_);
return v_res_3654_;
}
}
LEAN_EXPORT lean_object* l_Array_filter(lean_object* v_00_u03b1_3655_, lean_object* v_p_3656_, lean_object* v_as_3657_, lean_object* v_start_3658_, lean_object* v_stop_3659_){
_start:
{
lean_object* v___x_3660_; lean_object* v___x_3661_; uint8_t v___x_3662_; 
v___x_3660_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3661_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3662_ = lean_nat_dec_lt(v_start_3658_, v_stop_3659_);
if (v___x_3662_ == 0)
{
lean_dec_ref(v_as_3657_);
lean_dec_ref(v_p_3656_);
return v___x_3660_;
}
else
{
lean_object* v___f_3663_; lean_object* v___x_3664_; uint8_t v___x_3665_; 
v___f_3663_ = lean_alloc_closure((void*)(l_Array_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3663_, 0, v_p_3656_);
v___x_3664_ = lean_array_get_size(v_as_3657_);
v___x_3665_ = lean_nat_dec_le(v_stop_3659_, v___x_3664_);
if (v___x_3665_ == 0)
{
uint8_t v___x_3666_; 
v___x_3666_ = lean_nat_dec_lt(v_start_3658_, v___x_3664_);
if (v___x_3666_ == 0)
{
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_as_3657_);
return v___x_3660_;
}
else
{
size_t v___x_3667_; size_t v___x_3668_; lean_object* v___x_3669_; 
v___x_3667_ = lean_usize_of_nat(v_start_3658_);
v___x_3668_ = lean_usize_of_nat(v___x_3664_);
v___x_3669_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3661_, v___f_3663_, v_as_3657_, v___x_3667_, v___x_3668_, v___x_3660_);
return v___x_3669_;
}
}
else
{
size_t v___x_3670_; size_t v___x_3671_; lean_object* v___x_3672_; 
v___x_3670_ = lean_usize_of_nat(v_start_3658_);
v___x_3671_ = lean_usize_of_nat(v_stop_3659_);
v___x_3672_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3661_, v___f_3663_, v_as_3657_, v___x_3670_, v___x_3671_, v___x_3660_);
return v___x_3672_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___boxed(lean_object* v_00_u03b1_3673_, lean_object* v_p_3674_, lean_object* v_as_3675_, lean_object* v_start_3676_, lean_object* v_stop_3677_){
_start:
{
lean_object* v_res_3678_; 
v_res_3678_ = l_Array_filter(v_00_u03b1_3673_, v_p_3674_, v_as_3675_, v_start_3676_, v_stop_3677_);
lean_dec(v_stop_3677_);
lean_dec(v_start_3676_);
return v_res_3678_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0(lean_object* v_toPure_3679_, lean_object* v_acc_3680_, lean_object* v_a_3681_, uint8_t v_____do__lift_3682_){
_start:
{
if (v_____do__lift_3682_ == 0)
{
lean_object* v___x_3683_; 
lean_dec(v_a_3681_);
v___x_3683_ = lean_apply_2(v_toPure_3679_, lean_box(0), v_acc_3680_);
return v___x_3683_;
}
else
{
lean_object* v___x_3684_; lean_object* v___x_3685_; 
v___x_3684_ = lean_array_push(v_acc_3680_, v_a_3681_);
v___x_3685_ = lean_apply_2(v_toPure_3679_, lean_box(0), v___x_3684_);
return v___x_3685_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0___boxed(lean_object* v_toPure_3686_, lean_object* v_acc_3687_, lean_object* v_a_3688_, lean_object* v_____do__lift_3689_){
_start:
{
uint8_t v_____do__lift_91__boxed_3690_; lean_object* v_res_3691_; 
v_____do__lift_91__boxed_3690_ = lean_unbox(v_____do__lift_3689_);
v_res_3691_ = l_Array_filterM___redArg___lam__0(v_toPure_3686_, v_acc_3687_, v_a_3688_, v_____do__lift_91__boxed_3690_);
return v_res_3691_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__1(lean_object* v_toPure_3692_, lean_object* v_p_3693_, lean_object* v_toBind_3694_, lean_object* v_acc_3695_, lean_object* v_a_3696_){
_start:
{
lean_object* v___f_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; 
lean_inc(v_a_3696_);
v___f_3697_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3697_, 0, v_toPure_3692_);
lean_closure_set(v___f_3697_, 1, v_acc_3695_);
lean_closure_set(v___f_3697_, 2, v_a_3696_);
v___x_3698_ = lean_apply_1(v_p_3693_, v_a_3696_);
v___x_3699_ = lean_apply_4(v_toBind_3694_, lean_box(0), lean_box(0), v___x_3698_, v___f_3697_);
return v___x_3699_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg(lean_object* v_inst_3700_, lean_object* v_p_3701_, lean_object* v_as_3702_, lean_object* v_start_3703_, lean_object* v_stop_3704_){
_start:
{
lean_object* v_toApplicative_3705_; lean_object* v_toBind_3706_; lean_object* v_toPure_3707_; lean_object* v___x_3708_; uint8_t v___x_3709_; 
v_toApplicative_3705_ = lean_ctor_get(v_inst_3700_, 0);
v_toBind_3706_ = lean_ctor_get(v_inst_3700_, 1);
v_toPure_3707_ = lean_ctor_get(v_toApplicative_3705_, 1);
v___x_3708_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3709_ = lean_nat_dec_lt(v_start_3703_, v_stop_3704_);
if (v___x_3709_ == 0)
{
lean_object* v___x_3710_; 
lean_inc(v_toPure_3707_);
lean_dec_ref(v_as_3702_);
lean_dec(v_p_3701_);
lean_dec_ref(v_inst_3700_);
v___x_3710_ = lean_apply_2(v_toPure_3707_, lean_box(0), v___x_3708_);
return v___x_3710_;
}
else
{
lean_object* v___f_3711_; lean_object* v___x_3712_; uint8_t v___x_3713_; 
lean_inc(v_toBind_3706_);
lean_inc(v_toPure_3707_);
v___f_3711_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3711_, 0, v_toPure_3707_);
lean_closure_set(v___f_3711_, 1, v_p_3701_);
lean_closure_set(v___f_3711_, 2, v_toBind_3706_);
v___x_3712_ = lean_array_get_size(v_as_3702_);
v___x_3713_ = lean_nat_dec_le(v_stop_3704_, v___x_3712_);
if (v___x_3713_ == 0)
{
uint8_t v___x_3714_; 
v___x_3714_ = lean_nat_dec_lt(v_start_3703_, v___x_3712_);
if (v___x_3714_ == 0)
{
lean_object* v___x_3715_; 
lean_inc(v_toPure_3707_);
lean_dec_ref(v___f_3711_);
lean_dec_ref(v_as_3702_);
lean_dec_ref(v_inst_3700_);
v___x_3715_ = lean_apply_2(v_toPure_3707_, lean_box(0), v___x_3708_);
return v___x_3715_;
}
else
{
size_t v___x_3716_; size_t v___x_3717_; lean_object* v___x_3718_; 
v___x_3716_ = lean_usize_of_nat(v_start_3703_);
v___x_3717_ = lean_usize_of_nat(v___x_3712_);
v___x_3718_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3700_, v___f_3711_, v_as_3702_, v___x_3716_, v___x_3717_, v___x_3708_);
return v___x_3718_;
}
}
else
{
size_t v___x_3719_; size_t v___x_3720_; lean_object* v___x_3721_; 
v___x_3719_ = lean_usize_of_nat(v_start_3703_);
v___x_3720_ = lean_usize_of_nat(v_stop_3704_);
v___x_3721_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3700_, v___f_3711_, v_as_3702_, v___x_3719_, v___x_3720_, v___x_3708_);
return v___x_3721_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___boxed(lean_object* v_inst_3722_, lean_object* v_p_3723_, lean_object* v_as_3724_, lean_object* v_start_3725_, lean_object* v_stop_3726_){
_start:
{
lean_object* v_res_3727_; 
v_res_3727_ = l_Array_filterM___redArg(v_inst_3722_, v_p_3723_, v_as_3724_, v_start_3725_, v_stop_3726_);
lean_dec(v_stop_3726_);
lean_dec(v_start_3725_);
return v_res_3727_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM(lean_object* v_m_3728_, lean_object* v_00_u03b1_3729_, lean_object* v_inst_3730_, lean_object* v_p_3731_, lean_object* v_as_3732_, lean_object* v_start_3733_, lean_object* v_stop_3734_){
_start:
{
lean_object* v_toApplicative_3735_; lean_object* v_toBind_3736_; lean_object* v_toPure_3737_; lean_object* v___x_3738_; uint8_t v___x_3739_; 
v_toApplicative_3735_ = lean_ctor_get(v_inst_3730_, 0);
v_toBind_3736_ = lean_ctor_get(v_inst_3730_, 1);
v_toPure_3737_ = lean_ctor_get(v_toApplicative_3735_, 1);
v___x_3738_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3739_ = lean_nat_dec_lt(v_start_3733_, v_stop_3734_);
if (v___x_3739_ == 0)
{
lean_object* v___x_3740_; 
lean_inc(v_toPure_3737_);
lean_dec_ref(v_as_3732_);
lean_dec(v_p_3731_);
lean_dec_ref(v_inst_3730_);
v___x_3740_ = lean_apply_2(v_toPure_3737_, lean_box(0), v___x_3738_);
return v___x_3740_;
}
else
{
lean_object* v___f_3741_; lean_object* v___x_3742_; uint8_t v___x_3743_; 
lean_inc(v_toBind_3736_);
lean_inc(v_toPure_3737_);
v___f_3741_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3741_, 0, v_toPure_3737_);
lean_closure_set(v___f_3741_, 1, v_p_3731_);
lean_closure_set(v___f_3741_, 2, v_toBind_3736_);
v___x_3742_ = lean_array_get_size(v_as_3732_);
v___x_3743_ = lean_nat_dec_le(v_stop_3734_, v___x_3742_);
if (v___x_3743_ == 0)
{
uint8_t v___x_3744_; 
v___x_3744_ = lean_nat_dec_lt(v_start_3733_, v___x_3742_);
if (v___x_3744_ == 0)
{
lean_object* v___x_3745_; 
lean_inc(v_toPure_3737_);
lean_dec_ref(v___f_3741_);
lean_dec_ref(v_as_3732_);
lean_dec_ref(v_inst_3730_);
v___x_3745_ = lean_apply_2(v_toPure_3737_, lean_box(0), v___x_3738_);
return v___x_3745_;
}
else
{
size_t v___x_3746_; size_t v___x_3747_; lean_object* v___x_3748_; 
v___x_3746_ = lean_usize_of_nat(v_start_3733_);
v___x_3747_ = lean_usize_of_nat(v___x_3742_);
v___x_3748_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3730_, v___f_3741_, v_as_3732_, v___x_3746_, v___x_3747_, v___x_3738_);
return v___x_3748_;
}
}
else
{
size_t v___x_3749_; size_t v___x_3750_; lean_object* v___x_3751_; 
v___x_3749_ = lean_usize_of_nat(v_start_3733_);
v___x_3750_ = lean_usize_of_nat(v_stop_3734_);
v___x_3751_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3730_, v___f_3741_, v_as_3732_, v___x_3749_, v___x_3750_, v___x_3738_);
return v___x_3751_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___boxed(lean_object* v_m_3752_, lean_object* v_00_u03b1_3753_, lean_object* v_inst_3754_, lean_object* v_p_3755_, lean_object* v_as_3756_, lean_object* v_start_3757_, lean_object* v_stop_3758_){
_start:
{
lean_object* v_res_3759_; 
v_res_3759_ = l_Array_filterM(v_m_3752_, v_00_u03b1_3753_, v_inst_3754_, v_p_3755_, v_as_3756_, v_start_3757_, v_stop_3758_);
lean_dec(v_stop_3758_);
lean_dec(v_start_3757_);
return v_res_3759_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___lam__1(lean_object* v_toPure_3760_, lean_object* v_p_3761_, lean_object* v_toBind_3762_, lean_object* v_a_3763_, lean_object* v_acc_3764_){
_start:
{
lean_object* v___f_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; 
lean_inc(v_a_3763_);
v___f_3765_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3765_, 0, v_toPure_3760_);
lean_closure_set(v___f_3765_, 1, v_acc_3764_);
lean_closure_set(v___f_3765_, 2, v_a_3763_);
v___x_3766_ = lean_apply_1(v_p_3761_, v_a_3763_);
v___x_3767_ = lean_apply_4(v_toBind_3762_, lean_box(0), lean_box(0), v___x_3766_, v___f_3765_);
return v___x_3767_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg(lean_object* v_inst_3769_, lean_object* v_p_3770_, lean_object* v_as_3771_, lean_object* v_start_3772_, lean_object* v_stop_3773_){
_start:
{
lean_object* v_toApplicative_3774_; lean_object* v_toFunctor_3775_; lean_object* v_toBind_3776_; lean_object* v_toPure_3777_; lean_object* v_map_3778_; lean_object* v___f_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; uint8_t v___x_3783_; 
v_toApplicative_3774_ = lean_ctor_get(v_inst_3769_, 0);
v_toFunctor_3775_ = lean_ctor_get(v_toApplicative_3774_, 0);
v_toBind_3776_ = lean_ctor_get(v_inst_3769_, 1);
v_toPure_3777_ = lean_ctor_get(v_toApplicative_3774_, 1);
v_map_3778_ = lean_ctor_get(v_toFunctor_3775_, 0);
lean_inc(v_map_3778_);
lean_inc(v_toBind_3776_);
lean_inc(v_toPure_3777_);
v___f_3779_ = lean_alloc_closure((void*)(l_Array_filterRevM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3779_, 0, v_toPure_3777_);
lean_closure_set(v___f_3779_, 1, v_p_3770_);
lean_closure_set(v___f_3779_, 2, v_toBind_3776_);
v___x_3780_ = ((lean_object*)(l_Array_filterRevM___redArg___closed__0));
v___x_3781_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3782_ = lean_array_get_size(v_as_3771_);
v___x_3783_ = lean_nat_dec_le(v_start_3772_, v___x_3782_);
if (v___x_3783_ == 0)
{
uint8_t v___x_3784_; 
v___x_3784_ = lean_nat_dec_lt(v_stop_3773_, v___x_3782_);
if (v___x_3784_ == 0)
{
lean_object* v___x_3785_; lean_object* v___x_3786_; 
lean_inc(v_toPure_3777_);
lean_dec_ref(v___f_3779_);
lean_dec_ref(v_as_3771_);
lean_dec_ref(v_inst_3769_);
v___x_3785_ = lean_apply_2(v_toPure_3777_, lean_box(0), v___x_3781_);
v___x_3786_ = lean_apply_4(v_map_3778_, lean_box(0), lean_box(0), v___x_3780_, v___x_3785_);
return v___x_3786_;
}
else
{
size_t v___x_3787_; size_t v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; 
v___x_3787_ = lean_usize_of_nat(v___x_3782_);
v___x_3788_ = lean_usize_of_nat(v_stop_3773_);
v___x_3789_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3769_, v___f_3779_, v_as_3771_, v___x_3787_, v___x_3788_, v___x_3781_);
v___x_3790_ = lean_apply_4(v_map_3778_, lean_box(0), lean_box(0), v___x_3780_, v___x_3789_);
return v___x_3790_;
}
}
else
{
uint8_t v___x_3791_; 
v___x_3791_ = lean_nat_dec_lt(v_stop_3773_, v_start_3772_);
if (v___x_3791_ == 0)
{
lean_object* v___x_3792_; lean_object* v___x_3793_; 
lean_inc(v_toPure_3777_);
lean_dec_ref(v___f_3779_);
lean_dec_ref(v_as_3771_);
lean_dec_ref(v_inst_3769_);
v___x_3792_ = lean_apply_2(v_toPure_3777_, lean_box(0), v___x_3781_);
v___x_3793_ = lean_apply_4(v_map_3778_, lean_box(0), lean_box(0), v___x_3780_, v___x_3792_);
return v___x_3793_;
}
else
{
size_t v___x_3794_; size_t v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; 
v___x_3794_ = lean_usize_of_nat(v_start_3772_);
v___x_3795_ = lean_usize_of_nat(v_stop_3773_);
v___x_3796_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3769_, v___f_3779_, v_as_3771_, v___x_3794_, v___x_3795_, v___x_3781_);
v___x_3797_ = lean_apply_4(v_map_3778_, lean_box(0), lean_box(0), v___x_3780_, v___x_3796_);
return v___x_3797_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___boxed(lean_object* v_inst_3798_, lean_object* v_p_3799_, lean_object* v_as_3800_, lean_object* v_start_3801_, lean_object* v_stop_3802_){
_start:
{
lean_object* v_res_3803_; 
v_res_3803_ = l_Array_filterRevM___redArg(v_inst_3798_, v_p_3799_, v_as_3800_, v_start_3801_, v_stop_3802_);
lean_dec(v_stop_3802_);
lean_dec(v_start_3801_);
return v_res_3803_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM(lean_object* v_m_3804_, lean_object* v_00_u03b1_3805_, lean_object* v_inst_3806_, lean_object* v_p_3807_, lean_object* v_as_3808_, lean_object* v_start_3809_, lean_object* v_stop_3810_){
_start:
{
lean_object* v_toApplicative_3811_; lean_object* v_toFunctor_3812_; lean_object* v_toBind_3813_; lean_object* v_toPure_3814_; lean_object* v_map_3815_; lean_object* v___f_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; uint8_t v___x_3820_; 
v_toApplicative_3811_ = lean_ctor_get(v_inst_3806_, 0);
v_toFunctor_3812_ = lean_ctor_get(v_toApplicative_3811_, 0);
v_toBind_3813_ = lean_ctor_get(v_inst_3806_, 1);
v_toPure_3814_ = lean_ctor_get(v_toApplicative_3811_, 1);
v_map_3815_ = lean_ctor_get(v_toFunctor_3812_, 0);
lean_inc(v_map_3815_);
lean_inc(v_toBind_3813_);
lean_inc(v_toPure_3814_);
v___f_3816_ = lean_alloc_closure((void*)(l_Array_filterRevM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3816_, 0, v_toPure_3814_);
lean_closure_set(v___f_3816_, 1, v_p_3807_);
lean_closure_set(v___f_3816_, 2, v_toBind_3813_);
v___x_3817_ = ((lean_object*)(l_Array_filterRevM___redArg___closed__0));
v___x_3818_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3819_ = lean_array_get_size(v_as_3808_);
v___x_3820_ = lean_nat_dec_le(v_start_3809_, v___x_3819_);
if (v___x_3820_ == 0)
{
uint8_t v___x_3821_; 
v___x_3821_ = lean_nat_dec_lt(v_stop_3810_, v___x_3819_);
if (v___x_3821_ == 0)
{
lean_object* v___x_3822_; lean_object* v___x_3823_; 
lean_inc(v_toPure_3814_);
lean_dec_ref(v___f_3816_);
lean_dec_ref(v_as_3808_);
lean_dec_ref(v_inst_3806_);
v___x_3822_ = lean_apply_2(v_toPure_3814_, lean_box(0), v___x_3818_);
v___x_3823_ = lean_apply_4(v_map_3815_, lean_box(0), lean_box(0), v___x_3817_, v___x_3822_);
return v___x_3823_;
}
else
{
size_t v___x_3824_; size_t v___x_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; 
v___x_3824_ = lean_usize_of_nat(v___x_3819_);
v___x_3825_ = lean_usize_of_nat(v_stop_3810_);
v___x_3826_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3806_, v___f_3816_, v_as_3808_, v___x_3824_, v___x_3825_, v___x_3818_);
v___x_3827_ = lean_apply_4(v_map_3815_, lean_box(0), lean_box(0), v___x_3817_, v___x_3826_);
return v___x_3827_;
}
}
else
{
uint8_t v___x_3828_; 
v___x_3828_ = lean_nat_dec_lt(v_stop_3810_, v_start_3809_);
if (v___x_3828_ == 0)
{
lean_object* v___x_3829_; lean_object* v___x_3830_; 
lean_inc(v_toPure_3814_);
lean_dec_ref(v___f_3816_);
lean_dec_ref(v_as_3808_);
lean_dec_ref(v_inst_3806_);
v___x_3829_ = lean_apply_2(v_toPure_3814_, lean_box(0), v___x_3818_);
v___x_3830_ = lean_apply_4(v_map_3815_, lean_box(0), lean_box(0), v___x_3817_, v___x_3829_);
return v___x_3830_;
}
else
{
size_t v___x_3831_; size_t v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; 
v___x_3831_ = lean_usize_of_nat(v_start_3809_);
v___x_3832_ = lean_usize_of_nat(v_stop_3810_);
v___x_3833_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3806_, v___f_3816_, v_as_3808_, v___x_3831_, v___x_3832_, v___x_3818_);
v___x_3834_ = lean_apply_4(v_map_3815_, lean_box(0), lean_box(0), v___x_3817_, v___x_3833_);
return v___x_3834_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___boxed(lean_object* v_m_3835_, lean_object* v_00_u03b1_3836_, lean_object* v_inst_3837_, lean_object* v_p_3838_, lean_object* v_as_3839_, lean_object* v_start_3840_, lean_object* v_stop_3841_){
_start:
{
lean_object* v_res_3842_; 
v_res_3842_ = l_Array_filterRevM(v_m_3835_, v_00_u03b1_3836_, v_inst_3837_, v_p_3838_, v_as_3839_, v_start_3840_, v_stop_3841_);
lean_dec(v_stop_3841_);
lean_dec(v_start_3840_);
return v_res_3842_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__0(lean_object* v_toPure_3843_, lean_object* v_bs_3844_, lean_object* v_____do__lift_3845_){
_start:
{
if (lean_obj_tag(v_____do__lift_3845_) == 0)
{
lean_object* v___x_3846_; 
v___x_3846_ = lean_apply_2(v_toPure_3843_, lean_box(0), v_bs_3844_);
return v___x_3846_;
}
else
{
lean_object* v_val_3847_; lean_object* v___x_3848_; lean_object* v___x_3849_; 
v_val_3847_ = lean_ctor_get(v_____do__lift_3845_, 0);
lean_inc(v_val_3847_);
lean_dec_ref_known(v_____do__lift_3845_, 1);
v___x_3848_ = lean_array_push(v_bs_3844_, v_val_3847_);
v___x_3849_ = lean_apply_2(v_toPure_3843_, lean_box(0), v___x_3848_);
return v___x_3849_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__1(lean_object* v_toPure_3850_, lean_object* v_f_3851_, lean_object* v_toBind_3852_, lean_object* v_bs_3853_, lean_object* v_a_3854_){
_start:
{
lean_object* v___f_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; 
v___f_3855_ = lean_alloc_closure((void*)(l_Array_filterMapM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3855_, 0, v_toPure_3850_);
lean_closure_set(v___f_3855_, 1, v_bs_3853_);
v___x_3856_ = lean_apply_1(v_f_3851_, v_a_3854_);
v___x_3857_ = lean_apply_4(v_toBind_3852_, lean_box(0), lean_box(0), v___x_3856_, v___f_3855_);
return v___x_3857_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg(lean_object* v_inst_3858_, lean_object* v_f_3859_, lean_object* v_as_3860_, lean_object* v_start_3861_, lean_object* v_stop_3862_){
_start:
{
lean_object* v_toApplicative_3863_; lean_object* v_toBind_3864_; lean_object* v_toPure_3865_; lean_object* v___x_3866_; uint8_t v___x_3867_; 
v_toApplicative_3863_ = lean_ctor_get(v_inst_3858_, 0);
v_toBind_3864_ = lean_ctor_get(v_inst_3858_, 1);
v_toPure_3865_ = lean_ctor_get(v_toApplicative_3863_, 1);
v___x_3866_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3867_ = lean_nat_dec_lt(v_start_3861_, v_stop_3862_);
if (v___x_3867_ == 0)
{
lean_object* v___x_3868_; 
lean_inc(v_toPure_3865_);
lean_dec_ref(v_as_3860_);
lean_dec(v_f_3859_);
lean_dec_ref(v_inst_3858_);
v___x_3868_ = lean_apply_2(v_toPure_3865_, lean_box(0), v___x_3866_);
return v___x_3868_;
}
else
{
lean_object* v___f_3869_; lean_object* v___x_3870_; uint8_t v___x_3871_; 
lean_inc(v_toBind_3864_);
lean_inc(v_toPure_3865_);
v___f_3869_ = lean_alloc_closure((void*)(l_Array_filterMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3869_, 0, v_toPure_3865_);
lean_closure_set(v___f_3869_, 1, v_f_3859_);
lean_closure_set(v___f_3869_, 2, v_toBind_3864_);
v___x_3870_ = lean_array_get_size(v_as_3860_);
v___x_3871_ = lean_nat_dec_le(v_stop_3862_, v___x_3870_);
if (v___x_3871_ == 0)
{
uint8_t v___x_3872_; 
v___x_3872_ = lean_nat_dec_lt(v_start_3861_, v___x_3870_);
if (v___x_3872_ == 0)
{
lean_object* v___x_3873_; 
lean_inc(v_toPure_3865_);
lean_dec_ref(v___f_3869_);
lean_dec_ref(v_as_3860_);
lean_dec_ref(v_inst_3858_);
v___x_3873_ = lean_apply_2(v_toPure_3865_, lean_box(0), v___x_3866_);
return v___x_3873_;
}
else
{
size_t v___x_3874_; size_t v___x_3875_; lean_object* v___x_3876_; 
v___x_3874_ = lean_usize_of_nat(v_start_3861_);
v___x_3875_ = lean_usize_of_nat(v___x_3870_);
v___x_3876_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3858_, v___f_3869_, v_as_3860_, v___x_3874_, v___x_3875_, v___x_3866_);
return v___x_3876_;
}
}
else
{
size_t v___x_3877_; size_t v___x_3878_; lean_object* v___x_3879_; 
v___x_3877_ = lean_usize_of_nat(v_start_3861_);
v___x_3878_ = lean_usize_of_nat(v_stop_3862_);
v___x_3879_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3858_, v___f_3869_, v_as_3860_, v___x_3877_, v___x_3878_, v___x_3866_);
return v___x_3879_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___boxed(lean_object* v_inst_3880_, lean_object* v_f_3881_, lean_object* v_as_3882_, lean_object* v_start_3883_, lean_object* v_stop_3884_){
_start:
{
lean_object* v_res_3885_; 
v_res_3885_ = l_Array_filterMapM___redArg(v_inst_3880_, v_f_3881_, v_as_3882_, v_start_3883_, v_stop_3884_);
lean_dec(v_stop_3884_);
lean_dec(v_start_3883_);
return v_res_3885_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM(lean_object* v_00_u03b1_3886_, lean_object* v_m_3887_, lean_object* v_00_u03b2_3888_, lean_object* v_inst_3889_, lean_object* v_f_3890_, lean_object* v_as_3891_, lean_object* v_start_3892_, lean_object* v_stop_3893_){
_start:
{
lean_object* v___x_3894_; 
v___x_3894_ = l_Array_filterMapM___redArg(v_inst_3889_, v_f_3890_, v_as_3891_, v_start_3892_, v_stop_3893_);
return v___x_3894_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___boxed(lean_object* v_00_u03b1_3895_, lean_object* v_m_3896_, lean_object* v_00_u03b2_3897_, lean_object* v_inst_3898_, lean_object* v_f_3899_, lean_object* v_as_3900_, lean_object* v_start_3901_, lean_object* v_stop_3902_){
_start:
{
lean_object* v_res_3903_; 
v_res_3903_ = l_Array_filterMapM(v_00_u03b1_3895_, v_m_3896_, v_00_u03b2_3897_, v_inst_3898_, v_f_3899_, v_as_3900_, v_start_3901_, v_stop_3902_);
lean_dec(v_stop_3902_);
lean_dec(v_start_3901_);
return v_res_3903_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___redArg(lean_object* v_f_3904_, lean_object* v_as_3905_, lean_object* v_start_3906_, lean_object* v_stop_3907_){
_start:
{
lean_object* v___f_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; 
v___f_3908_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3908_, 0, v_f_3904_);
v___x_3909_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3910_ = l_Array_filterMapM___redArg(v___x_3909_, v___f_3908_, v_as_3905_, v_start_3906_, v_stop_3907_);
return v___x_3910_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___redArg___boxed(lean_object* v_f_3911_, lean_object* v_as_3912_, lean_object* v_start_3913_, lean_object* v_stop_3914_){
_start:
{
lean_object* v_res_3915_; 
v_res_3915_ = l_Array_filterMap___redArg(v_f_3911_, v_as_3912_, v_start_3913_, v_stop_3914_);
lean_dec(v_stop_3914_);
lean_dec(v_start_3913_);
return v_res_3915_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap(lean_object* v_00_u03b1_3916_, lean_object* v_00_u03b2_3917_, lean_object* v_f_3918_, lean_object* v_as_3919_, lean_object* v_start_3920_, lean_object* v_stop_3921_){
_start:
{
lean_object* v___f_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; 
v___f_3922_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3922_, 0, v_f_3918_);
v___x_3923_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3924_ = l_Array_filterMapM___redArg(v___x_3923_, v___f_3922_, v_as_3919_, v_start_3920_, v_stop_3921_);
return v___x_3924_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___boxed(lean_object* v_00_u03b1_3925_, lean_object* v_00_u03b2_3926_, lean_object* v_f_3927_, lean_object* v_as_3928_, lean_object* v_start_3929_, lean_object* v_stop_3930_){
_start:
{
lean_object* v_res_3931_; 
v_res_3931_ = l_Array_filterMap(v_00_u03b1_3925_, v_00_u03b2_3926_, v_f_3927_, v_as_3928_, v_start_3929_, v_stop_3930_);
lean_dec(v_stop_3930_);
lean_dec(v_start_3929_);
return v_res_3931_;
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg___lam__0(lean_object* v_lt_3932_, lean_object* v_x1_3933_, lean_object* v_x2_3934_){
_start:
{
lean_object* v___x_3935_; uint8_t v___x_3936_; 
lean_inc(v_x2_3934_);
lean_inc(v_x1_3933_);
v___x_3935_ = lean_apply_2(v_lt_3932_, v_x1_3933_, v_x2_3934_);
v___x_3936_ = lean_unbox(v___x_3935_);
if (v___x_3936_ == 0)
{
lean_dec(v_x2_3934_);
return v_x1_3933_;
}
else
{
lean_dec(v_x1_3933_);
return v_x2_3934_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg(lean_object* v_as_3937_, lean_object* v_lt_3938_){
_start:
{
lean_object* v___x_3939_; lean_object* v___x_3940_; uint8_t v___x_3941_; 
v___x_3939_ = lean_unsigned_to_nat(0u);
v___x_3940_ = lean_array_get_size(v_as_3937_);
v___x_3941_ = lean_nat_dec_lt(v___x_3939_, v___x_3940_);
if (v___x_3941_ == 0)
{
lean_object* v___x_3942_; 
lean_dec_ref(v_lt_3938_);
lean_dec_ref(v_as_3937_);
v___x_3942_ = lean_box(0);
return v___x_3942_;
}
else
{
lean_object* v_a0_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; uint8_t v___x_3946_; 
v_a0_3943_ = lean_array_fget(v_as_3937_, v___x_3939_);
v___x_3944_ = lean_unsigned_to_nat(1u);
v___x_3945_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3946_ = lean_nat_dec_lt(v___x_3944_, v___x_3940_);
if (v___x_3946_ == 0)
{
lean_object* v___x_3947_; 
lean_dec_ref(v_lt_3938_);
lean_dec_ref(v_as_3937_);
v___x_3947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3947_, 0, v_a0_3943_);
return v___x_3947_;
}
else
{
lean_object* v___f_3948_; size_t v___x_3949_; size_t v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; 
v___f_3948_ = lean_alloc_closure((void*)(l_Array_getMax_x3f___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3948_, 0, v_lt_3938_);
v___x_3949_ = ((size_t)1ULL);
v___x_3950_ = lean_usize_of_nat(v___x_3940_);
v___x_3951_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3945_, v___f_3948_, v_as_3937_, v___x_3949_, v___x_3950_, v_a0_3943_);
v___x_3952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3952_, 0, v___x_3951_);
return v___x_3952_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f(lean_object* v_00_u03b1_3953_, lean_object* v_as_3954_, lean_object* v_lt_3955_){
_start:
{
lean_object* v___x_3956_; 
v___x_3956_ = l_Array_getMax_x3f___redArg(v_as_3954_, v_lt_3955_);
return v___x_3956_;
}
}
LEAN_EXPORT lean_object* l_Array_partition___redArg___lam__0(lean_object* v_p_3957_, lean_object* v_a_3958_, lean_object* v_x_3959_, lean_object* v___y_3960_){
_start:
{
lean_object* v_fst_3961_; lean_object* v_snd_3962_; lean_object* v___x_3964_; uint8_t v_isShared_3965_; uint8_t v_isSharedCheck_3978_; 
v_fst_3961_ = lean_ctor_get(v___y_3960_, 0);
v_snd_3962_ = lean_ctor_get(v___y_3960_, 1);
v_isSharedCheck_3978_ = !lean_is_exclusive(v___y_3960_);
if (v_isSharedCheck_3978_ == 0)
{
v___x_3964_ = v___y_3960_;
v_isShared_3965_ = v_isSharedCheck_3978_;
goto v_resetjp_3963_;
}
else
{
lean_inc(v_snd_3962_);
lean_inc(v_fst_3961_);
lean_dec(v___y_3960_);
v___x_3964_ = lean_box(0);
v_isShared_3965_ = v_isSharedCheck_3978_;
goto v_resetjp_3963_;
}
v_resetjp_3963_:
{
lean_object* v___x_3966_; uint8_t v___x_3967_; 
lean_inc(v_a_3958_);
v___x_3966_ = lean_apply_1(v_p_3957_, v_a_3958_);
v___x_3967_ = lean_unbox(v___x_3966_);
if (v___x_3967_ == 0)
{
lean_object* v___x_3968_; lean_object* v___x_3970_; 
v___x_3968_ = lean_array_push(v_snd_3962_, v_a_3958_);
if (v_isShared_3965_ == 0)
{
lean_ctor_set(v___x_3964_, 1, v___x_3968_);
v___x_3970_ = v___x_3964_;
goto v_reusejp_3969_;
}
else
{
lean_object* v_reuseFailAlloc_3972_; 
v_reuseFailAlloc_3972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3972_, 0, v_fst_3961_);
lean_ctor_set(v_reuseFailAlloc_3972_, 1, v___x_3968_);
v___x_3970_ = v_reuseFailAlloc_3972_;
goto v_reusejp_3969_;
}
v_reusejp_3969_:
{
lean_object* v___x_3971_; 
v___x_3971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3971_, 0, v___x_3970_);
return v___x_3971_;
}
}
else
{
lean_object* v___x_3973_; lean_object* v___x_3975_; 
v___x_3973_ = lean_array_push(v_fst_3961_, v_a_3958_);
if (v_isShared_3965_ == 0)
{
lean_ctor_set(v___x_3964_, 0, v___x_3973_);
v___x_3975_ = v___x_3964_;
goto v_reusejp_3974_;
}
else
{
lean_object* v_reuseFailAlloc_3977_; 
v_reuseFailAlloc_3977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3977_, 0, v___x_3973_);
lean_ctor_set(v_reuseFailAlloc_3977_, 1, v_snd_3962_);
v___x_3975_ = v_reuseFailAlloc_3977_;
goto v_reusejp_3974_;
}
v_reusejp_3974_:
{
lean_object* v___x_3976_; 
v___x_3976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3976_, 0, v___x_3975_);
return v___x_3976_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_partition___redArg(lean_object* v_p_3981_, lean_object* v_as_3982_){
_start:
{
lean_object* v___f_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; size_t v_sz_3986_; size_t v___x_3987_; lean_object* v___x_3988_; lean_object* v_fst_3989_; lean_object* v_snd_3990_; lean_object* v___x_3992_; uint8_t v_isShared_3993_; uint8_t v_isSharedCheck_3997_; 
v___f_3983_ = lean_alloc_closure((void*)(l_Array_partition___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3983_, 0, v_p_3981_);
v___x_3984_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3985_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v_sz_3986_ = lean_array_size(v_as_3982_);
v___x_3987_ = ((size_t)0ULL);
v___x_3988_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_3984_, v_as_3982_, v___f_3983_, v_sz_3986_, v___x_3987_, v___x_3985_);
v_fst_3989_ = lean_ctor_get(v___x_3988_, 0);
v_snd_3990_ = lean_ctor_get(v___x_3988_, 1);
v_isSharedCheck_3997_ = !lean_is_exclusive(v___x_3988_);
if (v_isSharedCheck_3997_ == 0)
{
v___x_3992_ = v___x_3988_;
v_isShared_3993_ = v_isSharedCheck_3997_;
goto v_resetjp_3991_;
}
else
{
lean_inc(v_snd_3990_);
lean_inc(v_fst_3989_);
lean_dec(v___x_3988_);
v___x_3992_ = lean_box(0);
v_isShared_3993_ = v_isSharedCheck_3997_;
goto v_resetjp_3991_;
}
v_resetjp_3991_:
{
lean_object* v___x_3995_; 
if (v_isShared_3993_ == 0)
{
v___x_3995_ = v___x_3992_;
goto v_reusejp_3994_;
}
else
{
lean_object* v_reuseFailAlloc_3996_; 
v_reuseFailAlloc_3996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3996_, 0, v_fst_3989_);
lean_ctor_set(v_reuseFailAlloc_3996_, 1, v_snd_3990_);
v___x_3995_ = v_reuseFailAlloc_3996_;
goto v_reusejp_3994_;
}
v_reusejp_3994_:
{
return v___x_3995_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_partition(lean_object* v_00_u03b1_3998_, lean_object* v_p_3999_, lean_object* v_as_4000_){
_start:
{
lean_object* v___f_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; size_t v_sz_4004_; size_t v___x_4005_; lean_object* v___x_4006_; lean_object* v_fst_4007_; lean_object* v_snd_4008_; lean_object* v___x_4010_; uint8_t v_isShared_4011_; uint8_t v_isSharedCheck_4015_; 
v___f_4001_ = lean_alloc_closure((void*)(l_Array_partition___redArg___lam__0), 4, 1);
lean_closure_set(v___f_4001_, 0, v_p_3999_);
v___x_4002_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4003_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v_sz_4004_ = lean_array_size(v_as_4000_);
v___x_4005_ = ((size_t)0ULL);
v___x_4006_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_4002_, v_as_4000_, v___f_4001_, v_sz_4004_, v___x_4005_, v___x_4003_);
v_fst_4007_ = lean_ctor_get(v___x_4006_, 0);
v_snd_4008_ = lean_ctor_get(v___x_4006_, 1);
v_isSharedCheck_4015_ = !lean_is_exclusive(v___x_4006_);
if (v_isSharedCheck_4015_ == 0)
{
v___x_4010_ = v___x_4006_;
v_isShared_4011_ = v_isSharedCheck_4015_;
goto v_resetjp_4009_;
}
else
{
lean_inc(v_snd_4008_);
lean_inc(v_fst_4007_);
lean_dec(v___x_4006_);
v___x_4010_ = lean_box(0);
v_isShared_4011_ = v_isSharedCheck_4015_;
goto v_resetjp_4009_;
}
v_resetjp_4009_:
{
lean_object* v___x_4013_; 
if (v_isShared_4011_ == 0)
{
v___x_4013_ = v___x_4010_;
goto v_reusejp_4012_;
}
else
{
lean_object* v_reuseFailAlloc_4014_; 
v_reuseFailAlloc_4014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4014_, 0, v_fst_4007_);
lean_ctor_set(v_reuseFailAlloc_4014_, 1, v_snd_4008_);
v___x_4013_ = v_reuseFailAlloc_4014_;
goto v_reusejp_4012_;
}
v_reusejp_4012_:
{
return v___x_4013_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_popWhile___redArg(lean_object* v_p_4016_, lean_object* v_as_4017_){
_start:
{
lean_object* v___x_4018_; lean_object* v___x_4019_; uint8_t v___x_4020_; 
v___x_4018_ = lean_unsigned_to_nat(0u);
v___x_4019_ = lean_array_get_size(v_as_4017_);
v___x_4020_ = lean_nat_dec_lt(v___x_4018_, v___x_4019_);
if (v___x_4020_ == 0)
{
lean_dec_ref(v_p_4016_);
return v_as_4017_;
}
else
{
lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; lean_object* v___x_4024_; uint8_t v___x_4025_; 
v___x_4021_ = lean_unsigned_to_nat(1u);
v___x_4022_ = lean_nat_sub(v___x_4019_, v___x_4021_);
v___x_4023_ = lean_array_fget_borrowed(v_as_4017_, v___x_4022_);
lean_dec(v___x_4022_);
lean_inc_ref(v_p_4016_);
lean_inc(v___x_4023_);
v___x_4024_ = lean_apply_1(v_p_4016_, v___x_4023_);
v___x_4025_ = lean_unbox(v___x_4024_);
if (v___x_4025_ == 0)
{
lean_dec_ref(v_p_4016_);
return v_as_4017_;
}
else
{
lean_object* v___x_4026_; 
v___x_4026_ = lean_array_pop(v_as_4017_);
v_as_4017_ = v___x_4026_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_popWhile(lean_object* v_00_u03b1_4028_, lean_object* v_p_4029_, lean_object* v_as_4030_){
_start:
{
lean_object* v___x_4031_; 
v___x_4031_ = l_Array_popWhile___redArg(v_p_4029_, v_as_4030_);
return v___x_4031_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(lean_object* v_p_4032_, lean_object* v_as_4033_, lean_object* v_i_4034_, lean_object* v_acc_4035_){
_start:
{
lean_object* v___x_4036_; uint8_t v___x_4037_; 
v___x_4036_ = lean_array_get_size(v_as_4033_);
v___x_4037_ = lean_nat_dec_lt(v_i_4034_, v___x_4036_);
if (v___x_4037_ == 0)
{
lean_dec(v_i_4034_);
lean_dec_ref(v_p_4032_);
return v_acc_4035_;
}
else
{
lean_object* v_a_4038_; lean_object* v___x_4039_; uint8_t v___x_4040_; 
v_a_4038_ = lean_array_fget_borrowed(v_as_4033_, v_i_4034_);
lean_inc_ref(v_p_4032_);
lean_inc(v_a_4038_);
v___x_4039_ = lean_apply_1(v_p_4032_, v_a_4038_);
v___x_4040_ = lean_unbox(v___x_4039_);
if (v___x_4040_ == 0)
{
lean_dec(v_i_4034_);
lean_dec_ref(v_p_4032_);
return v_acc_4035_;
}
else
{
lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; 
v___x_4041_ = lean_unsigned_to_nat(1u);
v___x_4042_ = lean_nat_add(v_i_4034_, v___x_4041_);
lean_dec(v_i_4034_);
lean_inc(v_a_4038_);
v___x_4043_ = lean_array_push(v_acc_4035_, v_a_4038_);
v_i_4034_ = v___x_4042_;
v_acc_4035_ = v___x_4043_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg___boxed(lean_object* v_p_4045_, lean_object* v_as_4046_, lean_object* v_i_4047_, lean_object* v_acc_4048_){
_start:
{
lean_object* v_res_4049_; 
v_res_4049_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4045_, v_as_4046_, v_i_4047_, v_acc_4048_);
lean_dec_ref(v_as_4046_);
return v_res_4049_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go(lean_object* v_00_u03b1_4050_, lean_object* v_p_4051_, lean_object* v_as_4052_, lean_object* v_i_4053_, lean_object* v_acc_4054_){
_start:
{
lean_object* v___x_4055_; 
v___x_4055_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4051_, v_as_4052_, v_i_4053_, v_acc_4054_);
return v___x_4055_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___boxed(lean_object* v_00_u03b1_4056_, lean_object* v_p_4057_, lean_object* v_as_4058_, lean_object* v_i_4059_, lean_object* v_acc_4060_){
_start:
{
lean_object* v_res_4061_; 
v_res_4061_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go(v_00_u03b1_4056_, v_p_4057_, v_as_4058_, v_i_4059_, v_acc_4060_);
lean_dec_ref(v_as_4058_);
return v_res_4061_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg(lean_object* v_p_4062_, lean_object* v_as_4063_){
_start:
{
lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; 
v___x_4064_ = lean_unsigned_to_nat(0u);
v___x_4065_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4066_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4062_, v_as_4063_, v___x_4064_, v___x_4065_);
return v___x_4066_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg___boxed(lean_object* v_p_4067_, lean_object* v_as_4068_){
_start:
{
lean_object* v_res_4069_; 
v_res_4069_ = l_Array_takeWhile___redArg(v_p_4067_, v_as_4068_);
lean_dec_ref(v_as_4068_);
return v_res_4069_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile(lean_object* v_00_u03b1_4070_, lean_object* v_p_4071_, lean_object* v_as_4072_){
_start:
{
lean_object* v___x_4073_; 
v___x_4073_ = l_Array_takeWhile___redArg(v_p_4071_, v_as_4072_);
return v___x_4073_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___boxed(lean_object* v_00_u03b1_4074_, lean_object* v_p_4075_, lean_object* v_as_4076_){
_start:
{
lean_object* v_res_4077_; 
v_res_4077_ = l_Array_takeWhile(v_00_u03b1_4074_, v_p_4075_, v_as_4076_);
lean_dec_ref(v_as_4076_);
return v_res_4077_;
}
}
static lean_object* _init_l_Array_eraseIdx___auto__1(void){
_start:
{
lean_object* v___x_4078_; 
v___x_4078_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_4078_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx___redArg(lean_object* v_xs_4079_, lean_object* v_i_4080_){
_start:
{
lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; uint8_t v___x_4084_; 
v___x_4081_ = lean_unsigned_to_nat(1u);
v___x_4082_ = lean_nat_add(v_i_4080_, v___x_4081_);
v___x_4083_ = lean_array_get_size(v_xs_4079_);
v___x_4084_ = lean_nat_dec_lt(v___x_4082_, v___x_4083_);
if (v___x_4084_ == 0)
{
lean_object* v___x_4085_; 
lean_dec(v___x_4082_);
lean_dec(v_i_4080_);
v___x_4085_ = lean_array_pop(v_xs_4079_);
return v___x_4085_;
}
else
{
lean_object* v_xs_x27_4086_; 
v_xs_x27_4086_ = lean_array_fswap(v_xs_4079_, v___x_4082_, v_i_4080_);
lean_dec(v_i_4080_);
v_xs_4079_ = v_xs_x27_4086_;
v_i_4080_ = v___x_4082_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx(lean_object* v_00_u03b1_4088_, lean_object* v_xs_4089_, lean_object* v_i_4090_, lean_object* v_h_4091_){
_start:
{
lean_object* v___x_4092_; 
v___x_4092_ = l_Array_eraseIdx___redArg(v_xs_4089_, v_i_4090_);
return v___x_4092_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds___redArg(lean_object* v_xs_4093_, lean_object* v_i_4094_){
_start:
{
lean_object* v___x_4095_; uint8_t v___x_4096_; 
v___x_4095_ = lean_array_get_size(v_xs_4093_);
v___x_4096_ = lean_nat_dec_lt(v_i_4094_, v___x_4095_);
if (v___x_4096_ == 0)
{
lean_dec(v_i_4094_);
return v_xs_4093_;
}
else
{
lean_object* v___x_4097_; 
v___x_4097_ = l_Array_eraseIdx___redArg(v_xs_4093_, v_i_4094_);
return v___x_4097_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds(lean_object* v_00_u03b1_4098_, lean_object* v_xs_4099_, lean_object* v_i_4100_){
_start:
{
lean_object* v___x_4101_; 
v___x_4101_ = l_Array_eraseIdxIfInBounds___redArg(v_xs_4099_, v_i_4100_);
return v___x_4101_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(lean_object* v_msg_4102_){
_start:
{
lean_object* v___x_4103_; lean_object* v___x_4104_; 
v___x_4103_ = lean_obj_once(&l_Array_instInhabited___closed__0, &l_Array_instInhabited___closed__0_once, _init_l_Array_instInhabited___closed__0);
v___x_4104_ = lean_panic_fn_borrowed(v___x_4103_, v_msg_4102_);
return v___x_4104_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0(lean_object* v_00_u03b1_4105_, lean_object* v_msg_4106_){
_start:
{
lean_object* v___x_4107_; 
v___x_4107_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v_msg_4106_);
return v___x_4107_;
}
}
static lean_object* _init_l_Array_eraseIdx_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; 
v___x_4110_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__1));
v___x_4111_ = lean_unsigned_to_nat(47u);
v___x_4112_ = lean_unsigned_to_nat(1874u);
v___x_4113_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__0));
v___x_4114_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_4115_ = l_mkPanicMessageWithDecl(v___x_4114_, v___x_4113_, v___x_4112_, v___x_4111_, v___x_4110_);
return v___x_4115_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21___redArg(lean_object* v_xs_4116_, lean_object* v_i_4117_){
_start:
{
lean_object* v___x_4118_; uint8_t v___x_4119_; 
v___x_4118_ = lean_array_get_size(v_xs_4116_);
v___x_4119_ = lean_nat_dec_lt(v_i_4117_, v___x_4118_);
if (v___x_4119_ == 0)
{
lean_object* v___x_4120_; lean_object* v___x_4121_; 
lean_dec(v_i_4117_);
lean_dec_ref(v_xs_4116_);
v___x_4120_ = lean_obj_once(&l_Array_eraseIdx_x21___redArg___closed__2, &l_Array_eraseIdx_x21___redArg___closed__2_once, _init_l_Array_eraseIdx_x21___redArg___closed__2);
v___x_4121_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v___x_4120_);
return v___x_4121_;
}
else
{
lean_object* v___x_4122_; 
v___x_4122_ = l_Array_eraseIdx___redArg(v_xs_4116_, v_i_4117_);
return v___x_4122_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21(lean_object* v_00_u03b1_4123_, lean_object* v_xs_4124_, lean_object* v_i_4125_){
_start:
{
lean_object* v___x_4126_; 
v___x_4126_ = l_Array_eraseIdx_x21___redArg(v_xs_4124_, v_i_4125_);
return v___x_4126_;
}
}
LEAN_EXPORT lean_object* l_Array_erase___redArg(lean_object* v_inst_4127_, lean_object* v_as_4128_, lean_object* v_a_4129_){
_start:
{
lean_object* v___x_4130_; 
v___x_4130_ = l_Array_finIdxOf_x3f___redArg(v_inst_4127_, v_as_4128_, v_a_4129_);
if (lean_obj_tag(v___x_4130_) == 0)
{
return v_as_4128_;
}
else
{
lean_object* v_val_4131_; lean_object* v___x_4132_; 
v_val_4131_ = lean_ctor_get(v___x_4130_, 0);
lean_inc(v_val_4131_);
lean_dec_ref_known(v___x_4130_, 1);
v___x_4132_ = l_Array_eraseIdx___redArg(v_as_4128_, v_val_4131_);
return v___x_4132_;
}
}
}
LEAN_EXPORT lean_object* l_Array_erase(lean_object* v_00_u03b1_4133_, lean_object* v_inst_4134_, lean_object* v_as_4135_, lean_object* v_a_4136_){
_start:
{
lean_object* v___x_4137_; 
v___x_4137_ = l_Array_erase___redArg(v_inst_4134_, v_as_4135_, v_a_4136_);
return v___x_4137_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseP___redArg(lean_object* v_as_4138_, lean_object* v_p_4139_){
_start:
{
lean_object* v___x_4140_; lean_object* v___x_4141_; 
v___x_4140_ = lean_unsigned_to_nat(0u);
v___x_4141_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_4139_, v_as_4138_, v___x_4140_);
if (lean_obj_tag(v___x_4141_) == 0)
{
return v_as_4138_;
}
else
{
lean_object* v_val_4142_; lean_object* v___x_4143_; 
v_val_4142_ = lean_ctor_get(v___x_4141_, 0);
lean_inc(v_val_4142_);
lean_dec_ref_known(v___x_4141_, 1);
v___x_4143_ = l_Array_eraseIdx___redArg(v_as_4138_, v_val_4142_);
return v___x_4143_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseP(lean_object* v_00_u03b1_4144_, lean_object* v_as_4145_, lean_object* v_p_4146_){
_start:
{
lean_object* v___x_4147_; 
v___x_4147_ = l_Array_eraseP___redArg(v_as_4145_, v_p_4146_);
return v___x_4147_;
}
}
static lean_object* _init_l_Array_insertIdx___auto__1(void){
_start:
{
lean_object* v___x_4148_; 
v___x_4148_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_4148_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(lean_object* v_i_4149_, lean_object* v_as_4150_, lean_object* v_j_4151_){
_start:
{
uint8_t v___x_4152_; 
v___x_4152_ = lean_nat_dec_lt(v_i_4149_, v_j_4151_);
if (v___x_4152_ == 0)
{
lean_dec(v_j_4151_);
return v_as_4150_;
}
else
{
lean_object* v___x_4153_; lean_object* v___x_4154_; lean_object* v_as_4155_; 
v___x_4153_ = lean_unsigned_to_nat(1u);
v___x_4154_ = lean_nat_sub(v_j_4151_, v___x_4153_);
v_as_4155_ = lean_array_fswap(v_as_4150_, v___x_4154_, v_j_4151_);
lean_dec(v_j_4151_);
v_as_4150_ = v_as_4155_;
v_j_4151_ = v___x_4154_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg___boxed(lean_object* v_i_4157_, lean_object* v_as_4158_, lean_object* v_j_4159_){
_start:
{
lean_object* v_res_4160_; 
v_res_4160_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4157_, v_as_4158_, v_j_4159_);
lean_dec(v_i_4157_);
return v_res_4160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_object* v_00_u03b1_4161_, lean_object* v_i_4162_, lean_object* v_as_4163_, lean_object* v_j_4164_){
_start:
{
lean_object* v___x_4165_; 
v___x_4165_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4162_, v_as_4163_, v_j_4164_);
return v___x_4165_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___boxed(lean_object* v_00_u03b1_4166_, lean_object* v_i_4167_, lean_object* v_as_4168_, lean_object* v_j_4169_){
_start:
{
lean_object* v_res_4170_; 
v_res_4170_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(v_00_u03b1_4166_, v_i_4167_, v_as_4168_, v_j_4169_);
lean_dec(v_i_4167_);
return v_res_4170_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg(lean_object* v_as_4171_, lean_object* v_i_4172_, lean_object* v_a_4173_){
_start:
{
lean_object* v_j_4174_; lean_object* v_as_4175_; lean_object* v___x_4176_; 
v_j_4174_ = lean_array_get_size(v_as_4171_);
v_as_4175_ = lean_array_push(v_as_4171_, v_a_4173_);
v___x_4176_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4172_, v_as_4175_, v_j_4174_);
return v___x_4176_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg___boxed(lean_object* v_as_4177_, lean_object* v_i_4178_, lean_object* v_a_4179_){
_start:
{
lean_object* v_res_4180_; 
v_res_4180_ = l_Array_insertIdx___redArg(v_as_4177_, v_i_4178_, v_a_4179_);
lean_dec(v_i_4178_);
return v_res_4180_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx(lean_object* v_00_u03b1_4181_, lean_object* v_as_4182_, lean_object* v_i_4183_, lean_object* v_a_4184_, lean_object* v_x_4185_){
_start:
{
lean_object* v_j_4186_; lean_object* v_as_4187_; lean_object* v___x_4188_; 
v_j_4186_ = lean_array_get_size(v_as_4182_);
v_as_4187_ = lean_array_push(v_as_4182_, v_a_4184_);
v___x_4188_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4183_, v_as_4187_, v_j_4186_);
return v___x_4188_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___boxed(lean_object* v_00_u03b1_4189_, lean_object* v_as_4190_, lean_object* v_i_4191_, lean_object* v_a_4192_, lean_object* v_x_4193_){
_start:
{
lean_object* v_res_4194_; 
v_res_4194_ = l_Array_insertIdx(v_00_u03b1_4189_, v_as_4190_, v_i_4191_, v_a_4192_, v_x_4193_);
lean_dec(v_i_4191_);
return v_res_4194_;
}
}
static lean_object* _init_l_Array_insertIdx_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; lean_object* v___x_4201_; 
v___x_4196_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__1));
v___x_4197_ = lean_unsigned_to_nat(7u);
v___x_4198_ = lean_unsigned_to_nat(1956u);
v___x_4199_ = ((lean_object*)(l_Array_insertIdx_x21___redArg___closed__0));
v___x_4200_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_4201_ = l_mkPanicMessageWithDecl(v___x_4200_, v___x_4199_, v___x_4198_, v___x_4197_, v___x_4196_);
return v___x_4201_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg(lean_object* v_as_4202_, lean_object* v_i_4203_, lean_object* v_a_4204_){
_start:
{
lean_object* v___x_4205_; uint8_t v___x_4206_; 
v___x_4205_ = lean_array_get_size(v_as_4202_);
v___x_4206_ = lean_nat_dec_le(v_i_4203_, v___x_4205_);
if (v___x_4206_ == 0)
{
lean_object* v___x_4207_; lean_object* v___x_4208_; 
lean_dec(v_a_4204_);
lean_dec_ref(v_as_4202_);
v___x_4207_ = lean_obj_once(&l_Array_insertIdx_x21___redArg___closed__1, &l_Array_insertIdx_x21___redArg___closed__1_once, _init_l_Array_insertIdx_x21___redArg___closed__1);
v___x_4208_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v___x_4207_);
return v___x_4208_;
}
else
{
lean_object* v_as_4209_; lean_object* v___x_4210_; 
v_as_4209_ = lean_array_push(v_as_4202_, v_a_4204_);
v___x_4210_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4203_, v_as_4209_, v___x_4205_);
return v___x_4210_;
}
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg___boxed(lean_object* v_as_4211_, lean_object* v_i_4212_, lean_object* v_a_4213_){
_start:
{
lean_object* v_res_4214_; 
v_res_4214_ = l_Array_insertIdx_x21___redArg(v_as_4211_, v_i_4212_, v_a_4213_);
lean_dec(v_i_4212_);
return v_res_4214_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21(lean_object* v_00_u03b1_4215_, lean_object* v_as_4216_, lean_object* v_i_4217_, lean_object* v_a_4218_){
_start:
{
lean_object* v___x_4219_; 
v___x_4219_ = l_Array_insertIdx_x21___redArg(v_as_4216_, v_i_4217_, v_a_4218_);
return v___x_4219_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___boxed(lean_object* v_00_u03b1_4220_, lean_object* v_as_4221_, lean_object* v_i_4222_, lean_object* v_a_4223_){
_start:
{
lean_object* v_res_4224_; 
v_res_4224_ = l_Array_insertIdx_x21(v_00_u03b1_4220_, v_as_4221_, v_i_4222_, v_a_4223_);
lean_dec(v_i_4222_);
return v_res_4224_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg(lean_object* v_as_4225_, lean_object* v_i_4226_, lean_object* v_a_4227_){
_start:
{
lean_object* v___x_4228_; uint8_t v___x_4229_; 
v___x_4228_ = lean_array_get_size(v_as_4225_);
v___x_4229_ = lean_nat_dec_le(v_i_4226_, v___x_4228_);
if (v___x_4229_ == 0)
{
lean_dec(v_a_4227_);
return v_as_4225_;
}
else
{
lean_object* v_as_4230_; lean_object* v___x_4231_; 
v_as_4230_ = lean_array_push(v_as_4225_, v_a_4227_);
v___x_4231_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4226_, v_as_4230_, v___x_4228_);
return v___x_4231_;
}
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg___boxed(lean_object* v_as_4232_, lean_object* v_i_4233_, lean_object* v_a_4234_){
_start:
{
lean_object* v_res_4235_; 
v_res_4235_ = l_Array_insertIdxIfInBounds___redArg(v_as_4232_, v_i_4233_, v_a_4234_);
lean_dec(v_i_4233_);
return v_res_4235_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds(lean_object* v_00_u03b1_4236_, lean_object* v_as_4237_, lean_object* v_i_4238_, lean_object* v_a_4239_){
_start:
{
lean_object* v___x_4240_; 
v___x_4240_ = l_Array_insertIdxIfInBounds___redArg(v_as_4237_, v_i_4238_, v_a_4239_);
return v___x_4240_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___boxed(lean_object* v_00_u03b1_4241_, lean_object* v_as_4242_, lean_object* v_i_4243_, lean_object* v_a_4244_){
_start:
{
lean_object* v_res_4245_; 
v_res_4245_ = l_Array_insertIdxIfInBounds(v_00_u03b1_4241_, v_as_4242_, v_i_4243_, v_a_4244_);
lean_dec(v_i_4243_);
return v_res_4245_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux___redArg(lean_object* v_inst_4246_, lean_object* v_as_4247_, lean_object* v_bs_4248_, lean_object* v_i_4249_){
_start:
{
lean_object* v___x_4250_; uint8_t v___x_4251_; 
v___x_4250_ = lean_array_get_size(v_as_4247_);
v___x_4251_ = lean_nat_dec_lt(v_i_4249_, v___x_4250_);
if (v___x_4251_ == 0)
{
uint8_t v___x_4252_; 
lean_dec(v_i_4249_);
lean_dec_ref(v_inst_4246_);
v___x_4252_ = 1;
return v___x_4252_;
}
else
{
lean_object* v_a_4253_; lean_object* v_b_4254_; lean_object* v___x_4255_; uint8_t v___x_4256_; 
v_a_4253_ = lean_array_fget_borrowed(v_as_4247_, v_i_4249_);
v_b_4254_ = lean_array_fget_borrowed(v_bs_4248_, v_i_4249_);
lean_inc_ref(v_inst_4246_);
lean_inc(v_b_4254_);
lean_inc(v_a_4253_);
v___x_4255_ = lean_apply_2(v_inst_4246_, v_a_4253_, v_b_4254_);
v___x_4256_ = lean_unbox(v___x_4255_);
if (v___x_4256_ == 0)
{
uint8_t v___x_4257_; 
lean_dec(v_i_4249_);
lean_dec_ref(v_inst_4246_);
v___x_4257_ = lean_unbox(v___x_4255_);
return v___x_4257_;
}
else
{
lean_object* v___x_4258_; lean_object* v___x_4259_; 
v___x_4258_ = lean_unsigned_to_nat(1u);
v___x_4259_ = lean_nat_add(v_i_4249_, v___x_4258_);
lean_dec(v_i_4249_);
v_i_4249_ = v___x_4259_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___redArg___boxed(lean_object* v_inst_4261_, lean_object* v_as_4262_, lean_object* v_bs_4263_, lean_object* v_i_4264_){
_start:
{
uint8_t v_res_4265_; lean_object* v_r_4266_; 
v_res_4265_ = l_Array_isPrefixOfAux___redArg(v_inst_4261_, v_as_4262_, v_bs_4263_, v_i_4264_);
lean_dec_ref(v_bs_4263_);
lean_dec_ref(v_as_4262_);
v_r_4266_ = lean_box(v_res_4265_);
return v_r_4266_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux(lean_object* v_00_u03b1_4267_, lean_object* v_inst_4268_, lean_object* v_as_4269_, lean_object* v_bs_4270_, lean_object* v_hle_4271_, lean_object* v_i_4272_){
_start:
{
uint8_t v___x_4273_; 
v___x_4273_ = l_Array_isPrefixOfAux___redArg(v_inst_4268_, v_as_4269_, v_bs_4270_, v_i_4272_);
return v___x_4273_;
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___boxed(lean_object* v_00_u03b1_4274_, lean_object* v_inst_4275_, lean_object* v_as_4276_, lean_object* v_bs_4277_, lean_object* v_hle_4278_, lean_object* v_i_4279_){
_start:
{
uint8_t v_res_4280_; lean_object* v_r_4281_; 
v_res_4280_ = l_Array_isPrefixOfAux(v_00_u03b1_4274_, v_inst_4275_, v_as_4276_, v_bs_4277_, v_hle_4278_, v_i_4279_);
lean_dec_ref(v_bs_4277_);
lean_dec_ref(v_as_4276_);
v_r_4281_ = lean_box(v_res_4280_);
return v_r_4281_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOf___redArg(lean_object* v_inst_4282_, lean_object* v_as_4283_, lean_object* v_bs_4284_){
_start:
{
lean_object* v___x_4285_; lean_object* v___x_4286_; uint8_t v___x_4287_; 
v___x_4285_ = lean_array_get_size(v_as_4283_);
v___x_4286_ = lean_array_get_size(v_bs_4284_);
v___x_4287_ = lean_nat_dec_le(v___x_4285_, v___x_4286_);
if (v___x_4287_ == 0)
{
lean_dec_ref(v_inst_4282_);
return v___x_4287_;
}
else
{
lean_object* v___x_4288_; uint8_t v___x_4289_; 
v___x_4288_ = lean_unsigned_to_nat(0u);
v___x_4289_ = l_Array_isPrefixOfAux___redArg(v_inst_4282_, v_as_4283_, v_bs_4284_, v___x_4288_);
return v___x_4289_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOf___redArg___boxed(lean_object* v_inst_4290_, lean_object* v_as_4291_, lean_object* v_bs_4292_){
_start:
{
uint8_t v_res_4293_; lean_object* v_r_4294_; 
v_res_4293_ = l_Array_isPrefixOf___redArg(v_inst_4290_, v_as_4291_, v_bs_4292_);
lean_dec_ref(v_bs_4292_);
lean_dec_ref(v_as_4291_);
v_r_4294_ = lean_box(v_res_4293_);
return v_r_4294_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOf(lean_object* v_00_u03b1_4295_, lean_object* v_inst_4296_, lean_object* v_as_4297_, lean_object* v_bs_4298_){
_start:
{
uint8_t v___x_4299_; 
v___x_4299_ = l_Array_isPrefixOf___redArg(v_inst_4296_, v_as_4297_, v_bs_4298_);
return v___x_4299_;
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOf___boxed(lean_object* v_00_u03b1_4300_, lean_object* v_inst_4301_, lean_object* v_as_4302_, lean_object* v_bs_4303_){
_start:
{
uint8_t v_res_4304_; lean_object* v_r_4305_; 
v_res_4304_ = l_Array_isPrefixOf(v_00_u03b1_4300_, v_inst_4301_, v_as_4302_, v_bs_4303_);
lean_dec_ref(v_bs_4303_);
lean_dec_ref(v_as_4302_);
v_r_4305_ = lean_box(v_res_4304_);
return v_r_4305_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0___boxed(lean_object* v_i_4306_, lean_object* v_cs_4307_, lean_object* v_inst_4308_, lean_object* v_as_4309_, lean_object* v_bs_4310_, lean_object* v_f_4311_, lean_object* v_____do__lift_4312_){
_start:
{
lean_object* v_res_4313_; 
v_res_4313_ = l_Array_zipWithMAux___redArg___lam__0(v_i_4306_, v_cs_4307_, v_inst_4308_, v_as_4309_, v_bs_4310_, v_f_4311_, v_____do__lift_4312_);
lean_dec(v_i_4306_);
return v_res_4313_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg(lean_object* v_inst_4314_, lean_object* v_as_4315_, lean_object* v_bs_4316_, lean_object* v_f_4317_, lean_object* v_i_4318_, lean_object* v_cs_4319_){
_start:
{
lean_object* v_toApplicative_4320_; lean_object* v_toBind_4321_; lean_object* v_toPure_4322_; lean_object* v___x_4323_; uint8_t v___x_4324_; 
v_toApplicative_4320_ = lean_ctor_get(v_inst_4314_, 0);
v_toBind_4321_ = lean_ctor_get(v_inst_4314_, 1);
lean_inc(v_toBind_4321_);
v_toPure_4322_ = lean_ctor_get(v_toApplicative_4320_, 1);
v___x_4323_ = lean_array_get_size(v_as_4315_);
v___x_4324_ = lean_nat_dec_lt(v_i_4318_, v___x_4323_);
if (v___x_4324_ == 0)
{
lean_object* v___x_4325_; 
lean_inc(v_toPure_4322_);
lean_dec(v_toBind_4321_);
lean_dec(v_i_4318_);
lean_dec(v_f_4317_);
lean_dec_ref(v_bs_4316_);
lean_dec_ref(v_as_4315_);
lean_dec_ref(v_inst_4314_);
v___x_4325_ = lean_apply_2(v_toPure_4322_, lean_box(0), v_cs_4319_);
return v___x_4325_;
}
else
{
lean_object* v___x_4326_; uint8_t v___x_4327_; 
v___x_4326_ = lean_array_get_size(v_bs_4316_);
v___x_4327_ = lean_nat_dec_lt(v_i_4318_, v___x_4326_);
if (v___x_4327_ == 0)
{
lean_object* v___x_4328_; 
lean_inc(v_toPure_4322_);
lean_dec(v_toBind_4321_);
lean_dec(v_i_4318_);
lean_dec(v_f_4317_);
lean_dec_ref(v_bs_4316_);
lean_dec_ref(v_as_4315_);
lean_dec_ref(v_inst_4314_);
v___x_4328_ = lean_apply_2(v_toPure_4322_, lean_box(0), v_cs_4319_);
return v___x_4328_;
}
else
{
lean_object* v___f_4329_; lean_object* v_a_4330_; lean_object* v_b_4331_; lean_object* v___x_4332_; lean_object* v___x_4333_; 
lean_inc(v_f_4317_);
lean_inc_ref(v_bs_4316_);
lean_inc_ref(v_as_4315_);
lean_inc(v_i_4318_);
v___f_4329_ = lean_alloc_closure((void*)(l_Array_zipWithMAux___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_4329_, 0, v_i_4318_);
lean_closure_set(v___f_4329_, 1, v_cs_4319_);
lean_closure_set(v___f_4329_, 2, v_inst_4314_);
lean_closure_set(v___f_4329_, 3, v_as_4315_);
lean_closure_set(v___f_4329_, 4, v_bs_4316_);
lean_closure_set(v___f_4329_, 5, v_f_4317_);
v_a_4330_ = lean_array_fget(v_as_4315_, v_i_4318_);
lean_dec_ref(v_as_4315_);
v_b_4331_ = lean_array_fget(v_bs_4316_, v_i_4318_);
lean_dec(v_i_4318_);
lean_dec_ref(v_bs_4316_);
v___x_4332_ = lean_apply_2(v_f_4317_, v_a_4330_, v_b_4331_);
v___x_4333_ = lean_apply_4(v_toBind_4321_, lean_box(0), lean_box(0), v___x_4332_, v___f_4329_);
return v___x_4333_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0(lean_object* v_i_4334_, lean_object* v_cs_4335_, lean_object* v_inst_4336_, lean_object* v_as_4337_, lean_object* v_bs_4338_, lean_object* v_f_4339_, lean_object* v_____do__lift_4340_){
_start:
{
lean_object* v___x_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; 
v___x_4341_ = lean_unsigned_to_nat(1u);
v___x_4342_ = lean_nat_add(v_i_4334_, v___x_4341_);
v___x_4343_ = lean_array_push(v_cs_4335_, v_____do__lift_4340_);
v___x_4344_ = l_Array_zipWithMAux___redArg(v_inst_4336_, v_as_4337_, v_bs_4338_, v_f_4339_, v___x_4342_, v___x_4343_);
return v___x_4344_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux(lean_object* v_00_u03b1_4345_, lean_object* v_00_u03b2_4346_, lean_object* v_00_u03b3_4347_, lean_object* v_m_4348_, lean_object* v_inst_4349_, lean_object* v_as_4350_, lean_object* v_bs_4351_, lean_object* v_f_4352_, lean_object* v_i_4353_, lean_object* v_cs_4354_){
_start:
{
lean_object* v___x_4355_; 
v___x_4355_ = l_Array_zipWithMAux___redArg(v_inst_4349_, v_as_4350_, v_bs_4351_, v_f_4352_, v_i_4353_, v_cs_4354_);
return v___x_4355_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWith___redArg(lean_object* v_f_4356_, lean_object* v_as_4357_, lean_object* v_bs_4358_){
_start:
{
lean_object* v___f_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; 
v___f_4359_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4359_, 0, v_f_4356_);
v___x_4360_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4361_ = lean_unsigned_to_nat(0u);
v___x_4362_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4363_ = l_Array_zipWithMAux___redArg(v___x_4360_, v_as_4357_, v_bs_4358_, v___f_4359_, v___x_4361_, v___x_4362_);
return v___x_4363_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWith(lean_object* v_00_u03b1_4364_, lean_object* v_00_u03b2_4365_, lean_object* v_00_u03b3_4366_, lean_object* v_f_4367_, lean_object* v_as_4368_, lean_object* v_bs_4369_){
_start:
{
lean_object* v___f_4370_; lean_object* v___x_4371_; lean_object* v___x_4372_; lean_object* v___x_4373_; lean_object* v___x_4374_; 
v___f_4370_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4370_, 0, v_f_4367_);
v___x_4371_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4372_ = lean_unsigned_to_nat(0u);
v___x_4373_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4374_ = l_Array_zipWithMAux___redArg(v___x_4371_, v_as_4368_, v_bs_4369_, v___f_4370_, v___x_4372_, v___x_4373_);
return v___x_4374_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(lean_object* v_as_4375_, lean_object* v_bs_4376_, lean_object* v_i_4377_, lean_object* v_cs_4378_){
_start:
{
lean_object* v___x_4379_; uint8_t v___x_4380_; 
v___x_4379_ = lean_array_get_size(v_as_4375_);
v___x_4380_ = lean_nat_dec_lt(v_i_4377_, v___x_4379_);
if (v___x_4380_ == 0)
{
lean_dec(v_i_4377_);
return v_cs_4378_;
}
else
{
lean_object* v___x_4381_; uint8_t v___x_4382_; 
v___x_4381_ = lean_array_get_size(v_bs_4376_);
v___x_4382_ = lean_nat_dec_lt(v_i_4377_, v___x_4381_);
if (v___x_4382_ == 0)
{
lean_dec(v_i_4377_);
return v_cs_4378_;
}
else
{
lean_object* v_a_4383_; lean_object* v_b_4384_; lean_object* v___x_4385_; lean_object* v___x_4386_; lean_object* v___x_4387_; lean_object* v___x_4388_; 
v_a_4383_ = lean_array_fget_borrowed(v_as_4375_, v_i_4377_);
v_b_4384_ = lean_array_fget_borrowed(v_bs_4376_, v_i_4377_);
lean_inc(v_b_4384_);
lean_inc(v_a_4383_);
v___x_4385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4385_, 0, v_a_4383_);
lean_ctor_set(v___x_4385_, 1, v_b_4384_);
v___x_4386_ = lean_unsigned_to_nat(1u);
v___x_4387_ = lean_nat_add(v_i_4377_, v___x_4386_);
lean_dec(v_i_4377_);
v___x_4388_ = lean_array_push(v_cs_4378_, v___x_4385_);
v_i_4377_ = v___x_4387_;
v_cs_4378_ = v___x_4388_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg___boxed(lean_object* v_as_4390_, lean_object* v_bs_4391_, lean_object* v_i_4392_, lean_object* v_cs_4393_){
_start:
{
lean_object* v_res_4394_; 
v_res_4394_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4390_, v_bs_4391_, v_i_4392_, v_cs_4393_);
lean_dec_ref(v_bs_4391_);
lean_dec_ref(v_as_4390_);
return v_res_4394_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___redArg(lean_object* v_as_4397_, lean_object* v_bs_4398_){
_start:
{
lean_object* v___x_4399_; lean_object* v___x_4400_; lean_object* v___x_4401_; 
v___x_4399_ = lean_unsigned_to_nat(0u);
v___x_4400_ = ((lean_object*)(l_Array_zip___redArg___closed__0));
v___x_4401_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4397_, v_bs_4398_, v___x_4399_, v___x_4400_);
return v___x_4401_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___redArg___boxed(lean_object* v_as_4402_, lean_object* v_bs_4403_){
_start:
{
lean_object* v_res_4404_; 
v_res_4404_ = l_Array_zip___redArg(v_as_4402_, v_bs_4403_);
lean_dec_ref(v_bs_4403_);
lean_dec_ref(v_as_4402_);
return v_res_4404_;
}
}
LEAN_EXPORT lean_object* l_Array_zip(lean_object* v_00_u03b1_4405_, lean_object* v_00_u03b2_4406_, lean_object* v_as_4407_, lean_object* v_bs_4408_){
_start:
{
lean_object* v___x_4409_; 
v___x_4409_ = l_Array_zip___redArg(v_as_4407_, v_bs_4408_);
return v___x_4409_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___boxed(lean_object* v_00_u03b1_4410_, lean_object* v_00_u03b2_4411_, lean_object* v_as_4412_, lean_object* v_bs_4413_){
_start:
{
lean_object* v_res_4414_; 
v_res_4414_ = l_Array_zip(v_00_u03b1_4410_, v_00_u03b2_4411_, v_as_4412_, v_bs_4413_);
lean_dec_ref(v_bs_4413_);
lean_dec_ref(v_as_4412_);
return v_res_4414_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0(lean_object* v_00_u03b1_4415_, lean_object* v_00_u03b2_4416_, lean_object* v_as_4417_, lean_object* v_bs_4418_, lean_object* v_i_4419_, lean_object* v_cs_4420_){
_start:
{
lean_object* v___x_4421_; 
v___x_4421_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4417_, v_bs_4418_, v_i_4419_, v_cs_4420_);
return v___x_4421_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___boxed(lean_object* v_00_u03b1_4422_, lean_object* v_00_u03b2_4423_, lean_object* v_as_4424_, lean_object* v_bs_4425_, lean_object* v_i_4426_, lean_object* v_cs_4427_){
_start:
{
lean_object* v_res_4428_; 
v_res_4428_ = l_Array_zipWithMAux___at___00Array_zip_spec__0(v_00_u03b1_4422_, v_00_u03b2_4423_, v_as_4424_, v_bs_4425_, v_i_4426_, v_cs_4427_);
lean_dec_ref(v_bs_4425_);
lean_dec_ref(v_as_4424_);
return v_res_4428_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(lean_object* v_f_4429_, lean_object* v_as_4430_, lean_object* v_bs_4431_, lean_object* v_i_4432_, lean_object* v_cs_4433_){
_start:
{
lean_object* v___y_4435_; lean_object* v___y_4436_; lean_object* v___y_4443_; lean_object* v___y_4450_; lean_object* v___x_4457_; lean_object* v___x_4458_; uint8_t v___x_4459_; 
v___x_4457_ = lean_array_get_size(v_as_4430_);
v___x_4458_ = lean_array_get_size(v_bs_4431_);
v___x_4459_ = lean_nat_dec_le(v___x_4457_, v___x_4458_);
if (v___x_4459_ == 0)
{
v___y_4450_ = v___x_4457_;
goto v___jp_4449_;
}
else
{
v___y_4450_ = v___x_4458_;
goto v___jp_4449_;
}
v___jp_4434_:
{
lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; 
v___x_4437_ = lean_unsigned_to_nat(1u);
v___x_4438_ = lean_nat_add(v_i_4432_, v___x_4437_);
lean_dec(v_i_4432_);
lean_inc(v_f_4429_);
v___x_4439_ = lean_apply_2(v_f_4429_, v___y_4435_, v___y_4436_);
v___x_4440_ = lean_array_push(v_cs_4433_, v___x_4439_);
v_i_4432_ = v___x_4438_;
v_cs_4433_ = v___x_4440_;
goto _start;
}
v___jp_4442_:
{
lean_object* v___x_4444_; uint8_t v___x_4445_; 
v___x_4444_ = lean_array_get_size(v_bs_4431_);
v___x_4445_ = lean_nat_dec_lt(v_i_4432_, v___x_4444_);
if (v___x_4445_ == 0)
{
lean_object* v___x_4446_; 
v___x_4446_ = lean_box(0);
v___y_4435_ = v___y_4443_;
v___y_4436_ = v___x_4446_;
goto v___jp_4434_;
}
else
{
lean_object* v___x_4447_; lean_object* v___x_4448_; 
v___x_4447_ = lean_array_fget_borrowed(v_bs_4431_, v_i_4432_);
lean_inc(v___x_4447_);
v___x_4448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4448_, 0, v___x_4447_);
v___y_4435_ = v___y_4443_;
v___y_4436_ = v___x_4448_;
goto v___jp_4434_;
}
}
v___jp_4449_:
{
uint8_t v___x_4451_; 
v___x_4451_ = lean_nat_dec_lt(v_i_4432_, v___y_4450_);
lean_dec(v___y_4450_);
if (v___x_4451_ == 0)
{
lean_dec(v_i_4432_);
lean_dec(v_f_4429_);
return v_cs_4433_;
}
else
{
lean_object* v___x_4452_; uint8_t v___x_4453_; 
v___x_4452_ = lean_array_get_size(v_as_4430_);
v___x_4453_ = lean_nat_dec_lt(v_i_4432_, v___x_4452_);
if (v___x_4453_ == 0)
{
lean_object* v___x_4454_; 
v___x_4454_ = lean_box(0);
v___y_4443_ = v___x_4454_;
goto v___jp_4442_;
}
else
{
lean_object* v___x_4455_; lean_object* v___x_4456_; 
v___x_4455_ = lean_array_fget_borrowed(v_as_4430_, v_i_4432_);
lean_inc(v___x_4455_);
v___x_4456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4456_, 0, v___x_4455_);
v___y_4443_ = v___x_4456_;
goto v___jp_4442_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg___boxed(lean_object* v_f_4460_, lean_object* v_as_4461_, lean_object* v_bs_4462_, lean_object* v_i_4463_, lean_object* v_cs_4464_){
_start:
{
lean_object* v_res_4465_; 
v_res_4465_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4460_, v_as_4461_, v_bs_4462_, v_i_4463_, v_cs_4464_);
lean_dec_ref(v_bs_4462_);
lean_dec_ref(v_as_4461_);
return v_res_4465_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go(lean_object* v_00_u03b1_4466_, lean_object* v_00_u03b2_4467_, lean_object* v_00_u03b3_4468_, lean_object* v_f_4469_, lean_object* v_as_4470_, lean_object* v_bs_4471_, lean_object* v_i_4472_, lean_object* v_cs_4473_){
_start:
{
lean_object* v___x_4474_; 
v___x_4474_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4469_, v_as_4470_, v_bs_4471_, v_i_4472_, v_cs_4473_);
return v___x_4474_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___boxed(lean_object* v_00_u03b1_4475_, lean_object* v_00_u03b2_4476_, lean_object* v_00_u03b3_4477_, lean_object* v_f_4478_, lean_object* v_as_4479_, lean_object* v_bs_4480_, lean_object* v_i_4481_, lean_object* v_cs_4482_){
_start:
{
lean_object* v_res_4483_; 
v_res_4483_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go(v_00_u03b1_4475_, v_00_u03b2_4476_, v_00_u03b3_4477_, v_f_4478_, v_as_4479_, v_bs_4480_, v_i_4481_, v_cs_4482_);
lean_dec_ref(v_bs_4480_);
lean_dec_ref(v_as_4479_);
return v_res_4483_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg(lean_object* v_f_4484_, lean_object* v_as_4485_, lean_object* v_bs_4486_){
_start:
{
lean_object* v___x_4487_; lean_object* v___x_4488_; lean_object* v___x_4489_; 
v___x_4487_ = lean_unsigned_to_nat(0u);
v___x_4488_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4489_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4484_, v_as_4485_, v_bs_4486_, v___x_4487_, v___x_4488_);
return v___x_4489_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg___boxed(lean_object* v_f_4490_, lean_object* v_as_4491_, lean_object* v_bs_4492_){
_start:
{
lean_object* v_res_4493_; 
v_res_4493_ = l_Array_zipWithAll___redArg(v_f_4490_, v_as_4491_, v_bs_4492_);
lean_dec_ref(v_bs_4492_);
lean_dec_ref(v_as_4491_);
return v_res_4493_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll(lean_object* v_00_u03b1_4494_, lean_object* v_00_u03b2_4495_, lean_object* v_00_u03b3_4496_, lean_object* v_f_4497_, lean_object* v_as_4498_, lean_object* v_bs_4499_){
_start:
{
lean_object* v___x_4500_; 
v___x_4500_ = l_Array_zipWithAll___redArg(v_f_4497_, v_as_4498_, v_bs_4499_);
return v___x_4500_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___boxed(lean_object* v_00_u03b1_4501_, lean_object* v_00_u03b2_4502_, lean_object* v_00_u03b3_4503_, lean_object* v_f_4504_, lean_object* v_as_4505_, lean_object* v_bs_4506_){
_start:
{
lean_object* v_res_4507_; 
v_res_4507_ = l_Array_zipWithAll(v_00_u03b1_4501_, v_00_u03b2_4502_, v_00_u03b3_4503_, v_f_4504_, v_as_4505_, v_bs_4506_);
lean_dec_ref(v_bs_4506_);
lean_dec_ref(v_as_4505_);
return v_res_4507_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithM___redArg(lean_object* v_inst_4508_, lean_object* v_f_4509_, lean_object* v_as_4510_, lean_object* v_bs_4511_){
_start:
{
lean_object* v___x_4512_; lean_object* v___x_4513_; lean_object* v___x_4514_; 
v___x_4512_ = lean_unsigned_to_nat(0u);
v___x_4513_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4514_ = l_Array_zipWithMAux___redArg(v_inst_4508_, v_as_4510_, v_bs_4511_, v_f_4509_, v___x_4512_, v___x_4513_);
return v___x_4514_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithM(lean_object* v_00_u03b1_4515_, lean_object* v_00_u03b2_4516_, lean_object* v_00_u03b3_4517_, lean_object* v_m_4518_, lean_object* v_inst_4519_, lean_object* v_f_4520_, lean_object* v_as_4521_, lean_object* v_bs_4522_){
_start:
{
lean_object* v___x_4523_; lean_object* v___x_4524_; lean_object* v___x_4525_; 
v___x_4523_ = lean_unsigned_to_nat(0u);
v___x_4524_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4525_ = l_Array_zipWithMAux___redArg(v_inst_4519_, v_as_4521_, v_bs_4522_, v_f_4520_, v___x_4523_, v___x_4524_);
return v___x_4525_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(lean_object* v_as_4526_, size_t v_i_4527_, size_t v_stop_4528_, lean_object* v_b_4529_){
_start:
{
uint8_t v___x_4530_; 
v___x_4530_ = lean_usize_dec_eq(v_i_4527_, v_stop_4528_);
if (v___x_4530_ == 0)
{
lean_object* v_fst_4531_; lean_object* v_snd_4532_; lean_object* v___x_4533_; lean_object* v_fst_4534_; lean_object* v_snd_4535_; lean_object* v___x_4537_; uint8_t v_isShared_4538_; uint8_t v_isSharedCheck_4547_; 
v_fst_4531_ = lean_ctor_get(v_b_4529_, 0);
lean_inc(v_fst_4531_);
v_snd_4532_ = lean_ctor_get(v_b_4529_, 1);
lean_inc(v_snd_4532_);
lean_dec_ref(v_b_4529_);
v___x_4533_ = lean_array_uget(v_as_4526_, v_i_4527_);
v_fst_4534_ = lean_ctor_get(v___x_4533_, 0);
v_snd_4535_ = lean_ctor_get(v___x_4533_, 1);
v_isSharedCheck_4547_ = !lean_is_exclusive(v___x_4533_);
if (v_isSharedCheck_4547_ == 0)
{
v___x_4537_ = v___x_4533_;
v_isShared_4538_ = v_isSharedCheck_4547_;
goto v_resetjp_4536_;
}
else
{
lean_inc(v_snd_4535_);
lean_inc(v_fst_4534_);
lean_dec(v___x_4533_);
v___x_4537_ = lean_box(0);
v_isShared_4538_ = v_isSharedCheck_4547_;
goto v_resetjp_4536_;
}
v_resetjp_4536_:
{
lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4542_; 
v___x_4539_ = lean_array_push(v_fst_4531_, v_fst_4534_);
v___x_4540_ = lean_array_push(v_snd_4532_, v_snd_4535_);
if (v_isShared_4538_ == 0)
{
lean_ctor_set(v___x_4537_, 1, v___x_4540_);
lean_ctor_set(v___x_4537_, 0, v___x_4539_);
v___x_4542_ = v___x_4537_;
goto v_reusejp_4541_;
}
else
{
lean_object* v_reuseFailAlloc_4546_; 
v_reuseFailAlloc_4546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4546_, 0, v___x_4539_);
lean_ctor_set(v_reuseFailAlloc_4546_, 1, v___x_4540_);
v___x_4542_ = v_reuseFailAlloc_4546_;
goto v_reusejp_4541_;
}
v_reusejp_4541_:
{
size_t v___x_4543_; size_t v___x_4544_; 
v___x_4543_ = ((size_t)1ULL);
v___x_4544_ = lean_usize_add(v_i_4527_, v___x_4543_);
v_i_4527_ = v___x_4544_;
v_b_4529_ = v___x_4542_;
goto _start;
}
}
}
else
{
return v_b_4529_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg___boxed(lean_object* v_as_4548_, lean_object* v_i_4549_, lean_object* v_stop_4550_, lean_object* v_b_4551_){
_start:
{
size_t v_i_boxed_4552_; size_t v_stop_boxed_4553_; lean_object* v_res_4554_; 
v_i_boxed_4552_ = lean_unbox_usize(v_i_4549_);
lean_dec(v_i_4549_);
v_stop_boxed_4553_ = lean_unbox_usize(v_stop_4550_);
lean_dec(v_stop_4550_);
v_res_4554_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4548_, v_i_boxed_4552_, v_stop_boxed_4553_, v_b_4551_);
lean_dec_ref(v_as_4548_);
return v_res_4554_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip___redArg(lean_object* v_as_4555_){
_start:
{
lean_object* v___x_4556_; lean_object* v___x_4557_; lean_object* v___x_4558_; uint8_t v___x_4559_; 
v___x_4556_ = lean_unsigned_to_nat(0u);
v___x_4557_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v___x_4558_ = lean_array_get_size(v_as_4555_);
v___x_4559_ = lean_nat_dec_lt(v___x_4556_, v___x_4558_);
if (v___x_4559_ == 0)
{
return v___x_4557_;
}
else
{
size_t v___x_4560_; size_t v___x_4561_; lean_object* v___x_4562_; 
v___x_4560_ = ((size_t)0ULL);
v___x_4561_ = lean_usize_of_nat(v___x_4558_);
v___x_4562_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4555_, v___x_4560_, v___x_4561_, v___x_4557_);
return v___x_4562_;
}
}
}
LEAN_EXPORT lean_object* l_Array_unzip___redArg___boxed(lean_object* v_as_4563_){
_start:
{
lean_object* v_res_4564_; 
v_res_4564_ = l_Array_unzip___redArg(v_as_4563_);
lean_dec_ref(v_as_4563_);
return v_res_4564_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip(lean_object* v_00_u03b1_4565_, lean_object* v_00_u03b2_4566_, lean_object* v_as_4567_){
_start:
{
lean_object* v___x_4568_; 
v___x_4568_ = l_Array_unzip___redArg(v_as_4567_);
return v___x_4568_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip___boxed(lean_object* v_00_u03b1_4569_, lean_object* v_00_u03b2_4570_, lean_object* v_as_4571_){
_start:
{
lean_object* v_res_4572_; 
v_res_4572_ = l_Array_unzip(v_00_u03b1_4569_, v_00_u03b2_4570_, v_as_4571_);
lean_dec_ref(v_as_4571_);
return v_res_4572_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0(lean_object* v_00_u03b1_4573_, lean_object* v_00_u03b2_4574_, lean_object* v_as_4575_, size_t v_i_4576_, size_t v_stop_4577_, lean_object* v_b_4578_){
_start:
{
lean_object* v___x_4579_; 
v___x_4579_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4575_, v_i_4576_, v_stop_4577_, v_b_4578_);
return v___x_4579_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___boxed(lean_object* v_00_u03b1_4580_, lean_object* v_00_u03b2_4581_, lean_object* v_as_4582_, lean_object* v_i_4583_, lean_object* v_stop_4584_, lean_object* v_b_4585_){
_start:
{
size_t v_i_boxed_4586_; size_t v_stop_boxed_4587_; lean_object* v_res_4588_; 
v_i_boxed_4586_ = lean_unbox_usize(v_i_4583_);
lean_dec(v_i_4583_);
v_stop_boxed_4587_ = lean_unbox_usize(v_stop_4584_);
lean_dec(v_stop_4584_);
v_res_4588_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0(v_00_u03b1_4580_, v_00_u03b2_4581_, v_as_4582_, v_i_boxed_4586_, v_stop_boxed_4587_, v_b_4585_);
lean_dec_ref(v_as_4582_);
return v_res_4588_;
}
}
LEAN_EXPORT lean_object* l_Array_replace___redArg(lean_object* v_inst_4589_, lean_object* v_xs_4590_, lean_object* v_a_4591_, lean_object* v_b_4592_){
_start:
{
lean_object* v___x_4593_; 
v___x_4593_ = l_Array_finIdxOf_x3f___redArg(v_inst_4589_, v_xs_4590_, v_a_4591_);
if (lean_obj_tag(v___x_4593_) == 0)
{
lean_dec(v_b_4592_);
return v_xs_4590_;
}
else
{
lean_object* v_val_4594_; lean_object* v___x_4595_; 
v_val_4594_ = lean_ctor_get(v___x_4593_, 0);
lean_inc(v_val_4594_);
lean_dec_ref_known(v___x_4593_, 1);
v___x_4595_ = lean_array_fset(v_xs_4590_, v_val_4594_, v_b_4592_);
lean_dec(v_val_4594_);
return v___x_4595_;
}
}
}
LEAN_EXPORT lean_object* l_Array_replace(lean_object* v_00_u03b1_4596_, lean_object* v_inst_4597_, lean_object* v_xs_4598_, lean_object* v_a_4599_, lean_object* v_b_4600_){
_start:
{
lean_object* v___x_4601_; 
v___x_4601_ = l_Array_replace___redArg(v_inst_4597_, v_xs_4598_, v_a_4599_, v_b_4600_);
return v___x_4601_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT___redArg(){
_start:
{
lean_object* v___x_4603_; 
v___x_4603_ = lean_box(0);
return v___x_4603_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT___redArg___boxed(lean_object* v___dummy_4604_){
_start:
{
lean_object* v_res_4605_; 
v_res_4605_ = l_Array_instLT___redArg();
return v_res_4605_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT(lean_object* v_00_u03b1_4606_, lean_object* v_inst_4607_){
_start:
{
lean_object* v___x_4608_; 
v___x_4608_ = lean_box(0);
return v___x_4608_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE___redArg(){
_start:
{
lean_object* v___x_4610_; 
v___x_4610_ = lean_box(0);
return v___x_4610_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE___redArg___boxed(lean_object* v___dummy_4611_){
_start:
{
lean_object* v_res_4612_; 
v_res_4612_ = l_Array_instLE___redArg();
return v_res_4612_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE(lean_object* v_00_u03b1_4613_, lean_object* v_inst_4614_){
_start:
{
lean_object* v___x_4615_; 
v___x_4615_ = lean_box(0);
return v___x_4615_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___redArg(lean_object* v_n_4616_, lean_object* v_a_4617_, lean_object* v_xs_4618_){
_start:
{
lean_object* v___x_4619_; lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; 
v___x_4619_ = lean_array_get_size(v_xs_4618_);
v___x_4620_ = lean_nat_sub(v_n_4616_, v___x_4619_);
v___x_4621_ = lean_mk_array(v___x_4620_, v_a_4617_);
v___x_4622_ = l_Array_append___redArg(v___x_4621_, v_xs_4618_);
return v___x_4622_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___redArg___boxed(lean_object* v_n_4623_, lean_object* v_a_4624_, lean_object* v_xs_4625_){
_start:
{
lean_object* v_res_4626_; 
v_res_4626_ = l_Array_leftpad___redArg(v_n_4623_, v_a_4624_, v_xs_4625_);
lean_dec_ref(v_xs_4625_);
lean_dec(v_n_4623_);
return v_res_4626_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad(lean_object* v_00_u03b1_4627_, lean_object* v_n_4628_, lean_object* v_a_4629_, lean_object* v_xs_4630_){
_start:
{
lean_object* v___x_4631_; 
v___x_4631_ = l_Array_leftpad___redArg(v_n_4628_, v_a_4629_, v_xs_4630_);
return v___x_4631_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___boxed(lean_object* v_00_u03b1_4632_, lean_object* v_n_4633_, lean_object* v_a_4634_, lean_object* v_xs_4635_){
_start:
{
lean_object* v_res_4636_; 
v_res_4636_ = l_Array_leftpad(v_00_u03b1_4632_, v_n_4633_, v_a_4634_, v_xs_4635_);
lean_dec_ref(v_xs_4635_);
lean_dec(v_n_4633_);
return v_res_4636_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___redArg(lean_object* v_n_4637_, lean_object* v_a_4638_, lean_object* v_xs_4639_){
_start:
{
lean_object* v___x_4640_; lean_object* v___x_4641_; lean_object* v___x_4642_; lean_object* v___x_4643_; 
v___x_4640_ = lean_array_get_size(v_xs_4639_);
v___x_4641_ = lean_nat_sub(v_n_4637_, v___x_4640_);
v___x_4642_ = lean_mk_array(v___x_4641_, v_a_4638_);
v___x_4643_ = l_Array_append___redArg(v_xs_4639_, v___x_4642_);
lean_dec_ref(v___x_4642_);
return v___x_4643_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___redArg___boxed(lean_object* v_n_4644_, lean_object* v_a_4645_, lean_object* v_xs_4646_){
_start:
{
lean_object* v_res_4647_; 
v_res_4647_ = l_Array_rightpad___redArg(v_n_4644_, v_a_4645_, v_xs_4646_);
lean_dec(v_n_4644_);
return v_res_4647_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad(lean_object* v_00_u03b1_4648_, lean_object* v_n_4649_, lean_object* v_a_4650_, lean_object* v_xs_4651_){
_start:
{
lean_object* v___x_4652_; 
v___x_4652_ = l_Array_rightpad___redArg(v_n_4649_, v_a_4650_, v_xs_4651_);
return v___x_4652_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___boxed(lean_object* v_00_u03b1_4653_, lean_object* v_n_4654_, lean_object* v_a_4655_, lean_object* v_xs_4656_){
_start:
{
lean_object* v_res_4657_; 
v_res_4657_ = l_Array_rightpad(v_00_u03b1_4653_, v_n_4654_, v_a_4655_, v_xs_4656_);
lean_dec(v_n_4654_);
return v_res_4657_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0(lean_object* v_x_4658_){
_start:
{
lean_inc(v_x_4658_);
return v_x_4658_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0___boxed(lean_object* v_x_4659_){
_start:
{
lean_object* v_res_4660_; 
v_res_4660_ = l_Array_reduceOption___redArg___lam__0(v_x_4659_);
lean_dec(v_x_4659_);
return v_res_4660_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg(lean_object* v_as_4662_){
_start:
{
lean_object* v___f_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; 
v___f_4663_ = ((lean_object*)(l_Array_reduceOption___redArg___closed__0));
v___x_4664_ = lean_unsigned_to_nat(0u);
v___x_4665_ = lean_array_get_size(v_as_4662_);
v___x_4666_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4667_ = l_Array_filterMapM___redArg(v___x_4666_, v___f_4663_, v_as_4662_, v___x_4664_, v___x_4665_);
return v___x_4667_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption(lean_object* v_00_u03b1_4668_, lean_object* v_as_4669_){
_start:
{
lean_object* v___f_4670_; lean_object* v___x_4671_; lean_object* v___x_4672_; lean_object* v___x_4673_; lean_object* v___x_4674_; 
v___f_4670_ = ((lean_object*)(l_Array_reduceOption___redArg___closed__0));
v___x_4671_ = lean_unsigned_to_nat(0u);
v___x_4672_ = lean_array_get_size(v_as_4669_);
v___x_4673_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4674_ = l_Array_filterMapM___redArg(v___x_4673_, v___f_4670_, v_as_4669_, v___x_4671_, v___x_4672_);
return v___x_4674_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg___lam__0(lean_object* v_inst_4675_, lean_object* v_x1_4676_, lean_object* v_x2_4677_){
_start:
{
lean_object* v_fst_4678_; lean_object* v_snd_4679_; lean_object* v___x_4680_; uint8_t v___x_4681_; 
v_fst_4678_ = lean_ctor_get(v_x1_4676_, 0);
v_snd_4679_ = lean_ctor_get(v_x1_4676_, 1);
lean_inc(v_fst_4678_);
lean_inc(v_x2_4677_);
v___x_4680_ = lean_apply_2(v_inst_4675_, v_x2_4677_, v_fst_4678_);
v___x_4681_ = lean_unbox(v___x_4680_);
if (v___x_4681_ == 0)
{
lean_object* v___x_4683_; uint8_t v_isShared_4684_; uint8_t v_isSharedCheck_4689_; 
lean_inc(v_snd_4679_);
lean_inc(v_fst_4678_);
v_isSharedCheck_4689_ = !lean_is_exclusive(v_x1_4676_);
if (v_isSharedCheck_4689_ == 0)
{
lean_object* v_unused_4690_; lean_object* v_unused_4691_; 
v_unused_4690_ = lean_ctor_get(v_x1_4676_, 1);
lean_dec(v_unused_4690_);
v_unused_4691_ = lean_ctor_get(v_x1_4676_, 0);
lean_dec(v_unused_4691_);
v___x_4683_ = v_x1_4676_;
v_isShared_4684_ = v_isSharedCheck_4689_;
goto v_resetjp_4682_;
}
else
{
lean_dec(v_x1_4676_);
v___x_4683_ = lean_box(0);
v_isShared_4684_ = v_isSharedCheck_4689_;
goto v_resetjp_4682_;
}
v_resetjp_4682_:
{
lean_object* v___x_4685_; lean_object* v___x_4687_; 
v___x_4685_ = lean_array_push(v_snd_4679_, v_fst_4678_);
if (v_isShared_4684_ == 0)
{
lean_ctor_set(v___x_4683_, 1, v___x_4685_);
lean_ctor_set(v___x_4683_, 0, v_x2_4677_);
v___x_4687_ = v___x_4683_;
goto v_reusejp_4686_;
}
else
{
lean_object* v_reuseFailAlloc_4688_; 
v_reuseFailAlloc_4688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4688_, 0, v_x2_4677_);
lean_ctor_set(v_reuseFailAlloc_4688_, 1, v___x_4685_);
v___x_4687_ = v_reuseFailAlloc_4688_;
goto v_reusejp_4686_;
}
v_reusejp_4686_:
{
return v___x_4687_;
}
}
}
else
{
lean_dec(v_x2_4677_);
return v_x1_4676_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg(lean_object* v_inst_4692_, lean_object* v_as_4693_){
_start:
{
lean_object* v___x_4694_; lean_object* v___x_4695_; uint8_t v___x_4696_; 
v___x_4694_ = lean_unsigned_to_nat(0u);
v___x_4695_ = lean_array_get_size(v_as_4693_);
v___x_4696_ = lean_nat_dec_lt(v___x_4694_, v___x_4695_);
if (v___x_4696_ == 0)
{
lean_object* v___x_4697_; 
lean_dec_ref(v_as_4693_);
lean_dec_ref(v_inst_4692_);
v___x_4697_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
return v___x_4697_;
}
else
{
lean_object* v___f_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v___x_4702_; size_t v___x_4703_; size_t v___x_4704_; lean_object* v___x_4705_; lean_object* v_fst_4706_; lean_object* v_snd_4707_; lean_object* v___x_4708_; 
v___f_4698_ = lean_alloc_closure((void*)(l_Array_eraseReps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4698_, 0, v_inst_4692_);
v___x_4699_ = lean_array_fget_borrowed(v_as_4693_, v___x_4694_);
v___x_4700_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4701_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
lean_inc(v___x_4699_);
v___x_4702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4702_, 0, v___x_4699_);
lean_ctor_set(v___x_4702_, 1, v___x_4700_);
v___x_4703_ = ((size_t)0ULL);
v___x_4704_ = lean_usize_of_nat(v___x_4695_);
v___x_4705_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4701_, v___f_4698_, v_as_4693_, v___x_4703_, v___x_4704_, v___x_4702_);
v_fst_4706_ = lean_ctor_get(v___x_4705_, 0);
lean_inc(v_fst_4706_);
v_snd_4707_ = lean_ctor_get(v___x_4705_, 1);
lean_inc(v_snd_4707_);
lean_dec(v___x_4705_);
v___x_4708_ = lean_array_push(v_snd_4707_, v_fst_4706_);
return v___x_4708_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps(lean_object* v_00_u03b1_4709_, lean_object* v_inst_4710_, lean_object* v_as_4711_){
_start:
{
lean_object* v___x_4712_; 
v___x_4712_ = l_Array_eraseReps___redArg(v_inst_4710_, v_as_4711_);
return v___x_4712_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(lean_object* v_inst_4713_, lean_object* v_as_4714_, lean_object* v_a_4715_, lean_object* v_x_4716_){
_start:
{
lean_object* v_zero_4717_; uint8_t v_isZero_4718_; 
v_zero_4717_ = lean_unsigned_to_nat(0u);
v_isZero_4718_ = lean_nat_dec_eq(v_x_4716_, v_zero_4717_);
if (v_isZero_4718_ == 1)
{
lean_dec(v_x_4716_);
lean_dec(v_a_4715_);
lean_dec_ref(v_inst_4713_);
return v_isZero_4718_;
}
else
{
lean_object* v_one_4719_; lean_object* v_n_4720_; lean_object* v___x_4721_; lean_object* v___x_4722_; uint8_t v___x_4723_; 
v_one_4719_ = lean_unsigned_to_nat(1u);
v_n_4720_ = lean_nat_sub(v_x_4716_, v_one_4719_);
lean_dec(v_x_4716_);
v___x_4721_ = lean_array_fget_borrowed(v_as_4714_, v_n_4720_);
lean_inc_ref(v_inst_4713_);
lean_inc(v___x_4721_);
lean_inc(v_a_4715_);
v___x_4722_ = lean_apply_2(v_inst_4713_, v_a_4715_, v___x_4721_);
v___x_4723_ = lean_unbox(v___x_4722_);
if (v___x_4723_ == 0)
{
v_x_4716_ = v_n_4720_;
goto _start;
}
else
{
lean_dec(v_n_4720_);
lean_dec(v_a_4715_);
lean_dec_ref(v_inst_4713_);
return v_isZero_4718_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg___boxed(lean_object* v_inst_4725_, lean_object* v_as_4726_, lean_object* v_a_4727_, lean_object* v_x_4728_){
_start:
{
uint8_t v_res_4729_; lean_object* v_r_4730_; 
v_res_4729_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4725_, v_as_4726_, v_a_4727_, v_x_4728_);
lean_dec_ref(v_as_4726_);
v_r_4730_ = lean_box(v_res_4729_);
return v_r_4730_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux(lean_object* v_00_u03b1_4731_, lean_object* v_inst_4732_, lean_object* v_as_4733_, lean_object* v_a_4734_, lean_object* v_x_4735_, lean_object* v_x_4736_){
_start:
{
uint8_t v___x_4737_; 
v___x_4737_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4732_, v_as_4733_, v_a_4734_, v_x_4735_);
return v___x_4737_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___boxed(lean_object* v_00_u03b1_4738_, lean_object* v_inst_4739_, lean_object* v_as_4740_, lean_object* v_a_4741_, lean_object* v_x_4742_, lean_object* v_x_4743_){
_start:
{
uint8_t v_res_4744_; lean_object* v_r_4745_; 
v_res_4744_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux(v_00_u03b1_4738_, v_inst_4739_, v_as_4740_, v_a_4741_, v_x_4742_, v_x_4743_);
lean_dec_ref(v_as_4740_);
v_r_4745_ = lean_box(v_res_4744_);
return v_r_4745_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(lean_object* v_inst_4746_, lean_object* v_as_4747_, lean_object* v_i_4748_){
_start:
{
lean_object* v___x_4749_; uint8_t v___x_4750_; 
v___x_4749_ = lean_array_get_size(v_as_4747_);
v___x_4750_ = lean_nat_dec_lt(v_i_4748_, v___x_4749_);
if (v___x_4750_ == 0)
{
uint8_t v___x_4751_; 
lean_dec(v_i_4748_);
lean_dec_ref(v_inst_4746_);
v___x_4751_ = 1;
return v___x_4751_;
}
else
{
lean_object* v___x_4752_; uint8_t v___x_4753_; 
v___x_4752_ = lean_array_fget_borrowed(v_as_4747_, v_i_4748_);
lean_inc(v_i_4748_);
lean_inc(v___x_4752_);
lean_inc_ref(v_inst_4746_);
v___x_4753_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4746_, v_as_4747_, v___x_4752_, v_i_4748_);
if (v___x_4753_ == 0)
{
lean_dec(v_i_4748_);
lean_dec_ref(v_inst_4746_);
return v___x_4753_;
}
else
{
lean_object* v___x_4754_; lean_object* v___x_4755_; 
v___x_4754_ = lean_unsigned_to_nat(1u);
v___x_4755_ = lean_nat_add(v_i_4748_, v___x_4754_);
lean_dec(v_i_4748_);
v_i_4748_ = v___x_4755_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg___boxed(lean_object* v_inst_4757_, lean_object* v_as_4758_, lean_object* v_i_4759_){
_start:
{
uint8_t v_res_4760_; lean_object* v_r_4761_; 
v_res_4760_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4757_, v_as_4758_, v_i_4759_);
lean_dec_ref(v_as_4758_);
v_r_4761_ = lean_box(v_res_4760_);
return v_r_4761_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux(lean_object* v_00_u03b1_4762_, lean_object* v_inst_4763_, lean_object* v_as_4764_, lean_object* v_i_4765_){
_start:
{
uint8_t v___x_4766_; 
v___x_4766_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4763_, v_as_4764_, v_i_4765_);
return v___x_4766_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___boxed(lean_object* v_00_u03b1_4767_, lean_object* v_inst_4768_, lean_object* v_as_4769_, lean_object* v_i_4770_){
_start:
{
uint8_t v_res_4771_; lean_object* v_r_4772_; 
v_res_4771_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux(v_00_u03b1_4767_, v_inst_4768_, v_as_4769_, v_i_4770_);
lean_dec_ref(v_as_4769_);
v_r_4772_ = lean_box(v_res_4771_);
return v_r_4772_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff___redArg(lean_object* v_inst_4773_, lean_object* v_as_4774_){
_start:
{
lean_object* v___x_4775_; uint8_t v___x_4776_; 
v___x_4775_ = lean_unsigned_to_nat(0u);
v___x_4776_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4773_, v_as_4774_, v___x_4775_);
return v___x_4776_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___redArg___boxed(lean_object* v_inst_4777_, lean_object* v_as_4778_){
_start:
{
uint8_t v_res_4779_; lean_object* v_r_4780_; 
v_res_4779_ = l_Array_allDiff___redArg(v_inst_4777_, v_as_4778_);
lean_dec_ref(v_as_4778_);
v_r_4780_ = lean_box(v_res_4779_);
return v_r_4780_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff(lean_object* v_00_u03b1_4781_, lean_object* v_inst_4782_, lean_object* v_as_4783_){
_start:
{
uint8_t v___x_4784_; 
v___x_4784_ = l_Array_allDiff___redArg(v_inst_4782_, v_as_4783_);
return v___x_4784_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___boxed(lean_object* v_00_u03b1_4785_, lean_object* v_inst_4786_, lean_object* v_as_4787_){
_start:
{
uint8_t v_res_4788_; lean_object* v_r_4789_; 
v_res_4788_ = l_Array_allDiff(v_00_u03b1_4785_, v_inst_4786_, v_as_4787_);
lean_dec_ref(v_as_4787_);
v_r_4789_ = lean_box(v_res_4788_);
return v_r_4789_;
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0(uint8_t v___x_4790_, lean_object* v_x1_4791_, lean_object* v_x2_4792_){
_start:
{
lean_object* v_fst_4793_; uint8_t v___x_4794_; 
v_fst_4793_ = lean_ctor_get(v_x1_4791_, 0);
v___x_4794_ = lean_unbox(v_fst_4793_);
if (v___x_4794_ == 0)
{
lean_object* v_snd_4795_; lean_object* v___x_4797_; uint8_t v_isShared_4798_; uint8_t v_isSharedCheck_4803_; 
lean_dec(v_x2_4792_);
v_snd_4795_ = lean_ctor_get(v_x1_4791_, 1);
v_isSharedCheck_4803_ = !lean_is_exclusive(v_x1_4791_);
if (v_isSharedCheck_4803_ == 0)
{
lean_object* v_unused_4804_; 
v_unused_4804_ = lean_ctor_get(v_x1_4791_, 0);
lean_dec(v_unused_4804_);
v___x_4797_ = v_x1_4791_;
v_isShared_4798_ = v_isSharedCheck_4803_;
goto v_resetjp_4796_;
}
else
{
lean_inc(v_snd_4795_);
lean_dec(v_x1_4791_);
v___x_4797_ = lean_box(0);
v_isShared_4798_ = v_isSharedCheck_4803_;
goto v_resetjp_4796_;
}
v_resetjp_4796_:
{
lean_object* v___x_4799_; lean_object* v___x_4801_; 
v___x_4799_ = lean_box(v___x_4790_);
if (v_isShared_4798_ == 0)
{
lean_ctor_set(v___x_4797_, 0, v___x_4799_);
v___x_4801_ = v___x_4797_;
goto v_reusejp_4800_;
}
else
{
lean_object* v_reuseFailAlloc_4802_; 
v_reuseFailAlloc_4802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4802_, 0, v___x_4799_);
lean_ctor_set(v_reuseFailAlloc_4802_, 1, v_snd_4795_);
v___x_4801_ = v_reuseFailAlloc_4802_;
goto v_reusejp_4800_;
}
v_reusejp_4800_:
{
return v___x_4801_;
}
}
}
else
{
lean_object* v_snd_4805_; lean_object* v___x_4807_; uint8_t v_isShared_4808_; uint8_t v_isSharedCheck_4815_; 
v_snd_4805_ = lean_ctor_get(v_x1_4791_, 1);
v_isSharedCheck_4815_ = !lean_is_exclusive(v_x1_4791_);
if (v_isSharedCheck_4815_ == 0)
{
lean_object* v_unused_4816_; 
v_unused_4816_ = lean_ctor_get(v_x1_4791_, 0);
lean_dec(v_unused_4816_);
v___x_4807_ = v_x1_4791_;
v_isShared_4808_ = v_isSharedCheck_4815_;
goto v_resetjp_4806_;
}
else
{
lean_inc(v_snd_4805_);
lean_dec(v_x1_4791_);
v___x_4807_ = lean_box(0);
v_isShared_4808_ = v_isSharedCheck_4815_;
goto v_resetjp_4806_;
}
v_resetjp_4806_:
{
uint8_t v___x_4809_; lean_object* v___x_4810_; lean_object* v___x_4811_; lean_object* v___x_4813_; 
v___x_4809_ = 0;
v___x_4810_ = lean_array_push(v_snd_4805_, v_x2_4792_);
v___x_4811_ = lean_box(v___x_4809_);
if (v_isShared_4808_ == 0)
{
lean_ctor_set(v___x_4807_, 1, v___x_4810_);
lean_ctor_set(v___x_4807_, 0, v___x_4811_);
v___x_4813_ = v___x_4807_;
goto v_reusejp_4812_;
}
else
{
lean_object* v_reuseFailAlloc_4814_; 
v_reuseFailAlloc_4814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4814_, 0, v___x_4811_);
lean_ctor_set(v_reuseFailAlloc_4814_, 1, v___x_4810_);
v___x_4813_ = v_reuseFailAlloc_4814_;
goto v_reusejp_4812_;
}
v_reusejp_4812_:
{
return v___x_4813_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0___boxed(lean_object* v___x_4817_, lean_object* v_x1_4818_, lean_object* v_x2_4819_){
_start:
{
uint8_t v___x_137__boxed_4820_; lean_object* v_res_4821_; 
v___x_137__boxed_4820_ = lean_unbox(v___x_4817_);
v_res_4821_ = l_Array_getEvenElems___redArg___lam__0(v___x_137__boxed_4820_, v_x1_4818_, v_x2_4819_);
return v_res_4821_;
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg(lean_object* v_as_4822_){
_start:
{
lean_object* v___x_4823_; lean_object* v___x_4824_; lean_object* v___x_4825_; lean_object* v___x_4826_; uint8_t v___x_4827_; 
v___x_4823_ = lean_unsigned_to_nat(0u);
v___x_4824_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_4825_ = lean_array_get_size(v_as_4822_);
v___x_4826_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4827_ = lean_nat_dec_lt(v___x_4823_, v___x_4825_);
if (v___x_4827_ == 0)
{
lean_dec_ref(v_as_4822_);
return v___x_4824_;
}
else
{
lean_object* v___x_4828_; lean_object* v___f_4829_; lean_object* v___x_4830_; lean_object* v___x_4831_; size_t v___x_4832_; size_t v___x_4833_; lean_object* v___x_4834_; lean_object* v_snd_4835_; 
v___x_4828_ = lean_box(v___x_4827_);
v___f_4829_ = lean_alloc_closure((void*)(l_Array_getEvenElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4829_, 0, v___x_4828_);
v___x_4830_ = lean_box(v___x_4827_);
v___x_4831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4831_, 0, v___x_4830_);
lean_ctor_set(v___x_4831_, 1, v___x_4824_);
v___x_4832_ = ((size_t)0ULL);
v___x_4833_ = lean_usize_of_nat(v___x_4825_);
v___x_4834_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4826_, v___f_4829_, v_as_4822_, v___x_4832_, v___x_4833_, v___x_4831_);
v_snd_4835_ = lean_ctor_get(v___x_4834_, 1);
lean_inc(v_snd_4835_);
lean_dec(v___x_4834_);
return v_snd_4835_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems(lean_object* v_00_u03b1_4836_, lean_object* v_as_4837_){
_start:
{
lean_object* v___x_4838_; lean_object* v___x_4839_; lean_object* v___x_4840_; lean_object* v___x_4841_; uint8_t v___x_4842_; 
v___x_4838_ = lean_unsigned_to_nat(0u);
v___x_4839_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_4840_ = lean_array_get_size(v_as_4837_);
v___x_4841_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4842_ = lean_nat_dec_lt(v___x_4838_, v___x_4840_);
if (v___x_4842_ == 0)
{
lean_dec_ref(v_as_4837_);
return v___x_4839_;
}
else
{
lean_object* v___x_4843_; lean_object* v___f_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; size_t v___x_4847_; size_t v___x_4848_; lean_object* v___x_4849_; lean_object* v_snd_4850_; 
v___x_4843_ = lean_box(v___x_4842_);
v___f_4844_ = lean_alloc_closure((void*)(l_Array_getEvenElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4844_, 0, v___x_4843_);
v___x_4845_ = lean_box(v___x_4842_);
v___x_4846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4846_, 0, v___x_4845_);
lean_ctor_set(v___x_4846_, 1, v___x_4839_);
v___x_4847_ = ((size_t)0ULL);
v___x_4848_ = lean_usize_of_nat(v___x_4840_);
v___x_4849_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4841_, v___f_4844_, v_as_4837_, v___x_4847_, v___x_4848_, v___x_4846_);
v_snd_4850_ = lean_ctor_get(v___x_4849_, 1);
lean_inc(v_snd_4850_);
lean_dec(v___x_4849_);
return v_snd_4850_;
}
}
}
static lean_object* _init_l_Array_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_4856_; lean_object* v___x_4857_; 
v___x_4856_ = ((lean_object*)(l_term_x23_x5b___x2c_x5d___closed__4));
v___x_4857_ = lean_string_length(v___x_4856_);
return v___x_4857_;
}
}
static lean_object* _init_l_Array_repr___redArg___closed__3(void){
_start:
{
lean_object* v___x_4858_; lean_object* v___x_4859_; 
v___x_4858_ = lean_obj_once(&l_Array_repr___redArg___closed__2, &l_Array_repr___redArg___closed__2_once, _init_l_Array_repr___redArg___closed__2);
v___x_4859_ = lean_nat_to_int(v___x_4858_);
return v___x_4859_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___redArg(lean_object* v_inst_4867_, lean_object* v_xs_4868_){
_start:
{
lean_object* v___x_4869_; lean_object* v___x_4870_; uint8_t v___x_4871_; 
v___x_4869_ = lean_array_get_size(v_xs_4868_);
v___x_4870_ = lean_unsigned_to_nat(0u);
v___x_4871_ = lean_nat_dec_eq(v___x_4869_, v___x_4870_);
if (v___x_4871_ == 0)
{
lean_object* v_x_4872_; lean_object* v___x_4873_; lean_object* v___x_4874_; lean_object* v___x_4875_; lean_object* v___x_4876_; lean_object* v___x_4877_; lean_object* v___x_4878_; lean_object* v___x_4879_; lean_object* v___x_4880_; lean_object* v___x_4881_; lean_object* v___x_4882_; 
v_x_4872_ = lean_alloc_closure((void*)(l_repr), 3, 2);
lean_closure_set(v_x_4872_, 0, lean_box(0));
lean_closure_set(v_x_4872_, 1, v_inst_4867_);
v___x_4873_ = lean_array_to_list(v_xs_4868_);
v___x_4874_ = ((lean_object*)(l_Array_repr___redArg___closed__1));
v___x_4875_ = l_Std_Format_joinSep___redArg(v_x_4872_, v___x_4873_, v___x_4874_);
v___x_4876_ = lean_obj_once(&l_Array_repr___redArg___closed__3, &l_Array_repr___redArg___closed__3_once, _init_l_Array_repr___redArg___closed__3);
v___x_4877_ = ((lean_object*)(l_Array_repr___redArg___closed__4));
v___x_4878_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4878_, 0, v___x_4877_);
lean_ctor_set(v___x_4878_, 1, v___x_4875_);
v___x_4879_ = ((lean_object*)(l_Array_repr___redArg___closed__5));
v___x_4880_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4880_, 0, v___x_4878_);
lean_ctor_set(v___x_4880_, 1, v___x_4879_);
v___x_4881_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4881_, 0, v___x_4876_);
lean_ctor_set(v___x_4881_, 1, v___x_4880_);
v___x_4882_ = l_Std_Format_fill(v___x_4881_);
return v___x_4882_;
}
else
{
lean_object* v___x_4883_; 
lean_dec_ref(v_xs_4868_);
lean_dec_ref(v_inst_4867_);
v___x_4883_ = ((lean_object*)(l_Array_repr___redArg___closed__7));
return v___x_4883_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr(lean_object* v_00_u03b1_4884_, lean_object* v_inst_4885_, lean_object* v_xs_4886_){
_start:
{
lean_object* v___x_4887_; 
v___x_4887_ = l_Array_repr___redArg(v_inst_4885_, v_xs_4886_);
return v___x_4887_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0(lean_object* v_inst_4888_, lean_object* v_xs_4889_, lean_object* v_x_4890_){
_start:
{
lean_object* v___x_4891_; 
v___x_4891_ = l_Array_repr___redArg(v_inst_4888_, v_xs_4889_);
return v___x_4891_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0___boxed(lean_object* v_inst_4892_, lean_object* v_xs_4893_, lean_object* v_x_4894_){
_start:
{
lean_object* v_res_4895_; 
v_res_4895_ = l_Array_instRepr___redArg___lam__0(v_inst_4892_, v_xs_4893_, v_x_4894_);
lean_dec(v_x_4894_);
return v_res_4895_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg(lean_object* v_inst_4896_){
_start:
{
lean_object* v___f_4897_; 
v___f_4897_ = lean_alloc_closure((void*)(l_Array_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4897_, 0, v_inst_4896_);
return v___f_4897_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr(lean_object* v_00_u03b1_4898_, lean_object* v_inst_4899_){
_start:
{
lean_object* v___f_4900_; 
v___f_4900_ = lean_alloc_closure((void*)(l_Array_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4900_, 0, v_inst_4899_);
return v___f_4900_;
}
}
lean_object* runtime_initialize_Init_Control_Do(uint8_t builtin);
lean_object* runtime_initialize_Init_GetElem(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_ToArrayImpl(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_ToArrayImpl(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Set(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Set(uint8_t builtin);
lean_object* runtime_initialize_Init_WF(uint8_t builtin);
lean_object* runtime_initialize_Init_WFTactics(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Array_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_GetElem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_ToArrayImpl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_ToArrayImpl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Set(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Set(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_MetaTypes(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Array_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_MetaTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Array_swap___auto__1 = _init_l_Array_swap___auto__1();
lean_mark_persistent(l_Array_swap___auto__1);
l_Array_swap___auto__3 = _init_l_Array_swap___auto__3();
lean_mark_persistent(l_Array_swap___auto__3);
l_Array_back___auto__1 = _init_l_Array_back___auto__1();
lean_mark_persistent(l_Array_back___auto__1);
l_Array_swapAt___auto__1 = _init_l_Array_swapAt___auto__1();
lean_mark_persistent(l_Array_swapAt___auto__1);
l_Array_eraseIdx___auto__1 = _init_l_Array_eraseIdx___auto__1();
lean_mark_persistent(l_Array_eraseIdx___auto__1);
l_Array_insertIdx___auto__1 = _init_l_Array_insertIdx___auto__1();
lean_mark_persistent(l_Array_insertIdx___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Control_Do(uint8_t builtin);
lean_object* initialize_Init_GetElem(uint8_t builtin);
lean_object* initialize_Init_Data_List_ToArrayImpl(uint8_t builtin);
lean_object* initialize_Init_Data_List_ToArrayImpl(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Set(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Set(uint8_t builtin);
lean_object* initialize_Init_WF(uint8_t builtin);
lean_object* initialize_Init_MetaTypes(uint8_t builtin);
lean_object* initialize_Init_WFTactics(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Array_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_GetElem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_ToArrayImpl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_ToArrayImpl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Set(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Set(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_MetaTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Array_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
