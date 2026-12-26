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
lean_object* lean_array_uset_exclusive_no_dec(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Array_usetExclusiveNoDec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Array_instMembership___redArg(){
_start:
{
lean_object* v___x_117_; 
v___x_117_ = lean_box(0);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_Array_instMembership___redArg___boxed(lean_object* v___dummy_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l_Array_instMembership___redArg();
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l_Array_instMembership(lean_object* v_00_u03b1_120_){
_start:
{
lean_object* v___x_121_; 
v___x_121_ = lean_box(0);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Array_usize___boxed(lean_object* v_00_u03b1_124_, lean_object* v_xs_125_){
_start:
{
size_t v_res_126_; lean_object* v_r_127_; 
v_res_126_ = lean_array_size(v_xs_125_);
lean_dec_ref(v_xs_125_);
v_r_127_ = lean_box_usize(v_res_126_);
return v_r_127_;
}
}
LEAN_EXPORT lean_object* l_Array_uget___boxed(lean_object* v_00_u03b1_132_, lean_object* v_xs_133_, lean_object* v_i_134_, lean_object* v_h_135_){
_start:
{
size_t v_i_boxed_136_; lean_object* v_res_137_; 
v_i_boxed_136_ = lean_unbox_usize(v_i_134_);
lean_dec(v_i_134_);
v_res_137_ = lean_array_uget(v_xs_133_, v_i_boxed_136_);
lean_dec_ref(v_xs_133_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_Array_ugetBorrowed___boxed(lean_object* v_00_u03b1_142_, lean_object* v_xs_143_, lean_object* v_i_144_, lean_object* v_h_145_){
_start:
{
size_t v_i_boxed_146_; lean_object* v_res_147_; 
v_i_boxed_146_ = lean_unbox_usize(v_i_144_);
lean_dec(v_i_144_);
v_res_147_ = lean_array_uget_borrowed(v_xs_143_, v_i_boxed_146_);
lean_dec_ref(v_xs_143_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Array_uset___boxed(lean_object* v_00_u03b1_153_, lean_object* v_xs_154_, lean_object* v_i_155_, lean_object* v_v_156_, lean_object* v_h_157_){
_start:
{
size_t v_i_boxed_158_; lean_object* v_res_159_; 
v_i_boxed_158_ = lean_unbox_usize(v_i_155_);
lean_dec(v_i_155_);
v_res_159_ = lean_array_uset(v_xs_154_, v_i_boxed_158_, v_v_156_);
return v_res_159_;
}
}
LEAN_EXPORT lean_object* l_Array_usetExclusiveNoDec___boxed(lean_object* v_00_u03b1_165_, lean_object* v_xs_166_, lean_object* v_i_167_, lean_object* v_v_168_, lean_object* v_h_169_){
_start:
{
size_t v_i_boxed_170_; lean_object* v_res_171_; 
v_i_boxed_170_ = lean_unbox_usize(v_i_167_);
lean_dec(v_i_167_);
v_res_171_ = lean_array_uset_exclusive_no_dec(v_xs_166_, v_i_boxed_170_, v_v_168_);
return v_res_171_;
}
}
LEAN_EXPORT lean_object* l_Array_pop___boxed(lean_object* v_00_u03b1_174_, lean_object* v_xs_175_){
_start:
{
lean_object* v_res_176_; 
v_res_176_ = lean_array_pop(v_xs_175_);
return v_res_176_;
}
}
LEAN_EXPORT lean_object* l_Array_markLinear___boxed(lean_object* v_00_u03b1_179_, lean_object* v_xs_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = lean_array_mark_linear(v_xs_180_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Array_propagateMark___boxed(lean_object* v_00_u03b1_186_, lean_object* v_00_u03b2_187_, lean_object* v_xs_188_, lean_object* v_ys_189_){
_start:
{
lean_object* v_res_190_; 
v_res_190_ = lean_array_propagate_mark(v_xs_188_, v_ys_189_);
lean_dec_ref(v_xs_188_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* l_Array_replicate___boxed(lean_object* v_00_u03b1_194_, lean_object* v_n_195_, lean_object* v_v_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = lean_mk_array(v_n_195_, v_v_196_);
return v_res_197_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__9(void){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_217_ = ((lean_object*)(l_Array_swap___auto__1___closed__8));
v___x_218_ = l_Lean_mkAtom(v___x_217_);
return v___x_218_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__10(void){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_219_ = lean_obj_once(&l_Array_swap___auto__1___closed__9, &l_Array_swap___auto__1___closed__9_once, _init_l_Array_swap___auto__1___closed__9);
v___x_220_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_221_ = lean_array_push(v___x_220_, v___x_219_);
return v___x_221_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__11(void){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_222_ = lean_obj_once(&l_Array_swap___auto__1___closed__10, &l_Array_swap___auto__1___closed__10_once, _init_l_Array_swap___auto__1___closed__10);
v___x_223_ = ((lean_object*)(l_Array_swap___auto__1___closed__7));
v___x_224_ = lean_box(2);
v___x_225_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
lean_ctor_set(v___x_225_, 1, v___x_223_);
lean_ctor_set(v___x_225_, 2, v___x_222_);
return v___x_225_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__12(void){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_226_ = lean_obj_once(&l_Array_swap___auto__1___closed__11, &l_Array_swap___auto__1___closed__11_once, _init_l_Array_swap___auto__1___closed__11);
v___x_227_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_228_ = lean_array_push(v___x_227_, v___x_226_);
return v___x_228_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__13(void){
_start:
{
lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_229_ = lean_obj_once(&l_Array_swap___auto__1___closed__12, &l_Array_swap___auto__1___closed__12_once, _init_l_Array_swap___auto__1___closed__12);
v___x_230_ = ((lean_object*)(l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__13));
v___x_231_ = lean_box(2);
v___x_232_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_232_, 0, v___x_231_);
lean_ctor_set(v___x_232_, 1, v___x_230_);
lean_ctor_set(v___x_232_, 2, v___x_229_);
return v___x_232_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__14(void){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_233_ = lean_obj_once(&l_Array_swap___auto__1___closed__13, &l_Array_swap___auto__1___closed__13_once, _init_l_Array_swap___auto__1___closed__13);
v___x_234_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_235_ = lean_array_push(v___x_234_, v___x_233_);
return v___x_235_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__15(void){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_236_ = lean_obj_once(&l_Array_swap___auto__1___closed__14, &l_Array_swap___auto__1___closed__14_once, _init_l_Array_swap___auto__1___closed__14);
v___x_237_ = ((lean_object*)(l_Array_swap___auto__1___closed__5));
v___x_238_ = lean_box(2);
v___x_239_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
lean_ctor_set(v___x_239_, 1, v___x_237_);
lean_ctor_set(v___x_239_, 2, v___x_236_);
return v___x_239_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__16(void){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_240_ = lean_obj_once(&l_Array_swap___auto__1___closed__15, &l_Array_swap___auto__1___closed__15_once, _init_l_Array_swap___auto__1___closed__15);
v___x_241_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_242_ = lean_array_push(v___x_241_, v___x_240_);
return v___x_242_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__17(void){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_243_ = lean_obj_once(&l_Array_swap___auto__1___closed__16, &l_Array_swap___auto__1___closed__16_once, _init_l_Array_swap___auto__1___closed__16);
v___x_244_ = ((lean_object*)(l_Array_swap___auto__1___closed__2));
v___x_245_ = lean_box(2);
v___x_246_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_246_, 0, v___x_245_);
lean_ctor_set(v___x_246_, 1, v___x_244_);
lean_ctor_set(v___x_246_, 2, v___x_243_);
return v___x_246_;
}
}
static lean_object* _init_l_Array_swap___auto__1(void){
_start:
{
lean_object* v___x_247_; 
v___x_247_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_247_;
}
}
static lean_object* _init_l_Array_swap___auto__3(void){
_start:
{
lean_object* v___x_248_; 
v___x_248_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_248_;
}
}
LEAN_EXPORT lean_object* l_Array_swap___boxed(lean_object* v_00_u03b1_255_, lean_object* v_xs_256_, lean_object* v_i_257_, lean_object* v_j_258_, lean_object* v_hi_259_, lean_object* v_hj_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = lean_array_fswap(v_xs_256_, v_i_257_, v_j_258_);
lean_dec(v_j_258_);
lean_dec(v_i_257_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l_Array_swapIfInBounds___boxed(lean_object* v_00_u03b1_266_, lean_object* v_xs_267_, lean_object* v_i_268_, lean_object* v_j_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = lean_array_swap(v_xs_267_, v_i_268_, v_j_269_);
lean_dec(v_j_269_);
lean_dec(v_i_268_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0(lean_object* v_xs_271_, size_t v_i_272_, lean_object* v_h_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = lean_array_uget_borrowed(v_xs_271_, v_i_272_);
lean_inc(v___x_274_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0___boxed(lean_object* v_xs_275_, lean_object* v_i_276_, lean_object* v_h_277_){
_start:
{
size_t v_i_boxed_278_; lean_object* v_res_279_; 
v_i_boxed_278_ = lean_unbox_usize(v_i_276_);
lean_dec(v_i_276_);
v_res_279_ = l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0(v_xs_275_, v_i_boxed_278_, v_h_277_);
lean_dec_ref(v_xs_275_);
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg(){
_start:
{
lean_object* v___f_282_; 
v___f_282_ = ((lean_object*)(l_Array_instGetElemUSizeLtNatToNatSize___redArg___closed__0));
return v___f_282_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___boxed(lean_object* v___dummy_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l_Array_instGetElemUSizeLtNatToNatSize___redArg();
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize(lean_object* v_00_u03b1_285_){
_start:
{
lean_object* v___f_286_; 
v___f_286_ = ((lean_object*)(l_Array_instGetElemUSizeLtNatToNatSize___redArg___closed__0));
return v___f_286_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_290_; 
v___x_290_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection___redArg___boxed(lean_object* v___dummy_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = l_Array_instEmptyCollection___redArg();
return v_res_292_;
}
}
static lean_object* _init_l_Array_instEmptyCollection___closed__0(void){
_start:
{
lean_object* v___x_293_; 
v___x_293_ = l_Array_instEmptyCollection___redArg();
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection(lean_object* v_00_u03b1_294_){
_start:
{
lean_object* v___x_295_; 
v___x_295_ = lean_obj_once(&l_Array_instEmptyCollection___closed__0, &l_Array_instEmptyCollection___closed__0_once, _init_l_Array_instEmptyCollection___closed__0);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited___redArg(){
_start:
{
lean_object* v___x_297_; 
v___x_297_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
return v___x_297_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited___redArg___boxed(lean_object* v___dummy_298_){
_start:
{
lean_object* v_res_299_; 
v_res_299_ = l_Array_instInhabited___redArg();
return v_res_299_;
}
}
static lean_object* _init_l_Array_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_300_; 
v___x_300_ = l_Array_instInhabited___redArg();
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited(lean_object* v_00_u03b1_301_){
_start:
{
lean_object* v___x_302_; 
v___x_302_ = lean_obj_once(&l_Array_instInhabited___closed__0, &l_Array_instInhabited___closed__0_once, _init_l_Array_instInhabited___closed__0);
return v___x_302_;
}
}
LEAN_EXPORT uint8_t l_Array_isEmpty___redArg(lean_object* v_xs_303_){
_start:
{
lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v___x_306_; 
v___x_304_ = lean_array_get_size(v_xs_303_);
v___x_305_ = lean_unsigned_to_nat(0u);
v___x_306_ = lean_nat_dec_eq(v___x_304_, v___x_305_);
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_Array_isEmpty___redArg___boxed(lean_object* v_xs_307_){
_start:
{
uint8_t v_res_308_; lean_object* v_r_309_; 
v_res_308_ = l_Array_isEmpty___redArg(v_xs_307_);
lean_dec_ref(v_xs_307_);
v_r_309_ = lean_box(v_res_308_);
return v_r_309_;
}
}
LEAN_EXPORT uint8_t l_Array_isEmpty(lean_object* v_00_u03b1_310_, lean_object* v_xs_311_){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; uint8_t v___x_314_; 
v___x_312_ = lean_array_get_size(v_xs_311_);
v___x_313_ = lean_unsigned_to_nat(0u);
v___x_314_ = lean_nat_dec_eq(v___x_312_, v___x_313_);
return v___x_314_;
}
}
LEAN_EXPORT lean_object* l_Array_isEmpty___boxed(lean_object* v_00_u03b1_315_, lean_object* v_xs_316_){
_start:
{
uint8_t v_res_317_; lean_object* v_r_318_; 
v_res_317_ = l_Array_isEmpty(v_00_u03b1_315_, v_xs_316_);
lean_dec_ref(v_xs_316_);
v_r_318_ = lean_box(v_res_317_);
return v_r_318_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___redArg(lean_object* v_xs_319_, lean_object* v_ys_320_, lean_object* v_p_321_, lean_object* v_x_322_){
_start:
{
lean_object* v_zero_323_; uint8_t v_isZero_324_; 
v_zero_323_ = lean_unsigned_to_nat(0u);
v_isZero_324_ = lean_nat_dec_eq(v_x_322_, v_zero_323_);
if (v_isZero_324_ == 1)
{
lean_dec(v_x_322_);
lean_dec_ref(v_p_321_);
return v_isZero_324_;
}
else
{
lean_object* v_one_325_; lean_object* v_n_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; uint8_t v___x_330_; 
v_one_325_ = lean_unsigned_to_nat(1u);
v_n_326_ = lean_nat_sub(v_x_322_, v_one_325_);
lean_dec(v_x_322_);
v___x_327_ = lean_array_fget_borrowed(v_xs_319_, v_n_326_);
v___x_328_ = lean_array_fget_borrowed(v_ys_320_, v_n_326_);
lean_inc_ref(v_p_321_);
lean_inc(v___x_328_);
lean_inc(v___x_327_);
v___x_329_ = lean_apply_2(v_p_321_, v___x_327_, v___x_328_);
v___x_330_ = lean_unbox(v___x_329_);
if (v___x_330_ == 0)
{
uint8_t v___x_331_; 
lean_dec(v_n_326_);
lean_dec_ref(v_p_321_);
v___x_331_ = lean_unbox(v___x_329_);
return v___x_331_;
}
else
{
v_x_322_ = v_n_326_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___redArg___boxed(lean_object* v_xs_333_, lean_object* v_ys_334_, lean_object* v_p_335_, lean_object* v_x_336_){
_start:
{
uint8_t v_res_337_; lean_object* v_r_338_; 
v_res_337_ = l_Array_isEqvAux___redArg(v_xs_333_, v_ys_334_, v_p_335_, v_x_336_);
lean_dec_ref(v_ys_334_);
lean_dec_ref(v_xs_333_);
v_r_338_ = lean_box(v_res_337_);
return v_r_338_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux(lean_object* v_00_u03b1_339_, lean_object* v_xs_340_, lean_object* v_ys_341_, lean_object* v_hsz_342_, lean_object* v_p_343_, lean_object* v_x_344_, lean_object* v_x_345_){
_start:
{
uint8_t v___x_346_; 
v___x_346_ = l_Array_isEqvAux___redArg(v_xs_340_, v_ys_341_, v_p_343_, v_x_344_);
return v___x_346_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___boxed(lean_object* v_00_u03b1_347_, lean_object* v_xs_348_, lean_object* v_ys_349_, lean_object* v_hsz_350_, lean_object* v_p_351_, lean_object* v_x_352_, lean_object* v_x_353_){
_start:
{
uint8_t v_res_354_; lean_object* v_r_355_; 
v_res_354_ = l_Array_isEqvAux(v_00_u03b1_347_, v_xs_348_, v_ys_349_, v_hsz_350_, v_p_351_, v_x_352_, v_x_353_);
lean_dec_ref(v_ys_349_);
lean_dec_ref(v_xs_348_);
v_r_355_ = lean_box(v_res_354_);
return v_r_355_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqv___redArg(lean_object* v_xs_356_, lean_object* v_ys_357_, lean_object* v_p_358_){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; uint8_t v___x_361_; 
v___x_359_ = lean_array_get_size(v_xs_356_);
v___x_360_ = lean_array_get_size(v_ys_357_);
v___x_361_ = lean_nat_dec_eq(v___x_359_, v___x_360_);
if (v___x_361_ == 0)
{
lean_dec_ref(v_p_358_);
return v___x_361_;
}
else
{
uint8_t v___x_362_; 
v___x_362_ = l_Array_isEqvAux___redArg(v_xs_356_, v_ys_357_, v_p_358_, v___x_359_);
return v___x_362_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqv___redArg___boxed(lean_object* v_xs_363_, lean_object* v_ys_364_, lean_object* v_p_365_){
_start:
{
uint8_t v_res_366_; lean_object* v_r_367_; 
v_res_366_ = l_Array_isEqv___redArg(v_xs_363_, v_ys_364_, v_p_365_);
lean_dec_ref(v_ys_364_);
lean_dec_ref(v_xs_363_);
v_r_367_ = lean_box(v_res_366_);
return v_r_367_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqv(lean_object* v_00_u03b1_368_, lean_object* v_xs_369_, lean_object* v_ys_370_, lean_object* v_p_371_){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_372_ = lean_array_get_size(v_xs_369_);
v___x_373_ = lean_array_get_size(v_ys_370_);
v___x_374_ = lean_nat_dec_eq(v___x_372_, v___x_373_);
if (v___x_374_ == 0)
{
lean_dec_ref(v_p_371_);
return v___x_374_;
}
else
{
uint8_t v___x_375_; 
v___x_375_ = l_Array_isEqvAux___redArg(v_xs_369_, v_ys_370_, v_p_371_, v___x_372_);
return v___x_375_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqv___boxed(lean_object* v_00_u03b1_376_, lean_object* v_xs_377_, lean_object* v_ys_378_, lean_object* v_p_379_){
_start:
{
uint8_t v_res_380_; lean_object* v_r_381_; 
v_res_380_ = l_Array_isEqv(v_00_u03b1_376_, v_xs_377_, v_ys_378_, v_p_379_);
lean_dec_ref(v_ys_378_);
lean_dec_ref(v_xs_377_);
v_r_381_ = lean_box(v_res_380_);
return v_r_381_;
}
}
LEAN_EXPORT uint8_t l_Array_instBEq___redArg___lam__0(lean_object* v_inst_382_, lean_object* v_xs_383_, lean_object* v_ys_384_){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; uint8_t v___x_387_; 
v___x_385_ = lean_array_get_size(v_xs_383_);
v___x_386_ = lean_array_get_size(v_ys_384_);
v___x_387_ = lean_nat_dec_eq(v___x_385_, v___x_386_);
if (v___x_387_ == 0)
{
lean_dec_ref(v_inst_382_);
return v___x_387_;
}
else
{
uint8_t v___x_388_; 
v___x_388_ = l_Array_isEqvAux___redArg(v_xs_383_, v_ys_384_, v_inst_382_, v___x_385_);
return v___x_388_;
}
}
}
LEAN_EXPORT lean_object* l_Array_instBEq___redArg___lam__0___boxed(lean_object* v_inst_389_, lean_object* v_xs_390_, lean_object* v_ys_391_){
_start:
{
uint8_t v_res_392_; lean_object* v_r_393_; 
v_res_392_ = l_Array_instBEq___redArg___lam__0(v_inst_389_, v_xs_390_, v_ys_391_);
lean_dec_ref(v_ys_391_);
lean_dec_ref(v_xs_390_);
v_r_393_ = lean_box(v_res_392_);
return v_r_393_;
}
}
LEAN_EXPORT lean_object* l_Array_instBEq___redArg(lean_object* v_inst_394_){
_start:
{
lean_object* v___f_395_; 
v___f_395_ = lean_alloc_closure((void*)(l_Array_instBEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_395_, 0, v_inst_394_);
return v___f_395_;
}
}
LEAN_EXPORT lean_object* l_Array_instBEq(lean_object* v_00_u03b1_396_, lean_object* v_inst_397_){
_start:
{
lean_object* v___f_398_; 
v___f_398_ = lean_alloc_closure((void*)(l_Array_instBEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_398_, 0, v_inst_397_);
return v___f_398_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___redArg(lean_object* v_n_399_, lean_object* v_f_400_, lean_object* v_acc_401_, lean_object* v_i_402_){
_start:
{
lean_object* v_zero_403_; uint8_t v_isZero_404_; 
v_zero_403_ = lean_unsigned_to_nat(0u);
v_isZero_404_ = lean_nat_dec_eq(v_i_402_, v_zero_403_);
if (v_isZero_404_ == 1)
{
lean_dec(v_i_402_);
lean_dec(v_f_400_);
return v_acc_401_;
}
else
{
lean_object* v_one_405_; lean_object* v_n_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v_one_405_ = lean_unsigned_to_nat(1u);
v_n_406_ = lean_nat_sub(v_i_402_, v_one_405_);
lean_dec(v_i_402_);
v___x_407_ = lean_nat_sub(v_n_399_, v_n_406_);
v___x_408_ = lean_nat_sub(v___x_407_, v_one_405_);
lean_dec(v___x_407_);
lean_inc(v_f_400_);
v___x_409_ = lean_apply_1(v_f_400_, v___x_408_);
v___x_410_ = lean_array_push(v_acc_401_, v___x_409_);
v_acc_401_ = v___x_410_;
v_i_402_ = v_n_406_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___redArg___boxed(lean_object* v_n_412_, lean_object* v_f_413_, lean_object* v_acc_414_, lean_object* v_i_415_){
_start:
{
lean_object* v_res_416_; 
v_res_416_ = l_Array_ofFn_go___redArg(v_n_412_, v_f_413_, v_acc_414_, v_i_415_);
lean_dec(v_n_412_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go(lean_object* v_00_u03b1_417_, lean_object* v_n_418_, lean_object* v_f_419_, lean_object* v_acc_420_, lean_object* v_i_421_, lean_object* v_a_422_){
_start:
{
lean_object* v___x_423_; 
v___x_423_ = l_Array_ofFn_go___redArg(v_n_418_, v_f_419_, v_acc_420_, v_i_421_);
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___boxed(lean_object* v_00_u03b1_424_, lean_object* v_n_425_, lean_object* v_f_426_, lean_object* v_acc_427_, lean_object* v_i_428_, lean_object* v_a_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l_Array_ofFn_go(v_00_u03b1_424_, v_n_425_, v_f_426_, v_acc_427_, v_i_428_, v_a_429_);
lean_dec(v_n_425_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn___redArg(lean_object* v_n_431_, lean_object* v_f_432_){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_433_ = lean_mk_empty_array_with_capacity(v_n_431_);
lean_inc(v_n_431_);
v___x_434_ = l_Array_ofFn_go___redArg(v_n_431_, v_f_432_, v___x_433_, v_n_431_);
lean_dec(v_n_431_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn(lean_object* v_00_u03b1_435_, lean_object* v_n_436_, lean_object* v_f_437_){
_start:
{
lean_object* v___x_438_; 
v___x_438_ = l_Array_ofFn___redArg(v_n_436_, v_f_437_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l_Array_range___lam__0(lean_object* v_i_439_){
_start:
{
lean_inc(v_i_439_);
return v_i_439_;
}
}
LEAN_EXPORT lean_object* l_Array_range___lam__0___boxed(lean_object* v_i_440_){
_start:
{
lean_object* v_res_441_; 
v_res_441_ = l_Array_range___lam__0(v_i_440_);
lean_dec(v_i_440_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_Array_range(lean_object* v_n_443_){
_start:
{
lean_object* v___f_444_; lean_object* v___x_445_; 
v___f_444_ = ((lean_object*)(l_Array_range___closed__0));
v___x_445_ = l_Array_ofFn___redArg(v_n_443_, v___f_444_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27___lam__0(lean_object* v_step_446_, lean_object* v_start_447_, lean_object* v_i_448_){
_start:
{
lean_object* v___x_449_; lean_object* v___x_450_; 
v___x_449_ = lean_nat_mul(v_step_446_, v_i_448_);
v___x_450_ = lean_nat_add(v_start_447_, v___x_449_);
lean_dec(v___x_449_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27___lam__0___boxed(lean_object* v_step_451_, lean_object* v_start_452_, lean_object* v_i_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l_Array_range_x27___lam__0(v_step_451_, v_start_452_, v_i_453_);
lean_dec(v_i_453_);
lean_dec(v_start_452_);
lean_dec(v_step_451_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27(lean_object* v_start_455_, lean_object* v_size_456_, lean_object* v_step_457_){
_start:
{
lean_object* v___f_458_; lean_object* v___x_459_; 
v___f_458_ = lean_alloc_closure((void*)(l_Array_range_x27___lam__0___boxed), 3, 2);
lean_closure_set(v___f_458_, 0, v_step_457_);
lean_closure_set(v___f_458_, 1, v_start_455_);
v___x_459_ = l_Array_ofFn___redArg(v_size_456_, v___f_458_);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l_Array_singleton___redArg(lean_object* v_v_460_){
_start:
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_461_ = lean_unsigned_to_nat(1u);
v___x_462_ = lean_mk_empty_array_with_capacity(v___x_461_);
v___x_463_ = lean_array_push(v___x_462_, v_v_460_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_Array_singleton(lean_object* v_00_u03b1_464_, lean_object* v_v_465_){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_466_ = lean_unsigned_to_nat(1u);
v___x_467_ = lean_mk_empty_array_with_capacity(v___x_466_);
v___x_468_ = lean_array_push(v___x_467_, v_v_465_);
return v___x_468_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___redArg(lean_object* v_inst_469_, lean_object* v_xs_470_){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_471_ = lean_array_get_size(v_xs_470_);
v___x_472_ = lean_unsigned_to_nat(1u);
v___x_473_ = lean_nat_sub(v___x_471_, v___x_472_);
v___x_474_ = lean_array_get_borrowed(v_inst_469_, v_xs_470_, v___x_473_);
lean_dec(v___x_473_);
lean_inc(v___x_474_);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___redArg___boxed(lean_object* v_inst_475_, lean_object* v_xs_476_){
_start:
{
lean_object* v_res_477_; 
v_res_477_ = l_Array_back_x21___redArg(v_inst_475_, v_xs_476_);
lean_dec_ref(v_xs_476_);
lean_dec(v_inst_475_);
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21(lean_object* v_00_u03b1_478_, lean_object* v_inst_479_, lean_object* v_xs_480_){
_start:
{
lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_481_ = lean_array_get_size(v_xs_480_);
v___x_482_ = lean_unsigned_to_nat(1u);
v___x_483_ = lean_nat_sub(v___x_481_, v___x_482_);
v___x_484_ = lean_array_get_borrowed(v_inst_479_, v_xs_480_, v___x_483_);
lean_dec(v___x_483_);
lean_inc(v___x_484_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___boxed(lean_object* v_00_u03b1_485_, lean_object* v_inst_486_, lean_object* v_xs_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_Array_back_x21(v_00_u03b1_485_, v_inst_486_, v_xs_487_);
lean_dec_ref(v_xs_487_);
lean_dec(v_inst_486_);
return v_res_488_;
}
}
static lean_object* _init_l_Array_back___auto__1(void){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Array_back___redArg(lean_object* v_xs_490_){
_start:
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_491_ = lean_array_get_size(v_xs_490_);
v___x_492_ = lean_unsigned_to_nat(1u);
v___x_493_ = lean_nat_sub(v___x_491_, v___x_492_);
v___x_494_ = lean_array_fget_borrowed(v_xs_490_, v___x_493_);
lean_dec(v___x_493_);
lean_inc(v___x_494_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Array_back___redArg___boxed(lean_object* v_xs_495_){
_start:
{
lean_object* v_res_496_; 
v_res_496_ = l_Array_back___redArg(v_xs_495_);
lean_dec_ref(v_xs_495_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Array_back(lean_object* v_00_u03b1_497_, lean_object* v_xs_498_, lean_object* v_h_499_){
_start:
{
lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_500_ = lean_array_get_size(v_xs_498_);
v___x_501_ = lean_unsigned_to_nat(1u);
v___x_502_ = lean_nat_sub(v___x_500_, v___x_501_);
v___x_503_ = lean_array_fget_borrowed(v_xs_498_, v___x_502_);
lean_dec(v___x_502_);
lean_inc(v___x_503_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_Array_back___boxed(lean_object* v_00_u03b1_504_, lean_object* v_xs_505_, lean_object* v_h_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l_Array_back(v_00_u03b1_504_, v_xs_505_, v_h_506_);
lean_dec_ref(v_xs_505_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___redArg(lean_object* v_xs_508_){
_start:
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; uint8_t v___x_512_; 
v___x_509_ = lean_array_get_size(v_xs_508_);
v___x_510_ = lean_unsigned_to_nat(1u);
v___x_511_ = lean_nat_sub(v___x_509_, v___x_510_);
v___x_512_ = lean_nat_dec_lt(v___x_511_, v___x_509_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; 
lean_dec(v___x_511_);
v___x_513_ = lean_box(0);
return v___x_513_;
}
else
{
lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_514_ = lean_array_fget_borrowed(v_xs_508_, v___x_511_);
lean_dec(v___x_511_);
lean_inc(v___x_514_);
v___x_515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
return v___x_515_;
}
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___redArg___boxed(lean_object* v_xs_516_){
_start:
{
lean_object* v_res_517_; 
v_res_517_ = l_Array_back_x3f___redArg(v_xs_516_);
lean_dec_ref(v_xs_516_);
return v_res_517_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f(lean_object* v_00_u03b1_518_, lean_object* v_xs_519_){
_start:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; uint8_t v___x_523_; 
v___x_520_ = lean_array_get_size(v_xs_519_);
v___x_521_ = lean_unsigned_to_nat(1u);
v___x_522_ = lean_nat_sub(v___x_520_, v___x_521_);
v___x_523_ = lean_nat_dec_lt(v___x_522_, v___x_520_);
if (v___x_523_ == 0)
{
lean_object* v___x_524_; 
lean_dec(v___x_522_);
v___x_524_ = lean_box(0);
return v___x_524_;
}
else
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = lean_array_fget_borrowed(v_xs_519_, v___x_522_);
lean_dec(v___x_522_);
lean_inc(v___x_525_);
v___x_526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_526_, 0, v___x_525_);
return v___x_526_;
}
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___boxed(lean_object* v_00_u03b1_527_, lean_object* v_xs_528_){
_start:
{
lean_object* v_res_529_; 
v_res_529_ = l_Array_back_x3f(v_00_u03b1_527_, v_xs_528_);
lean_dec_ref(v_xs_528_);
return v_res_529_;
}
}
static lean_object* _init_l_Array_swapAt___auto__1(void){
_start:
{
lean_object* v___x_530_; 
v___x_530_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___redArg(lean_object* v_xs_531_, lean_object* v_i_532_, lean_object* v_v_533_){
_start:
{
lean_object* v_e_534_; lean_object* v_xs_x27_535_; lean_object* v___x_536_; 
v_e_534_ = lean_array_fget(v_xs_531_, v_i_532_);
v_xs_x27_535_ = lean_array_fset(v_xs_531_, v_i_532_, v_v_533_);
v___x_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_536_, 0, v_e_534_);
lean_ctor_set(v___x_536_, 1, v_xs_x27_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___redArg___boxed(lean_object* v_xs_537_, lean_object* v_i_538_, lean_object* v_v_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l_Array_swapAt___redArg(v_xs_537_, v_i_538_, v_v_539_);
lean_dec(v_i_538_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt(lean_object* v_00_u03b1_541_, lean_object* v_xs_542_, lean_object* v_i_543_, lean_object* v_v_544_, lean_object* v_hi_545_){
_start:
{
lean_object* v_e_546_; lean_object* v_xs_x27_547_; lean_object* v___x_548_; 
v_e_546_ = lean_array_fget(v_xs_542_, v_i_543_);
v_xs_x27_547_ = lean_array_fset(v_xs_542_, v_i_543_, v_v_544_);
v___x_548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_548_, 0, v_e_546_);
lean_ctor_set(v___x_548_, 1, v_xs_x27_547_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___boxed(lean_object* v_00_u03b1_549_, lean_object* v_xs_550_, lean_object* v_i_551_, lean_object* v_v_552_, lean_object* v_hi_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = l_Array_swapAt(v_00_u03b1_549_, v_xs_550_, v_i_551_, v_v_552_, v_hi_553_);
lean_dec(v_i_551_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg(lean_object* v_xs_559_, lean_object* v_i_560_, lean_object* v_v_561_){
_start:
{
lean_object* v___x_562_; uint8_t v___x_563_; 
v___x_562_ = lean_array_get_size(v_xs_559_);
v___x_563_ = lean_nat_dec_lt(v_i_560_, v___x_562_);
if (v___x_563_ == 0)
{
lean_object* v_this_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v_this_564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_564_, 0, v_v_561_);
lean_ctor_set(v_this_564_, 1, v_xs_559_);
v___x_565_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_566_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__1));
v___x_567_ = lean_unsigned_to_nat(468u);
v___x_568_ = lean_unsigned_to_nat(4u);
v___x_569_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__2));
v___x_570_ = l_Nat_reprFast(v_i_560_);
v___x_571_ = lean_string_append(v___x_569_, v___x_570_);
lean_dec_ref(v___x_570_);
v___x_572_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__3));
v___x_573_ = lean_string_append(v___x_571_, v___x_572_);
v___x_574_ = l_mkPanicMessageWithDecl(v___x_565_, v___x_566_, v___x_567_, v___x_568_, v___x_573_);
lean_dec_ref(v___x_573_);
v___x_575_ = l_panic___redArg(v_this_564_, v___x_574_);
lean_dec_ref_known(v_this_564_, 2);
return v___x_575_;
}
else
{
lean_object* v_e_576_; lean_object* v_xs_x27_577_; lean_object* v___x_578_; 
v_e_576_ = lean_array_fget(v_xs_559_, v_i_560_);
v_xs_x27_577_ = lean_array_fset(v_xs_559_, v_i_560_, v_v_561_);
v___x_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_578_, 0, v_e_576_);
lean_ctor_set(v___x_578_, 1, v_xs_x27_577_);
return v___x_578_;
}
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg___boxed(lean_object* v_xs_579_, lean_object* v_i_580_, lean_object* v_v_581_){
_start:
{
lean_object* v_res_582_; 
v_res_582_ = l_Array_swapAt_x21___redArg(v_xs_579_, v_i_580_, v_v_581_);
lean_dec(v_i_580_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21(lean_object* v_00_u03b1_583_, lean_object* v_xs_584_, lean_object* v_i_585_, lean_object* v_v_586_){
_start:
{
lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_587_ = lean_array_get_size(v_xs_584_);
v___x_588_ = lean_nat_dec_lt(v_i_585_, v___x_587_);
if (v___x_588_ == 0)
{
lean_object* v_this_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v_this_589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_589_, 0, v_v_586_);
lean_ctor_set(v_this_589_, 1, v_xs_584_);
v___x_590_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_591_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__1));
v___x_592_ = lean_unsigned_to_nat(468u);
v___x_593_ = lean_unsigned_to_nat(4u);
v___x_594_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__2));
v___x_595_ = l_Nat_reprFast(v_i_585_);
v___x_596_ = lean_string_append(v___x_594_, v___x_595_);
lean_dec_ref(v___x_595_);
v___x_597_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__3));
v___x_598_ = lean_string_append(v___x_596_, v___x_597_);
v___x_599_ = l_mkPanicMessageWithDecl(v___x_590_, v___x_591_, v___x_592_, v___x_593_, v___x_598_);
lean_dec_ref(v___x_598_);
v___x_600_ = l_panic___redArg(v_this_589_, v___x_599_);
lean_dec_ref_known(v_this_589_, 2);
return v___x_600_;
}
else
{
lean_object* v_e_601_; lean_object* v_xs_x27_602_; lean_object* v___x_603_; 
v_e_601_ = lean_array_fget(v_xs_584_, v_i_585_);
v_xs_x27_602_ = lean_array_fset(v_xs_584_, v_i_585_, v_v_586_);
v___x_603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_603_, 0, v_e_601_);
lean_ctor_set(v___x_603_, 1, v_xs_x27_602_);
return v___x_603_;
}
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___boxed(lean_object* v_00_u03b1_604_, lean_object* v_xs_605_, lean_object* v_i_606_, lean_object* v_v_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l_Array_swapAt_x21(v_00_u03b1_604_, v_xs_605_, v_i_606_, v_v_607_);
lean_dec(v_i_606_);
return v_res_608_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(lean_object* v_x_609_, lean_object* v_x_610_){
_start:
{
lean_object* v_zero_611_; uint8_t v_isZero_612_; 
v_zero_611_ = lean_unsigned_to_nat(0u);
v_isZero_612_ = lean_nat_dec_eq(v_x_609_, v_zero_611_);
if (v_isZero_612_ == 1)
{
lean_dec(v_x_609_);
return v_x_610_;
}
else
{
lean_object* v_one_613_; lean_object* v_n_614_; lean_object* v___x_615_; 
v_one_613_ = lean_unsigned_to_nat(1u);
v_n_614_ = lean_nat_sub(v_x_609_, v_one_613_);
lean_dec(v_x_609_);
v___x_615_ = lean_array_pop(v_x_610_);
v_x_609_ = v_n_614_;
v_x_610_ = v___x_615_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop(lean_object* v_00_u03b1_617_, lean_object* v_x_618_, lean_object* v_x_619_){
_start:
{
lean_object* v___x_620_; 
v___x_620_ = l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(v_x_618_, v_x_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___redArg(lean_object* v_xs_621_, lean_object* v_n_622_){
_start:
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_623_ = lean_array_get_size(v_xs_621_);
v___x_624_ = lean_nat_sub(v___x_623_, v_n_622_);
v___x_625_ = l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(v___x_624_, v_xs_621_);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___redArg___boxed(lean_object* v_xs_626_, lean_object* v_n_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_Array_shrink___redArg(v_xs_626_, v_n_627_);
lean_dec(v_n_627_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink(lean_object* v_00_u03b1_629_, lean_object* v_xs_630_, lean_object* v_n_631_){
_start:
{
lean_object* v___x_632_; 
v___x_632_ = l_Array_shrink___redArg(v_xs_630_, v_n_631_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___boxed(lean_object* v_00_u03b1_633_, lean_object* v_xs_634_, lean_object* v_n_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Array_shrink(v_00_u03b1_633_, v_xs_634_, v_n_635_);
lean_dec(v_n_635_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Array_take___redArg(lean_object* v_xs_637_, lean_object* v_i_638_){
_start:
{
lean_object* v___x_639_; lean_object* v___x_640_; 
v___x_639_ = lean_unsigned_to_nat(0u);
v___x_640_ = l_Array_extract___redArg(v_xs_637_, v___x_639_, v_i_638_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* l_Array_take___redArg___boxed(lean_object* v_xs_641_, lean_object* v_i_642_){
_start:
{
lean_object* v_res_643_; 
v_res_643_ = l_Array_take___redArg(v_xs_641_, v_i_642_);
lean_dec_ref(v_xs_641_);
return v_res_643_;
}
}
LEAN_EXPORT lean_object* l_Array_take(lean_object* v_00_u03b1_644_, lean_object* v_xs_645_, lean_object* v_i_646_){
_start:
{
lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_647_ = lean_unsigned_to_nat(0u);
v___x_648_ = l_Array_extract___redArg(v_xs_645_, v___x_647_, v_i_646_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l_Array_take___boxed(lean_object* v_00_u03b1_649_, lean_object* v_xs_650_, lean_object* v_i_651_){
_start:
{
lean_object* v_res_652_; 
v_res_652_ = l_Array_take(v_00_u03b1_649_, v_xs_650_, v_i_651_);
lean_dec_ref(v_xs_650_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___redArg(lean_object* v_xs_653_, lean_object* v_i_654_){
_start:
{
lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_655_ = lean_array_get_size(v_xs_653_);
v___x_656_ = l_Array_extract___redArg(v_xs_653_, v_i_654_, v___x_655_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___redArg___boxed(lean_object* v_xs_657_, lean_object* v_i_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = l_Array_drop___redArg(v_xs_657_, v_i_658_);
lean_dec_ref(v_xs_657_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Array_drop(lean_object* v_00_u03b1_660_, lean_object* v_xs_661_, lean_object* v_i_662_){
_start:
{
lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_663_ = lean_array_get_size(v_xs_661_);
v___x_664_ = l_Array_extract___redArg(v_xs_661_, v_i_662_, v___x_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___boxed(lean_object* v_00_u03b1_665_, lean_object* v_xs_666_, lean_object* v_i_667_){
_start:
{
lean_object* v_res_668_; 
v_res_668_ = l_Array_drop(v_00_u03b1_665_, v_xs_666_, v_i_667_);
lean_dec_ref(v_xs_666_);
return v_res_668_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0(lean_object* v_xs_x27_669_, lean_object* v_i_670_, lean_object* v_toPure_671_, lean_object* v_v_672_){
_start:
{
lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_673_ = lean_array_fset(v_xs_x27_669_, v_i_670_, v_v_672_);
v___x_674_ = lean_apply_2(v_toPure_671_, lean_box(0), v___x_673_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0___boxed(lean_object* v_xs_x27_675_, lean_object* v_i_676_, lean_object* v_toPure_677_, lean_object* v_v_678_){
_start:
{
lean_object* v_res_679_; 
v_res_679_ = l_Array_modifyMUnsafe___redArg___lam__0(v_xs_x27_675_, v_i_676_, v_toPure_677_, v_v_678_);
lean_dec(v_i_676_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg(lean_object* v_inst_680_, lean_object* v_xs_681_, lean_object* v_i_682_, lean_object* v_f_683_){
_start:
{
lean_object* v_toApplicative_684_; lean_object* v_toBind_685_; lean_object* v_toPure_686_; lean_object* v___x_687_; uint8_t v___x_688_; 
v_toApplicative_684_ = lean_ctor_get(v_inst_680_, 0);
lean_inc_ref(v_toApplicative_684_);
v_toBind_685_ = lean_ctor_get(v_inst_680_, 1);
lean_inc(v_toBind_685_);
lean_dec_ref(v_inst_680_);
v_toPure_686_ = lean_ctor_get(v_toApplicative_684_, 1);
lean_inc(v_toPure_686_);
lean_dec_ref(v_toApplicative_684_);
v___x_687_ = lean_array_get_size(v_xs_681_);
v___x_688_ = lean_nat_dec_lt(v_i_682_, v___x_687_);
if (v___x_688_ == 0)
{
lean_object* v___x_689_; 
lean_dec(v_toBind_685_);
lean_dec(v_f_683_);
lean_dec(v_i_682_);
v___x_689_ = lean_apply_2(v_toPure_686_, lean_box(0), v_xs_681_);
return v___x_689_;
}
else
{
lean_object* v_v_690_; lean_object* v___x_691_; lean_object* v_xs_x27_692_; lean_object* v___f_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
v_v_690_ = lean_array_fget(v_xs_681_, v_i_682_);
v___x_691_ = lean_box(0);
v_xs_x27_692_ = lean_array_fset(v_xs_681_, v_i_682_, v___x_691_);
v___f_693_ = lean_alloc_closure((void*)(l_Array_modifyMUnsafe___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_693_, 0, v_xs_x27_692_);
lean_closure_set(v___f_693_, 1, v_i_682_);
lean_closure_set(v___f_693_, 2, v_toPure_686_);
v___x_694_ = lean_apply_1(v_f_683_, v_v_690_);
v___x_695_ = lean_apply_4(v_toBind_685_, lean_box(0), lean_box(0), v___x_694_, v___f_693_);
return v___x_695_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe(lean_object* v_00_u03b1_696_, lean_object* v_m_697_, lean_object* v_inst_698_, lean_object* v_xs_699_, lean_object* v_i_700_, lean_object* v_f_701_){
_start:
{
lean_object* v_toApplicative_702_; lean_object* v_toBind_703_; lean_object* v_toPure_704_; lean_object* v___x_705_; uint8_t v___x_706_; 
v_toApplicative_702_ = lean_ctor_get(v_inst_698_, 0);
lean_inc_ref(v_toApplicative_702_);
v_toBind_703_ = lean_ctor_get(v_inst_698_, 1);
lean_inc(v_toBind_703_);
lean_dec_ref(v_inst_698_);
v_toPure_704_ = lean_ctor_get(v_toApplicative_702_, 1);
lean_inc(v_toPure_704_);
lean_dec_ref(v_toApplicative_702_);
v___x_705_ = lean_array_get_size(v_xs_699_);
v___x_706_ = lean_nat_dec_lt(v_i_700_, v___x_705_);
if (v___x_706_ == 0)
{
lean_object* v___x_707_; 
lean_dec(v_toBind_703_);
lean_dec(v_f_701_);
lean_dec(v_i_700_);
v___x_707_ = lean_apply_2(v_toPure_704_, lean_box(0), v_xs_699_);
return v___x_707_;
}
else
{
lean_object* v_v_708_; lean_object* v___x_709_; lean_object* v_xs_x27_710_; lean_object* v___f_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v_v_708_ = lean_array_fget(v_xs_699_, v_i_700_);
v___x_709_ = lean_box(0);
v_xs_x27_710_ = lean_array_fset(v_xs_699_, v_i_700_, v___x_709_);
v___f_711_ = lean_alloc_closure((void*)(l_Array_modifyMUnsafe___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_711_, 0, v_xs_x27_710_);
lean_closure_set(v___f_711_, 1, v_i_700_);
lean_closure_set(v___f_711_, 2, v_toPure_704_);
v___x_712_ = lean_apply_1(v_f_701_, v_v_708_);
v___x_713_ = lean_apply_4(v_toBind_703_, lean_box(0), lean_box(0), v___x_712_, v___f_711_);
return v___x_713_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___redArg(lean_object* v_xs_714_, lean_object* v_i_715_, lean_object* v_f_716_){
_start:
{
lean_object* v___x_717_; uint8_t v___x_718_; 
v___x_717_ = lean_array_get_size(v_xs_714_);
v___x_718_ = lean_nat_dec_lt(v_i_715_, v___x_717_);
if (v___x_718_ == 0)
{
lean_dec(v_f_716_);
return v_xs_714_;
}
else
{
lean_object* v_v_719_; lean_object* v___x_720_; lean_object* v_xs_x27_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v_v_719_ = lean_array_fget(v_xs_714_, v_i_715_);
v___x_720_ = lean_box(0);
v_xs_x27_721_ = lean_array_fset(v_xs_714_, v_i_715_, v___x_720_);
v___x_722_ = lean_apply_1(v_f_716_, v_v_719_);
v___x_723_ = lean_array_fset(v_xs_x27_721_, v_i_715_, v___x_722_);
return v___x_723_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___redArg___boxed(lean_object* v_xs_724_, lean_object* v_i_725_, lean_object* v_f_726_){
_start:
{
lean_object* v_res_727_; 
v_res_727_ = l_Array_modify___redArg(v_xs_724_, v_i_725_, v_f_726_);
lean_dec(v_i_725_);
return v_res_727_;
}
}
LEAN_EXPORT lean_object* l_Array_modify(lean_object* v_00_u03b1_728_, lean_object* v_xs_729_, lean_object* v_i_730_, lean_object* v_f_731_){
_start:
{
lean_object* v___x_732_; uint8_t v___x_733_; 
v___x_732_ = lean_array_get_size(v_xs_729_);
v___x_733_ = lean_nat_dec_lt(v_i_730_, v___x_732_);
if (v___x_733_ == 0)
{
lean_dec(v_f_731_);
return v_xs_729_;
}
else
{
lean_object* v_v_734_; lean_object* v___x_735_; lean_object* v_xs_x27_736_; lean_object* v___x_737_; lean_object* v___x_738_; 
v_v_734_ = lean_array_fget(v_xs_729_, v_i_730_);
v___x_735_ = lean_box(0);
v_xs_x27_736_ = lean_array_fset(v_xs_729_, v_i_730_, v___x_735_);
v___x_737_ = lean_apply_1(v_f_731_, v_v_734_);
v___x_738_ = lean_array_fset(v_xs_x27_736_, v_i_730_, v___x_737_);
return v___x_738_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___boxed(lean_object* v_00_u03b1_739_, lean_object* v_xs_740_, lean_object* v_i_741_, lean_object* v_f_742_){
_start:
{
lean_object* v_res_743_; 
v_res_743_ = l_Array_modify(v_00_u03b1_739_, v_xs_740_, v_i_741_, v_f_742_);
lean_dec(v_i_741_);
return v_res_743_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg(lean_object* v_xs_744_, lean_object* v_idx_745_, lean_object* v_f_746_){
_start:
{
lean_object* v___x_747_; uint8_t v___x_748_; 
v___x_747_ = lean_array_get_size(v_xs_744_);
v___x_748_ = lean_nat_dec_lt(v_idx_745_, v___x_747_);
if (v___x_748_ == 0)
{
lean_dec(v_f_746_);
return v_xs_744_;
}
else
{
lean_object* v_v_749_; lean_object* v___x_750_; lean_object* v_xs_x27_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v_v_749_ = lean_array_fget(v_xs_744_, v_idx_745_);
v___x_750_ = lean_box(0);
v_xs_x27_751_ = lean_array_fset(v_xs_744_, v_idx_745_, v___x_750_);
v___x_752_ = lean_apply_1(v_f_746_, v_v_749_);
v___x_753_ = lean_array_fset(v_xs_x27_751_, v_idx_745_, v___x_752_);
return v___x_753_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg___boxed(lean_object* v_xs_754_, lean_object* v_idx_755_, lean_object* v_f_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l_Array_modifyOp___redArg(v_xs_754_, v_idx_755_, v_f_756_);
lean_dec(v_idx_755_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp(lean_object* v_00_u03b1_758_, lean_object* v_xs_759_, lean_object* v_idx_760_, lean_object* v_f_761_){
_start:
{
lean_object* v___x_762_; uint8_t v___x_763_; 
v___x_762_ = lean_array_get_size(v_xs_759_);
v___x_763_ = lean_nat_dec_lt(v_idx_760_, v___x_762_);
if (v___x_763_ == 0)
{
lean_dec(v_f_761_);
return v_xs_759_;
}
else
{
lean_object* v_v_764_; lean_object* v___x_765_; lean_object* v_xs_x27_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
v_v_764_ = lean_array_fget(v_xs_759_, v_idx_760_);
v___x_765_ = lean_box(0);
v_xs_x27_766_ = lean_array_fset(v_xs_759_, v_idx_760_, v___x_765_);
v___x_767_ = lean_apply_1(v_f_761_, v_v_764_);
v___x_768_ = lean_array_fset(v_xs_x27_766_, v_idx_760_, v___x_767_);
return v___x_768_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___boxed(lean_object* v_00_u03b1_769_, lean_object* v_xs_770_, lean_object* v_idx_771_, lean_object* v_f_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l_Array_modifyOp(v_00_u03b1_769_, v_xs_770_, v_idx_771_, v_f_772_);
lean_dec(v_idx_771_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0___boxed(lean_object* v_toPure_774_, lean_object* v_i_775_, lean_object* v_inst_776_, lean_object* v_as_777_, lean_object* v_f_778_, lean_object* v_sz_779_, lean_object* v_____do__lift_780_){
_start:
{
size_t v_i_boxed_781_; size_t v_sz_boxed_782_; lean_object* v_res_783_; 
v_i_boxed_781_ = lean_unbox_usize(v_i_775_);
lean_dec(v_i_775_);
v_sz_boxed_782_ = lean_unbox_usize(v_sz_779_);
lean_dec(v_sz_779_);
v_res_783_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0(v_toPure_774_, v_i_boxed_781_, v_inst_776_, v_as_777_, v_f_778_, v_sz_boxed_782_, v_____do__lift_780_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(lean_object* v_inst_784_, lean_object* v_as_785_, lean_object* v_f_786_, size_t v_sz_787_, size_t v_i_788_, lean_object* v_b_789_){
_start:
{
lean_object* v_toApplicative_790_; lean_object* v_toBind_791_; lean_object* v_toPure_792_; uint8_t v___x_793_; 
v_toApplicative_790_ = lean_ctor_get(v_inst_784_, 0);
v_toBind_791_ = lean_ctor_get(v_inst_784_, 1);
lean_inc(v_toBind_791_);
v_toPure_792_ = lean_ctor_get(v_toApplicative_790_, 1);
lean_inc(v_toPure_792_);
v___x_793_ = lean_usize_dec_lt(v_i_788_, v_sz_787_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; 
lean_dec(v_toBind_791_);
lean_dec(v_f_786_);
lean_dec_ref(v_as_785_);
lean_dec_ref(v_inst_784_);
v___x_794_ = lean_apply_2(v_toPure_792_, lean_box(0), v_b_789_);
return v___x_794_;
}
else
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___f_797_; lean_object* v_a_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_795_ = lean_box_usize(v_i_788_);
v___x_796_ = lean_box_usize(v_sz_787_);
lean_inc(v_f_786_);
lean_inc_ref(v_as_785_);
v___f_797_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_797_, 0, v_toPure_792_);
lean_closure_set(v___f_797_, 1, v___x_795_);
lean_closure_set(v___f_797_, 2, v_inst_784_);
lean_closure_set(v___f_797_, 3, v_as_785_);
lean_closure_set(v___f_797_, 4, v_f_786_);
lean_closure_set(v___f_797_, 5, v___x_796_);
v_a_798_ = lean_array_uget(v_as_785_, v_i_788_);
lean_dec_ref(v_as_785_);
v___x_799_ = lean_apply_3(v_f_786_, v_a_798_, lean_box(0), v_b_789_);
v___x_800_ = lean_apply_4(v_toBind_791_, lean_box(0), lean_box(0), v___x_799_, v___f_797_);
return v___x_800_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0(lean_object* v_toPure_801_, size_t v_i_802_, lean_object* v_inst_803_, lean_object* v_as_804_, lean_object* v_f_805_, size_t v_sz_806_, lean_object* v_____do__lift_807_){
_start:
{
if (lean_obj_tag(v_____do__lift_807_) == 0)
{
lean_object* v_a_808_; lean_object* v___x_809_; 
lean_dec(v_f_805_);
lean_dec_ref(v_as_804_);
lean_dec_ref(v_inst_803_);
v_a_808_ = lean_ctor_get(v_____do__lift_807_, 0);
lean_inc(v_a_808_);
lean_dec_ref_known(v_____do__lift_807_, 1);
v___x_809_ = lean_apply_2(v_toPure_801_, lean_box(0), v_a_808_);
return v___x_809_;
}
else
{
lean_object* v_a_810_; size_t v___x_811_; size_t v___x_812_; lean_object* v___x_813_; 
lean_dec(v_toPure_801_);
v_a_810_ = lean_ctor_get(v_____do__lift_807_, 0);
lean_inc(v_a_810_);
lean_dec_ref_known(v_____do__lift_807_, 1);
v___x_811_ = ((size_t)1ULL);
v___x_812_ = lean_usize_add(v_i_802_, v___x_811_);
v___x_813_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_803_, v_as_804_, v_f_805_, v_sz_806_, v___x_812_, v_a_810_);
return v___x_813_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___boxed(lean_object* v_inst_814_, lean_object* v_as_815_, lean_object* v_f_816_, lean_object* v_sz_817_, lean_object* v_i_818_, lean_object* v_b_819_){
_start:
{
size_t v_sz_boxed_820_; size_t v_i_boxed_821_; lean_object* v_res_822_; 
v_sz_boxed_820_ = lean_unbox_usize(v_sz_817_);
lean_dec(v_sz_817_);
v_i_boxed_821_ = lean_unbox_usize(v_i_818_);
lean_dec(v_i_818_);
v_res_822_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_814_, v_as_815_, v_f_816_, v_sz_boxed_820_, v_i_boxed_821_, v_b_819_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object* v_00_u03b1_823_, lean_object* v_00_u03b2_824_, lean_object* v_m_825_, lean_object* v_inst_826_, lean_object* v_as_827_, lean_object* v_f_828_, size_t v_sz_829_, size_t v_i_830_, lean_object* v_b_831_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_826_, v_as_827_, v_f_828_, v_sz_829_, v_i_830_, v_b_831_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___boxed(lean_object* v_00_u03b1_833_, lean_object* v_00_u03b2_834_, lean_object* v_m_835_, lean_object* v_inst_836_, lean_object* v_as_837_, lean_object* v_f_838_, lean_object* v_sz_839_, lean_object* v_i_840_, lean_object* v_b_841_){
_start:
{
size_t v_sz_boxed_842_; size_t v_i_boxed_843_; lean_object* v_res_844_; 
v_sz_boxed_842_ = lean_unbox_usize(v_sz_839_);
lean_dec(v_sz_839_);
v_i_boxed_843_ = lean_unbox_usize(v_i_840_);
lean_dec(v_i_840_);
v_res_844_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(v_00_u03b1_833_, v_00_u03b2_834_, v_m_835_, v_inst_836_, v_as_837_, v_f_838_, v_sz_boxed_842_, v_i_boxed_843_, v_b_841_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe___redArg(lean_object* v_inst_845_, lean_object* v_as_846_, lean_object* v_b_847_, lean_object* v_f_848_){
_start:
{
size_t v_sz_849_; size_t v___x_850_; lean_object* v___x_851_; 
v_sz_849_ = lean_array_size(v_as_846_);
v___x_850_ = ((size_t)0ULL);
v___x_851_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_845_, v_as_846_, v_f_848_, v_sz_849_, v___x_850_, v_b_847_);
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe(lean_object* v_00_u03b1_852_, lean_object* v_00_u03b2_853_, lean_object* v_m_854_, lean_object* v_inst_855_, lean_object* v_as_856_, lean_object* v_b_857_, lean_object* v_f_858_){
_start:
{
size_t v_sz_859_; size_t v___x_860_; lean_object* v___x_861_; 
v_sz_859_ = lean_array_size(v_as_856_);
v___x_860_ = ((size_t)0ULL);
v___x_861_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_855_, v_as_856_, v_f_858_, v_sz_859_, v___x_860_, v_b_857_);
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0___boxed(lean_object* v_toPure_862_, lean_object* v_inst_863_, lean_object* v_as_864_, lean_object* v_f_865_, lean_object* v_n_866_, lean_object* v_____do__lift_867_){
_start:
{
lean_object* v_res_868_; 
v_res_868_ = l_Array_forIn_x27_loop___redArg___lam__0(v_toPure_862_, v_inst_863_, v_as_864_, v_f_865_, v_n_866_, v_____do__lift_867_);
lean_dec(v_n_866_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg(lean_object* v_inst_869_, lean_object* v_as_870_, lean_object* v_f_871_, lean_object* v_i_872_, lean_object* v_b_873_){
_start:
{
lean_object* v_toApplicative_874_; lean_object* v_toBind_875_; lean_object* v_toPure_876_; lean_object* v_zero_877_; uint8_t v_isZero_878_; 
v_toApplicative_874_ = lean_ctor_get(v_inst_869_, 0);
v_toBind_875_ = lean_ctor_get(v_inst_869_, 1);
lean_inc(v_toBind_875_);
v_toPure_876_ = lean_ctor_get(v_toApplicative_874_, 1);
lean_inc(v_toPure_876_);
v_zero_877_ = lean_unsigned_to_nat(0u);
v_isZero_878_ = lean_nat_dec_eq(v_i_872_, v_zero_877_);
if (v_isZero_878_ == 1)
{
lean_object* v___x_879_; 
lean_dec(v_toBind_875_);
lean_dec(v_f_871_);
lean_dec_ref(v_as_870_);
lean_dec_ref(v_inst_869_);
v___x_879_ = lean_apply_2(v_toPure_876_, lean_box(0), v_b_873_);
return v___x_879_;
}
else
{
lean_object* v_one_880_; lean_object* v_n_881_; lean_object* v___f_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v_one_880_ = lean_unsigned_to_nat(1u);
v_n_881_ = lean_nat_sub(v_i_872_, v_one_880_);
lean_inc(v_n_881_);
lean_inc(v_f_871_);
lean_inc_ref(v_as_870_);
v___f_882_ = lean_alloc_closure((void*)(l_Array_forIn_x27_loop___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_882_, 0, v_toPure_876_);
lean_closure_set(v___f_882_, 1, v_inst_869_);
lean_closure_set(v___f_882_, 2, v_as_870_);
lean_closure_set(v___f_882_, 3, v_f_871_);
lean_closure_set(v___f_882_, 4, v_n_881_);
v___x_883_ = lean_array_get_size(v_as_870_);
v___x_884_ = lean_nat_sub(v___x_883_, v_one_880_);
v___x_885_ = lean_nat_sub(v___x_884_, v_n_881_);
lean_dec(v_n_881_);
lean_dec(v___x_884_);
v___x_886_ = lean_array_fget(v_as_870_, v___x_885_);
lean_dec(v___x_885_);
lean_dec_ref(v_as_870_);
v___x_887_ = lean_apply_3(v_f_871_, v___x_886_, lean_box(0), v_b_873_);
v___x_888_ = lean_apply_4(v_toBind_875_, lean_box(0), lean_box(0), v___x_887_, v___f_882_);
return v___x_888_;
}
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0(lean_object* v_toPure_889_, lean_object* v_inst_890_, lean_object* v_as_891_, lean_object* v_f_892_, lean_object* v_n_893_, lean_object* v_____do__lift_894_){
_start:
{
if (lean_obj_tag(v_____do__lift_894_) == 0)
{
lean_object* v_a_895_; lean_object* v___x_896_; 
lean_dec(v_f_892_);
lean_dec_ref(v_as_891_);
lean_dec_ref(v_inst_890_);
v_a_895_ = lean_ctor_get(v_____do__lift_894_, 0);
lean_inc(v_a_895_);
lean_dec_ref_known(v_____do__lift_894_, 1);
v___x_896_ = lean_apply_2(v_toPure_889_, lean_box(0), v_a_895_);
return v___x_896_;
}
else
{
lean_object* v_a_897_; lean_object* v___x_898_; 
lean_dec(v_toPure_889_);
v_a_897_ = lean_ctor_get(v_____do__lift_894_, 0);
lean_inc(v_a_897_);
lean_dec_ref_known(v_____do__lift_894_, 1);
v___x_898_ = l_Array_forIn_x27_loop___redArg(v_inst_890_, v_as_891_, v_f_892_, v_n_893_, v_a_897_);
return v___x_898_;
}
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___boxed(lean_object* v_inst_899_, lean_object* v_as_900_, lean_object* v_f_901_, lean_object* v_i_902_, lean_object* v_b_903_){
_start:
{
lean_object* v_res_904_; 
v_res_904_ = l_Array_forIn_x27_loop___redArg(v_inst_899_, v_as_900_, v_f_901_, v_i_902_, v_b_903_);
lean_dec(v_i_902_);
return v_res_904_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop(lean_object* v_00_u03b1_905_, lean_object* v_00_u03b2_906_, lean_object* v_m_907_, lean_object* v_inst_908_, lean_object* v_as_909_, lean_object* v_f_910_, lean_object* v_i_911_, lean_object* v_h_912_, lean_object* v_b_913_){
_start:
{
lean_object* v___x_914_; 
v___x_914_ = l_Array_forIn_x27_loop___redArg(v_inst_908_, v_as_909_, v_f_910_, v_i_911_, v_b_913_);
return v___x_914_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___boxed(lean_object* v_00_u03b1_915_, lean_object* v_00_u03b2_916_, lean_object* v_m_917_, lean_object* v_inst_918_, lean_object* v_as_919_, lean_object* v_f_920_, lean_object* v_i_921_, lean_object* v_h_922_, lean_object* v_b_923_){
_start:
{
lean_object* v_res_924_; 
v_res_924_ = l_Array_forIn_x27_loop(v_00_u03b1_915_, v_00_u03b2_916_, v_m_917_, v_inst_918_, v_as_919_, v_f_920_, v_i_921_, v_h_922_, v_b_923_);
lean_dec(v_i_921_);
return v_res_924_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0(lean_object* v_inst_925_, lean_object* v_00_u03b2_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_){
_start:
{
size_t v_sz_930_; size_t v___x_931_; lean_object* v___x_932_; 
v_sz_930_ = lean_array_size(v___y_927_);
v___x_931_ = ((size_t)0ULL);
v___x_932_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_925_, v___y_927_, v___y_929_, v_sz_930_, v___x_931_, v___y_928_);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg(lean_object* v_inst_933_){
_start:
{
lean_object* v___f_934_; 
v___f_934_ = lean_alloc_closure((void*)(l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 5, 1);
lean_closure_set(v___f_934_, 0, v_inst_933_);
return v___f_934_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad(lean_object* v_00_u03b1_935_, lean_object* v_m_936_, lean_object* v_inst_937_){
_start:
{
lean_object* v___f_938_; 
v___f_938_ = lean_alloc_closure((void*)(l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 5, 1);
lean_closure_set(v___f_938_, 0, v_inst_937_);
return v___f_938_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0___boxed(lean_object* v_i_939_, lean_object* v_inst_940_, lean_object* v_f_941_, lean_object* v_as_942_, lean_object* v_stop_943_, lean_object* v_____do__lift_944_){
_start:
{
size_t v_i_boxed_945_; size_t v_stop_boxed_946_; lean_object* v_res_947_; 
v_i_boxed_945_ = lean_unbox_usize(v_i_939_);
lean_dec(v_i_939_);
v_stop_boxed_946_ = lean_unbox_usize(v_stop_943_);
lean_dec(v_stop_943_);
v_res_947_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0(v_i_boxed_945_, v_inst_940_, v_f_941_, v_as_942_, v_stop_boxed_946_, v_____do__lift_944_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(lean_object* v_inst_948_, lean_object* v_f_949_, lean_object* v_as_950_, size_t v_i_951_, size_t v_stop_952_, lean_object* v_b_953_){
_start:
{
lean_object* v_toApplicative_954_; lean_object* v_toBind_955_; lean_object* v_toPure_956_; uint8_t v___x_957_; 
v_toApplicative_954_ = lean_ctor_get(v_inst_948_, 0);
v_toBind_955_ = lean_ctor_get(v_inst_948_, 1);
lean_inc(v_toBind_955_);
v_toPure_956_ = lean_ctor_get(v_toApplicative_954_, 1);
v___x_957_ = lean_usize_dec_eq(v_i_951_, v_stop_952_);
if (v___x_957_ == 0)
{
lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___f_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_958_ = lean_box_usize(v_i_951_);
v___x_959_ = lean_box_usize(v_stop_952_);
lean_inc_ref(v_as_950_);
lean_inc(v_f_949_);
v___f_960_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_960_, 0, v___x_958_);
lean_closure_set(v___f_960_, 1, v_inst_948_);
lean_closure_set(v___f_960_, 2, v_f_949_);
lean_closure_set(v___f_960_, 3, v_as_950_);
lean_closure_set(v___f_960_, 4, v___x_959_);
v___x_961_ = lean_array_uget(v_as_950_, v_i_951_);
lean_dec_ref(v_as_950_);
v___x_962_ = lean_apply_2(v_f_949_, v_b_953_, v___x_961_);
v___x_963_ = lean_apply_4(v_toBind_955_, lean_box(0), lean_box(0), v___x_962_, v___f_960_);
return v___x_963_;
}
else
{
lean_object* v___x_964_; 
lean_inc(v_toPure_956_);
lean_dec(v_toBind_955_);
lean_dec_ref(v_as_950_);
lean_dec(v_f_949_);
lean_dec_ref(v_inst_948_);
v___x_964_ = lean_apply_2(v_toPure_956_, lean_box(0), v_b_953_);
return v___x_964_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0(size_t v_i_965_, lean_object* v_inst_966_, lean_object* v_f_967_, lean_object* v_as_968_, size_t v_stop_969_, lean_object* v_____do__lift_970_){
_start:
{
size_t v___x_971_; size_t v___x_972_; lean_object* v___x_973_; 
v___x_971_ = ((size_t)1ULL);
v___x_972_ = lean_usize_add(v_i_965_, v___x_971_);
v___x_973_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_966_, v_f_967_, v_as_968_, v___x_972_, v_stop_969_, v_____do__lift_970_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___boxed(lean_object* v_inst_974_, lean_object* v_f_975_, lean_object* v_as_976_, lean_object* v_i_977_, lean_object* v_stop_978_, lean_object* v_b_979_){
_start:
{
size_t v_i_boxed_980_; size_t v_stop_boxed_981_; lean_object* v_res_982_; 
v_i_boxed_980_ = lean_unbox_usize(v_i_977_);
lean_dec(v_i_977_);
v_stop_boxed_981_ = lean_unbox_usize(v_stop_978_);
lean_dec(v_stop_978_);
v_res_982_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_974_, v_f_975_, v_as_976_, v_i_boxed_980_, v_stop_boxed_981_, v_b_979_);
return v_res_982_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object* v_00_u03b1_983_, lean_object* v_00_u03b2_984_, lean_object* v_m_985_, lean_object* v_inst_986_, lean_object* v_f_987_, lean_object* v_as_988_, size_t v_i_989_, size_t v_stop_990_, lean_object* v_b_991_){
_start:
{
lean_object* v___x_992_; 
v___x_992_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_986_, v_f_987_, v_as_988_, v_i_989_, v_stop_990_, v_b_991_);
return v___x_992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___boxed(lean_object* v_00_u03b1_993_, lean_object* v_00_u03b2_994_, lean_object* v_m_995_, lean_object* v_inst_996_, lean_object* v_f_997_, lean_object* v_as_998_, lean_object* v_i_999_, lean_object* v_stop_1000_, lean_object* v_b_1001_){
_start:
{
size_t v_i_boxed_1002_; size_t v_stop_boxed_1003_; lean_object* v_res_1004_; 
v_i_boxed_1002_ = lean_unbox_usize(v_i_999_);
lean_dec(v_i_999_);
v_stop_boxed_1003_ = lean_unbox_usize(v_stop_1000_);
lean_dec(v_stop_1000_);
v_res_1004_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(v_00_u03b1_993_, v_00_u03b2_994_, v_m_995_, v_inst_996_, v_f_997_, v_as_998_, v_i_boxed_1002_, v_stop_boxed_1003_, v_b_1001_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg(lean_object* v_inst_1005_, lean_object* v_f_1006_, lean_object* v_init_1007_, lean_object* v_as_1008_, lean_object* v_start_1009_, lean_object* v_stop_1010_){
_start:
{
lean_object* v_toApplicative_1011_; lean_object* v_toPure_1012_; uint8_t v___x_1013_; 
v_toApplicative_1011_ = lean_ctor_get(v_inst_1005_, 0);
v_toPure_1012_ = lean_ctor_get(v_toApplicative_1011_, 1);
v___x_1013_ = lean_nat_dec_lt(v_start_1009_, v_stop_1010_);
if (v___x_1013_ == 0)
{
lean_object* v___x_1014_; 
lean_inc(v_toPure_1012_);
lean_dec_ref(v_as_1008_);
lean_dec(v_f_1006_);
lean_dec_ref(v_inst_1005_);
v___x_1014_ = lean_apply_2(v_toPure_1012_, lean_box(0), v_init_1007_);
return v___x_1014_;
}
else
{
lean_object* v___x_1015_; uint8_t v___x_1016_; 
v___x_1015_ = lean_array_get_size(v_as_1008_);
v___x_1016_ = lean_nat_dec_le(v_stop_1010_, v___x_1015_);
if (v___x_1016_ == 0)
{
uint8_t v___x_1017_; 
v___x_1017_ = lean_nat_dec_lt(v_start_1009_, v___x_1015_);
if (v___x_1017_ == 0)
{
lean_object* v___x_1018_; 
lean_inc(v_toPure_1012_);
lean_dec_ref(v_as_1008_);
lean_dec(v_f_1006_);
lean_dec_ref(v_inst_1005_);
v___x_1018_ = lean_apply_2(v_toPure_1012_, lean_box(0), v_init_1007_);
return v___x_1018_;
}
else
{
size_t v___x_1019_; size_t v___x_1020_; lean_object* v___x_1021_; 
v___x_1019_ = lean_usize_of_nat(v_start_1009_);
v___x_1020_ = lean_usize_of_nat(v___x_1015_);
v___x_1021_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1005_, v_f_1006_, v_as_1008_, v___x_1019_, v___x_1020_, v_init_1007_);
return v___x_1021_;
}
}
else
{
size_t v___x_1022_; size_t v___x_1023_; lean_object* v___x_1024_; 
v___x_1022_ = lean_usize_of_nat(v_start_1009_);
v___x_1023_ = lean_usize_of_nat(v_stop_1010_);
v___x_1024_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1005_, v_f_1006_, v_as_1008_, v___x_1022_, v___x_1023_, v_init_1007_);
return v___x_1024_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg___boxed(lean_object* v_inst_1025_, lean_object* v_f_1026_, lean_object* v_init_1027_, lean_object* v_as_1028_, lean_object* v_start_1029_, lean_object* v_stop_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l_Array_foldlMUnsafe___redArg(v_inst_1025_, v_f_1026_, v_init_1027_, v_as_1028_, v_start_1029_, v_stop_1030_);
lean_dec(v_stop_1030_);
lean_dec(v_start_1029_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe(lean_object* v_00_u03b1_1032_, lean_object* v_00_u03b2_1033_, lean_object* v_m_1034_, lean_object* v_inst_1035_, lean_object* v_f_1036_, lean_object* v_init_1037_, lean_object* v_as_1038_, lean_object* v_start_1039_, lean_object* v_stop_1040_){
_start:
{
lean_object* v_toApplicative_1041_; lean_object* v_toPure_1042_; uint8_t v___x_1043_; 
v_toApplicative_1041_ = lean_ctor_get(v_inst_1035_, 0);
v_toPure_1042_ = lean_ctor_get(v_toApplicative_1041_, 1);
v___x_1043_ = lean_nat_dec_lt(v_start_1039_, v_stop_1040_);
if (v___x_1043_ == 0)
{
lean_object* v___x_1044_; 
lean_inc(v_toPure_1042_);
lean_dec_ref(v_as_1038_);
lean_dec(v_f_1036_);
lean_dec_ref(v_inst_1035_);
v___x_1044_ = lean_apply_2(v_toPure_1042_, lean_box(0), v_init_1037_);
return v___x_1044_;
}
else
{
lean_object* v___x_1045_; uint8_t v___x_1046_; 
v___x_1045_ = lean_array_get_size(v_as_1038_);
v___x_1046_ = lean_nat_dec_le(v_stop_1040_, v___x_1045_);
if (v___x_1046_ == 0)
{
uint8_t v___x_1047_; 
v___x_1047_ = lean_nat_dec_lt(v_start_1039_, v___x_1045_);
if (v___x_1047_ == 0)
{
lean_object* v___x_1048_; 
lean_inc(v_toPure_1042_);
lean_dec_ref(v_as_1038_);
lean_dec(v_f_1036_);
lean_dec_ref(v_inst_1035_);
v___x_1048_ = lean_apply_2(v_toPure_1042_, lean_box(0), v_init_1037_);
return v___x_1048_;
}
else
{
size_t v___x_1049_; size_t v___x_1050_; lean_object* v___x_1051_; 
v___x_1049_ = lean_usize_of_nat(v_start_1039_);
v___x_1050_ = lean_usize_of_nat(v___x_1045_);
v___x_1051_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1035_, v_f_1036_, v_as_1038_, v___x_1049_, v___x_1050_, v_init_1037_);
return v___x_1051_;
}
}
else
{
size_t v___x_1052_; size_t v___x_1053_; lean_object* v___x_1054_; 
v___x_1052_ = lean_usize_of_nat(v_start_1039_);
v___x_1053_ = lean_usize_of_nat(v_stop_1040_);
v___x_1054_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1035_, v_f_1036_, v_as_1038_, v___x_1052_, v___x_1053_, v_init_1037_);
return v___x_1054_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___boxed(lean_object* v_00_u03b1_1055_, lean_object* v_00_u03b2_1056_, lean_object* v_m_1057_, lean_object* v_inst_1058_, lean_object* v_f_1059_, lean_object* v_init_1060_, lean_object* v_as_1061_, lean_object* v_start_1062_, lean_object* v_stop_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l_Array_foldlMUnsafe(v_00_u03b1_1055_, v_00_u03b2_1056_, v_m_1057_, v_inst_1058_, v_f_1059_, v_init_1060_, v_as_1061_, v_start_1062_, v_stop_1063_);
lean_dec(v_stop_1063_);
lean_dec(v_start_1062_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0___boxed(lean_object* v_j_1065_, lean_object* v_inst_1066_, lean_object* v_f_1067_, lean_object* v_as_1068_, lean_object* v_stop_1069_, lean_object* v_n_1070_, lean_object* v_____do__lift_1071_){
_start:
{
lean_object* v_res_1072_; 
v_res_1072_ = l_Array_foldlM_loop___redArg___lam__0(v_j_1065_, v_inst_1066_, v_f_1067_, v_as_1068_, v_stop_1069_, v_n_1070_, v_____do__lift_1071_);
lean_dec(v_n_1070_);
lean_dec(v_j_1065_);
return v_res_1072_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg(lean_object* v_inst_1073_, lean_object* v_f_1074_, lean_object* v_as_1075_, lean_object* v_stop_1076_, lean_object* v_i_1077_, lean_object* v_j_1078_, lean_object* v_b_1079_){
_start:
{
lean_object* v_toApplicative_1080_; lean_object* v_toBind_1081_; lean_object* v_toPure_1082_; uint8_t v___x_1083_; 
v_toApplicative_1080_ = lean_ctor_get(v_inst_1073_, 0);
v_toBind_1081_ = lean_ctor_get(v_inst_1073_, 1);
lean_inc(v_toBind_1081_);
v_toPure_1082_ = lean_ctor_get(v_toApplicative_1080_, 1);
v___x_1083_ = lean_nat_dec_lt(v_j_1078_, v_stop_1076_);
if (v___x_1083_ == 0)
{
lean_object* v___x_1084_; 
lean_inc(v_toPure_1082_);
lean_dec(v_toBind_1081_);
lean_dec(v_j_1078_);
lean_dec(v_stop_1076_);
lean_dec_ref(v_as_1075_);
lean_dec(v_f_1074_);
lean_dec_ref(v_inst_1073_);
v___x_1084_ = lean_apply_2(v_toPure_1082_, lean_box(0), v_b_1079_);
return v___x_1084_;
}
else
{
lean_object* v_zero_1085_; uint8_t v_isZero_1086_; 
v_zero_1085_ = lean_unsigned_to_nat(0u);
v_isZero_1086_ = lean_nat_dec_eq(v_i_1077_, v_zero_1085_);
if (v_isZero_1086_ == 1)
{
lean_object* v___x_1087_; 
lean_inc(v_toPure_1082_);
lean_dec(v_toBind_1081_);
lean_dec(v_j_1078_);
lean_dec(v_stop_1076_);
lean_dec_ref(v_as_1075_);
lean_dec(v_f_1074_);
lean_dec_ref(v_inst_1073_);
v___x_1087_ = lean_apply_2(v_toPure_1082_, lean_box(0), v_b_1079_);
return v___x_1087_;
}
else
{
lean_object* v_one_1088_; lean_object* v_n_1089_; lean_object* v___f_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; 
v_one_1088_ = lean_unsigned_to_nat(1u);
v_n_1089_ = lean_nat_sub(v_i_1077_, v_one_1088_);
lean_inc_ref(v_as_1075_);
lean_inc(v_f_1074_);
lean_inc(v_j_1078_);
v___f_1090_ = lean_alloc_closure((void*)(l_Array_foldlM_loop___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1090_, 0, v_j_1078_);
lean_closure_set(v___f_1090_, 1, v_inst_1073_);
lean_closure_set(v___f_1090_, 2, v_f_1074_);
lean_closure_set(v___f_1090_, 3, v_as_1075_);
lean_closure_set(v___f_1090_, 4, v_stop_1076_);
lean_closure_set(v___f_1090_, 5, v_n_1089_);
v___x_1091_ = lean_array_fget(v_as_1075_, v_j_1078_);
lean_dec(v_j_1078_);
lean_dec_ref(v_as_1075_);
v___x_1092_ = lean_apply_2(v_f_1074_, v_b_1079_, v___x_1091_);
v___x_1093_ = lean_apply_4(v_toBind_1081_, lean_box(0), lean_box(0), v___x_1092_, v___f_1090_);
return v___x_1093_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0(lean_object* v_j_1094_, lean_object* v_inst_1095_, lean_object* v_f_1096_, lean_object* v_as_1097_, lean_object* v_stop_1098_, lean_object* v_n_1099_, lean_object* v_____do__lift_1100_){
_start:
{
lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___x_1101_ = lean_unsigned_to_nat(1u);
v___x_1102_ = lean_nat_add(v_j_1094_, v___x_1101_);
v___x_1103_ = l_Array_foldlM_loop___redArg(v_inst_1095_, v_f_1096_, v_as_1097_, v_stop_1098_, v_n_1099_, v___x_1102_, v_____do__lift_1100_);
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___boxed(lean_object* v_inst_1104_, lean_object* v_f_1105_, lean_object* v_as_1106_, lean_object* v_stop_1107_, lean_object* v_i_1108_, lean_object* v_j_1109_, lean_object* v_b_1110_){
_start:
{
lean_object* v_res_1111_; 
v_res_1111_ = l_Array_foldlM_loop___redArg(v_inst_1104_, v_f_1105_, v_as_1106_, v_stop_1107_, v_i_1108_, v_j_1109_, v_b_1110_);
lean_dec(v_i_1108_);
return v_res_1111_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop(lean_object* v_00_u03b1_1112_, lean_object* v_00_u03b2_1113_, lean_object* v_m_1114_, lean_object* v_inst_1115_, lean_object* v_f_1116_, lean_object* v_as_1117_, lean_object* v_stop_1118_, lean_object* v_h_1119_, lean_object* v_i_1120_, lean_object* v_j_1121_, lean_object* v_b_1122_){
_start:
{
lean_object* v___x_1123_; 
v___x_1123_ = l_Array_foldlM_loop___redArg(v_inst_1115_, v_f_1116_, v_as_1117_, v_stop_1118_, v_i_1120_, v_j_1121_, v_b_1122_);
return v___x_1123_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___boxed(lean_object* v_00_u03b1_1124_, lean_object* v_00_u03b2_1125_, lean_object* v_m_1126_, lean_object* v_inst_1127_, lean_object* v_f_1128_, lean_object* v_as_1129_, lean_object* v_stop_1130_, lean_object* v_h_1131_, lean_object* v_i_1132_, lean_object* v_j_1133_, lean_object* v_b_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_Array_foldlM_loop(v_00_u03b1_1124_, v_00_u03b2_1125_, v_m_1126_, v_inst_1127_, v_f_1128_, v_as_1129_, v_stop_1130_, v_h_1131_, v_i_1132_, v_j_1133_, v_b_1134_);
lean_dec(v_i_1132_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0___boxed(lean_object* v_inst_1136_, lean_object* v_f_1137_, lean_object* v_as_1138_, lean_object* v___x_1139_, lean_object* v_stop_1140_, lean_object* v_____do__lift_1141_){
_start:
{
size_t v___x_63__boxed_1142_; size_t v_stop_boxed_1143_; lean_object* v_res_1144_; 
v___x_63__boxed_1142_ = lean_unbox_usize(v___x_1139_);
lean_dec(v___x_1139_);
v_stop_boxed_1143_ = lean_unbox_usize(v_stop_1140_);
lean_dec(v_stop_1140_);
v_res_1144_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0(v_inst_1136_, v_f_1137_, v_as_1138_, v___x_63__boxed_1142_, v_stop_boxed_1143_, v_____do__lift_1141_);
return v_res_1144_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(lean_object* v_inst_1145_, lean_object* v_f_1146_, lean_object* v_as_1147_, size_t v_i_1148_, size_t v_stop_1149_, lean_object* v_b_1150_){
_start:
{
lean_object* v_toApplicative_1151_; lean_object* v_toBind_1152_; lean_object* v_toPure_1153_; uint8_t v___x_1154_; 
v_toApplicative_1151_ = lean_ctor_get(v_inst_1145_, 0);
v_toBind_1152_ = lean_ctor_get(v_inst_1145_, 1);
lean_inc(v_toBind_1152_);
v_toPure_1153_ = lean_ctor_get(v_toApplicative_1151_, 1);
v___x_1154_ = lean_usize_dec_eq(v_i_1148_, v_stop_1149_);
if (v___x_1154_ == 0)
{
size_t v___x_1155_; size_t v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___f_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; 
v___x_1155_ = ((size_t)1ULL);
v___x_1156_ = lean_usize_sub(v_i_1148_, v___x_1155_);
v___x_1157_ = lean_box_usize(v___x_1156_);
v___x_1158_ = lean_box_usize(v_stop_1149_);
lean_inc_ref(v_as_1147_);
lean_inc(v_f_1146_);
v___f_1159_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1159_, 0, v_inst_1145_);
lean_closure_set(v___f_1159_, 1, v_f_1146_);
lean_closure_set(v___f_1159_, 2, v_as_1147_);
lean_closure_set(v___f_1159_, 3, v___x_1157_);
lean_closure_set(v___f_1159_, 4, v___x_1158_);
v___x_1160_ = lean_array_uget(v_as_1147_, v___x_1156_);
lean_dec_ref(v_as_1147_);
v___x_1161_ = lean_apply_2(v_f_1146_, v___x_1160_, v_b_1150_);
v___x_1162_ = lean_apply_4(v_toBind_1152_, lean_box(0), lean_box(0), v___x_1161_, v___f_1159_);
return v___x_1162_;
}
else
{
lean_object* v___x_1163_; 
lean_inc(v_toPure_1153_);
lean_dec(v_toBind_1152_);
lean_dec_ref(v_as_1147_);
lean_dec(v_f_1146_);
lean_dec_ref(v_inst_1145_);
v___x_1163_ = lean_apply_2(v_toPure_1153_, lean_box(0), v_b_1150_);
return v___x_1163_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0(lean_object* v_inst_1164_, lean_object* v_f_1165_, lean_object* v_as_1166_, size_t v___x_1167_, size_t v_stop_1168_, lean_object* v_____do__lift_1169_){
_start:
{
lean_object* v___x_1170_; 
v___x_1170_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1164_, v_f_1165_, v_as_1166_, v___x_1167_, v_stop_1168_, v_____do__lift_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___boxed(lean_object* v_inst_1171_, lean_object* v_f_1172_, lean_object* v_as_1173_, lean_object* v_i_1174_, lean_object* v_stop_1175_, lean_object* v_b_1176_){
_start:
{
size_t v_i_boxed_1177_; size_t v_stop_boxed_1178_; lean_object* v_res_1179_; 
v_i_boxed_1177_ = lean_unbox_usize(v_i_1174_);
lean_dec(v_i_1174_);
v_stop_boxed_1178_ = lean_unbox_usize(v_stop_1175_);
lean_dec(v_stop_1175_);
v_res_1179_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1171_, v_f_1172_, v_as_1173_, v_i_boxed_1177_, v_stop_boxed_1178_, v_b_1176_);
return v_res_1179_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object* v_00_u03b1_1180_, lean_object* v_00_u03b2_1181_, lean_object* v_m_1182_, lean_object* v_inst_1183_, lean_object* v_f_1184_, lean_object* v_as_1185_, size_t v_i_1186_, size_t v_stop_1187_, lean_object* v_b_1188_){
_start:
{
lean_object* v___x_1189_; 
v___x_1189_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1183_, v_f_1184_, v_as_1185_, v_i_1186_, v_stop_1187_, v_b_1188_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___boxed(lean_object* v_00_u03b1_1190_, lean_object* v_00_u03b2_1191_, lean_object* v_m_1192_, lean_object* v_inst_1193_, lean_object* v_f_1194_, lean_object* v_as_1195_, lean_object* v_i_1196_, lean_object* v_stop_1197_, lean_object* v_b_1198_){
_start:
{
size_t v_i_boxed_1199_; size_t v_stop_boxed_1200_; lean_object* v_res_1201_; 
v_i_boxed_1199_ = lean_unbox_usize(v_i_1196_);
lean_dec(v_i_1196_);
v_stop_boxed_1200_ = lean_unbox_usize(v_stop_1197_);
lean_dec(v_stop_1197_);
v_res_1201_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(v_00_u03b1_1190_, v_00_u03b2_1191_, v_m_1192_, v_inst_1193_, v_f_1194_, v_as_1195_, v_i_boxed_1199_, v_stop_boxed_1200_, v_b_1198_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg(lean_object* v_inst_1202_, lean_object* v_f_1203_, lean_object* v_init_1204_, lean_object* v_as_1205_, lean_object* v_start_1206_, lean_object* v_stop_1207_){
_start:
{
lean_object* v_toApplicative_1208_; lean_object* v_toPure_1209_; lean_object* v___x_1210_; uint8_t v___x_1211_; 
v_toApplicative_1208_ = lean_ctor_get(v_inst_1202_, 0);
v_toPure_1209_ = lean_ctor_get(v_toApplicative_1208_, 1);
v___x_1210_ = lean_array_get_size(v_as_1205_);
v___x_1211_ = lean_nat_dec_le(v_start_1206_, v___x_1210_);
if (v___x_1211_ == 0)
{
uint8_t v___x_1212_; 
v___x_1212_ = lean_nat_dec_lt(v_stop_1207_, v___x_1210_);
if (v___x_1212_ == 0)
{
lean_object* v___x_1213_; 
lean_inc(v_toPure_1209_);
lean_dec_ref(v_as_1205_);
lean_dec(v_f_1203_);
lean_dec_ref(v_inst_1202_);
v___x_1213_ = lean_apply_2(v_toPure_1209_, lean_box(0), v_init_1204_);
return v___x_1213_;
}
else
{
size_t v___x_1214_; size_t v___x_1215_; lean_object* v___x_1216_; 
v___x_1214_ = lean_usize_of_nat(v___x_1210_);
v___x_1215_ = lean_usize_of_nat(v_stop_1207_);
v___x_1216_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1202_, v_f_1203_, v_as_1205_, v___x_1214_, v___x_1215_, v_init_1204_);
return v___x_1216_;
}
}
else
{
uint8_t v___x_1217_; 
v___x_1217_ = lean_nat_dec_lt(v_stop_1207_, v_start_1206_);
if (v___x_1217_ == 0)
{
lean_object* v___x_1218_; 
lean_inc(v_toPure_1209_);
lean_dec_ref(v_as_1205_);
lean_dec(v_f_1203_);
lean_dec_ref(v_inst_1202_);
v___x_1218_ = lean_apply_2(v_toPure_1209_, lean_box(0), v_init_1204_);
return v___x_1218_;
}
else
{
size_t v___x_1219_; size_t v___x_1220_; lean_object* v___x_1221_; 
v___x_1219_ = lean_usize_of_nat(v_start_1206_);
v___x_1220_ = lean_usize_of_nat(v_stop_1207_);
v___x_1221_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1202_, v_f_1203_, v_as_1205_, v___x_1219_, v___x_1220_, v_init_1204_);
return v___x_1221_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg___boxed(lean_object* v_inst_1222_, lean_object* v_f_1223_, lean_object* v_init_1224_, lean_object* v_as_1225_, lean_object* v_start_1226_, lean_object* v_stop_1227_){
_start:
{
lean_object* v_res_1228_; 
v_res_1228_ = l_Array_foldrMUnsafe___redArg(v_inst_1222_, v_f_1223_, v_init_1224_, v_as_1225_, v_start_1226_, v_stop_1227_);
lean_dec(v_stop_1227_);
lean_dec(v_start_1226_);
return v_res_1228_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe(lean_object* v_00_u03b1_1229_, lean_object* v_00_u03b2_1230_, lean_object* v_m_1231_, lean_object* v_inst_1232_, lean_object* v_f_1233_, lean_object* v_init_1234_, lean_object* v_as_1235_, lean_object* v_start_1236_, lean_object* v_stop_1237_){
_start:
{
lean_object* v_toApplicative_1238_; lean_object* v_toPure_1239_; lean_object* v___x_1240_; uint8_t v___x_1241_; 
v_toApplicative_1238_ = lean_ctor_get(v_inst_1232_, 0);
v_toPure_1239_ = lean_ctor_get(v_toApplicative_1238_, 1);
v___x_1240_ = lean_array_get_size(v_as_1235_);
v___x_1241_ = lean_nat_dec_le(v_start_1236_, v___x_1240_);
if (v___x_1241_ == 0)
{
uint8_t v___x_1242_; 
v___x_1242_ = lean_nat_dec_lt(v_stop_1237_, v___x_1240_);
if (v___x_1242_ == 0)
{
lean_object* v___x_1243_; 
lean_inc(v_toPure_1239_);
lean_dec_ref(v_as_1235_);
lean_dec(v_f_1233_);
lean_dec_ref(v_inst_1232_);
v___x_1243_ = lean_apply_2(v_toPure_1239_, lean_box(0), v_init_1234_);
return v___x_1243_;
}
else
{
size_t v___x_1244_; size_t v___x_1245_; lean_object* v___x_1246_; 
v___x_1244_ = lean_usize_of_nat(v___x_1240_);
v___x_1245_ = lean_usize_of_nat(v_stop_1237_);
v___x_1246_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1232_, v_f_1233_, v_as_1235_, v___x_1244_, v___x_1245_, v_init_1234_);
return v___x_1246_;
}
}
else
{
uint8_t v___x_1247_; 
v___x_1247_ = lean_nat_dec_lt(v_stop_1237_, v_start_1236_);
if (v___x_1247_ == 0)
{
lean_object* v___x_1248_; 
lean_inc(v_toPure_1239_);
lean_dec_ref(v_as_1235_);
lean_dec(v_f_1233_);
lean_dec_ref(v_inst_1232_);
v___x_1248_ = lean_apply_2(v_toPure_1239_, lean_box(0), v_init_1234_);
return v___x_1248_;
}
else
{
size_t v___x_1249_; size_t v___x_1250_; lean_object* v___x_1251_; 
v___x_1249_ = lean_usize_of_nat(v_start_1236_);
v___x_1250_ = lean_usize_of_nat(v_stop_1237_);
v___x_1251_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1232_, v_f_1233_, v_as_1235_, v___x_1249_, v___x_1250_, v_init_1234_);
return v___x_1251_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___boxed(lean_object* v_00_u03b1_1252_, lean_object* v_00_u03b2_1253_, lean_object* v_m_1254_, lean_object* v_inst_1255_, lean_object* v_f_1256_, lean_object* v_init_1257_, lean_object* v_as_1258_, lean_object* v_start_1259_, lean_object* v_stop_1260_){
_start:
{
lean_object* v_res_1261_; 
v_res_1261_ = l_Array_foldrMUnsafe(v_00_u03b1_1252_, v_00_u03b2_1253_, v_m_1254_, v_inst_1255_, v_f_1256_, v_init_1257_, v_as_1258_, v_start_1259_, v_stop_1260_);
lean_dec(v_stop_1260_);
lean_dec(v_start_1259_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0___boxed(lean_object* v_inst_1262_, lean_object* v_f_1263_, lean_object* v_as_1264_, lean_object* v_stop_1265_, lean_object* v_n_1266_, lean_object* v_____do__lift_1267_){
_start:
{
lean_object* v_res_1268_; 
v_res_1268_ = l_Array_foldrM_fold___redArg___lam__0(v_inst_1262_, v_f_1263_, v_as_1264_, v_stop_1265_, v_n_1266_, v_____do__lift_1267_);
lean_dec(v_n_1266_);
return v_res_1268_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg(lean_object* v_inst_1269_, lean_object* v_f_1270_, lean_object* v_as_1271_, lean_object* v_stop_1272_, lean_object* v_i_1273_, lean_object* v_b_1274_){
_start:
{
lean_object* v_toApplicative_1275_; lean_object* v_toBind_1276_; lean_object* v_toPure_1277_; uint8_t v___x_1278_; 
v_toApplicative_1275_ = lean_ctor_get(v_inst_1269_, 0);
v_toBind_1276_ = lean_ctor_get(v_inst_1269_, 1);
lean_inc(v_toBind_1276_);
v_toPure_1277_ = lean_ctor_get(v_toApplicative_1275_, 1);
v___x_1278_ = lean_nat_dec_eq(v_i_1273_, v_stop_1272_);
if (v___x_1278_ == 0)
{
lean_object* v_zero_1279_; uint8_t v_isZero_1280_; 
v_zero_1279_ = lean_unsigned_to_nat(0u);
v_isZero_1280_ = lean_nat_dec_eq(v_i_1273_, v_zero_1279_);
if (v_isZero_1280_ == 1)
{
lean_object* v___x_1281_; 
lean_inc(v_toPure_1277_);
lean_dec(v_toBind_1276_);
lean_dec(v_stop_1272_);
lean_dec_ref(v_as_1271_);
lean_dec(v_f_1270_);
lean_dec_ref(v_inst_1269_);
v___x_1281_ = lean_apply_2(v_toPure_1277_, lean_box(0), v_b_1274_);
return v___x_1281_;
}
else
{
lean_object* v_one_1282_; lean_object* v_n_1283_; lean_object* v___f_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; 
v_one_1282_ = lean_unsigned_to_nat(1u);
v_n_1283_ = lean_nat_sub(v_i_1273_, v_one_1282_);
lean_inc(v_n_1283_);
lean_inc_ref(v_as_1271_);
lean_inc(v_f_1270_);
v___f_1284_ = lean_alloc_closure((void*)(l_Array_foldrM_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1284_, 0, v_inst_1269_);
lean_closure_set(v___f_1284_, 1, v_f_1270_);
lean_closure_set(v___f_1284_, 2, v_as_1271_);
lean_closure_set(v___f_1284_, 3, v_stop_1272_);
lean_closure_set(v___f_1284_, 4, v_n_1283_);
v___x_1285_ = lean_array_fget(v_as_1271_, v_n_1283_);
lean_dec(v_n_1283_);
lean_dec_ref(v_as_1271_);
v___x_1286_ = lean_apply_2(v_f_1270_, v___x_1285_, v_b_1274_);
v___x_1287_ = lean_apply_4(v_toBind_1276_, lean_box(0), lean_box(0), v___x_1286_, v___f_1284_);
return v___x_1287_;
}
}
else
{
lean_object* v___x_1288_; 
lean_inc(v_toPure_1277_);
lean_dec(v_toBind_1276_);
lean_dec(v_stop_1272_);
lean_dec_ref(v_as_1271_);
lean_dec(v_f_1270_);
lean_dec_ref(v_inst_1269_);
v___x_1288_ = lean_apply_2(v_toPure_1277_, lean_box(0), v_b_1274_);
return v___x_1288_;
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0(lean_object* v_inst_1289_, lean_object* v_f_1290_, lean_object* v_as_1291_, lean_object* v_stop_1292_, lean_object* v_n_1293_, lean_object* v_____do__lift_1294_){
_start:
{
lean_object* v___x_1295_; 
v___x_1295_ = l_Array_foldrM_fold___redArg(v_inst_1289_, v_f_1290_, v_as_1291_, v_stop_1292_, v_n_1293_, v_____do__lift_1294_);
return v___x_1295_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___boxed(lean_object* v_inst_1296_, lean_object* v_f_1297_, lean_object* v_as_1298_, lean_object* v_stop_1299_, lean_object* v_i_1300_, lean_object* v_b_1301_){
_start:
{
lean_object* v_res_1302_; 
v_res_1302_ = l_Array_foldrM_fold___redArg(v_inst_1296_, v_f_1297_, v_as_1298_, v_stop_1299_, v_i_1300_, v_b_1301_);
lean_dec(v_i_1300_);
return v_res_1302_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold(lean_object* v_00_u03b1_1303_, lean_object* v_00_u03b2_1304_, lean_object* v_m_1305_, lean_object* v_inst_1306_, lean_object* v_f_1307_, lean_object* v_as_1308_, lean_object* v_stop_1309_, lean_object* v_i_1310_, lean_object* v_h_1311_, lean_object* v_b_1312_){
_start:
{
lean_object* v___x_1313_; 
v___x_1313_ = l_Array_foldrM_fold___redArg(v_inst_1306_, v_f_1307_, v_as_1308_, v_stop_1309_, v_i_1310_, v_b_1312_);
return v___x_1313_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___boxed(lean_object* v_00_u03b1_1314_, lean_object* v_00_u03b2_1315_, lean_object* v_m_1316_, lean_object* v_inst_1317_, lean_object* v_f_1318_, lean_object* v_as_1319_, lean_object* v_stop_1320_, lean_object* v_i_1321_, lean_object* v_h_1322_, lean_object* v_b_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_Array_foldrM_fold(v_00_u03b1_1314_, v_00_u03b2_1315_, v_m_1316_, v_inst_1317_, v_f_1318_, v_as_1319_, v_stop_1320_, v_i_1321_, v_h_1322_, v_b_1323_);
lean_dec(v_i_1321_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0___boxed(lean_object* v_i_1325_, lean_object* v_bs_x27_1326_, lean_object* v_inst_1327_, lean_object* v_f_1328_, lean_object* v_sz_1329_, lean_object* v_vNew_1330_){
_start:
{
size_t v_i_boxed_1331_; size_t v_sz_boxed_1332_; lean_object* v_res_1333_; 
v_i_boxed_1331_ = lean_unbox_usize(v_i_1325_);
lean_dec(v_i_1325_);
v_sz_boxed_1332_ = lean_unbox_usize(v_sz_1329_);
lean_dec(v_sz_1329_);
v_res_1333_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0(v_i_boxed_1331_, v_bs_x27_1326_, v_inst_1327_, v_f_1328_, v_sz_boxed_1332_, v_vNew_1330_);
return v_res_1333_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(lean_object* v_inst_1334_, lean_object* v_f_1335_, size_t v_sz_1336_, size_t v_i_1337_, lean_object* v_bs_1338_){
_start:
{
lean_object* v_toApplicative_1339_; lean_object* v_toBind_1340_; lean_object* v_toPure_1341_; uint8_t v___x_1342_; 
v_toApplicative_1339_ = lean_ctor_get(v_inst_1334_, 0);
v_toBind_1340_ = lean_ctor_get(v_inst_1334_, 1);
lean_inc(v_toBind_1340_);
v_toPure_1341_ = lean_ctor_get(v_toApplicative_1339_, 1);
v___x_1342_ = lean_usize_dec_lt(v_i_1337_, v_sz_1336_);
if (v___x_1342_ == 0)
{
lean_object* v___x_1343_; 
lean_inc(v_toPure_1341_);
lean_dec(v_toBind_1340_);
lean_dec(v_f_1335_);
lean_dec_ref(v_inst_1334_);
v___x_1343_ = lean_apply_2(v_toPure_1341_, lean_box(0), v_bs_1338_);
return v___x_1343_;
}
else
{
lean_object* v_v_1344_; lean_object* v___x_1345_; lean_object* v_bs_x27_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___f_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; 
v_v_1344_ = lean_array_uget(v_bs_1338_, v_i_1337_);
v___x_1345_ = lean_unsigned_to_nat(0u);
v_bs_x27_1346_ = lean_array_uset(v_bs_1338_, v_i_1337_, v___x_1345_);
v___x_1347_ = lean_box_usize(v_i_1337_);
v___x_1348_ = lean_box_usize(v_sz_1336_);
lean_inc(v_f_1335_);
v___f_1349_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1349_, 0, v___x_1347_);
lean_closure_set(v___f_1349_, 1, v_bs_x27_1346_);
lean_closure_set(v___f_1349_, 2, v_inst_1334_);
lean_closure_set(v___f_1349_, 3, v_f_1335_);
lean_closure_set(v___f_1349_, 4, v___x_1348_);
v___x_1350_ = lean_apply_1(v_f_1335_, v_v_1344_);
v___x_1351_ = lean_apply_4(v_toBind_1340_, lean_box(0), lean_box(0), v___x_1350_, v___f_1349_);
return v___x_1351_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0(size_t v_i_1352_, lean_object* v_bs_x27_1353_, lean_object* v_inst_1354_, lean_object* v_f_1355_, size_t v_sz_1356_, lean_object* v_vNew_1357_){
_start:
{
size_t v___x_1358_; size_t v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
v___x_1358_ = ((size_t)1ULL);
v___x_1359_ = lean_usize_add(v_i_1352_, v___x_1358_);
v___x_1360_ = lean_array_uset(v_bs_x27_1353_, v_i_1352_, v_vNew_1357_);
v___x_1361_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1354_, v_f_1355_, v_sz_1356_, v___x_1359_, v___x_1360_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___boxed(lean_object* v_inst_1362_, lean_object* v_f_1363_, lean_object* v_sz_1364_, lean_object* v_i_1365_, lean_object* v_bs_1366_){
_start:
{
size_t v_sz_boxed_1367_; size_t v_i_boxed_1368_; lean_object* v_res_1369_; 
v_sz_boxed_1367_ = lean_unbox_usize(v_sz_1364_);
lean_dec(v_sz_1364_);
v_i_boxed_1368_ = lean_unbox_usize(v_i_1365_);
lean_dec(v_i_1365_);
v_res_1369_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1362_, v_f_1363_, v_sz_boxed_1367_, v_i_boxed_1368_, v_bs_1366_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object* v_00_u03b1_1370_, lean_object* v_00_u03b2_1371_, lean_object* v_m_1372_, lean_object* v_inst_1373_, lean_object* v_f_1374_, size_t v_sz_1375_, size_t v_i_1376_, lean_object* v_bs_1377_){
_start:
{
lean_object* v___x_1378_; 
v___x_1378_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1373_, v_f_1374_, v_sz_1375_, v_i_1376_, v_bs_1377_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___boxed(lean_object* v_00_u03b1_1379_, lean_object* v_00_u03b2_1380_, lean_object* v_m_1381_, lean_object* v_inst_1382_, lean_object* v_f_1383_, lean_object* v_sz_1384_, lean_object* v_i_1385_, lean_object* v_bs_1386_){
_start:
{
size_t v_sz_boxed_1387_; size_t v_i_boxed_1388_; lean_object* v_res_1389_; 
v_sz_boxed_1387_ = lean_unbox_usize(v_sz_1384_);
lean_dec(v_sz_1384_);
v_i_boxed_1388_ = lean_unbox_usize(v_i_1385_);
lean_dec(v_i_1385_);
v_res_1389_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(v_00_u03b1_1379_, v_00_u03b2_1380_, v_m_1381_, v_inst_1382_, v_f_1383_, v_sz_boxed_1387_, v_i_boxed_1388_, v_bs_1386_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l_Array_mapMUnsafe___redArg(lean_object* v_inst_1390_, lean_object* v_f_1391_, lean_object* v_as_1392_){
_start:
{
size_t v_sz_1393_; size_t v___x_1394_; lean_object* v___x_1395_; 
v_sz_1393_ = lean_array_size(v_as_1392_);
v___x_1394_ = ((size_t)0ULL);
v___x_1395_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1390_, v_f_1391_, v_sz_1393_, v___x_1394_, v_as_1392_);
return v___x_1395_;
}
}
LEAN_EXPORT lean_object* l_Array_mapMUnsafe(lean_object* v_00_u03b1_1396_, lean_object* v_00_u03b2_1397_, lean_object* v_m_1398_, lean_object* v_inst_1399_, lean_object* v_f_1400_, lean_object* v_as_1401_){
_start:
{
size_t v_sz_1402_; size_t v___x_1403_; lean_object* v___x_1404_; 
v_sz_1402_ = lean_array_size(v_as_1401_);
v___x_1403_ = ((size_t)0ULL);
v___x_1404_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1399_, v_f_1400_, v_sz_1402_, v___x_1403_, v_as_1401_);
return v___x_1404_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0___boxed(lean_object* v_i_1405_, lean_object* v_bs_1406_, lean_object* v_inst_1407_, lean_object* v_f_1408_, lean_object* v_as_1409_, lean_object* v_____do__lift_1410_){
_start:
{
lean_object* v_res_1411_; 
v_res_1411_ = l_Array_mapM_map___redArg___lam__0(v_i_1405_, v_bs_1406_, v_inst_1407_, v_f_1408_, v_as_1409_, v_____do__lift_1410_);
lean_dec(v_i_1405_);
return v_res_1411_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg(lean_object* v_inst_1412_, lean_object* v_f_1413_, lean_object* v_as_1414_, lean_object* v_i_1415_, lean_object* v_bs_1416_){
_start:
{
lean_object* v_toApplicative_1417_; lean_object* v_toBind_1418_; lean_object* v_toPure_1419_; lean_object* v___x_1420_; uint8_t v___x_1421_; 
v_toApplicative_1417_ = lean_ctor_get(v_inst_1412_, 0);
v_toBind_1418_ = lean_ctor_get(v_inst_1412_, 1);
lean_inc(v_toBind_1418_);
v_toPure_1419_ = lean_ctor_get(v_toApplicative_1417_, 1);
v___x_1420_ = lean_array_get_size(v_as_1414_);
v___x_1421_ = lean_nat_dec_lt(v_i_1415_, v___x_1420_);
if (v___x_1421_ == 0)
{
lean_object* v___x_1422_; 
lean_inc(v_toPure_1419_);
lean_dec(v_toBind_1418_);
lean_dec(v_i_1415_);
lean_dec_ref(v_as_1414_);
lean_dec(v_f_1413_);
lean_dec_ref(v_inst_1412_);
v___x_1422_ = lean_apply_2(v_toPure_1419_, lean_box(0), v_bs_1416_);
return v___x_1422_;
}
else
{
lean_object* v___f_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; 
lean_inc_ref(v_as_1414_);
lean_inc(v_f_1413_);
lean_inc(v_i_1415_);
v___f_1423_ = lean_alloc_closure((void*)(l_Array_mapM_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1423_, 0, v_i_1415_);
lean_closure_set(v___f_1423_, 1, v_bs_1416_);
lean_closure_set(v___f_1423_, 2, v_inst_1412_);
lean_closure_set(v___f_1423_, 3, v_f_1413_);
lean_closure_set(v___f_1423_, 4, v_as_1414_);
v___x_1424_ = lean_array_fget(v_as_1414_, v_i_1415_);
lean_dec(v_i_1415_);
lean_dec_ref(v_as_1414_);
v___x_1425_ = lean_apply_1(v_f_1413_, v___x_1424_);
v___x_1426_ = lean_apply_4(v_toBind_1418_, lean_box(0), lean_box(0), v___x_1425_, v___f_1423_);
return v___x_1426_;
}
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0(lean_object* v_i_1427_, lean_object* v_bs_1428_, lean_object* v_inst_1429_, lean_object* v_f_1430_, lean_object* v_as_1431_, lean_object* v_____do__lift_1432_){
_start:
{
lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; 
v___x_1433_ = lean_unsigned_to_nat(1u);
v___x_1434_ = lean_nat_add(v_i_1427_, v___x_1433_);
v___x_1435_ = lean_array_push(v_bs_1428_, v_____do__lift_1432_);
v___x_1436_ = l_Array_mapM_map___redArg(v_inst_1429_, v_f_1430_, v_as_1431_, v___x_1434_, v___x_1435_);
return v___x_1436_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map(lean_object* v_00_u03b1_1437_, lean_object* v_00_u03b2_1438_, lean_object* v_m_1439_, lean_object* v_inst_1440_, lean_object* v_f_1441_, lean_object* v_as_1442_, lean_object* v_i_1443_, lean_object* v_bs_1444_){
_start:
{
lean_object* v___x_1445_; 
v___x_1445_ = l_Array_mapM_map___redArg(v_inst_1440_, v_f_1441_, v_as_1442_, v_i_1443_, v_bs_1444_);
return v___x_1445_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0___boxed(lean_object* v_i_1446_, lean_object* v_bs_x27_1447_, lean_object* v_inst_1448_, lean_object* v_f_1449_, lean_object* v_sz_1450_, lean_object* v_vNew_1451_){
_start:
{
size_t v_i_boxed_1452_; size_t v_sz_boxed_1453_; lean_object* v_res_1454_; 
v_i_boxed_1452_ = lean_unbox_usize(v_i_1446_);
lean_dec(v_i_1446_);
v_sz_boxed_1453_ = lean_unbox_usize(v_sz_1450_);
lean_dec(v_sz_1450_);
v_res_1454_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0(v_i_boxed_1452_, v_bs_x27_1447_, v_inst_1448_, v_f_1449_, v_sz_boxed_1453_, v_vNew_1451_);
return v_res_1454_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(lean_object* v_inst_1455_, lean_object* v_f_1456_, size_t v_sz_1457_, size_t v_i_1458_, lean_object* v_bs_1459_){
_start:
{
lean_object* v_toApplicative_1460_; lean_object* v_toBind_1461_; lean_object* v_toPure_1462_; uint8_t v___x_1463_; 
v_toApplicative_1460_ = lean_ctor_get(v_inst_1455_, 0);
v_toBind_1461_ = lean_ctor_get(v_inst_1455_, 1);
lean_inc(v_toBind_1461_);
v_toPure_1462_ = lean_ctor_get(v_toApplicative_1460_, 1);
v___x_1463_ = lean_usize_dec_lt(v_i_1458_, v_sz_1457_);
if (v___x_1463_ == 0)
{
lean_object* v___x_1464_; 
lean_inc(v_toPure_1462_);
lean_dec(v_toBind_1461_);
lean_dec(v_f_1456_);
lean_dec_ref(v_inst_1455_);
v___x_1464_ = lean_apply_2(v_toPure_1462_, lean_box(0), v_bs_1459_);
return v___x_1464_;
}
else
{
lean_object* v_v_1465_; lean_object* v___x_1466_; lean_object* v_bs_x27_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___f_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; 
v_v_1465_ = lean_array_uget(v_bs_1459_, v_i_1458_);
v___x_1466_ = lean_unsigned_to_nat(0u);
v_bs_x27_1467_ = lean_array_uset(v_bs_1459_, v_i_1458_, v___x_1466_);
v___x_1468_ = lean_box_usize(v_i_1458_);
v___x_1469_ = lean_box_usize(v_sz_1457_);
lean_inc(v_f_1456_);
v___f_1470_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1470_, 0, v___x_1468_);
lean_closure_set(v___f_1470_, 1, v_bs_x27_1467_);
lean_closure_set(v___f_1470_, 2, v_inst_1455_);
lean_closure_set(v___f_1470_, 3, v_f_1456_);
lean_closure_set(v___f_1470_, 4, v___x_1469_);
v___x_1471_ = lean_usize_to_nat(v_i_1458_);
v___x_1472_ = lean_apply_3(v_f_1456_, v___x_1471_, v_v_1465_, lean_box(0));
v___x_1473_ = lean_apply_4(v_toBind_1461_, lean_box(0), lean_box(0), v___x_1472_, v___f_1470_);
return v___x_1473_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0(size_t v_i_1474_, lean_object* v_bs_x27_1475_, lean_object* v_inst_1476_, lean_object* v_f_1477_, size_t v_sz_1478_, lean_object* v_vNew_1479_){
_start:
{
size_t v___x_1480_; size_t v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1480_ = ((size_t)1ULL);
v___x_1481_ = lean_usize_add(v_i_1474_, v___x_1480_);
v___x_1482_ = lean_array_uset(v_bs_x27_1475_, v_i_1474_, v_vNew_1479_);
v___x_1483_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1476_, v_f_1477_, v_sz_1478_, v___x_1481_, v___x_1482_);
return v___x_1483_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___boxed(lean_object* v_inst_1484_, lean_object* v_f_1485_, lean_object* v_sz_1486_, lean_object* v_i_1487_, lean_object* v_bs_1488_){
_start:
{
size_t v_sz_boxed_1489_; size_t v_i_boxed_1490_; lean_object* v_res_1491_; 
v_sz_boxed_1489_ = lean_unbox_usize(v_sz_1486_);
lean_dec(v_sz_1486_);
v_i_boxed_1490_ = lean_unbox_usize(v_i_1487_);
lean_dec(v_i_1487_);
v_res_1491_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1484_, v_f_1485_, v_sz_boxed_1489_, v_i_boxed_1490_, v_bs_1488_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_object* v_00_u03b1_1492_, lean_object* v_00_u03b2_1493_, lean_object* v_m_1494_, lean_object* v_inst_1495_, lean_object* v_as_1496_, lean_object* v_f_1497_, size_t v_sz_1498_, size_t v_i_1499_, lean_object* v_bs_1500_){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1495_, v_f_1497_, v_sz_1498_, v_i_1499_, v_bs_1500_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___boxed(lean_object* v_00_u03b1_1502_, lean_object* v_00_u03b2_1503_, lean_object* v_m_1504_, lean_object* v_inst_1505_, lean_object* v_as_1506_, lean_object* v_f_1507_, lean_object* v_sz_1508_, lean_object* v_i_1509_, lean_object* v_bs_1510_){
_start:
{
size_t v_sz_boxed_1511_; size_t v_i_boxed_1512_; lean_object* v_res_1513_; 
v_sz_boxed_1511_ = lean_unbox_usize(v_sz_1508_);
lean_dec(v_sz_1508_);
v_i_boxed_1512_ = lean_unbox_usize(v_i_1509_);
lean_dec(v_i_1509_);
v_res_1513_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(v_00_u03b1_1502_, v_00_u03b2_1503_, v_m_1504_, v_inst_1505_, v_as_1506_, v_f_1507_, v_sz_boxed_1511_, v_i_boxed_1512_, v_bs_1510_);
lean_dec_ref(v_as_1506_);
return v_res_1513_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe___redArg(lean_object* v_inst_1514_, lean_object* v_as_1515_, lean_object* v_f_1516_){
_start:
{
size_t v_sz_1517_; size_t v___x_1518_; lean_object* v___x_1519_; 
v_sz_1517_ = lean_array_size(v_as_1515_);
v___x_1518_ = ((size_t)0ULL);
v___x_1519_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1514_, v_f_1516_, v_sz_1517_, v___x_1518_, v_as_1515_);
return v___x_1519_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe(lean_object* v_00_u03b1_1520_, lean_object* v_00_u03b2_1521_, lean_object* v_m_1522_, lean_object* v_inst_1523_, lean_object* v_as_1524_, lean_object* v_f_1525_){
_start:
{
size_t v_sz_1526_; size_t v___x_1527_; lean_object* v___x_1528_; 
v_sz_1526_ = lean_array_size(v_as_1524_);
v___x_1527_ = ((size_t)0ULL);
v___x_1528_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1523_, v_f_1525_, v_sz_1526_, v___x_1527_, v_as_1524_);
return v___x_1528_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0___boxed(lean_object* v_j_1529_, lean_object* v_bs_1530_, lean_object* v_inst_1531_, lean_object* v_as_1532_, lean_object* v_f_1533_, lean_object* v_n_1534_, lean_object* v_____do__lift_1535_){
_start:
{
lean_object* v_res_1536_; 
v_res_1536_ = l_Array_mapFinIdxM_map___redArg___lam__0(v_j_1529_, v_bs_1530_, v_inst_1531_, v_as_1532_, v_f_1533_, v_n_1534_, v_____do__lift_1535_);
lean_dec(v_n_1534_);
lean_dec(v_j_1529_);
return v_res_1536_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg(lean_object* v_inst_1537_, lean_object* v_as_1538_, lean_object* v_f_1539_, lean_object* v_i_1540_, lean_object* v_j_1541_, lean_object* v_bs_1542_){
_start:
{
lean_object* v_toApplicative_1543_; lean_object* v_toBind_1544_; lean_object* v_toPure_1545_; lean_object* v_zero_1546_; uint8_t v_isZero_1547_; 
v_toApplicative_1543_ = lean_ctor_get(v_inst_1537_, 0);
v_toBind_1544_ = lean_ctor_get(v_inst_1537_, 1);
lean_inc(v_toBind_1544_);
v_toPure_1545_ = lean_ctor_get(v_toApplicative_1543_, 1);
v_zero_1546_ = lean_unsigned_to_nat(0u);
v_isZero_1547_ = lean_nat_dec_eq(v_i_1540_, v_zero_1546_);
if (v_isZero_1547_ == 1)
{
lean_object* v___x_1548_; 
lean_inc(v_toPure_1545_);
lean_dec(v_toBind_1544_);
lean_dec(v_j_1541_);
lean_dec(v_f_1539_);
lean_dec_ref(v_as_1538_);
lean_dec_ref(v_inst_1537_);
v___x_1548_ = lean_apply_2(v_toPure_1545_, lean_box(0), v_bs_1542_);
return v___x_1548_;
}
else
{
lean_object* v_one_1549_; lean_object* v_n_1550_; lean_object* v___f_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; 
v_one_1549_ = lean_unsigned_to_nat(1u);
v_n_1550_ = lean_nat_sub(v_i_1540_, v_one_1549_);
lean_inc(v_f_1539_);
lean_inc_ref(v_as_1538_);
lean_inc(v_j_1541_);
v___f_1551_ = lean_alloc_closure((void*)(l_Array_mapFinIdxM_map___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1551_, 0, v_j_1541_);
lean_closure_set(v___f_1551_, 1, v_bs_1542_);
lean_closure_set(v___f_1551_, 2, v_inst_1537_);
lean_closure_set(v___f_1551_, 3, v_as_1538_);
lean_closure_set(v___f_1551_, 4, v_f_1539_);
lean_closure_set(v___f_1551_, 5, v_n_1550_);
v___x_1552_ = lean_array_fget(v_as_1538_, v_j_1541_);
lean_dec_ref(v_as_1538_);
v___x_1553_ = lean_apply_3(v_f_1539_, v_j_1541_, v___x_1552_, lean_box(0));
v___x_1554_ = lean_apply_4(v_toBind_1544_, lean_box(0), lean_box(0), v___x_1553_, v___f_1551_);
return v___x_1554_;
}
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0(lean_object* v_j_1555_, lean_object* v_bs_1556_, lean_object* v_inst_1557_, lean_object* v_as_1558_, lean_object* v_f_1559_, lean_object* v_n_1560_, lean_object* v_____do__lift_1561_){
_start:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___x_1562_ = lean_unsigned_to_nat(1u);
v___x_1563_ = lean_nat_add(v_j_1555_, v___x_1562_);
v___x_1564_ = lean_array_push(v_bs_1556_, v_____do__lift_1561_);
v___x_1565_ = l_Array_mapFinIdxM_map___redArg(v_inst_1557_, v_as_1558_, v_f_1559_, v_n_1560_, v___x_1563_, v___x_1564_);
return v___x_1565_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___boxed(lean_object* v_inst_1566_, lean_object* v_as_1567_, lean_object* v_f_1568_, lean_object* v_i_1569_, lean_object* v_j_1570_, lean_object* v_bs_1571_){
_start:
{
lean_object* v_res_1572_; 
v_res_1572_ = l_Array_mapFinIdxM_map___redArg(v_inst_1566_, v_as_1567_, v_f_1568_, v_i_1569_, v_j_1570_, v_bs_1571_);
lean_dec(v_i_1569_);
return v_res_1572_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map(lean_object* v_00_u03b1_1573_, lean_object* v_00_u03b2_1574_, lean_object* v_m_1575_, lean_object* v_inst_1576_, lean_object* v_as_1577_, lean_object* v_f_1578_, lean_object* v_i_1579_, lean_object* v_j_1580_, lean_object* v_inv_1581_, lean_object* v_bs_1582_){
_start:
{
lean_object* v___x_1583_; 
v___x_1583_ = l_Array_mapFinIdxM_map___redArg(v_inst_1576_, v_as_1577_, v_f_1578_, v_i_1579_, v_j_1580_, v_bs_1582_);
return v___x_1583_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___boxed(lean_object* v_00_u03b1_1584_, lean_object* v_00_u03b2_1585_, lean_object* v_m_1586_, lean_object* v_inst_1587_, lean_object* v_as_1588_, lean_object* v_f_1589_, lean_object* v_i_1590_, lean_object* v_j_1591_, lean_object* v_inv_1592_, lean_object* v_bs_1593_){
_start:
{
lean_object* v_res_1594_; 
v_res_1594_ = l_Array_mapFinIdxM_map(v_00_u03b1_1584_, v_00_u03b2_1585_, v_m_1586_, v_inst_1587_, v_as_1588_, v_f_1589_, v_i_1590_, v_j_1591_, v_inv_1592_, v_bs_1593_);
lean_dec(v_i_1590_);
return v_res_1594_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg___lam__0(lean_object* v_f_1595_, lean_object* v_i_1596_, lean_object* v_a_1597_, lean_object* v_x_1598_){
_start:
{
lean_object* v___x_1599_; 
v___x_1599_ = lean_apply_2(v_f_1595_, v_i_1596_, v_a_1597_);
return v___x_1599_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg(lean_object* v_inst_1600_, lean_object* v_f_1601_, lean_object* v_as_1602_){
_start:
{
lean_object* v___f_1603_; size_t v_sz_1604_; size_t v___x_1605_; lean_object* v___x_1606_; 
v___f_1603_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1603_, 0, v_f_1601_);
v_sz_1604_ = lean_array_size(v_as_1602_);
v___x_1605_ = ((size_t)0ULL);
v___x_1606_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1600_, v___f_1603_, v_sz_1604_, v___x_1605_, v_as_1602_);
return v___x_1606_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM(lean_object* v_00_u03b1_1607_, lean_object* v_00_u03b2_1608_, lean_object* v_m_1609_, lean_object* v_inst_1610_, lean_object* v_f_1611_, lean_object* v_as_1612_){
_start:
{
lean_object* v___f_1613_; size_t v_sz_1614_; size_t v___x_1615_; lean_object* v___x_1616_; 
v___f_1613_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1613_, 0, v_f_1611_);
v_sz_1614_ = lean_array_size(v_as_1612_);
v___x_1615_ = ((size_t)0ULL);
v___x_1616_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1610_, v___f_1613_, v_sz_1614_, v___x_1615_, v_as_1612_);
return v___x_1616_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0___boxed(lean_object* v_i_1617_, lean_object* v_inst_1618_, lean_object* v_f_1619_, lean_object* v_as_1620_, lean_object* v_x_1621_){
_start:
{
lean_object* v_res_1622_; 
v_res_1622_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0(v_i_1617_, v_inst_1618_, v_f_1619_, v_as_1620_, v_x_1621_);
lean_dec(v_i_1617_);
return v_res_1622_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(lean_object* v_inst_1623_, lean_object* v_f_1624_, lean_object* v_as_1625_, lean_object* v_i_1626_){
_start:
{
lean_object* v___x_1627_; uint8_t v___x_1628_; 
v___x_1627_ = lean_array_get_size(v_as_1625_);
v___x_1628_ = lean_nat_dec_lt(v_i_1626_, v___x_1627_);
if (v___x_1628_ == 0)
{
lean_object* v_failure_1629_; lean_object* v___x_1630_; 
lean_dec(v_i_1626_);
lean_dec_ref(v_as_1625_);
lean_dec(v_f_1624_);
v_failure_1629_ = lean_ctor_get(v_inst_1623_, 1);
lean_inc(v_failure_1629_);
lean_dec_ref(v_inst_1623_);
v___x_1630_ = lean_apply_1(v_failure_1629_, lean_box(0));
return v___x_1630_;
}
else
{
lean_object* v_orElse_1631_; lean_object* v___f_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
v_orElse_1631_ = lean_ctor_get(v_inst_1623_, 2);
lean_inc(v_orElse_1631_);
lean_inc_ref(v_as_1625_);
lean_inc(v_f_1624_);
lean_inc(v_i_1626_);
v___f_1632_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1632_, 0, v_i_1626_);
lean_closure_set(v___f_1632_, 1, v_inst_1623_);
lean_closure_set(v___f_1632_, 2, v_f_1624_);
lean_closure_set(v___f_1632_, 3, v_as_1625_);
v___x_1633_ = lean_array_fget(v_as_1625_, v_i_1626_);
lean_dec(v_i_1626_);
lean_dec_ref(v_as_1625_);
v___x_1634_ = lean_apply_1(v_f_1624_, v___x_1633_);
v___x_1635_ = lean_apply_3(v_orElse_1631_, lean_box(0), v___x_1634_, v___f_1632_);
return v___x_1635_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0(lean_object* v_i_1636_, lean_object* v_inst_1637_, lean_object* v_f_1638_, lean_object* v_as_1639_, lean_object* v_x_1640_){
_start:
{
lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; 
v___x_1641_ = lean_unsigned_to_nat(1u);
v___x_1642_ = lean_nat_add(v_i_1636_, v___x_1641_);
v___x_1643_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1637_, v_f_1638_, v_as_1639_, v___x_1642_);
return v___x_1643_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_object* v_00_u03b2_1644_, lean_object* v_00_u03b1_1645_, lean_object* v_m_1646_, lean_object* v_inst_1647_, lean_object* v_f_1648_, lean_object* v_as_1649_, lean_object* v_i_1650_){
_start:
{
lean_object* v___x_1651_; 
v___x_1651_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1647_, v_f_1648_, v_as_1649_, v_i_1650_);
return v___x_1651_;
}
}
LEAN_EXPORT lean_object* l_Array_firstM___redArg(lean_object* v_inst_1652_, lean_object* v_f_1653_, lean_object* v_as_1654_){
_start:
{
lean_object* v___x_1655_; lean_object* v___x_1656_; 
v___x_1655_ = lean_unsigned_to_nat(0u);
v___x_1656_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1652_, v_f_1653_, v_as_1654_, v___x_1655_);
return v___x_1656_;
}
}
LEAN_EXPORT lean_object* l_Array_firstM(lean_object* v_00_u03b2_1657_, lean_object* v_00_u03b1_1658_, lean_object* v_m_1659_, lean_object* v_inst_1660_, lean_object* v_f_1661_, lean_object* v_as_1662_){
_start:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1663_ = lean_unsigned_to_nat(0u);
v___x_1664_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1660_, v_f_1661_, v_as_1662_, v___x_1663_);
return v___x_1664_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__0(lean_object* v___x_1665_, lean_object* v_toPure_1666_, lean_object* v___x_1667_, lean_object* v_____do__lift_1668_){
_start:
{
if (lean_obj_tag(v_____do__lift_1668_) == 0)
{
lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1665_);
v___x_1670_ = lean_apply_2(v_toPure_1666_, lean_box(0), v___x_1669_);
return v___x_1670_;
}
else
{
lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
lean_dec_ref(v___x_1665_);
v___x_1671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1671_, 0, v_____do__lift_1668_);
v___x_1672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1672_, 0, v___x_1671_);
lean_ctor_set(v___x_1672_, 1, v___x_1667_);
v___x_1673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1673_, 0, v___x_1672_);
v___x_1674_ = lean_apply_2(v_toPure_1666_, lean_box(0), v___x_1673_);
return v___x_1674_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1(lean_object* v_f_1675_, lean_object* v_toBind_1676_, lean_object* v___f_1677_, lean_object* v_a_1678_, lean_object* v_x_1679_, lean_object* v___y_1680_){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1681_ = lean_apply_1(v_f_1675_, v_a_1678_);
v___x_1682_ = lean_apply_4(v_toBind_1676_, lean_box(0), lean_box(0), v___x_1681_, v___f_1677_);
return v___x_1682_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1___boxed(lean_object* v_f_1683_, lean_object* v_toBind_1684_, lean_object* v___f_1685_, lean_object* v_a_1686_, lean_object* v_x_1687_, lean_object* v___y_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = l_Array_findSomeM_x3f___redArg___lam__1(v_f_1683_, v_toBind_1684_, v___f_1685_, v_a_1686_, v_x_1687_, v___y_1688_);
lean_dec_ref(v___y_1688_);
return v_res_1689_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__2(lean_object* v_toPure_1690_, lean_object* v_____s_1691_){
_start:
{
lean_object* v_fst_1692_; 
v_fst_1692_ = lean_ctor_get(v_____s_1691_, 0);
lean_inc(v_fst_1692_);
lean_dec_ref(v_____s_1691_);
if (lean_obj_tag(v_fst_1692_) == 0)
{
lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1693_ = lean_box(0);
v___x_1694_ = lean_apply_2(v_toPure_1690_, lean_box(0), v___x_1693_);
return v___x_1694_;
}
else
{
lean_object* v_val_1695_; lean_object* v___x_1696_; 
v_val_1695_ = lean_ctor_get(v_fst_1692_, 0);
lean_inc(v_val_1695_);
lean_dec_ref_known(v_fst_1692_, 1);
v___x_1696_ = lean_apply_2(v_toPure_1690_, lean_box(0), v_val_1695_);
return v___x_1696_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg(lean_object* v_inst_1700_, lean_object* v_f_1701_, lean_object* v_as_1702_){
_start:
{
lean_object* v_toApplicative_1703_; lean_object* v_toBind_1704_; lean_object* v_toPure_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___f_1708_; lean_object* v___f_1709_; lean_object* v___f_1710_; size_t v_sz_1711_; size_t v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
v_toApplicative_1703_ = lean_ctor_get(v_inst_1700_, 0);
v_toBind_1704_ = lean_ctor_get(v_inst_1700_, 1);
lean_inc_n(v_toBind_1704_, 2);
v_toPure_1705_ = lean_ctor_get(v_toApplicative_1703_, 1);
v___x_1706_ = lean_box(0);
v___x_1707_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1705_, 2);
v___f_1708_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1708_, 0, v___x_1707_);
lean_closure_set(v___f_1708_, 1, v_toPure_1705_);
lean_closure_set(v___f_1708_, 2, v___x_1706_);
v___f_1709_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1709_, 0, v_f_1701_);
lean_closure_set(v___f_1709_, 1, v_toBind_1704_);
lean_closure_set(v___f_1709_, 2, v___f_1708_);
v___f_1710_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1710_, 0, v_toPure_1705_);
v_sz_1711_ = lean_array_size(v_as_1702_);
v___x_1712_ = ((size_t)0ULL);
v___x_1713_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1700_, v_as_1702_, v___f_1709_, v_sz_1711_, v___x_1712_, v___x_1707_);
v___x_1714_ = lean_apply_4(v_toBind_1704_, lean_box(0), lean_box(0), v___x_1713_, v___f_1710_);
return v___x_1714_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f(lean_object* v_00_u03b1_1715_, lean_object* v_00_u03b2_1716_, lean_object* v_m_1717_, lean_object* v_inst_1718_, lean_object* v_f_1719_, lean_object* v_as_1720_){
_start:
{
lean_object* v_toApplicative_1721_; lean_object* v_toBind_1722_; lean_object* v_toPure_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___f_1726_; lean_object* v___f_1727_; lean_object* v___f_1728_; size_t v_sz_1729_; size_t v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; 
v_toApplicative_1721_ = lean_ctor_get(v_inst_1718_, 0);
v_toBind_1722_ = lean_ctor_get(v_inst_1718_, 1);
lean_inc_n(v_toBind_1722_, 2);
v_toPure_1723_ = lean_ctor_get(v_toApplicative_1721_, 1);
v___x_1724_ = lean_box(0);
v___x_1725_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1723_, 2);
v___f_1726_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1726_, 0, v___x_1725_);
lean_closure_set(v___f_1726_, 1, v_toPure_1723_);
lean_closure_set(v___f_1726_, 2, v___x_1724_);
v___f_1727_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1727_, 0, v_f_1719_);
lean_closure_set(v___f_1727_, 1, v_toBind_1722_);
lean_closure_set(v___f_1727_, 2, v___f_1726_);
v___f_1728_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1728_, 0, v_toPure_1723_);
v_sz_1729_ = lean_array_size(v_as_1720_);
v___x_1730_ = ((size_t)0ULL);
v___x_1731_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1718_, v_as_1720_, v___f_1727_, v_sz_1729_, v___x_1730_, v___x_1725_);
v___x_1732_ = lean_apply_4(v_toBind_1722_, lean_box(0), lean_box(0), v___x_1731_, v___f_1728_);
return v___x_1732_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0(lean_object* v___x_1733_, lean_object* v_toPure_1734_, lean_object* v_a_1735_, lean_object* v___x_1736_, uint8_t v_____do__lift_1737_){
_start:
{
if (v_____do__lift_1737_ == 0)
{
lean_object* v___x_1738_; lean_object* v___x_1739_; 
lean_dec(v_a_1735_);
v___x_1738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1738_, 0, v___x_1733_);
v___x_1739_ = lean_apply_2(v_toPure_1734_, lean_box(0), v___x_1738_);
return v___x_1739_;
}
else
{
lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; 
lean_dec_ref(v___x_1733_);
v___x_1740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1740_, 0, v_a_1735_);
v___x_1741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1741_, 0, v___x_1740_);
v___x_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1741_);
lean_ctor_set(v___x_1742_, 1, v___x_1736_);
v___x_1743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1742_);
v___x_1744_ = lean_apply_2(v_toPure_1734_, lean_box(0), v___x_1743_);
return v___x_1744_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0___boxed(lean_object* v___x_1745_, lean_object* v_toPure_1746_, lean_object* v_a_1747_, lean_object* v___x_1748_, lean_object* v_____do__lift_1749_){
_start:
{
uint8_t v_____do__lift_184__boxed_1750_; lean_object* v_res_1751_; 
v_____do__lift_184__boxed_1750_ = lean_unbox(v_____do__lift_1749_);
v_res_1751_ = l_Array_findM_x3f___redArg___lam__0(v___x_1745_, v_toPure_1746_, v_a_1747_, v___x_1748_, v_____do__lift_184__boxed_1750_);
return v_res_1751_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1(lean_object* v___x_1752_, lean_object* v_toPure_1753_, lean_object* v___x_1754_, lean_object* v_p_1755_, lean_object* v_toBind_1756_, lean_object* v_a_1757_, lean_object* v_x_1758_, lean_object* v___y_1759_){
_start:
{
lean_object* v___f_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; 
lean_inc(v_a_1757_);
v___f_1760_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1760_, 0, v___x_1752_);
lean_closure_set(v___f_1760_, 1, v_toPure_1753_);
lean_closure_set(v___f_1760_, 2, v_a_1757_);
lean_closure_set(v___f_1760_, 3, v___x_1754_);
v___x_1761_ = lean_apply_1(v_p_1755_, v_a_1757_);
v___x_1762_ = lean_apply_4(v_toBind_1756_, lean_box(0), lean_box(0), v___x_1761_, v___f_1760_);
return v___x_1762_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1___boxed(lean_object* v___x_1763_, lean_object* v_toPure_1764_, lean_object* v___x_1765_, lean_object* v_p_1766_, lean_object* v_toBind_1767_, lean_object* v_a_1768_, lean_object* v_x_1769_, lean_object* v___y_1770_){
_start:
{
lean_object* v_res_1771_; 
v_res_1771_ = l_Array_findM_x3f___redArg___lam__1(v___x_1763_, v_toPure_1764_, v___x_1765_, v_p_1766_, v_toBind_1767_, v_a_1768_, v_x_1769_, v___y_1770_);
lean_dec_ref(v___y_1770_);
return v_res_1771_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg(lean_object* v_inst_1772_, lean_object* v_p_1773_, lean_object* v_as_1774_){
_start:
{
lean_object* v_toApplicative_1775_; lean_object* v_toBind_1776_; lean_object* v_toPure_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___f_1780_; lean_object* v___f_1781_; size_t v_sz_1782_; size_t v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; 
v_toApplicative_1775_ = lean_ctor_get(v_inst_1772_, 0);
v_toBind_1776_ = lean_ctor_get(v_inst_1772_, 1);
lean_inc_n(v_toBind_1776_, 2);
v_toPure_1777_ = lean_ctor_get(v_toApplicative_1775_, 1);
v___x_1778_ = lean_box(0);
v___x_1779_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1777_, 2);
v___f_1780_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1780_, 0, v___x_1779_);
lean_closure_set(v___f_1780_, 1, v_toPure_1777_);
lean_closure_set(v___f_1780_, 2, v___x_1778_);
lean_closure_set(v___f_1780_, 3, v_p_1773_);
lean_closure_set(v___f_1780_, 4, v_toBind_1776_);
v___f_1781_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1781_, 0, v_toPure_1777_);
v_sz_1782_ = lean_array_size(v_as_1774_);
v___x_1783_ = ((size_t)0ULL);
v___x_1784_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1772_, v_as_1774_, v___f_1780_, v_sz_1782_, v___x_1783_, v___x_1779_);
v___x_1785_ = lean_apply_4(v_toBind_1776_, lean_box(0), lean_box(0), v___x_1784_, v___f_1781_);
return v___x_1785_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f(lean_object* v_m_1786_, lean_object* v_00_u03b1_1787_, lean_object* v_inst_1788_, lean_object* v_p_1789_, lean_object* v_as_1790_){
_start:
{
lean_object* v_toApplicative_1791_; lean_object* v_toBind_1792_; lean_object* v_toPure_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___f_1796_; lean_object* v___f_1797_; size_t v_sz_1798_; size_t v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
v_toApplicative_1791_ = lean_ctor_get(v_inst_1788_, 0);
v_toBind_1792_ = lean_ctor_get(v_inst_1788_, 1);
lean_inc_n(v_toBind_1792_, 2);
v_toPure_1793_ = lean_ctor_get(v_toApplicative_1791_, 1);
v___x_1794_ = lean_box(0);
v___x_1795_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1793_, 2);
v___f_1796_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1796_, 0, v___x_1795_);
lean_closure_set(v___f_1796_, 1, v_toPure_1793_);
lean_closure_set(v___f_1796_, 2, v___x_1794_);
lean_closure_set(v___f_1796_, 3, v_p_1789_);
lean_closure_set(v___f_1796_, 4, v_toBind_1792_);
v___f_1797_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1797_, 0, v_toPure_1793_);
v_sz_1798_ = lean_array_size(v_as_1790_);
v___x_1799_ = ((size_t)0ULL);
v___x_1800_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1788_, v_as_1790_, v___f_1796_, v_sz_1798_, v___x_1799_, v___x_1795_);
v___x_1801_ = lean_apply_4(v_toBind_1792_, lean_box(0), lean_box(0), v___x_1800_, v___f_1797_);
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0(lean_object* v_snd_1802_, lean_object* v___x_1803_, lean_object* v_toPure_1804_, uint8_t v_____do__lift_1805_){
_start:
{
if (v_____do__lift_1805_ == 0)
{
lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v___x_1806_ = lean_unsigned_to_nat(1u);
v___x_1807_ = lean_nat_add(v_snd_1802_, v___x_1806_);
lean_dec(v_snd_1802_);
v___x_1808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1808_, 0, v___x_1803_);
lean_ctor_set(v___x_1808_, 1, v___x_1807_);
v___x_1809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1809_, 0, v___x_1808_);
v___x_1810_ = lean_apply_2(v_toPure_1804_, lean_box(0), v___x_1809_);
return v___x_1810_;
}
else
{
lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; 
lean_dec(v___x_1803_);
lean_inc(v_snd_1802_);
v___x_1811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1811_, 0, v_snd_1802_);
v___x_1812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1812_, 0, v___x_1811_);
v___x_1813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1812_);
lean_ctor_set(v___x_1813_, 1, v_snd_1802_);
v___x_1814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1814_, 0, v___x_1813_);
v___x_1815_ = lean_apply_2(v_toPure_1804_, lean_box(0), v___x_1814_);
return v___x_1815_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0___boxed(lean_object* v_snd_1816_, lean_object* v___x_1817_, lean_object* v_toPure_1818_, lean_object* v_____do__lift_1819_){
_start:
{
uint8_t v_____do__lift_215__boxed_1820_; lean_object* v_res_1821_; 
v_____do__lift_215__boxed_1820_ = lean_unbox(v_____do__lift_1819_);
v_res_1821_ = l_Array_findIdxM_x3f___redArg___lam__0(v_snd_1816_, v___x_1817_, v_toPure_1818_, v_____do__lift_215__boxed_1820_);
return v_res_1821_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__1(lean_object* v___x_1822_, lean_object* v_toPure_1823_, lean_object* v_p_1824_, lean_object* v_toBind_1825_, lean_object* v_a_1826_, lean_object* v_x_1827_, lean_object* v___y_1828_){
_start:
{
lean_object* v_snd_1829_; lean_object* v___f_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
v_snd_1829_ = lean_ctor_get(v___y_1828_, 1);
lean_inc(v_snd_1829_);
lean_dec_ref(v___y_1828_);
v___f_1830_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1830_, 0, v_snd_1829_);
lean_closure_set(v___f_1830_, 1, v___x_1822_);
lean_closure_set(v___f_1830_, 2, v_toPure_1823_);
v___x_1831_ = lean_apply_1(v_p_1824_, v_a_1826_);
v___x_1832_ = lean_apply_4(v_toBind_1825_, lean_box(0), lean_box(0), v___x_1831_, v___f_1830_);
return v___x_1832_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__2(lean_object* v_toPure_1833_, lean_object* v_____s_1834_){
_start:
{
lean_object* v_fst_1835_; 
v_fst_1835_ = lean_ctor_get(v_____s_1834_, 0);
lean_inc(v_fst_1835_);
lean_dec_ref(v_____s_1834_);
if (lean_obj_tag(v_fst_1835_) == 0)
{
lean_object* v___x_1836_; lean_object* v___x_1837_; 
v___x_1836_ = lean_box(0);
v___x_1837_ = lean_apply_2(v_toPure_1833_, lean_box(0), v___x_1836_);
return v___x_1837_;
}
else
{
lean_object* v_val_1838_; lean_object* v___x_1839_; 
v_val_1838_ = lean_ctor_get(v_fst_1835_, 0);
lean_inc(v_val_1838_);
lean_dec_ref_known(v_fst_1835_, 1);
v___x_1839_ = lean_apply_2(v_toPure_1833_, lean_box(0), v_val_1838_);
return v___x_1839_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg(lean_object* v_inst_1843_, lean_object* v_p_1844_, lean_object* v_as_1845_){
_start:
{
lean_object* v_toApplicative_1846_; lean_object* v_toBind_1847_; lean_object* v_toPure_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___f_1851_; lean_object* v___f_1852_; size_t v_sz_1853_; size_t v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; 
v_toApplicative_1846_ = lean_ctor_get(v_inst_1843_, 0);
v_toBind_1847_ = lean_ctor_get(v_inst_1843_, 1);
lean_inc_n(v_toBind_1847_, 2);
v_toPure_1848_ = lean_ctor_get(v_toApplicative_1846_, 1);
v___x_1849_ = lean_box(0);
v___x_1850_ = ((lean_object*)(l_Array_findIdxM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1848_, 2);
v___f_1851_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__1), 7, 4);
lean_closure_set(v___f_1851_, 0, v___x_1849_);
lean_closure_set(v___f_1851_, 1, v_toPure_1848_);
lean_closure_set(v___f_1851_, 2, v_p_1844_);
lean_closure_set(v___f_1851_, 3, v_toBind_1847_);
v___f_1852_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1852_, 0, v_toPure_1848_);
v_sz_1853_ = lean_array_size(v_as_1845_);
v___x_1854_ = ((size_t)0ULL);
v___x_1855_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1843_, v_as_1845_, v___f_1851_, v_sz_1853_, v___x_1854_, v___x_1850_);
v___x_1856_ = lean_apply_4(v_toBind_1847_, lean_box(0), lean_box(0), v___x_1855_, v___f_1852_);
return v___x_1856_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f(lean_object* v_00_u03b1_1857_, lean_object* v_m_1858_, lean_object* v_inst_1859_, lean_object* v_p_1860_, lean_object* v_as_1861_){
_start:
{
lean_object* v_toApplicative_1862_; lean_object* v_toBind_1863_; lean_object* v_toPure_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___f_1867_; lean_object* v___f_1868_; size_t v_sz_1869_; size_t v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; 
v_toApplicative_1862_ = lean_ctor_get(v_inst_1859_, 0);
v_toBind_1863_ = lean_ctor_get(v_inst_1859_, 1);
lean_inc_n(v_toBind_1863_, 2);
v_toPure_1864_ = lean_ctor_get(v_toApplicative_1862_, 1);
v___x_1865_ = lean_box(0);
v___x_1866_ = ((lean_object*)(l_Array_findIdxM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1864_, 2);
v___f_1867_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__1), 7, 4);
lean_closure_set(v___f_1867_, 0, v___x_1865_);
lean_closure_set(v___f_1867_, 1, v_toPure_1864_);
lean_closure_set(v___f_1867_, 2, v_p_1860_);
lean_closure_set(v___f_1867_, 3, v_toBind_1863_);
v___f_1868_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1868_, 0, v_toPure_1864_);
v_sz_1869_ = lean_array_size(v_as_1861_);
v___x_1870_ = ((size_t)0ULL);
v___x_1871_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1859_, v_as_1861_, v___f_1867_, v_sz_1869_, v___x_1870_, v___x_1866_);
v___x_1872_ = lean_apply_4(v_toBind_1863_, lean_box(0), lean_box(0), v___x_1871_, v___f_1868_);
return v___x_1872_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0___boxed(lean_object* v_i_1873_, lean_object* v_inst_1874_, lean_object* v_p_1875_, lean_object* v_as_1876_, lean_object* v_stop_1877_, lean_object* v_toPure_1878_, lean_object* v___x_1879_, lean_object* v_____do__lift_1880_){
_start:
{
size_t v_i_boxed_1881_; size_t v_stop_boxed_1882_; uint8_t v___x_78__boxed_1883_; uint8_t v_____do__lift_79__boxed_1884_; lean_object* v_res_1885_; 
v_i_boxed_1881_ = lean_unbox_usize(v_i_1873_);
lean_dec(v_i_1873_);
v_stop_boxed_1882_ = lean_unbox_usize(v_stop_1877_);
lean_dec(v_stop_1877_);
v___x_78__boxed_1883_ = lean_unbox(v___x_1879_);
v_____do__lift_79__boxed_1884_ = lean_unbox(v_____do__lift_1880_);
v_res_1885_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0(v_i_boxed_1881_, v_inst_1874_, v_p_1875_, v_as_1876_, v_stop_boxed_1882_, v_toPure_1878_, v___x_78__boxed_1883_, v_____do__lift_79__boxed_1884_);
return v_res_1885_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(lean_object* v_inst_1886_, lean_object* v_p_1887_, lean_object* v_as_1888_, size_t v_i_1889_, size_t v_stop_1890_){
_start:
{
lean_object* v_toApplicative_1891_; lean_object* v_toBind_1892_; lean_object* v_toPure_1893_; uint8_t v___x_1894_; 
v_toApplicative_1891_ = lean_ctor_get(v_inst_1886_, 0);
v_toBind_1892_ = lean_ctor_get(v_inst_1886_, 1);
lean_inc(v_toBind_1892_);
v_toPure_1893_ = lean_ctor_get(v_toApplicative_1891_, 1);
lean_inc(v_toPure_1893_);
v___x_1894_ = lean_usize_dec_eq(v_i_1889_, v_stop_1890_);
if (v___x_1894_ == 0)
{
uint8_t v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___f_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; 
v___x_1895_ = 1;
v___x_1896_ = lean_box_usize(v_i_1889_);
v___x_1897_ = lean_box_usize(v_stop_1890_);
v___x_1898_ = lean_box(v___x_1895_);
lean_inc_ref(v_as_1888_);
lean_inc(v_p_1887_);
v___f_1899_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_1899_, 0, v___x_1896_);
lean_closure_set(v___f_1899_, 1, v_inst_1886_);
lean_closure_set(v___f_1899_, 2, v_p_1887_);
lean_closure_set(v___f_1899_, 3, v_as_1888_);
lean_closure_set(v___f_1899_, 4, v___x_1897_);
lean_closure_set(v___f_1899_, 5, v_toPure_1893_);
lean_closure_set(v___f_1899_, 6, v___x_1898_);
v___x_1900_ = lean_array_uget(v_as_1888_, v_i_1889_);
lean_dec_ref(v_as_1888_);
v___x_1901_ = lean_apply_1(v_p_1887_, v___x_1900_);
v___x_1902_ = lean_apply_4(v_toBind_1892_, lean_box(0), lean_box(0), v___x_1901_, v___f_1899_);
return v___x_1902_;
}
else
{
uint8_t v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; 
lean_dec(v_toBind_1892_);
lean_dec_ref(v_as_1888_);
lean_dec(v_p_1887_);
lean_dec_ref(v_inst_1886_);
v___x_1903_ = 0;
v___x_1904_ = lean_box(v___x_1903_);
v___x_1905_ = lean_apply_2(v_toPure_1893_, lean_box(0), v___x_1904_);
return v___x_1905_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0(size_t v_i_1906_, lean_object* v_inst_1907_, lean_object* v_p_1908_, lean_object* v_as_1909_, size_t v_stop_1910_, lean_object* v_toPure_1911_, uint8_t v___x_1912_, uint8_t v_____do__lift_1913_){
_start:
{
if (v_____do__lift_1913_ == 0)
{
size_t v___x_1914_; size_t v___x_1915_; lean_object* v___x_1916_; 
lean_dec(v_toPure_1911_);
v___x_1914_ = ((size_t)1ULL);
v___x_1915_ = lean_usize_add(v_i_1906_, v___x_1914_);
v___x_1916_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1907_, v_p_1908_, v_as_1909_, v___x_1915_, v_stop_1910_);
return v___x_1916_;
}
else
{
lean_object* v___x_1917_; lean_object* v___x_1918_; 
lean_dec_ref(v_as_1909_);
lean_dec(v_p_1908_);
lean_dec_ref(v_inst_1907_);
v___x_1917_ = lean_box(v___x_1912_);
v___x_1918_ = lean_apply_2(v_toPure_1911_, lean_box(0), v___x_1917_);
return v___x_1918_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___boxed(lean_object* v_inst_1919_, lean_object* v_p_1920_, lean_object* v_as_1921_, lean_object* v_i_1922_, lean_object* v_stop_1923_){
_start:
{
size_t v_i_boxed_1924_; size_t v_stop_boxed_1925_; lean_object* v_res_1926_; 
v_i_boxed_1924_ = lean_unbox_usize(v_i_1922_);
lean_dec(v_i_1922_);
v_stop_boxed_1925_ = lean_unbox_usize(v_stop_1923_);
lean_dec(v_stop_1923_);
v_res_1926_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1919_, v_p_1920_, v_as_1921_, v_i_boxed_1924_, v_stop_boxed_1925_);
return v_res_1926_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object* v_00_u03b1_1927_, lean_object* v_m_1928_, lean_object* v_inst_1929_, lean_object* v_p_1930_, lean_object* v_as_1931_, size_t v_i_1932_, size_t v_stop_1933_){
_start:
{
lean_object* v___x_1934_; 
v___x_1934_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1929_, v_p_1930_, v_as_1931_, v_i_1932_, v_stop_1933_);
return v___x_1934_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___boxed(lean_object* v_00_u03b1_1935_, lean_object* v_m_1936_, lean_object* v_inst_1937_, lean_object* v_p_1938_, lean_object* v_as_1939_, lean_object* v_i_1940_, lean_object* v_stop_1941_){
_start:
{
size_t v_i_boxed_1942_; size_t v_stop_boxed_1943_; lean_object* v_res_1944_; 
v_i_boxed_1942_ = lean_unbox_usize(v_i_1940_);
lean_dec(v_i_1940_);
v_stop_boxed_1943_ = lean_unbox_usize(v_stop_1941_);
lean_dec(v_stop_1941_);
v_res_1944_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(v_00_u03b1_1935_, v_m_1936_, v_inst_1937_, v_p_1938_, v_as_1939_, v_i_boxed_1942_, v_stop_boxed_1943_);
return v_res_1944_;
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg(lean_object* v_inst_1945_, lean_object* v_p_1946_, lean_object* v_as_1947_, lean_object* v_start_1948_, lean_object* v_stop_1949_){
_start:
{
lean_object* v_toApplicative_1950_; lean_object* v_toPure_1951_; lean_object* v___y_1953_; uint8_t v___x_1960_; 
v_toApplicative_1950_ = lean_ctor_get(v_inst_1945_, 0);
v_toPure_1951_ = lean_ctor_get(v_toApplicative_1950_, 1);
v___x_1960_ = lean_nat_dec_lt(v_start_1948_, v_stop_1949_);
if (v___x_1960_ == 0)
{
lean_object* v___x_1961_; lean_object* v___x_1962_; 
lean_inc(v_toPure_1951_);
lean_dec(v_stop_1949_);
lean_dec_ref(v_as_1947_);
lean_dec(v_p_1946_);
lean_dec_ref(v_inst_1945_);
v___x_1961_ = lean_box(v___x_1960_);
v___x_1962_ = lean_apply_2(v_toPure_1951_, lean_box(0), v___x_1961_);
return v___x_1962_;
}
else
{
lean_object* v___x_1963_; uint8_t v___x_1964_; 
v___x_1963_ = lean_array_get_size(v_as_1947_);
v___x_1964_ = lean_nat_dec_le(v_stop_1949_, v___x_1963_);
if (v___x_1964_ == 0)
{
lean_dec(v_stop_1949_);
v___y_1953_ = v___x_1963_;
goto v___jp_1952_;
}
else
{
v___y_1953_ = v_stop_1949_;
goto v___jp_1952_;
}
}
v___jp_1952_:
{
uint8_t v___x_1954_; 
v___x_1954_ = lean_nat_dec_lt(v_start_1948_, v___y_1953_);
if (v___x_1954_ == 0)
{
lean_object* v___x_1955_; lean_object* v___x_1956_; 
lean_inc(v_toPure_1951_);
lean_dec(v___y_1953_);
lean_dec_ref(v_as_1947_);
lean_dec(v_p_1946_);
lean_dec_ref(v_inst_1945_);
v___x_1955_ = lean_box(v___x_1954_);
v___x_1956_ = lean_apply_2(v_toPure_1951_, lean_box(0), v___x_1955_);
return v___x_1956_;
}
else
{
size_t v___x_1957_; size_t v___x_1958_; lean_object* v___x_1959_; 
v___x_1957_ = lean_usize_of_nat(v_start_1948_);
v___x_1958_ = lean_usize_of_nat(v___y_1953_);
lean_dec(v___y_1953_);
v___x_1959_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1945_, v_p_1946_, v_as_1947_, v___x_1957_, v___x_1958_);
return v___x_1959_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg___boxed(lean_object* v_inst_1965_, lean_object* v_p_1966_, lean_object* v_as_1967_, lean_object* v_start_1968_, lean_object* v_stop_1969_){
_start:
{
lean_object* v_res_1970_; 
v_res_1970_ = l_Array_anyMUnsafe___redArg(v_inst_1965_, v_p_1966_, v_as_1967_, v_start_1968_, v_stop_1969_);
lean_dec(v_start_1968_);
return v_res_1970_;
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe(lean_object* v_00_u03b1_1971_, lean_object* v_m_1972_, lean_object* v_inst_1973_, lean_object* v_p_1974_, lean_object* v_as_1975_, lean_object* v_start_1976_, lean_object* v_stop_1977_){
_start:
{
lean_object* v_toApplicative_1978_; lean_object* v_toPure_1979_; lean_object* v___y_1981_; uint8_t v___x_1988_; 
v_toApplicative_1978_ = lean_ctor_get(v_inst_1973_, 0);
v_toPure_1979_ = lean_ctor_get(v_toApplicative_1978_, 1);
v___x_1988_ = lean_nat_dec_lt(v_start_1976_, v_stop_1977_);
if (v___x_1988_ == 0)
{
lean_object* v___x_1989_; lean_object* v___x_1990_; 
lean_inc(v_toPure_1979_);
lean_dec(v_stop_1977_);
lean_dec_ref(v_as_1975_);
lean_dec(v_p_1974_);
lean_dec_ref(v_inst_1973_);
v___x_1989_ = lean_box(v___x_1988_);
v___x_1990_ = lean_apply_2(v_toPure_1979_, lean_box(0), v___x_1989_);
return v___x_1990_;
}
else
{
lean_object* v___x_1991_; uint8_t v___x_1992_; 
v___x_1991_ = lean_array_get_size(v_as_1975_);
v___x_1992_ = lean_nat_dec_le(v_stop_1977_, v___x_1991_);
if (v___x_1992_ == 0)
{
lean_dec(v_stop_1977_);
v___y_1981_ = v___x_1991_;
goto v___jp_1980_;
}
else
{
v___y_1981_ = v_stop_1977_;
goto v___jp_1980_;
}
}
v___jp_1980_:
{
uint8_t v___x_1982_; 
v___x_1982_ = lean_nat_dec_lt(v_start_1976_, v___y_1981_);
if (v___x_1982_ == 0)
{
lean_object* v___x_1983_; lean_object* v___x_1984_; 
lean_inc(v_toPure_1979_);
lean_dec(v___y_1981_);
lean_dec_ref(v_as_1975_);
lean_dec(v_p_1974_);
lean_dec_ref(v_inst_1973_);
v___x_1983_ = lean_box(v___x_1982_);
v___x_1984_ = lean_apply_2(v_toPure_1979_, lean_box(0), v___x_1983_);
return v___x_1984_;
}
else
{
size_t v___x_1985_; size_t v___x_1986_; lean_object* v___x_1987_; 
v___x_1985_ = lean_usize_of_nat(v_start_1976_);
v___x_1986_ = lean_usize_of_nat(v___y_1981_);
lean_dec(v___y_1981_);
v___x_1987_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1973_, v_p_1974_, v_as_1975_, v___x_1985_, v___x_1986_);
return v___x_1987_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___boxed(lean_object* v_00_u03b1_1993_, lean_object* v_m_1994_, lean_object* v_inst_1995_, lean_object* v_p_1996_, lean_object* v_as_1997_, lean_object* v_start_1998_, lean_object* v_stop_1999_){
_start:
{
lean_object* v_res_2000_; 
v_res_2000_ = l_Array_anyMUnsafe(v_00_u03b1_1993_, v_m_1994_, v_inst_1995_, v_p_1996_, v_as_1997_, v_start_1998_, v_stop_1999_);
lean_dec(v_start_1998_);
return v_res_2000_;
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0___boxed(lean_object* v_j_2001_, lean_object* v_inst_2002_, lean_object* v_p_2003_, lean_object* v_as_2004_, lean_object* v_stop_2005_, lean_object* v_toPure_2006_, lean_object* v___x_2007_, lean_object* v_____do__lift_2008_){
_start:
{
uint8_t v___x_63__boxed_2009_; uint8_t v_____do__lift_64__boxed_2010_; lean_object* v_res_2011_; 
v___x_63__boxed_2009_ = lean_unbox(v___x_2007_);
v_____do__lift_64__boxed_2010_ = lean_unbox(v_____do__lift_2008_);
v_res_2011_ = l_Array_anyM_loop___redArg___lam__0(v_j_2001_, v_inst_2002_, v_p_2003_, v_as_2004_, v_stop_2005_, v_toPure_2006_, v___x_63__boxed_2009_, v_____do__lift_64__boxed_2010_);
lean_dec(v_j_2001_);
return v_res_2011_;
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg(lean_object* v_inst_2012_, lean_object* v_p_2013_, lean_object* v_as_2014_, lean_object* v_stop_2015_, lean_object* v_j_2016_){
_start:
{
lean_object* v_toApplicative_2017_; lean_object* v_toBind_2018_; lean_object* v_toPure_2019_; uint8_t v___x_2020_; 
v_toApplicative_2017_ = lean_ctor_get(v_inst_2012_, 0);
v_toBind_2018_ = lean_ctor_get(v_inst_2012_, 1);
lean_inc(v_toBind_2018_);
v_toPure_2019_ = lean_ctor_get(v_toApplicative_2017_, 1);
lean_inc(v_toPure_2019_);
v___x_2020_ = lean_nat_dec_lt(v_j_2016_, v_stop_2015_);
if (v___x_2020_ == 0)
{
lean_object* v___x_2021_; lean_object* v___x_2022_; 
lean_dec(v_toBind_2018_);
lean_dec(v_j_2016_);
lean_dec(v_stop_2015_);
lean_dec_ref(v_as_2014_);
lean_dec(v_p_2013_);
lean_dec_ref(v_inst_2012_);
v___x_2021_ = lean_box(v___x_2020_);
v___x_2022_ = lean_apply_2(v_toPure_2019_, lean_box(0), v___x_2021_);
return v___x_2022_;
}
else
{
lean_object* v___x_2023_; lean_object* v___f_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; 
v___x_2023_ = lean_box(v___x_2020_);
lean_inc_ref(v_as_2014_);
lean_inc(v_p_2013_);
lean_inc(v_j_2016_);
v___f_2024_ = lean_alloc_closure((void*)(l_Array_anyM_loop___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_2024_, 0, v_j_2016_);
lean_closure_set(v___f_2024_, 1, v_inst_2012_);
lean_closure_set(v___f_2024_, 2, v_p_2013_);
lean_closure_set(v___f_2024_, 3, v_as_2014_);
lean_closure_set(v___f_2024_, 4, v_stop_2015_);
lean_closure_set(v___f_2024_, 5, v_toPure_2019_);
lean_closure_set(v___f_2024_, 6, v___x_2023_);
v___x_2025_ = lean_array_fget(v_as_2014_, v_j_2016_);
lean_dec(v_j_2016_);
lean_dec_ref(v_as_2014_);
v___x_2026_ = lean_apply_1(v_p_2013_, v___x_2025_);
v___x_2027_ = lean_apply_4(v_toBind_2018_, lean_box(0), lean_box(0), v___x_2026_, v___f_2024_);
return v___x_2027_;
}
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0(lean_object* v_j_2028_, lean_object* v_inst_2029_, lean_object* v_p_2030_, lean_object* v_as_2031_, lean_object* v_stop_2032_, lean_object* v_toPure_2033_, uint8_t v___x_2034_, uint8_t v_____do__lift_2035_){
_start:
{
if (v_____do__lift_2035_ == 0)
{
lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; 
lean_dec(v_toPure_2033_);
v___x_2036_ = lean_unsigned_to_nat(1u);
v___x_2037_ = lean_nat_add(v_j_2028_, v___x_2036_);
v___x_2038_ = l_Array_anyM_loop___redArg(v_inst_2029_, v_p_2030_, v_as_2031_, v_stop_2032_, v___x_2037_);
return v___x_2038_;
}
else
{
lean_object* v___x_2039_; lean_object* v___x_2040_; 
lean_dec(v_stop_2032_);
lean_dec_ref(v_as_2031_);
lean_dec(v_p_2030_);
lean_dec_ref(v_inst_2029_);
v___x_2039_ = lean_box(v___x_2034_);
v___x_2040_ = lean_apply_2(v_toPure_2033_, lean_box(0), v___x_2039_);
return v___x_2040_;
}
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop(lean_object* v_00_u03b1_2041_, lean_object* v_m_2042_, lean_object* v_inst_2043_, lean_object* v_p_2044_, lean_object* v_as_2045_, lean_object* v_stop_2046_, lean_object* v_h_2047_, lean_object* v_j_2048_){
_start:
{
lean_object* v___x_2049_; 
v___x_2049_ = l_Array_anyM_loop___redArg(v_inst_2043_, v_p_2044_, v_as_2045_, v_stop_2046_, v_j_2048_);
return v___x_2049_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0(lean_object* v_toPure_2050_, uint8_t v_____do__lift_2051_){
_start:
{
if (v_____do__lift_2051_ == 0)
{
uint8_t v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; 
v___x_2052_ = 1;
v___x_2053_ = lean_box(v___x_2052_);
v___x_2054_ = lean_apply_2(v_toPure_2050_, lean_box(0), v___x_2053_);
return v___x_2054_;
}
else
{
uint8_t v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; 
v___x_2055_ = 0;
v___x_2056_ = lean_box(v___x_2055_);
v___x_2057_ = lean_apply_2(v_toPure_2050_, lean_box(0), v___x_2056_);
return v___x_2057_;
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0___boxed(lean_object* v_toPure_2058_, lean_object* v_____do__lift_2059_){
_start:
{
uint8_t v_____do__lift_117__boxed_2060_; lean_object* v_res_2061_; 
v_____do__lift_117__boxed_2060_ = lean_unbox(v_____do__lift_2059_);
v_res_2061_ = l_Array_allM___redArg___lam__0(v_toPure_2058_, v_____do__lift_117__boxed_2060_);
return v_res_2061_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1(lean_object* v_toPure_2062_, uint8_t v___x_2063_, uint8_t v_____do__lift_2064_){
_start:
{
if (v_____do__lift_2064_ == 0)
{
lean_object* v___x_2065_; lean_object* v___x_2066_; 
v___x_2065_ = lean_box(v___x_2063_);
v___x_2066_ = lean_apply_2(v_toPure_2062_, lean_box(0), v___x_2065_);
return v___x_2066_;
}
else
{
uint8_t v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; 
v___x_2067_ = 0;
v___x_2068_ = lean_box(v___x_2067_);
v___x_2069_ = lean_apply_2(v_toPure_2062_, lean_box(0), v___x_2068_);
return v___x_2069_;
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1___boxed(lean_object* v_toPure_2070_, lean_object* v___x_2071_, lean_object* v_____do__lift_2072_){
_start:
{
uint8_t v___x_132__boxed_2073_; uint8_t v_____do__lift_133__boxed_2074_; lean_object* v_res_2075_; 
v___x_132__boxed_2073_ = lean_unbox(v___x_2071_);
v_____do__lift_133__boxed_2074_ = lean_unbox(v_____do__lift_2072_);
v_res_2075_ = l_Array_allM___redArg___lam__1(v_toPure_2070_, v___x_132__boxed_2073_, v_____do__lift_133__boxed_2074_);
return v_res_2075_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__2(lean_object* v_p_2076_, lean_object* v_toBind_2077_, lean_object* v___f_2078_, lean_object* v_v_2079_){
_start:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; 
v___x_2080_ = lean_apply_1(v_p_2076_, v_v_2079_);
v___x_2081_ = lean_apply_4(v_toBind_2077_, lean_box(0), lean_box(0), v___x_2080_, v___f_2078_);
return v___x_2081_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg(lean_object* v_inst_2082_, lean_object* v_p_2083_, lean_object* v_as_2084_, lean_object* v_start_2085_, lean_object* v_stop_2086_){
_start:
{
lean_object* v_toApplicative_2087_; lean_object* v_toBind_2088_; lean_object* v_toPure_2089_; lean_object* v___f_2090_; uint8_t v___x_2091_; 
v_toApplicative_2087_ = lean_ctor_get(v_inst_2082_, 0);
v_toBind_2088_ = lean_ctor_get(v_inst_2082_, 1);
lean_inc(v_toBind_2088_);
v_toPure_2089_ = lean_ctor_get(v_toApplicative_2087_, 1);
lean_inc(v_toPure_2089_);
v___f_2090_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2090_, 0, v_toPure_2089_);
v___x_2091_ = lean_nat_dec_lt(v_start_2085_, v_stop_2086_);
if (v___x_2091_ == 0)
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
lean_inc(v_toPure_2089_);
lean_dec(v_stop_2086_);
lean_dec_ref(v_as_2084_);
lean_dec(v_p_2083_);
lean_dec_ref(v_inst_2082_);
v___x_2092_ = lean_box(v___x_2091_);
v___x_2093_ = lean_apply_2(v_toPure_2089_, lean_box(0), v___x_2092_);
v___x_2094_ = lean_apply_4(v_toBind_2088_, lean_box(0), lean_box(0), v___x_2093_, v___f_2090_);
return v___x_2094_;
}
else
{
lean_object* v___x_2095_; lean_object* v___f_2096_; lean_object* v___f_2097_; lean_object* v___y_2099_; lean_object* v___x_2108_; uint8_t v___x_2109_; 
v___x_2095_ = lean_box(v___x_2091_);
lean_inc(v_toPure_2089_);
v___f_2096_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2096_, 0, v_toPure_2089_);
lean_closure_set(v___f_2096_, 1, v___x_2095_);
lean_inc(v_toBind_2088_);
v___f_2097_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2097_, 0, v_p_2083_);
lean_closure_set(v___f_2097_, 1, v_toBind_2088_);
lean_closure_set(v___f_2097_, 2, v___f_2096_);
v___x_2108_ = lean_array_get_size(v_as_2084_);
v___x_2109_ = lean_nat_dec_le(v_stop_2086_, v___x_2108_);
if (v___x_2109_ == 0)
{
lean_dec(v_stop_2086_);
v___y_2099_ = v___x_2108_;
goto v___jp_2098_;
}
else
{
v___y_2099_ = v_stop_2086_;
goto v___jp_2098_;
}
v___jp_2098_:
{
uint8_t v___x_2100_; 
v___x_2100_ = lean_nat_dec_lt(v_start_2085_, v___y_2099_);
if (v___x_2100_ == 0)
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; 
lean_inc(v_toPure_2089_);
lean_dec(v___y_2099_);
lean_dec_ref(v___f_2097_);
lean_dec_ref(v_as_2084_);
lean_dec_ref(v_inst_2082_);
v___x_2101_ = lean_box(v___x_2100_);
v___x_2102_ = lean_apply_2(v_toPure_2089_, lean_box(0), v___x_2101_);
v___x_2103_ = lean_apply_4(v_toBind_2088_, lean_box(0), lean_box(0), v___x_2102_, v___f_2090_);
return v___x_2103_;
}
else
{
size_t v___x_2104_; size_t v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; 
v___x_2104_ = lean_usize_of_nat(v_start_2085_);
v___x_2105_ = lean_usize_of_nat(v___y_2099_);
lean_dec(v___y_2099_);
v___x_2106_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_2082_, v___f_2097_, v_as_2084_, v___x_2104_, v___x_2105_);
v___x_2107_ = lean_apply_4(v_toBind_2088_, lean_box(0), lean_box(0), v___x_2106_, v___f_2090_);
return v___x_2107_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___boxed(lean_object* v_inst_2110_, lean_object* v_p_2111_, lean_object* v_as_2112_, lean_object* v_start_2113_, lean_object* v_stop_2114_){
_start:
{
lean_object* v_res_2115_; 
v_res_2115_ = l_Array_allM___redArg(v_inst_2110_, v_p_2111_, v_as_2112_, v_start_2113_, v_stop_2114_);
lean_dec(v_start_2113_);
return v_res_2115_;
}
}
LEAN_EXPORT lean_object* l_Array_allM(lean_object* v_00_u03b1_2116_, lean_object* v_m_2117_, lean_object* v_inst_2118_, lean_object* v_p_2119_, lean_object* v_as_2120_, lean_object* v_start_2121_, lean_object* v_stop_2122_){
_start:
{
lean_object* v_toApplicative_2123_; lean_object* v_toBind_2124_; lean_object* v_toPure_2125_; lean_object* v___f_2126_; uint8_t v___x_2127_; 
v_toApplicative_2123_ = lean_ctor_get(v_inst_2118_, 0);
v_toBind_2124_ = lean_ctor_get(v_inst_2118_, 1);
lean_inc(v_toBind_2124_);
v_toPure_2125_ = lean_ctor_get(v_toApplicative_2123_, 1);
lean_inc(v_toPure_2125_);
v___f_2126_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2126_, 0, v_toPure_2125_);
v___x_2127_ = lean_nat_dec_lt(v_start_2121_, v_stop_2122_);
if (v___x_2127_ == 0)
{
lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; 
lean_inc(v_toPure_2125_);
lean_dec(v_stop_2122_);
lean_dec_ref(v_as_2120_);
lean_dec(v_p_2119_);
lean_dec_ref(v_inst_2118_);
v___x_2128_ = lean_box(v___x_2127_);
v___x_2129_ = lean_apply_2(v_toPure_2125_, lean_box(0), v___x_2128_);
v___x_2130_ = lean_apply_4(v_toBind_2124_, lean_box(0), lean_box(0), v___x_2129_, v___f_2126_);
return v___x_2130_;
}
else
{
lean_object* v___x_2131_; lean_object* v___f_2132_; lean_object* v___f_2133_; lean_object* v___y_2135_; lean_object* v___x_2144_; uint8_t v___x_2145_; 
v___x_2131_ = lean_box(v___x_2127_);
lean_inc(v_toPure_2125_);
v___f_2132_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2132_, 0, v_toPure_2125_);
lean_closure_set(v___f_2132_, 1, v___x_2131_);
lean_inc(v_toBind_2124_);
v___f_2133_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2133_, 0, v_p_2119_);
lean_closure_set(v___f_2133_, 1, v_toBind_2124_);
lean_closure_set(v___f_2133_, 2, v___f_2132_);
v___x_2144_ = lean_array_get_size(v_as_2120_);
v___x_2145_ = lean_nat_dec_le(v_stop_2122_, v___x_2144_);
if (v___x_2145_ == 0)
{
lean_dec(v_stop_2122_);
v___y_2135_ = v___x_2144_;
goto v___jp_2134_;
}
else
{
v___y_2135_ = v_stop_2122_;
goto v___jp_2134_;
}
v___jp_2134_:
{
uint8_t v___x_2136_; 
v___x_2136_ = lean_nat_dec_lt(v_start_2121_, v___y_2135_);
if (v___x_2136_ == 0)
{
lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; 
lean_inc(v_toPure_2125_);
lean_dec(v___y_2135_);
lean_dec_ref(v___f_2133_);
lean_dec_ref(v_as_2120_);
lean_dec_ref(v_inst_2118_);
v___x_2137_ = lean_box(v___x_2136_);
v___x_2138_ = lean_apply_2(v_toPure_2125_, lean_box(0), v___x_2137_);
v___x_2139_ = lean_apply_4(v_toBind_2124_, lean_box(0), lean_box(0), v___x_2138_, v___f_2126_);
return v___x_2139_;
}
else
{
size_t v___x_2140_; size_t v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; 
v___x_2140_ = lean_usize_of_nat(v_start_2121_);
v___x_2141_ = lean_usize_of_nat(v___y_2135_);
lean_dec(v___y_2135_);
v___x_2142_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_2118_, v___f_2133_, v_as_2120_, v___x_2140_, v___x_2141_);
v___x_2143_ = lean_apply_4(v_toBind_2124_, lean_box(0), lean_box(0), v___x_2142_, v___f_2126_);
return v___x_2143_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___boxed(lean_object* v_00_u03b1_2146_, lean_object* v_m_2147_, lean_object* v_inst_2148_, lean_object* v_p_2149_, lean_object* v_as_2150_, lean_object* v_start_2151_, lean_object* v_stop_2152_){
_start:
{
lean_object* v_res_2153_; 
v_res_2153_ = l_Array_allM(v_00_u03b1_2146_, v_m_2147_, v_inst_2148_, v_p_2149_, v_as_2150_, v_start_2151_, v_stop_2152_);
lean_dec(v_start_2151_);
return v_res_2153_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0___boxed(lean_object* v_inst_2154_, lean_object* v_f_2155_, lean_object* v_as_2156_, lean_object* v_n_2157_, lean_object* v_toPure_2158_, lean_object* v_r_2159_){
_start:
{
lean_object* v_res_2160_; 
v_res_2160_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0(v_inst_2154_, v_f_2155_, v_as_2156_, v_n_2157_, v_toPure_2158_, v_r_2159_);
lean_dec(v_n_2157_);
return v_res_2160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(lean_object* v_inst_2161_, lean_object* v_f_2162_, lean_object* v_as_2163_, lean_object* v_i_2164_){
_start:
{
lean_object* v_toApplicative_2165_; lean_object* v_toBind_2166_; lean_object* v_toPure_2167_; lean_object* v_zero_2168_; uint8_t v_isZero_2169_; 
v_toApplicative_2165_ = lean_ctor_get(v_inst_2161_, 0);
v_toBind_2166_ = lean_ctor_get(v_inst_2161_, 1);
lean_inc(v_toBind_2166_);
v_toPure_2167_ = lean_ctor_get(v_toApplicative_2165_, 1);
lean_inc(v_toPure_2167_);
v_zero_2168_ = lean_unsigned_to_nat(0u);
v_isZero_2169_ = lean_nat_dec_eq(v_i_2164_, v_zero_2168_);
if (v_isZero_2169_ == 1)
{
lean_object* v___x_2170_; lean_object* v___x_2171_; 
lean_dec(v_toBind_2166_);
lean_dec_ref(v_as_2163_);
lean_dec(v_f_2162_);
lean_dec_ref(v_inst_2161_);
v___x_2170_ = lean_box(0);
v___x_2171_ = lean_apply_2(v_toPure_2167_, lean_box(0), v___x_2170_);
return v___x_2171_;
}
else
{
lean_object* v_one_2172_; lean_object* v_n_2173_; lean_object* v___f_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; 
v_one_2172_ = lean_unsigned_to_nat(1u);
v_n_2173_ = lean_nat_sub(v_i_2164_, v_one_2172_);
lean_inc(v_n_2173_);
lean_inc_ref(v_as_2163_);
lean_inc(v_f_2162_);
v___f_2174_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2174_, 0, v_inst_2161_);
lean_closure_set(v___f_2174_, 1, v_f_2162_);
lean_closure_set(v___f_2174_, 2, v_as_2163_);
lean_closure_set(v___f_2174_, 3, v_n_2173_);
lean_closure_set(v___f_2174_, 4, v_toPure_2167_);
v___x_2175_ = lean_array_fget(v_as_2163_, v_n_2173_);
lean_dec(v_n_2173_);
lean_dec_ref(v_as_2163_);
v___x_2176_ = lean_apply_1(v_f_2162_, v___x_2175_);
v___x_2177_ = lean_apply_4(v_toBind_2166_, lean_box(0), lean_box(0), v___x_2176_, v___f_2174_);
return v___x_2177_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0(lean_object* v_inst_2178_, lean_object* v_f_2179_, lean_object* v_as_2180_, lean_object* v_n_2181_, lean_object* v_toPure_2182_, lean_object* v_r_2183_){
_start:
{
if (lean_obj_tag(v_r_2183_) == 0)
{
lean_object* v___x_2184_; 
lean_dec(v_toPure_2182_);
v___x_2184_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2178_, v_f_2179_, v_as_2180_, v_n_2181_);
return v___x_2184_;
}
else
{
lean_object* v___x_2185_; 
lean_dec_ref(v_as_2180_);
lean_dec(v_f_2179_);
lean_dec_ref(v_inst_2178_);
v___x_2185_ = lean_apply_2(v_toPure_2182_, lean_box(0), v_r_2183_);
return v___x_2185_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___boxed(lean_object* v_inst_2186_, lean_object* v_f_2187_, lean_object* v_as_2188_, lean_object* v_i_2189_){
_start:
{
lean_object* v_res_2190_; 
v_res_2190_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2186_, v_f_2187_, v_as_2188_, v_i_2189_);
lean_dec(v_i_2189_);
return v_res_2190_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_object* v_00_u03b1_2191_, lean_object* v_00_u03b2_2192_, lean_object* v_m_2193_, lean_object* v_inst_2194_, lean_object* v_f_2195_, lean_object* v_as_2196_, lean_object* v_i_2197_, lean_object* v_a_2198_){
_start:
{
lean_object* v___x_2199_; 
v___x_2199_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2194_, v_f_2195_, v_as_2196_, v_i_2197_);
return v___x_2199_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___boxed(lean_object* v_00_u03b1_2200_, lean_object* v_00_u03b2_2201_, lean_object* v_m_2202_, lean_object* v_inst_2203_, lean_object* v_f_2204_, lean_object* v_as_2205_, lean_object* v_i_2206_, lean_object* v_a_2207_){
_start:
{
lean_object* v_res_2208_; 
v_res_2208_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(v_00_u03b1_2200_, v_00_u03b2_2201_, v_m_2202_, v_inst_2203_, v_f_2204_, v_as_2205_, v_i_2206_, v_a_2207_);
lean_dec(v_i_2206_);
return v_res_2208_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f___redArg(lean_object* v_inst_2209_, lean_object* v_f_2210_, lean_object* v_as_2211_){
_start:
{
lean_object* v___x_2212_; lean_object* v___x_2213_; 
v___x_2212_ = lean_array_get_size(v_as_2211_);
v___x_2213_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2209_, v_f_2210_, v_as_2211_, v___x_2212_);
return v___x_2213_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f(lean_object* v_00_u03b1_2214_, lean_object* v_00_u03b2_2215_, lean_object* v_m_2216_, lean_object* v_inst_2217_, lean_object* v_f_2218_, lean_object* v_as_2219_){
_start:
{
lean_object* v___x_2220_; lean_object* v___x_2221_; 
v___x_2220_ = lean_array_get_size(v_as_2219_);
v___x_2221_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2217_, v_f_2218_, v_as_2219_, v___x_2220_);
return v___x_2221_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0(lean_object* v_toPure_2222_, lean_object* v_a_2223_, uint8_t v_____do__lift_2224_){
_start:
{
if (v_____do__lift_2224_ == 0)
{
lean_object* v___x_2225_; lean_object* v___x_2226_; 
lean_dec(v_a_2223_);
v___x_2225_ = lean_box(0);
v___x_2226_ = lean_apply_2(v_toPure_2222_, lean_box(0), v___x_2225_);
return v___x_2226_;
}
else
{
lean_object* v___x_2227_; lean_object* v___x_2228_; 
v___x_2227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2227_, 0, v_a_2223_);
v___x_2228_ = lean_apply_2(v_toPure_2222_, lean_box(0), v___x_2227_);
return v___x_2228_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0___boxed(lean_object* v_toPure_2229_, lean_object* v_a_2230_, lean_object* v_____do__lift_2231_){
_start:
{
uint8_t v_____do__lift_60__boxed_2232_; lean_object* v_res_2233_; 
v_____do__lift_60__boxed_2232_ = lean_unbox(v_____do__lift_2231_);
v_res_2233_ = l_Array_findRevM_x3f___redArg___lam__0(v_toPure_2229_, v_a_2230_, v_____do__lift_60__boxed_2232_);
return v_res_2233_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__1(lean_object* v_toPure_2234_, lean_object* v_p_2235_, lean_object* v_toBind_2236_, lean_object* v_a_2237_){
_start:
{
lean_object* v___f_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
lean_inc(v_a_2237_);
v___f_2238_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2238_, 0, v_toPure_2234_);
lean_closure_set(v___f_2238_, 1, v_a_2237_);
v___x_2239_ = lean_apply_1(v_p_2235_, v_a_2237_);
v___x_2240_ = lean_apply_4(v_toBind_2236_, lean_box(0), lean_box(0), v___x_2239_, v___f_2238_);
return v___x_2240_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg(lean_object* v_inst_2241_, lean_object* v_p_2242_, lean_object* v_as_2243_){
_start:
{
lean_object* v_toApplicative_2244_; lean_object* v_toBind_2245_; lean_object* v_toPure_2246_; lean_object* v___f_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; 
v_toApplicative_2244_ = lean_ctor_get(v_inst_2241_, 0);
v_toBind_2245_ = lean_ctor_get(v_inst_2241_, 1);
v_toPure_2246_ = lean_ctor_get(v_toApplicative_2244_, 1);
lean_inc(v_toBind_2245_);
lean_inc(v_toPure_2246_);
v___f_2247_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2247_, 0, v_toPure_2246_);
lean_closure_set(v___f_2247_, 1, v_p_2242_);
lean_closure_set(v___f_2247_, 2, v_toBind_2245_);
v___x_2248_ = lean_array_get_size(v_as_2243_);
v___x_2249_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2241_, v___f_2247_, v_as_2243_, v___x_2248_);
return v___x_2249_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f(lean_object* v_00_u03b1_2250_, lean_object* v_m_2251_, lean_object* v_inst_2252_, lean_object* v_p_2253_, lean_object* v_as_2254_){
_start:
{
lean_object* v_toApplicative_2255_; lean_object* v_toBind_2256_; lean_object* v_toPure_2257_; lean_object* v___f_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; 
v_toApplicative_2255_ = lean_ctor_get(v_inst_2252_, 0);
v_toBind_2256_ = lean_ctor_get(v_inst_2252_, 1);
v_toPure_2257_ = lean_ctor_get(v_toApplicative_2255_, 1);
lean_inc(v_toBind_2256_);
lean_inc(v_toPure_2257_);
v___f_2258_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2258_, 0, v_toPure_2257_);
lean_closure_set(v___f_2258_, 1, v_p_2253_);
lean_closure_set(v___f_2258_, 2, v_toBind_2256_);
v___x_2259_ = lean_array_get_size(v_as_2254_);
v___x_2260_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2252_, v___f_2258_, v_as_2254_, v___x_2259_);
return v___x_2260_;
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg___lam__0(lean_object* v_f_2261_, lean_object* v_x_2262_, lean_object* v___y_2263_){
_start:
{
lean_object* v___x_2264_; 
v___x_2264_ = lean_apply_1(v_f_2261_, v___y_2263_);
return v___x_2264_;
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg(lean_object* v_inst_2265_, lean_object* v_f_2266_, lean_object* v_as_2267_, lean_object* v_start_2268_, lean_object* v_stop_2269_){
_start:
{
lean_object* v_toApplicative_2270_; lean_object* v_toPure_2271_; lean_object* v___x_2272_; uint8_t v___x_2273_; 
v_toApplicative_2270_ = lean_ctor_get(v_inst_2265_, 0);
v_toPure_2271_ = lean_ctor_get(v_toApplicative_2270_, 1);
v___x_2272_ = lean_box(0);
v___x_2273_ = lean_nat_dec_lt(v_start_2268_, v_stop_2269_);
if (v___x_2273_ == 0)
{
lean_object* v___x_2274_; 
lean_inc(v_toPure_2271_);
lean_dec_ref(v_as_2267_);
lean_dec(v_f_2266_);
lean_dec_ref(v_inst_2265_);
v___x_2274_ = lean_apply_2(v_toPure_2271_, lean_box(0), v___x_2272_);
return v___x_2274_;
}
else
{
lean_object* v___f_2275_; lean_object* v___x_2276_; uint8_t v___x_2277_; 
v___f_2275_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2275_, 0, v_f_2266_);
v___x_2276_ = lean_array_get_size(v_as_2267_);
v___x_2277_ = lean_nat_dec_le(v_stop_2269_, v___x_2276_);
if (v___x_2277_ == 0)
{
uint8_t v___x_2278_; 
v___x_2278_ = lean_nat_dec_lt(v_start_2268_, v___x_2276_);
if (v___x_2278_ == 0)
{
lean_object* v___x_2279_; 
lean_inc(v_toPure_2271_);
lean_dec_ref(v___f_2275_);
lean_dec_ref(v_as_2267_);
lean_dec_ref(v_inst_2265_);
v___x_2279_ = lean_apply_2(v_toPure_2271_, lean_box(0), v___x_2272_);
return v___x_2279_;
}
else
{
size_t v___x_2280_; size_t v___x_2281_; lean_object* v___x_2282_; 
v___x_2280_ = lean_usize_of_nat(v_start_2268_);
v___x_2281_ = lean_usize_of_nat(v___x_2276_);
v___x_2282_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2265_, v___f_2275_, v_as_2267_, v___x_2280_, v___x_2281_, v___x_2272_);
return v___x_2282_;
}
}
else
{
size_t v___x_2283_; size_t v___x_2284_; lean_object* v___x_2285_; 
v___x_2283_ = lean_usize_of_nat(v_start_2268_);
v___x_2284_ = lean_usize_of_nat(v_stop_2269_);
v___x_2285_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2265_, v___f_2275_, v_as_2267_, v___x_2283_, v___x_2284_, v___x_2272_);
return v___x_2285_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg___boxed(lean_object* v_inst_2286_, lean_object* v_f_2287_, lean_object* v_as_2288_, lean_object* v_start_2289_, lean_object* v_stop_2290_){
_start:
{
lean_object* v_res_2291_; 
v_res_2291_ = l_Array_forM___redArg(v_inst_2286_, v_f_2287_, v_as_2288_, v_start_2289_, v_stop_2290_);
lean_dec(v_stop_2290_);
lean_dec(v_start_2289_);
return v_res_2291_;
}
}
LEAN_EXPORT lean_object* l_Array_forM(lean_object* v_00_u03b1_2292_, lean_object* v_m_2293_, lean_object* v_inst_2294_, lean_object* v_f_2295_, lean_object* v_as_2296_, lean_object* v_start_2297_, lean_object* v_stop_2298_){
_start:
{
lean_object* v_toApplicative_2299_; lean_object* v_toPure_2300_; lean_object* v___x_2301_; uint8_t v___x_2302_; 
v_toApplicative_2299_ = lean_ctor_get(v_inst_2294_, 0);
v_toPure_2300_ = lean_ctor_get(v_toApplicative_2299_, 1);
v___x_2301_ = lean_box(0);
v___x_2302_ = lean_nat_dec_lt(v_start_2297_, v_stop_2298_);
if (v___x_2302_ == 0)
{
lean_object* v___x_2303_; 
lean_inc(v_toPure_2300_);
lean_dec_ref(v_as_2296_);
lean_dec(v_f_2295_);
lean_dec_ref(v_inst_2294_);
v___x_2303_ = lean_apply_2(v_toPure_2300_, lean_box(0), v___x_2301_);
return v___x_2303_;
}
else
{
lean_object* v___f_2304_; lean_object* v___x_2305_; uint8_t v___x_2306_; 
v___f_2304_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2304_, 0, v_f_2295_);
v___x_2305_ = lean_array_get_size(v_as_2296_);
v___x_2306_ = lean_nat_dec_le(v_stop_2298_, v___x_2305_);
if (v___x_2306_ == 0)
{
uint8_t v___x_2307_; 
v___x_2307_ = lean_nat_dec_lt(v_start_2297_, v___x_2305_);
if (v___x_2307_ == 0)
{
lean_object* v___x_2308_; 
lean_inc(v_toPure_2300_);
lean_dec_ref(v___f_2304_);
lean_dec_ref(v_as_2296_);
lean_dec_ref(v_inst_2294_);
v___x_2308_ = lean_apply_2(v_toPure_2300_, lean_box(0), v___x_2301_);
return v___x_2308_;
}
else
{
size_t v___x_2309_; size_t v___x_2310_; lean_object* v___x_2311_; 
v___x_2309_ = lean_usize_of_nat(v_start_2297_);
v___x_2310_ = lean_usize_of_nat(v___x_2305_);
v___x_2311_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2294_, v___f_2304_, v_as_2296_, v___x_2309_, v___x_2310_, v___x_2301_);
return v___x_2311_;
}
}
else
{
size_t v___x_2312_; size_t v___x_2313_; lean_object* v___x_2314_; 
v___x_2312_ = lean_usize_of_nat(v_start_2297_);
v___x_2313_ = lean_usize_of_nat(v_stop_2298_);
v___x_2314_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2294_, v___f_2304_, v_as_2296_, v___x_2312_, v___x_2313_, v___x_2301_);
return v___x_2314_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forM___boxed(lean_object* v_00_u03b1_2315_, lean_object* v_m_2316_, lean_object* v_inst_2317_, lean_object* v_f_2318_, lean_object* v_as_2319_, lean_object* v_start_2320_, lean_object* v_stop_2321_){
_start:
{
lean_object* v_res_2322_; 
v_res_2322_ = l_Array_forM(v_00_u03b1_2315_, v_m_2316_, v_inst_2317_, v_f_2318_, v_as_2319_, v_start_2320_, v_stop_2321_);
lean_dec(v_stop_2321_);
lean_dec(v_start_2320_);
return v_res_2322_;
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg___lam__1(lean_object* v_inst_2323_, lean_object* v_xs_2324_, lean_object* v_f_2325_){
_start:
{
lean_object* v_toApplicative_2326_; lean_object* v_toPure_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; uint8_t v___x_2331_; 
v_toApplicative_2326_ = lean_ctor_get(v_inst_2323_, 0);
v_toPure_2327_ = lean_ctor_get(v_toApplicative_2326_, 1);
v___x_2328_ = lean_unsigned_to_nat(0u);
v___x_2329_ = lean_array_get_size(v_xs_2324_);
v___x_2330_ = lean_box(0);
v___x_2331_ = lean_nat_dec_lt(v___x_2328_, v___x_2329_);
if (v___x_2331_ == 0)
{
lean_object* v___x_2332_; 
lean_inc(v_toPure_2327_);
lean_dec(v_f_2325_);
lean_dec_ref(v_xs_2324_);
lean_dec_ref(v_inst_2323_);
v___x_2332_ = lean_apply_2(v_toPure_2327_, lean_box(0), v___x_2330_);
return v___x_2332_;
}
else
{
lean_object* v___f_2333_; size_t v___x_2334_; size_t v___x_2335_; lean_object* v___x_2336_; 
v___f_2333_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2333_, 0, v_f_2325_);
v___x_2334_ = ((size_t)0ULL);
v___x_2335_ = lean_usize_of_nat(v___x_2329_);
v___x_2336_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2323_, v___f_2333_, v_xs_2324_, v___x_2334_, v___x_2335_, v___x_2330_);
return v___x_2336_;
}
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg(lean_object* v_inst_2337_){
_start:
{
lean_object* v___f_2338_; 
v___f_2338_ = lean_alloc_closure((void*)(l_Array_instForMOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2338_, 0, v_inst_2337_);
return v___f_2338_;
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad(lean_object* v_00_u03b1_2339_, lean_object* v_m_2340_, lean_object* v_inst_2341_){
_start:
{
lean_object* v___f_2342_; 
v___f_2342_ = lean_alloc_closure((void*)(l_Array_instForMOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2342_, 0, v_inst_2341_);
return v___f_2342_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___lam__0(lean_object* v_f_2343_, lean_object* v_a_2344_, lean_object* v_x_2345_){
_start:
{
lean_object* v___x_2346_; 
v___x_2346_ = lean_apply_1(v_f_2343_, v_a_2344_);
return v___x_2346_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg(lean_object* v_inst_2347_, lean_object* v_f_2348_, lean_object* v_as_2349_, lean_object* v_start_2350_, lean_object* v_stop_2351_){
_start:
{
lean_object* v_toApplicative_2352_; lean_object* v_toPure_2353_; lean_object* v___f_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; uint8_t v___x_2357_; 
v_toApplicative_2352_ = lean_ctor_get(v_inst_2347_, 0);
v_toPure_2353_ = lean_ctor_get(v_toApplicative_2352_, 1);
v___f_2354_ = lean_alloc_closure((void*)(l_Array_forRevM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2354_, 0, v_f_2348_);
v___x_2355_ = lean_box(0);
v___x_2356_ = lean_array_get_size(v_as_2349_);
v___x_2357_ = lean_nat_dec_le(v_start_2350_, v___x_2356_);
if (v___x_2357_ == 0)
{
uint8_t v___x_2358_; 
v___x_2358_ = lean_nat_dec_lt(v_stop_2351_, v___x_2356_);
if (v___x_2358_ == 0)
{
lean_object* v___x_2359_; 
lean_inc(v_toPure_2353_);
lean_dec_ref(v___f_2354_);
lean_dec_ref(v_as_2349_);
lean_dec_ref(v_inst_2347_);
v___x_2359_ = lean_apply_2(v_toPure_2353_, lean_box(0), v___x_2355_);
return v___x_2359_;
}
else
{
size_t v___x_2360_; size_t v___x_2361_; lean_object* v___x_2362_; 
v___x_2360_ = lean_usize_of_nat(v___x_2356_);
v___x_2361_ = lean_usize_of_nat(v_stop_2351_);
v___x_2362_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2347_, v___f_2354_, v_as_2349_, v___x_2360_, v___x_2361_, v___x_2355_);
return v___x_2362_;
}
}
else
{
uint8_t v___x_2363_; 
v___x_2363_ = lean_nat_dec_lt(v_stop_2351_, v_start_2350_);
if (v___x_2363_ == 0)
{
lean_object* v___x_2364_; 
lean_inc(v_toPure_2353_);
lean_dec_ref(v___f_2354_);
lean_dec_ref(v_as_2349_);
lean_dec_ref(v_inst_2347_);
v___x_2364_ = lean_apply_2(v_toPure_2353_, lean_box(0), v___x_2355_);
return v___x_2364_;
}
else
{
size_t v___x_2365_; size_t v___x_2366_; lean_object* v___x_2367_; 
v___x_2365_ = lean_usize_of_nat(v_start_2350_);
v___x_2366_ = lean_usize_of_nat(v_stop_2351_);
v___x_2367_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2347_, v___f_2354_, v_as_2349_, v___x_2365_, v___x_2366_, v___x_2355_);
return v___x_2367_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___boxed(lean_object* v_inst_2368_, lean_object* v_f_2369_, lean_object* v_as_2370_, lean_object* v_start_2371_, lean_object* v_stop_2372_){
_start:
{
lean_object* v_res_2373_; 
v_res_2373_ = l_Array_forRevM___redArg(v_inst_2368_, v_f_2369_, v_as_2370_, v_start_2371_, v_stop_2372_);
lean_dec(v_stop_2372_);
lean_dec(v_start_2371_);
return v_res_2373_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM(lean_object* v_00_u03b1_2374_, lean_object* v_m_2375_, lean_object* v_inst_2376_, lean_object* v_f_2377_, lean_object* v_as_2378_, lean_object* v_start_2379_, lean_object* v_stop_2380_){
_start:
{
lean_object* v_toApplicative_2381_; lean_object* v_toPure_2382_; lean_object* v___f_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; uint8_t v___x_2386_; 
v_toApplicative_2381_ = lean_ctor_get(v_inst_2376_, 0);
v_toPure_2382_ = lean_ctor_get(v_toApplicative_2381_, 1);
v___f_2383_ = lean_alloc_closure((void*)(l_Array_forRevM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2383_, 0, v_f_2377_);
v___x_2384_ = lean_box(0);
v___x_2385_ = lean_array_get_size(v_as_2378_);
v___x_2386_ = lean_nat_dec_le(v_start_2379_, v___x_2385_);
if (v___x_2386_ == 0)
{
uint8_t v___x_2387_; 
v___x_2387_ = lean_nat_dec_lt(v_stop_2380_, v___x_2385_);
if (v___x_2387_ == 0)
{
lean_object* v___x_2388_; 
lean_inc(v_toPure_2382_);
lean_dec_ref(v___f_2383_);
lean_dec_ref(v_as_2378_);
lean_dec_ref(v_inst_2376_);
v___x_2388_ = lean_apply_2(v_toPure_2382_, lean_box(0), v___x_2384_);
return v___x_2388_;
}
else
{
size_t v___x_2389_; size_t v___x_2390_; lean_object* v___x_2391_; 
v___x_2389_ = lean_usize_of_nat(v___x_2385_);
v___x_2390_ = lean_usize_of_nat(v_stop_2380_);
v___x_2391_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2376_, v___f_2383_, v_as_2378_, v___x_2389_, v___x_2390_, v___x_2384_);
return v___x_2391_;
}
}
else
{
uint8_t v___x_2392_; 
v___x_2392_ = lean_nat_dec_lt(v_stop_2380_, v_start_2379_);
if (v___x_2392_ == 0)
{
lean_object* v___x_2393_; 
lean_inc(v_toPure_2382_);
lean_dec_ref(v___f_2383_);
lean_dec_ref(v_as_2378_);
lean_dec_ref(v_inst_2376_);
v___x_2393_ = lean_apply_2(v_toPure_2382_, lean_box(0), v___x_2384_);
return v___x_2393_;
}
else
{
size_t v___x_2394_; size_t v___x_2395_; lean_object* v___x_2396_; 
v___x_2394_ = lean_usize_of_nat(v_start_2379_);
v___x_2395_ = lean_usize_of_nat(v_stop_2380_);
v___x_2396_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2376_, v___f_2383_, v_as_2378_, v___x_2394_, v___x_2395_, v___x_2384_);
return v___x_2396_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___boxed(lean_object* v_00_u03b1_2397_, lean_object* v_m_2398_, lean_object* v_inst_2399_, lean_object* v_f_2400_, lean_object* v_as_2401_, lean_object* v_start_2402_, lean_object* v_stop_2403_){
_start:
{
lean_object* v_res_2404_; 
v_res_2404_ = l_Array_forRevM(v_00_u03b1_2397_, v_m_2398_, v_inst_2399_, v_f_2400_, v_as_2401_, v_start_2402_, v_stop_2403_);
lean_dec(v_stop_2403_);
lean_dec(v_start_2402_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg___lam__0(lean_object* v_f_2405_, lean_object* v_x1_2406_, lean_object* v_x2_2407_){
_start:
{
lean_object* v___x_2408_; 
v___x_2408_ = lean_apply_2(v_f_2405_, v_x1_2406_, v_x2_2407_);
return v___x_2408_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg(lean_object* v_f_2428_, lean_object* v_init_2429_, lean_object* v_as_2430_, lean_object* v_start_2431_, lean_object* v_stop_2432_){
_start:
{
lean_object* v___x_2433_; uint8_t v___x_2434_; 
v___x_2433_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2434_ = lean_nat_dec_lt(v_start_2431_, v_stop_2432_);
if (v___x_2434_ == 0)
{
lean_dec_ref(v_as_2430_);
lean_dec(v_f_2428_);
return v_init_2429_;
}
else
{
lean_object* v___f_2435_; lean_object* v___x_2436_; uint8_t v___x_2437_; 
v___f_2435_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2435_, 0, v_f_2428_);
v___x_2436_ = lean_array_get_size(v_as_2430_);
v___x_2437_ = lean_nat_dec_le(v_stop_2432_, v___x_2436_);
if (v___x_2437_ == 0)
{
uint8_t v___x_2438_; 
v___x_2438_ = lean_nat_dec_lt(v_start_2431_, v___x_2436_);
if (v___x_2438_ == 0)
{
lean_dec_ref(v___f_2435_);
lean_dec_ref(v_as_2430_);
return v_init_2429_;
}
else
{
size_t v___x_2439_; size_t v___x_2440_; lean_object* v___x_2441_; 
v___x_2439_ = lean_usize_of_nat(v_start_2431_);
v___x_2440_ = lean_usize_of_nat(v___x_2436_);
v___x_2441_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2433_, v___f_2435_, v_as_2430_, v___x_2439_, v___x_2440_, v_init_2429_);
return v___x_2441_;
}
}
else
{
size_t v___x_2442_; size_t v___x_2443_; lean_object* v___x_2444_; 
v___x_2442_ = lean_usize_of_nat(v_start_2431_);
v___x_2443_ = lean_usize_of_nat(v_stop_2432_);
v___x_2444_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2433_, v___f_2435_, v_as_2430_, v___x_2442_, v___x_2443_, v_init_2429_);
return v___x_2444_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg___boxed(lean_object* v_f_2445_, lean_object* v_init_2446_, lean_object* v_as_2447_, lean_object* v_start_2448_, lean_object* v_stop_2449_){
_start:
{
lean_object* v_res_2450_; 
v_res_2450_ = l_Array_foldl___redArg(v_f_2445_, v_init_2446_, v_as_2447_, v_start_2448_, v_stop_2449_);
lean_dec(v_stop_2449_);
lean_dec(v_start_2448_);
return v_res_2450_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl(lean_object* v_00_u03b1_2451_, lean_object* v_00_u03b2_2452_, lean_object* v_f_2453_, lean_object* v_init_2454_, lean_object* v_as_2455_, lean_object* v_start_2456_, lean_object* v_stop_2457_){
_start:
{
lean_object* v___x_2458_; uint8_t v___x_2459_; 
v___x_2458_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2459_ = lean_nat_dec_lt(v_start_2456_, v_stop_2457_);
if (v___x_2459_ == 0)
{
lean_dec_ref(v_as_2455_);
lean_dec(v_f_2453_);
return v_init_2454_;
}
else
{
lean_object* v___f_2460_; lean_object* v___x_2461_; uint8_t v___x_2462_; 
v___f_2460_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2460_, 0, v_f_2453_);
v___x_2461_ = lean_array_get_size(v_as_2455_);
v___x_2462_ = lean_nat_dec_le(v_stop_2457_, v___x_2461_);
if (v___x_2462_ == 0)
{
uint8_t v___x_2463_; 
v___x_2463_ = lean_nat_dec_lt(v_start_2456_, v___x_2461_);
if (v___x_2463_ == 0)
{
lean_dec_ref(v___f_2460_);
lean_dec_ref(v_as_2455_);
return v_init_2454_;
}
else
{
size_t v___x_2464_; size_t v___x_2465_; lean_object* v___x_2466_; 
v___x_2464_ = lean_usize_of_nat(v_start_2456_);
v___x_2465_ = lean_usize_of_nat(v___x_2461_);
v___x_2466_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2458_, v___f_2460_, v_as_2455_, v___x_2464_, v___x_2465_, v_init_2454_);
return v___x_2466_;
}
}
else
{
size_t v___x_2467_; size_t v___x_2468_; lean_object* v___x_2469_; 
v___x_2467_ = lean_usize_of_nat(v_start_2456_);
v___x_2468_ = lean_usize_of_nat(v_stop_2457_);
v___x_2469_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2458_, v___f_2460_, v_as_2455_, v___x_2467_, v___x_2468_, v_init_2454_);
return v___x_2469_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldl___boxed(lean_object* v_00_u03b1_2470_, lean_object* v_00_u03b2_2471_, lean_object* v_f_2472_, lean_object* v_init_2473_, lean_object* v_as_2474_, lean_object* v_start_2475_, lean_object* v_stop_2476_){
_start:
{
lean_object* v_res_2477_; 
v_res_2477_ = l_Array_foldl(v_00_u03b1_2470_, v_00_u03b2_2471_, v_f_2472_, v_init_2473_, v_as_2474_, v_start_2475_, v_stop_2476_);
lean_dec(v_stop_2476_);
lean_dec(v_start_2475_);
return v_res_2477_;
}
}
LEAN_EXPORT lean_object* l_Array_foldr___redArg(lean_object* v_f_2478_, lean_object* v_init_2479_, lean_object* v_as_2480_, lean_object* v_start_2481_, lean_object* v_stop_2482_){
_start:
{
lean_object* v___f_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; uint8_t v___x_2486_; 
v___f_2483_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2483_, 0, v_f_2478_);
v___x_2484_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2485_ = lean_array_get_size(v_as_2480_);
v___x_2486_ = lean_nat_dec_le(v_start_2481_, v___x_2485_);
if (v___x_2486_ == 0)
{
uint8_t v___x_2487_; 
v___x_2487_ = lean_nat_dec_lt(v_stop_2482_, v___x_2485_);
if (v___x_2487_ == 0)
{
lean_dec_ref(v___f_2483_);
lean_dec_ref(v_as_2480_);
return v_init_2479_;
}
else
{
size_t v___x_2488_; size_t v___x_2489_; lean_object* v___x_2490_; 
v___x_2488_ = lean_usize_of_nat(v___x_2485_);
v___x_2489_ = lean_usize_of_nat(v_stop_2482_);
v___x_2490_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2484_, v___f_2483_, v_as_2480_, v___x_2488_, v___x_2489_, v_init_2479_);
return v___x_2490_;
}
}
else
{
uint8_t v___x_2491_; 
v___x_2491_ = lean_nat_dec_lt(v_stop_2482_, v_start_2481_);
if (v___x_2491_ == 0)
{
lean_dec_ref(v___f_2483_);
lean_dec_ref(v_as_2480_);
return v_init_2479_;
}
else
{
size_t v___x_2492_; size_t v___x_2493_; lean_object* v___x_2494_; 
v___x_2492_ = lean_usize_of_nat(v_start_2481_);
v___x_2493_ = lean_usize_of_nat(v_stop_2482_);
v___x_2494_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2484_, v___f_2483_, v_as_2480_, v___x_2492_, v___x_2493_, v_init_2479_);
return v___x_2494_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldr___redArg___boxed(lean_object* v_f_2495_, lean_object* v_init_2496_, lean_object* v_as_2497_, lean_object* v_start_2498_, lean_object* v_stop_2499_){
_start:
{
lean_object* v_res_2500_; 
v_res_2500_ = l_Array_foldr___redArg(v_f_2495_, v_init_2496_, v_as_2497_, v_start_2498_, v_stop_2499_);
lean_dec(v_stop_2499_);
lean_dec(v_start_2498_);
return v_res_2500_;
}
}
LEAN_EXPORT lean_object* l_Array_foldr(lean_object* v_00_u03b1_2501_, lean_object* v_00_u03b2_2502_, lean_object* v_f_2503_, lean_object* v_init_2504_, lean_object* v_as_2505_, lean_object* v_start_2506_, lean_object* v_stop_2507_){
_start:
{
lean_object* v___f_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; uint8_t v___x_2511_; 
v___f_2508_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2508_, 0, v_f_2503_);
v___x_2509_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2510_ = lean_array_get_size(v_as_2505_);
v___x_2511_ = lean_nat_dec_le(v_start_2506_, v___x_2510_);
if (v___x_2511_ == 0)
{
uint8_t v___x_2512_; 
v___x_2512_ = lean_nat_dec_lt(v_stop_2507_, v___x_2510_);
if (v___x_2512_ == 0)
{
lean_dec_ref(v___f_2508_);
lean_dec_ref(v_as_2505_);
return v_init_2504_;
}
else
{
size_t v___x_2513_; size_t v___x_2514_; lean_object* v___x_2515_; 
v___x_2513_ = lean_usize_of_nat(v___x_2510_);
v___x_2514_ = lean_usize_of_nat(v_stop_2507_);
v___x_2515_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2509_, v___f_2508_, v_as_2505_, v___x_2513_, v___x_2514_, v_init_2504_);
return v___x_2515_;
}
}
else
{
uint8_t v___x_2516_; 
v___x_2516_ = lean_nat_dec_lt(v_stop_2507_, v_start_2506_);
if (v___x_2516_ == 0)
{
lean_dec_ref(v___f_2508_);
lean_dec_ref(v_as_2505_);
return v_init_2504_;
}
else
{
size_t v___x_2517_; size_t v___x_2518_; lean_object* v___x_2519_; 
v___x_2517_ = lean_usize_of_nat(v_start_2506_);
v___x_2518_ = lean_usize_of_nat(v_stop_2507_);
v___x_2519_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2509_, v___f_2508_, v_as_2505_, v___x_2517_, v___x_2518_, v_init_2504_);
return v___x_2519_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldr___boxed(lean_object* v_00_u03b1_2520_, lean_object* v_00_u03b2_2521_, lean_object* v_f_2522_, lean_object* v_init_2523_, lean_object* v_as_2524_, lean_object* v_start_2525_, lean_object* v_stop_2526_){
_start:
{
lean_object* v_res_2527_; 
v_res_2527_ = l_Array_foldr(v_00_u03b1_2520_, v_00_u03b2_2521_, v_f_2522_, v_init_2523_, v_as_2524_, v_start_2525_, v_stop_2526_);
lean_dec(v_stop_2526_);
lean_dec(v_start_2525_);
return v_res_2527_;
}
}
LEAN_EXPORT lean_object* l_Array_sum___redArg___lam__0(lean_object* v_inst_2528_, lean_object* v_x1_2529_, lean_object* v_x2_2530_){
_start:
{
lean_object* v___x_2531_; 
v___x_2531_ = lean_apply_2(v_inst_2528_, v_x1_2529_, v_x2_2530_);
return v___x_2531_;
}
}
LEAN_EXPORT lean_object* l_Array_sum___redArg(lean_object* v_inst_2532_, lean_object* v_inst_2533_, lean_object* v_as_2534_){
_start:
{
lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; uint8_t v___x_2538_; 
v___x_2535_ = lean_array_get_size(v_as_2534_);
v___x_2536_ = lean_unsigned_to_nat(0u);
v___x_2537_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2538_ = lean_nat_dec_lt(v___x_2536_, v___x_2535_);
if (v___x_2538_ == 0)
{
lean_dec_ref(v_as_2534_);
lean_dec(v_inst_2532_);
return v_inst_2533_;
}
else
{
lean_object* v___f_2539_; size_t v___x_2540_; size_t v___x_2541_; lean_object* v___x_2542_; 
v___f_2539_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2539_, 0, v_inst_2532_);
v___x_2540_ = lean_usize_of_nat(v___x_2535_);
v___x_2541_ = ((size_t)0ULL);
v___x_2542_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2537_, v___f_2539_, v_as_2534_, v___x_2540_, v___x_2541_, v_inst_2533_);
return v___x_2542_;
}
}
}
LEAN_EXPORT lean_object* l_Array_sum(lean_object* v_00_u03b1_2543_, lean_object* v_inst_2544_, lean_object* v_inst_2545_, lean_object* v_as_2546_){
_start:
{
lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; uint8_t v___x_2550_; 
v___x_2547_ = lean_array_get_size(v_as_2546_);
v___x_2548_ = lean_unsigned_to_nat(0u);
v___x_2549_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2550_ = lean_nat_dec_lt(v___x_2548_, v___x_2547_);
if (v___x_2550_ == 0)
{
lean_dec_ref(v_as_2546_);
lean_dec(v_inst_2544_);
return v_inst_2545_;
}
else
{
lean_object* v___f_2551_; size_t v___x_2552_; size_t v___x_2553_; lean_object* v___x_2554_; 
v___f_2551_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2551_, 0, v_inst_2544_);
v___x_2552_ = lean_usize_of_nat(v___x_2547_);
v___x_2553_ = ((size_t)0ULL);
v___x_2554_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2549_, v___f_2551_, v_as_2546_, v___x_2552_, v___x_2553_, v_inst_2545_);
return v___x_2554_;
}
}
}
LEAN_EXPORT lean_object* l_Array_prod___redArg(lean_object* v_inst_2555_, lean_object* v_inst_2556_, lean_object* v_as_2557_){
_start:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; uint8_t v___x_2561_; 
v___x_2558_ = lean_array_get_size(v_as_2557_);
v___x_2559_ = lean_unsigned_to_nat(0u);
v___x_2560_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2561_ = lean_nat_dec_lt(v___x_2559_, v___x_2558_);
if (v___x_2561_ == 0)
{
lean_dec_ref(v_as_2557_);
lean_dec(v_inst_2555_);
return v_inst_2556_;
}
else
{
lean_object* v___f_2562_; size_t v___x_2563_; size_t v___x_2564_; lean_object* v___x_2565_; 
v___f_2562_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2562_, 0, v_inst_2555_);
v___x_2563_ = lean_usize_of_nat(v___x_2558_);
v___x_2564_ = ((size_t)0ULL);
v___x_2565_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2560_, v___f_2562_, v_as_2557_, v___x_2563_, v___x_2564_, v_inst_2556_);
return v___x_2565_;
}
}
}
LEAN_EXPORT lean_object* l_Array_prod(lean_object* v_00_u03b1_2566_, lean_object* v_inst_2567_, lean_object* v_inst_2568_, lean_object* v_as_2569_){
_start:
{
lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; uint8_t v___x_2573_; 
v___x_2570_ = lean_array_get_size(v_as_2569_);
v___x_2571_ = lean_unsigned_to_nat(0u);
v___x_2572_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2573_ = lean_nat_dec_lt(v___x_2571_, v___x_2570_);
if (v___x_2573_ == 0)
{
lean_dec_ref(v_as_2569_);
lean_dec(v_inst_2567_);
return v_inst_2568_;
}
else
{
lean_object* v___f_2574_; size_t v___x_2575_; size_t v___x_2576_; lean_object* v___x_2577_; 
v___f_2574_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2574_, 0, v_inst_2567_);
v___x_2575_ = lean_usize_of_nat(v___x_2570_);
v___x_2576_ = ((size_t)0ULL);
v___x_2577_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2572_, v___f_2574_, v_as_2569_, v___x_2575_, v___x_2576_, v_inst_2568_);
return v___x_2577_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0(lean_object* v_p_2578_, lean_object* v_x1_2579_, lean_object* v_x2_2580_){
_start:
{
lean_object* v___x_2581_; uint8_t v___x_2582_; 
v___x_2581_ = lean_apply_1(v_p_2578_, v_x1_2579_);
v___x_2582_ = lean_unbox(v___x_2581_);
if (v___x_2582_ == 0)
{
lean_inc(v_x2_2580_);
return v_x2_2580_;
}
else
{
lean_object* v___x_2583_; lean_object* v___x_2584_; 
v___x_2583_ = lean_unsigned_to_nat(1u);
v___x_2584_ = lean_nat_add(v_x2_2580_, v___x_2583_);
return v___x_2584_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0___boxed(lean_object* v_p_2585_, lean_object* v_x1_2586_, lean_object* v_x2_2587_){
_start:
{
lean_object* v_res_2588_; 
v_res_2588_ = l_Array_countP___redArg___lam__0(v_p_2585_, v_x1_2586_, v_x2_2587_);
lean_dec(v_x2_2587_);
return v_res_2588_;
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg(lean_object* v_p_2589_, lean_object* v_as_2590_){
_start:
{
lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; uint8_t v___x_2594_; 
v___x_2591_ = lean_unsigned_to_nat(0u);
v___x_2592_ = lean_array_get_size(v_as_2590_);
v___x_2593_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2594_ = lean_nat_dec_lt(v___x_2591_, v___x_2592_);
if (v___x_2594_ == 0)
{
lean_dec_ref(v_as_2590_);
lean_dec_ref(v_p_2589_);
return v___x_2591_;
}
else
{
lean_object* v___f_2595_; size_t v___x_2596_; size_t v___x_2597_; lean_object* v___x_2598_; 
v___f_2595_ = lean_alloc_closure((void*)(l_Array_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2595_, 0, v_p_2589_);
v___x_2596_ = lean_usize_of_nat(v___x_2592_);
v___x_2597_ = ((size_t)0ULL);
v___x_2598_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2593_, v___f_2595_, v_as_2590_, v___x_2596_, v___x_2597_, v___x_2591_);
return v___x_2598_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP(lean_object* v_00_u03b1_2599_, lean_object* v_p_2600_, lean_object* v_as_2601_){
_start:
{
lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; uint8_t v___x_2605_; 
v___x_2602_ = lean_unsigned_to_nat(0u);
v___x_2603_ = lean_array_get_size(v_as_2601_);
v___x_2604_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2605_ = lean_nat_dec_lt(v___x_2602_, v___x_2603_);
if (v___x_2605_ == 0)
{
lean_dec_ref(v_as_2601_);
lean_dec_ref(v_p_2600_);
return v___x_2602_;
}
else
{
lean_object* v___f_2606_; size_t v___x_2607_; size_t v___x_2608_; lean_object* v___x_2609_; 
v___f_2606_ = lean_alloc_closure((void*)(l_Array_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2606_, 0, v_p_2600_);
v___x_2607_ = lean_usize_of_nat(v___x_2603_);
v___x_2608_ = ((size_t)0ULL);
v___x_2609_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2604_, v___f_2606_, v_as_2601_, v___x_2607_, v___x_2608_, v___x_2602_);
return v___x_2609_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0(lean_object* v_inst_2610_, lean_object* v_a_2611_, lean_object* v_x1_2612_, lean_object* v_x2_2613_){
_start:
{
lean_object* v___x_2614_; uint8_t v___x_2615_; 
v___x_2614_ = lean_apply_2(v_inst_2610_, v_x1_2612_, v_a_2611_);
v___x_2615_ = lean_unbox(v___x_2614_);
if (v___x_2615_ == 0)
{
lean_inc(v_x2_2613_);
return v_x2_2613_;
}
else
{
lean_object* v___x_2616_; lean_object* v___x_2617_; 
v___x_2616_ = lean_unsigned_to_nat(1u);
v___x_2617_ = lean_nat_add(v_x2_2613_, v___x_2616_);
return v___x_2617_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0___boxed(lean_object* v_inst_2618_, lean_object* v_a_2619_, lean_object* v_x1_2620_, lean_object* v_x2_2621_){
_start:
{
lean_object* v_res_2622_; 
v_res_2622_ = l_Array_count___redArg___lam__0(v_inst_2618_, v_a_2619_, v_x1_2620_, v_x2_2621_);
lean_dec(v_x2_2621_);
return v_res_2622_;
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg(lean_object* v_inst_2623_, lean_object* v_a_2624_, lean_object* v_as_2625_){
_start:
{
lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; uint8_t v___x_2629_; 
v___x_2626_ = lean_unsigned_to_nat(0u);
v___x_2627_ = lean_array_get_size(v_as_2625_);
v___x_2628_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2629_ = lean_nat_dec_lt(v___x_2626_, v___x_2627_);
if (v___x_2629_ == 0)
{
lean_dec_ref(v_as_2625_);
lean_dec(v_a_2624_);
lean_dec_ref(v_inst_2623_);
return v___x_2626_;
}
else
{
lean_object* v___f_2630_; size_t v___x_2631_; size_t v___x_2632_; lean_object* v___x_2633_; 
v___f_2630_ = lean_alloc_closure((void*)(l_Array_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2630_, 0, v_inst_2623_);
lean_closure_set(v___f_2630_, 1, v_a_2624_);
v___x_2631_ = lean_usize_of_nat(v___x_2627_);
v___x_2632_ = ((size_t)0ULL);
v___x_2633_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2628_, v___f_2630_, v_as_2625_, v___x_2631_, v___x_2632_, v___x_2626_);
return v___x_2633_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count(lean_object* v_00_u03b1_2634_, lean_object* v_inst_2635_, lean_object* v_a_2636_, lean_object* v_as_2637_){
_start:
{
lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; uint8_t v___x_2641_; 
v___x_2638_ = lean_unsigned_to_nat(0u);
v___x_2639_ = lean_array_get_size(v_as_2637_);
v___x_2640_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2641_ = lean_nat_dec_lt(v___x_2638_, v___x_2639_);
if (v___x_2641_ == 0)
{
lean_dec_ref(v_as_2637_);
lean_dec(v_a_2636_);
lean_dec_ref(v_inst_2635_);
return v___x_2638_;
}
else
{
lean_object* v___f_2642_; size_t v___x_2643_; size_t v___x_2644_; lean_object* v___x_2645_; 
v___f_2642_ = lean_alloc_closure((void*)(l_Array_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2642_, 0, v_inst_2635_);
lean_closure_set(v___f_2642_, 1, v_a_2636_);
v___x_2643_ = lean_usize_of_nat(v___x_2639_);
v___x_2644_ = ((size_t)0ULL);
v___x_2645_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2640_, v___f_2642_, v_as_2637_, v___x_2643_, v___x_2644_, v___x_2638_);
return v___x_2645_;
}
}
}
LEAN_EXPORT lean_object* l_Array_map___redArg___lam__0(lean_object* v_f_2646_, lean_object* v_x_2647_){
_start:
{
lean_object* v___x_2648_; 
v___x_2648_ = lean_apply_1(v_f_2646_, v_x_2647_);
return v___x_2648_;
}
}
LEAN_EXPORT lean_object* l_Array_map___redArg(lean_object* v_f_2649_, lean_object* v_as_2650_){
_start:
{
lean_object* v___f_2651_; lean_object* v___x_2652_; size_t v_sz_2653_; size_t v___x_2654_; lean_object* v___x_2655_; 
v___f_2651_ = lean_alloc_closure((void*)(l_Array_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2651_, 0, v_f_2649_);
v___x_2652_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2653_ = lean_array_size(v_as_2650_);
v___x_2654_ = ((size_t)0ULL);
v___x_2655_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2652_, v___f_2651_, v_sz_2653_, v___x_2654_, v_as_2650_);
return v___x_2655_;
}
}
LEAN_EXPORT lean_object* l_Array_map(lean_object* v_00_u03b1_2656_, lean_object* v_00_u03b2_2657_, lean_object* v_f_2658_, lean_object* v_as_2659_){
_start:
{
lean_object* v___f_2660_; lean_object* v___x_2661_; size_t v_sz_2662_; size_t v___x_2663_; lean_object* v___x_2664_; 
v___f_2660_ = lean_alloc_closure((void*)(l_Array_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2660_, 0, v_f_2658_);
v___x_2661_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2662_ = lean_array_size(v_as_2659_);
v___x_2663_ = ((size_t)0ULL);
v___x_2664_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2661_, v___f_2660_, v_sz_2662_, v___x_2663_, v_as_2659_);
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0(lean_object* v___y_2665_, lean_object* v_x_2666_){
_start:
{
lean_inc(v___y_2665_);
return v___y_2665_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0___boxed(lean_object* v___y_2667_, lean_object* v_x_2668_){
_start:
{
lean_object* v_res_2669_; 
v_res_2669_ = l_Array_instFunctor___lam__0(v___y_2667_, v_x_2668_);
lean_dec(v_x_2668_);
lean_dec(v___y_2667_);
return v_res_2669_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__1(lean_object* v_00_u03b1_2670_, lean_object* v_00_u03b2_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_){
_start:
{
lean_object* v___f_2674_; lean_object* v___x_2675_; size_t v_sz_2676_; size_t v___x_2677_; lean_object* v___x_2678_; 
v___f_2674_ = lean_alloc_closure((void*)(l_Array_instFunctor___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2674_, 0, v___y_2672_);
v___x_2675_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2676_ = lean_array_size(v___y_2673_);
v___x_2677_ = ((size_t)0ULL);
v___x_2678_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2675_, v___f_2674_, v_sz_2676_, v___x_2677_, v___y_2673_);
return v___x_2678_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg___lam__0(lean_object* v_f_2685_, lean_object* v_x1_2686_, lean_object* v_x2_2687_, lean_object* v_x3_2688_){
_start:
{
lean_object* v___x_2689_; 
v___x_2689_ = lean_apply_3(v_f_2685_, v_x1_2686_, v_x2_2687_, lean_box(0));
return v___x_2689_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg(lean_object* v_as_2690_, lean_object* v_f_2691_){
_start:
{
lean_object* v___f_2692_; lean_object* v___x_2693_; size_t v_sz_2694_; size_t v___x_2695_; lean_object* v___x_2696_; 
v___f_2692_ = lean_alloc_closure((void*)(l_Array_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2692_, 0, v_f_2691_);
v___x_2693_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2694_ = lean_array_size(v_as_2690_);
v___x_2695_ = ((size_t)0ULL);
v___x_2696_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2693_, v___f_2692_, v_sz_2694_, v___x_2695_, v_as_2690_);
return v___x_2696_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx(lean_object* v_00_u03b1_2697_, lean_object* v_00_u03b2_2698_, lean_object* v_as_2699_, lean_object* v_f_2700_){
_start:
{
lean_object* v___f_2701_; lean_object* v___x_2702_; size_t v_sz_2703_; size_t v___x_2704_; lean_object* v___x_2705_; 
v___f_2701_ = lean_alloc_closure((void*)(l_Array_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2701_, 0, v_f_2700_);
v___x_2702_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2703_ = lean_array_size(v_as_2699_);
v___x_2704_ = ((size_t)0ULL);
v___x_2705_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2702_, v___f_2701_, v_sz_2703_, v___x_2704_, v_as_2699_);
return v___x_2705_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdx___redArg(lean_object* v_f_2706_, lean_object* v_as_2707_){
_start:
{
lean_object* v___f_2708_; lean_object* v___x_2709_; size_t v_sz_2710_; size_t v___x_2711_; lean_object* v___x_2712_; 
v___f_2708_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2708_, 0, v_f_2706_);
v___x_2709_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2710_ = lean_array_size(v_as_2707_);
v___x_2711_ = ((size_t)0ULL);
v___x_2712_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2709_, v___f_2708_, v_sz_2710_, v___x_2711_, v_as_2707_);
return v___x_2712_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdx(lean_object* v_00_u03b1_2713_, lean_object* v_00_u03b2_2714_, lean_object* v_f_2715_, lean_object* v_as_2716_){
_start:
{
lean_object* v___f_2717_; lean_object* v___x_2718_; size_t v_sz_2719_; size_t v___x_2720_; lean_object* v___x_2721_; 
v___f_2717_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2717_, 0, v_f_2715_);
v___x_2718_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2719_ = lean_array_size(v_as_2716_);
v___x_2720_ = ((size_t)0ULL);
v___x_2721_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2718_, v___f_2717_, v_sz_2719_, v___x_2720_, v_as_2716_);
return v___x_2721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(lean_object* v_start_2722_, size_t v_sz_2723_, size_t v_i_2724_, lean_object* v_bs_2725_){
_start:
{
uint8_t v___x_2726_; 
v___x_2726_ = lean_usize_dec_lt(v_i_2724_, v_sz_2723_);
if (v___x_2726_ == 0)
{
return v_bs_2725_;
}
else
{
lean_object* v_v_2727_; lean_object* v___x_2728_; lean_object* v_bs_x27_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; size_t v___x_2733_; size_t v___x_2734_; lean_object* v___x_2735_; 
v_v_2727_ = lean_array_uget(v_bs_2725_, v_i_2724_);
v___x_2728_ = lean_unsigned_to_nat(0u);
v_bs_x27_2729_ = lean_array_uset(v_bs_2725_, v_i_2724_, v___x_2728_);
v___x_2730_ = lean_usize_to_nat(v_i_2724_);
v___x_2731_ = lean_nat_add(v_start_2722_, v___x_2730_);
lean_dec(v___x_2730_);
v___x_2732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2732_, 0, v_v_2727_);
lean_ctor_set(v___x_2732_, 1, v___x_2731_);
v___x_2733_ = ((size_t)1ULL);
v___x_2734_ = lean_usize_add(v_i_2724_, v___x_2733_);
v___x_2735_ = lean_array_uset(v_bs_x27_2729_, v_i_2724_, v___x_2732_);
v_i_2724_ = v___x_2734_;
v_bs_2725_ = v___x_2735_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg___boxed(lean_object* v_start_2737_, lean_object* v_sz_2738_, lean_object* v_i_2739_, lean_object* v_bs_2740_){
_start:
{
size_t v_sz_boxed_2741_; size_t v_i_boxed_2742_; lean_object* v_res_2743_; 
v_sz_boxed_2741_ = lean_unbox_usize(v_sz_2738_);
lean_dec(v_sz_2738_);
v_i_boxed_2742_ = lean_unbox_usize(v_i_2739_);
lean_dec(v_i_2739_);
v_res_2743_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2737_, v_sz_boxed_2741_, v_i_boxed_2742_, v_bs_2740_);
lean_dec(v_start_2737_);
return v_res_2743_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg(lean_object* v_xs_2744_, lean_object* v_start_2745_){
_start:
{
size_t v_sz_2746_; size_t v___x_2747_; lean_object* v___x_2748_; 
v_sz_2746_ = lean_array_size(v_xs_2744_);
v___x_2747_ = ((size_t)0ULL);
v___x_2748_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2745_, v_sz_2746_, v___x_2747_, v_xs_2744_);
return v___x_2748_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg___boxed(lean_object* v_xs_2749_, lean_object* v_start_2750_){
_start:
{
lean_object* v_res_2751_; 
v_res_2751_ = l_Array_zipIdx___redArg(v_xs_2749_, v_start_2750_);
lean_dec(v_start_2750_);
return v_res_2751_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx(lean_object* v_00_u03b1_2752_, lean_object* v_xs_2753_, lean_object* v_start_2754_){
_start:
{
lean_object* v___x_2755_; 
v___x_2755_ = l_Array_zipIdx___redArg(v_xs_2753_, v_start_2754_);
return v___x_2755_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___boxed(lean_object* v_00_u03b1_2756_, lean_object* v_xs_2757_, lean_object* v_start_2758_){
_start:
{
lean_object* v_res_2759_; 
v_res_2759_ = l_Array_zipIdx(v_00_u03b1_2756_, v_xs_2757_, v_start_2758_);
lean_dec(v_start_2758_);
return v_res_2759_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0(lean_object* v_00_u03b1_2760_, lean_object* v_start_2761_, lean_object* v_as_2762_, size_t v_sz_2763_, size_t v_i_2764_, lean_object* v_bs_2765_){
_start:
{
lean_object* v___x_2766_; 
v___x_2766_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2761_, v_sz_2763_, v_i_2764_, v_bs_2765_);
return v___x_2766_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___boxed(lean_object* v_00_u03b1_2767_, lean_object* v_start_2768_, lean_object* v_as_2769_, lean_object* v_sz_2770_, lean_object* v_i_2771_, lean_object* v_bs_2772_){
_start:
{
size_t v_sz_boxed_2773_; size_t v_i_boxed_2774_; lean_object* v_res_2775_; 
v_sz_boxed_2773_ = lean_unbox_usize(v_sz_2770_);
lean_dec(v_sz_2770_);
v_i_boxed_2774_ = lean_unbox_usize(v_i_2771_);
lean_dec(v_i_2771_);
v_res_2775_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0(v_00_u03b1_2767_, v_start_2768_, v_as_2769_, v_sz_boxed_2773_, v_i_boxed_2774_, v_bs_2772_);
lean_dec_ref(v_as_2769_);
lean_dec(v_start_2768_);
return v_res_2775_;
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0(lean_object* v_p_2776_, lean_object* v___x_2777_, lean_object* v___x_2778_, lean_object* v_a_2779_, lean_object* v_x_2780_, lean_object* v___y_2781_){
_start:
{
lean_object* v___x_2782_; uint8_t v___x_2783_; 
lean_inc(v_a_2779_);
v___x_2782_ = lean_apply_1(v_p_2776_, v_a_2779_);
v___x_2783_ = lean_unbox(v___x_2782_);
if (v___x_2783_ == 0)
{
lean_object* v___x_2784_; 
lean_dec(v_a_2779_);
v___x_2784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2784_, 0, v___x_2777_);
return v___x_2784_;
}
else
{
lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; 
lean_dec_ref(v___x_2777_);
v___x_2785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2785_, 0, v_a_2779_);
v___x_2786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2786_, 0, v___x_2785_);
v___x_2787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2787_, 0, v___x_2786_);
lean_ctor_set(v___x_2787_, 1, v___x_2778_);
v___x_2788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2788_, 0, v___x_2787_);
return v___x_2788_;
}
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0___boxed(lean_object* v_p_2789_, lean_object* v___x_2790_, lean_object* v___x_2791_, lean_object* v_a_2792_, lean_object* v_x_2793_, lean_object* v___y_2794_){
_start:
{
lean_object* v_res_2795_; 
v_res_2795_ = l_Array_find_x3f___redArg___lam__0(v_p_2789_, v___x_2790_, v___x_2791_, v_a_2792_, v_x_2793_, v___y_2794_);
lean_dec_ref(v___y_2794_);
return v_res_2795_;
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg(lean_object* v_p_2796_, lean_object* v_as_2797_){
_start:
{
lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___f_2802_; size_t v_sz_2803_; size_t v___x_2804_; lean_object* v___x_2805_; lean_object* v_fst_2806_; 
v___x_2798_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2799_ = lean_box(0);
v___x_2800_ = lean_box(0);
v___x_2801_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2802_ = lean_alloc_closure((void*)(l_Array_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2802_, 0, v_p_2796_);
lean_closure_set(v___f_2802_, 1, v___x_2801_);
lean_closure_set(v___f_2802_, 2, v___x_2800_);
v_sz_2803_ = lean_array_size(v_as_2797_);
v___x_2804_ = ((size_t)0ULL);
v___x_2805_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2798_, v_as_2797_, v___f_2802_, v_sz_2803_, v___x_2804_, v___x_2801_);
v_fst_2806_ = lean_ctor_get(v___x_2805_, 0);
lean_inc(v_fst_2806_);
lean_dec(v___x_2805_);
if (lean_obj_tag(v_fst_2806_) == 0)
{
return v___x_2799_;
}
else
{
lean_object* v_val_2807_; 
v_val_2807_ = lean_ctor_get(v_fst_2806_, 0);
lean_inc(v_val_2807_);
lean_dec_ref_known(v_fst_2806_, 1);
return v_val_2807_;
}
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f(lean_object* v_00_u03b1_2808_, lean_object* v_p_2809_, lean_object* v_as_2810_){
_start:
{
lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___f_2815_; size_t v_sz_2816_; size_t v___x_2817_; lean_object* v___x_2818_; lean_object* v_fst_2819_; 
v___x_2811_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2812_ = lean_box(0);
v___x_2813_ = lean_box(0);
v___x_2814_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2815_ = lean_alloc_closure((void*)(l_Array_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2815_, 0, v_p_2809_);
lean_closure_set(v___f_2815_, 1, v___x_2814_);
lean_closure_set(v___f_2815_, 2, v___x_2813_);
v_sz_2816_ = lean_array_size(v_as_2810_);
v___x_2817_ = ((size_t)0ULL);
v___x_2818_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2811_, v_as_2810_, v___f_2815_, v_sz_2816_, v___x_2817_, v___x_2814_);
v_fst_2819_ = lean_ctor_get(v___x_2818_, 0);
lean_inc(v_fst_2819_);
lean_dec(v___x_2818_);
if (lean_obj_tag(v_fst_2819_) == 0)
{
return v___x_2812_;
}
else
{
lean_object* v_val_2820_; 
v_val_2820_ = lean_ctor_get(v_fst_2819_, 0);
lean_inc(v_val_2820_);
lean_dec_ref_known(v_fst_2819_, 1);
return v_val_2820_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0(lean_object* v_f_2821_, lean_object* v___x_2822_, lean_object* v___x_2823_, lean_object* v_a_2824_, lean_object* v_x_2825_, lean_object* v___y_2826_){
_start:
{
lean_object* v___x_2827_; 
v___x_2827_ = lean_apply_1(v_f_2821_, v_a_2824_);
if (lean_obj_tag(v___x_2827_) == 0)
{
lean_object* v___x_2828_; 
v___x_2828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2828_, 0, v___x_2822_);
return v___x_2828_;
}
else
{
lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; 
lean_dec_ref(v___x_2822_);
v___x_2829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2829_, 0, v___x_2827_);
v___x_2830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2830_, 0, v___x_2829_);
lean_ctor_set(v___x_2830_, 1, v___x_2823_);
v___x_2831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2831_, 0, v___x_2830_);
return v___x_2831_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0___boxed(lean_object* v_f_2832_, lean_object* v___x_2833_, lean_object* v___x_2834_, lean_object* v_a_2835_, lean_object* v_x_2836_, lean_object* v___y_2837_){
_start:
{
lean_object* v_res_2838_; 
v_res_2838_ = l_Array_findSome_x3f___redArg___lam__0(v_f_2832_, v___x_2833_, v___x_2834_, v_a_2835_, v_x_2836_, v___y_2837_);
lean_dec_ref(v___y_2837_);
return v_res_2838_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg(lean_object* v_f_2839_, lean_object* v_as_2840_){
_start:
{
lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___f_2845_; size_t v_sz_2846_; size_t v___x_2847_; lean_object* v___x_2848_; lean_object* v_fst_2849_; 
v___x_2841_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2842_ = lean_box(0);
v___x_2843_ = lean_box(0);
v___x_2844_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2845_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2845_, 0, v_f_2839_);
lean_closure_set(v___f_2845_, 1, v___x_2844_);
lean_closure_set(v___f_2845_, 2, v___x_2843_);
v_sz_2846_ = lean_array_size(v_as_2840_);
v___x_2847_ = ((size_t)0ULL);
v___x_2848_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2841_, v_as_2840_, v___f_2845_, v_sz_2846_, v___x_2847_, v___x_2844_);
v_fst_2849_ = lean_ctor_get(v___x_2848_, 0);
lean_inc(v_fst_2849_);
lean_dec(v___x_2848_);
if (lean_obj_tag(v_fst_2849_) == 0)
{
return v___x_2842_;
}
else
{
lean_object* v_val_2850_; 
v_val_2850_ = lean_ctor_get(v_fst_2849_, 0);
lean_inc(v_val_2850_);
lean_dec_ref_known(v_fst_2849_, 1);
return v_val_2850_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f(lean_object* v_00_u03b1_2851_, lean_object* v_00_u03b2_2852_, lean_object* v_f_2853_, lean_object* v_as_2854_){
_start:
{
lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___f_2859_; size_t v_sz_2860_; size_t v___x_2861_; lean_object* v___x_2862_; lean_object* v_fst_2863_; 
v___x_2855_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2856_ = lean_box(0);
v___x_2857_ = lean_box(0);
v___x_2858_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2859_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2859_, 0, v_f_2853_);
lean_closure_set(v___f_2859_, 1, v___x_2858_);
lean_closure_set(v___f_2859_, 2, v___x_2857_);
v_sz_2860_ = lean_array_size(v_as_2854_);
v___x_2861_ = ((size_t)0ULL);
v___x_2862_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2855_, v_as_2854_, v___f_2859_, v_sz_2860_, v___x_2861_, v___x_2858_);
v_fst_2863_ = lean_ctor_get(v___x_2862_, 0);
lean_inc(v_fst_2863_);
lean_dec(v___x_2862_);
if (lean_obj_tag(v_fst_2863_) == 0)
{
return v___x_2856_;
}
else
{
lean_object* v_val_2864_; 
v_val_2864_ = lean_ctor_get(v_fst_2863_, 0);
lean_inc(v_val_2864_);
lean_dec_ref_known(v_fst_2863_, 1);
return v_val_2864_;
}
}
}
static lean_object* _init_l_Array_findSome_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; 
v___x_2867_ = ((lean_object*)(l_Array_findSome_x21___redArg___closed__1));
v___x_2868_ = lean_unsigned_to_nat(14u);
v___x_2869_ = lean_unsigned_to_nat(1291u);
v___x_2870_ = ((lean_object*)(l_Array_findSome_x21___redArg___closed__0));
v___x_2871_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_2872_ = l_mkPanicMessageWithDecl(v___x_2871_, v___x_2870_, v___x_2869_, v___x_2868_, v___x_2867_);
return v___x_2872_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg(lean_object* v_inst_2873_, lean_object* v_f_2874_, lean_object* v_xs_2875_){
_start:
{
lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___f_2882_; size_t v_sz_2883_; size_t v___x_2884_; lean_object* v___x_2885_; lean_object* v_fst_2886_; 
v___x_2879_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2880_ = lean_box(0);
v___x_2881_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2882_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2882_, 0, v_f_2874_);
lean_closure_set(v___f_2882_, 1, v___x_2881_);
lean_closure_set(v___f_2882_, 2, v___x_2880_);
v_sz_2883_ = lean_array_size(v_xs_2875_);
v___x_2884_ = ((size_t)0ULL);
v___x_2885_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2879_, v_xs_2875_, v___f_2882_, v_sz_2883_, v___x_2884_, v___x_2881_);
v_fst_2886_ = lean_ctor_get(v___x_2885_, 0);
lean_inc(v_fst_2886_);
lean_dec(v___x_2885_);
if (lean_obj_tag(v_fst_2886_) == 0)
{
goto v___jp_2876_;
}
else
{
lean_object* v_val_2887_; 
v_val_2887_ = lean_ctor_get(v_fst_2886_, 0);
lean_inc(v_val_2887_);
lean_dec_ref_known(v_fst_2886_, 1);
if (lean_obj_tag(v_val_2887_) == 0)
{
goto v___jp_2876_;
}
else
{
lean_object* v_val_2888_; 
v_val_2888_ = lean_ctor_get(v_val_2887_, 0);
lean_inc(v_val_2888_);
lean_dec_ref_known(v_val_2887_, 1);
return v_val_2888_;
}
}
v___jp_2876_:
{
lean_object* v___x_2877_; lean_object* v___x_2878_; 
v___x_2877_ = lean_obj_once(&l_Array_findSome_x21___redArg___closed__2, &l_Array_findSome_x21___redArg___closed__2_once, _init_l_Array_findSome_x21___redArg___closed__2);
v___x_2878_ = l_panic___redArg(v_inst_2873_, v___x_2877_);
return v___x_2878_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg___boxed(lean_object* v_inst_2889_, lean_object* v_f_2890_, lean_object* v_xs_2891_){
_start:
{
lean_object* v_res_2892_; 
v_res_2892_ = l_Array_findSome_x21___redArg(v_inst_2889_, v_f_2890_, v_xs_2891_);
lean_dec(v_inst_2889_);
return v_res_2892_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21(lean_object* v_00_u03b1_2893_, lean_object* v_00_u03b2_2894_, lean_object* v_inst_2895_, lean_object* v_f_2896_, lean_object* v_xs_2897_){
_start:
{
lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___f_2904_; size_t v_sz_2905_; size_t v___x_2906_; lean_object* v___x_2907_; lean_object* v_fst_2908_; 
v___x_2901_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2902_ = lean_box(0);
v___x_2903_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2904_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2904_, 0, v_f_2896_);
lean_closure_set(v___f_2904_, 1, v___x_2903_);
lean_closure_set(v___f_2904_, 2, v___x_2902_);
v_sz_2905_ = lean_array_size(v_xs_2897_);
v___x_2906_ = ((size_t)0ULL);
v___x_2907_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2901_, v_xs_2897_, v___f_2904_, v_sz_2905_, v___x_2906_, v___x_2903_);
v_fst_2908_ = lean_ctor_get(v___x_2907_, 0);
lean_inc(v_fst_2908_);
lean_dec(v___x_2907_);
if (lean_obj_tag(v_fst_2908_) == 0)
{
goto v___jp_2898_;
}
else
{
lean_object* v_val_2909_; 
v_val_2909_ = lean_ctor_get(v_fst_2908_, 0);
lean_inc(v_val_2909_);
lean_dec_ref_known(v_fst_2908_, 1);
if (lean_obj_tag(v_val_2909_) == 0)
{
goto v___jp_2898_;
}
else
{
lean_object* v_val_2910_; 
v_val_2910_ = lean_ctor_get(v_val_2909_, 0);
lean_inc(v_val_2910_);
lean_dec_ref_known(v_val_2909_, 1);
return v_val_2910_;
}
}
v___jp_2898_:
{
lean_object* v___x_2899_; lean_object* v___x_2900_; 
v___x_2899_ = lean_obj_once(&l_Array_findSome_x21___redArg___closed__2, &l_Array_findSome_x21___redArg___closed__2_once, _init_l_Array_findSome_x21___redArg___closed__2);
v___x_2900_ = l_panic___redArg(v_inst_2895_, v___x_2899_);
return v___x_2900_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___boxed(lean_object* v_00_u03b1_2911_, lean_object* v_00_u03b2_2912_, lean_object* v_inst_2913_, lean_object* v_f_2914_, lean_object* v_xs_2915_){
_start:
{
lean_object* v_res_2916_; 
v_res_2916_ = l_Array_findSome_x21(v_00_u03b1_2911_, v_00_u03b2_2912_, v_inst_2913_, v_f_2914_, v_xs_2915_);
lean_dec(v_inst_2913_);
return v_res_2916_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg___lam__0(lean_object* v_f_2917_, lean_object* v_x_2918_){
_start:
{
lean_object* v___x_2919_; 
v___x_2919_ = lean_apply_1(v_f_2917_, v_x_2918_);
return v___x_2919_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg(lean_object* v_f_2920_, lean_object* v_as_2921_){
_start:
{
lean_object* v___f_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; 
v___f_2922_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2922_, 0, v_f_2920_);
v___x_2923_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2924_ = lean_array_get_size(v_as_2921_);
v___x_2925_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2923_, v___f_2922_, v_as_2921_, v___x_2924_);
return v___x_2925_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f(lean_object* v_00_u03b1_2926_, lean_object* v_00_u03b2_2927_, lean_object* v_f_2928_, lean_object* v_as_2929_){
_start:
{
lean_object* v___f_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___f_2930_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2930_, 0, v_f_2928_);
v___x_2931_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2932_ = lean_array_get_size(v_as_2929_);
v___x_2933_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2931_, v___f_2930_, v_as_2929_, v___x_2932_);
return v___x_2933_;
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg___lam__0(lean_object* v_p_2934_, lean_object* v_a_2935_){
_start:
{
lean_object* v___x_2936_; uint8_t v___x_2937_; 
lean_inc(v_a_2935_);
v___x_2936_ = lean_apply_1(v_p_2934_, v_a_2935_);
v___x_2937_ = lean_unbox(v___x_2936_);
if (v___x_2937_ == 0)
{
lean_object* v___x_2938_; 
lean_dec(v_a_2935_);
v___x_2938_ = lean_box(0);
return v___x_2938_;
}
else
{
lean_object* v___x_2939_; 
v___x_2939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2939_, 0, v_a_2935_);
return v___x_2939_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg(lean_object* v_p_2940_, lean_object* v_as_2941_){
_start:
{
lean_object* v___f_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; 
v___f_2942_ = lean_alloc_closure((void*)(l_Array_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2942_, 0, v_p_2940_);
v___x_2943_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2944_ = lean_array_get_size(v_as_2941_);
v___x_2945_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2943_, v___f_2942_, v_as_2941_, v___x_2944_);
return v___x_2945_;
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f(lean_object* v_00_u03b1_2946_, lean_object* v_p_2947_, lean_object* v_as_2948_){
_start:
{
lean_object* v___f_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; 
v___f_2949_ = lean_alloc_closure((void*)(l_Array_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2949_, 0, v_p_2947_);
v___x_2950_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2951_ = lean_array_get_size(v_as_2948_);
v___x_2952_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2950_, v___f_2949_, v_as_2948_, v___x_2951_);
return v___x_2952_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg(lean_object* v_p_2953_, lean_object* v_as_2954_, lean_object* v_j_2955_){
_start:
{
lean_object* v___x_2956_; uint8_t v___x_2957_; 
v___x_2956_ = lean_array_get_size(v_as_2954_);
v___x_2957_ = lean_nat_dec_lt(v_j_2955_, v___x_2956_);
if (v___x_2957_ == 0)
{
lean_object* v___x_2958_; 
lean_dec(v_j_2955_);
lean_dec_ref(v_p_2953_);
v___x_2958_ = lean_box(0);
return v___x_2958_;
}
else
{
lean_object* v___x_2959_; lean_object* v___x_2960_; uint8_t v___x_2961_; 
v___x_2959_ = lean_array_fget_borrowed(v_as_2954_, v_j_2955_);
lean_inc_ref(v_p_2953_);
lean_inc(v___x_2959_);
v___x_2960_ = lean_apply_1(v_p_2953_, v___x_2959_);
v___x_2961_ = lean_unbox(v___x_2960_);
if (v___x_2961_ == 0)
{
lean_object* v___x_2962_; lean_object* v___x_2963_; 
v___x_2962_ = lean_unsigned_to_nat(1u);
v___x_2963_ = lean_nat_add(v_j_2955_, v___x_2962_);
lean_dec(v_j_2955_);
v_j_2955_ = v___x_2963_;
goto _start;
}
else
{
lean_object* v___x_2965_; 
lean_dec_ref(v_p_2953_);
v___x_2965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2965_, 0, v_j_2955_);
return v___x_2965_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg___boxed(lean_object* v_p_2966_, lean_object* v_as_2967_, lean_object* v_j_2968_){
_start:
{
lean_object* v_res_2969_; 
v_res_2969_ = l_Array_findIdx_x3f_loop___redArg(v_p_2966_, v_as_2967_, v_j_2968_);
lean_dec_ref(v_as_2967_);
return v_res_2969_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop(lean_object* v_00_u03b1_2970_, lean_object* v_p_2971_, lean_object* v_as_2972_, lean_object* v_j_2973_){
_start:
{
lean_object* v___x_2974_; 
v___x_2974_ = l_Array_findIdx_x3f_loop___redArg(v_p_2971_, v_as_2972_, v_j_2973_);
return v___x_2974_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___boxed(lean_object* v_00_u03b1_2975_, lean_object* v_p_2976_, lean_object* v_as_2977_, lean_object* v_j_2978_){
_start:
{
lean_object* v_res_2979_; 
v_res_2979_ = l_Array_findIdx_x3f_loop(v_00_u03b1_2975_, v_p_2976_, v_as_2977_, v_j_2978_);
lean_dec_ref(v_as_2977_);
return v_res_2979_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg(lean_object* v_p_2980_, lean_object* v_as_2981_){
_start:
{
lean_object* v___x_2982_; lean_object* v___x_2983_; 
v___x_2982_ = lean_unsigned_to_nat(0u);
v___x_2983_ = l_Array_findIdx_x3f_loop___redArg(v_p_2980_, v_as_2981_, v___x_2982_);
return v___x_2983_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg___boxed(lean_object* v_p_2984_, lean_object* v_as_2985_){
_start:
{
lean_object* v_res_2986_; 
v_res_2986_ = l_Array_findIdx_x3f___redArg(v_p_2984_, v_as_2985_);
lean_dec_ref(v_as_2985_);
return v_res_2986_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f(lean_object* v_00_u03b1_2987_, lean_object* v_p_2988_, lean_object* v_as_2989_){
_start:
{
lean_object* v___x_2990_; lean_object* v___x_2991_; 
v___x_2990_ = lean_unsigned_to_nat(0u);
v___x_2991_ = l_Array_findIdx_x3f_loop___redArg(v_p_2988_, v_as_2989_, v___x_2990_);
return v___x_2991_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___boxed(lean_object* v_00_u03b1_2992_, lean_object* v_p_2993_, lean_object* v_as_2994_){
_start:
{
lean_object* v_res_2995_; 
v_res_2995_ = l_Array_findIdx_x3f(v_00_u03b1_2992_, v_p_2993_, v_as_2994_);
lean_dec_ref(v_as_2994_);
return v_res_2995_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(lean_object* v_p_2996_, lean_object* v_as_2997_, lean_object* v_j_2998_){
_start:
{
lean_object* v___x_2999_; uint8_t v___x_3000_; 
v___x_2999_ = lean_array_get_size(v_as_2997_);
v___x_3000_ = lean_nat_dec_lt(v_j_2998_, v___x_2999_);
if (v___x_3000_ == 0)
{
lean_object* v___x_3001_; 
lean_dec(v_j_2998_);
lean_dec_ref(v_p_2996_);
v___x_3001_ = lean_box(0);
return v___x_3001_;
}
else
{
lean_object* v___x_3002_; lean_object* v___x_3003_; uint8_t v___x_3004_; 
v___x_3002_ = lean_array_fget_borrowed(v_as_2997_, v_j_2998_);
lean_inc_ref(v_p_2996_);
lean_inc(v___x_3002_);
v___x_3003_ = lean_apply_1(v_p_2996_, v___x_3002_);
v___x_3004_ = lean_unbox(v___x_3003_);
if (v___x_3004_ == 0)
{
lean_object* v___x_3005_; lean_object* v___x_3006_; 
v___x_3005_ = lean_unsigned_to_nat(1u);
v___x_3006_ = lean_nat_add(v_j_2998_, v___x_3005_);
lean_dec(v_j_2998_);
v_j_2998_ = v___x_3006_;
goto _start;
}
else
{
lean_object* v___x_3008_; 
lean_dec_ref(v_p_2996_);
v___x_3008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3008_, 0, v_j_2998_);
return v___x_3008_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg___boxed(lean_object* v_p_3009_, lean_object* v_as_3010_, lean_object* v_j_3011_){
_start:
{
lean_object* v_res_3012_; 
v_res_3012_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3009_, v_as_3010_, v_j_3011_);
lean_dec_ref(v_as_3010_);
return v_res_3012_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_object* v_00_u03b1_3013_, lean_object* v_p_3014_, lean_object* v_as_3015_, lean_object* v_j_3016_){
_start:
{
lean_object* v___x_3017_; 
v___x_3017_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3014_, v_as_3015_, v_j_3016_);
return v___x_3017_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___boxed(lean_object* v_00_u03b1_3018_, lean_object* v_p_3019_, lean_object* v_as_3020_, lean_object* v_j_3021_){
_start:
{
lean_object* v_res_3022_; 
v_res_3022_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(v_00_u03b1_3018_, v_p_3019_, v_as_3020_, v_j_3021_);
lean_dec_ref(v_as_3020_);
return v_res_3022_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg(lean_object* v_p_3023_, lean_object* v_as_3024_){
_start:
{
lean_object* v___x_3025_; lean_object* v___x_3026_; 
v___x_3025_ = lean_unsigned_to_nat(0u);
v___x_3026_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3023_, v_as_3024_, v___x_3025_);
return v___x_3026_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg___boxed(lean_object* v_p_3027_, lean_object* v_as_3028_){
_start:
{
lean_object* v_res_3029_; 
v_res_3029_ = l_Array_findFinIdx_x3f___redArg(v_p_3027_, v_as_3028_);
lean_dec_ref(v_as_3028_);
return v_res_3029_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f(lean_object* v_00_u03b1_3030_, lean_object* v_p_3031_, lean_object* v_as_3032_){
_start:
{
lean_object* v___x_3033_; lean_object* v___x_3034_; 
v___x_3033_ = lean_unsigned_to_nat(0u);
v___x_3034_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3031_, v_as_3032_, v___x_3033_);
return v___x_3034_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___boxed(lean_object* v_00_u03b1_3035_, lean_object* v_p_3036_, lean_object* v_as_3037_){
_start:
{
lean_object* v_res_3038_; 
v_res_3038_ = l_Array_findFinIdx_x3f(v_00_u03b1_3035_, v_p_3036_, v_as_3037_);
lean_dec_ref(v_as_3037_);
return v_res_3038_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___redArg(lean_object* v_p_3039_, lean_object* v_as_3040_){
_start:
{
lean_object* v___x_3041_; lean_object* v___x_3042_; 
v___x_3041_ = lean_unsigned_to_nat(0u);
v___x_3042_ = l_Array_findIdx_x3f_loop___redArg(v_p_3039_, v_as_3040_, v___x_3041_);
if (lean_obj_tag(v___x_3042_) == 0)
{
lean_object* v___x_3043_; 
v___x_3043_ = lean_array_get_size(v_as_3040_);
return v___x_3043_;
}
else
{
lean_object* v_val_3044_; 
v_val_3044_ = lean_ctor_get(v___x_3042_, 0);
lean_inc(v_val_3044_);
lean_dec_ref_known(v___x_3042_, 1);
return v_val_3044_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___redArg___boxed(lean_object* v_p_3045_, lean_object* v_as_3046_){
_start:
{
lean_object* v_res_3047_; 
v_res_3047_ = l_Array_findIdx___redArg(v_p_3045_, v_as_3046_);
lean_dec_ref(v_as_3046_);
return v_res_3047_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx(lean_object* v_00_u03b1_3048_, lean_object* v_p_3049_, lean_object* v_as_3050_){
_start:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; 
v___x_3051_ = lean_unsigned_to_nat(0u);
v___x_3052_ = l_Array_findIdx_x3f_loop___redArg(v_p_3049_, v_as_3050_, v___x_3051_);
if (lean_obj_tag(v___x_3052_) == 0)
{
lean_object* v___x_3053_; 
v___x_3053_ = lean_array_get_size(v_as_3050_);
return v___x_3053_;
}
else
{
lean_object* v_val_3054_; 
v_val_3054_ = lean_ctor_get(v___x_3052_, 0);
lean_inc(v_val_3054_);
lean_dec_ref_known(v___x_3052_, 1);
return v_val_3054_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___boxed(lean_object* v_00_u03b1_3055_, lean_object* v_p_3056_, lean_object* v_as_3057_){
_start:
{
lean_object* v_res_3058_; 
v_res_3058_ = l_Array_findIdx(v_00_u03b1_3055_, v_p_3056_, v_as_3057_);
lean_dec_ref(v_as_3057_);
return v_res_3058_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg(lean_object* v_inst_3059_, lean_object* v_xs_3060_, lean_object* v_v_3061_, lean_object* v_i_3062_){
_start:
{
lean_object* v___x_3063_; uint8_t v___x_3064_; 
v___x_3063_ = lean_array_get_size(v_xs_3060_);
v___x_3064_ = lean_nat_dec_lt(v_i_3062_, v___x_3063_);
if (v___x_3064_ == 0)
{
lean_object* v___x_3065_; 
lean_dec(v_i_3062_);
lean_dec(v_v_3061_);
lean_dec_ref(v_inst_3059_);
v___x_3065_ = lean_box(0);
return v___x_3065_;
}
else
{
lean_object* v___x_3066_; lean_object* v___x_3067_; uint8_t v___x_3068_; 
v___x_3066_ = lean_array_fget_borrowed(v_xs_3060_, v_i_3062_);
lean_inc_ref(v_inst_3059_);
lean_inc(v_v_3061_);
lean_inc(v___x_3066_);
v___x_3067_ = lean_apply_2(v_inst_3059_, v___x_3066_, v_v_3061_);
v___x_3068_ = lean_unbox(v___x_3067_);
if (v___x_3068_ == 0)
{
lean_object* v___x_3069_; lean_object* v___x_3070_; 
v___x_3069_ = lean_unsigned_to_nat(1u);
v___x_3070_ = lean_nat_add(v_i_3062_, v___x_3069_);
lean_dec(v_i_3062_);
v_i_3062_ = v___x_3070_;
goto _start;
}
else
{
lean_object* v___x_3072_; 
lean_dec(v_v_3061_);
lean_dec_ref(v_inst_3059_);
v___x_3072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3072_, 0, v_i_3062_);
return v___x_3072_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg___boxed(lean_object* v_inst_3073_, lean_object* v_xs_3074_, lean_object* v_v_3075_, lean_object* v_i_3076_){
_start:
{
lean_object* v_res_3077_; 
v_res_3077_ = l_Array_idxOfAux___redArg(v_inst_3073_, v_xs_3074_, v_v_3075_, v_i_3076_);
lean_dec_ref(v_xs_3074_);
return v_res_3077_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux(lean_object* v_00_u03b1_3078_, lean_object* v_inst_3079_, lean_object* v_xs_3080_, lean_object* v_v_3081_, lean_object* v_i_3082_){
_start:
{
lean_object* v___x_3083_; 
v___x_3083_ = l_Array_idxOfAux___redArg(v_inst_3079_, v_xs_3080_, v_v_3081_, v_i_3082_);
return v___x_3083_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___boxed(lean_object* v_00_u03b1_3084_, lean_object* v_inst_3085_, lean_object* v_xs_3086_, lean_object* v_v_3087_, lean_object* v_i_3088_){
_start:
{
lean_object* v_res_3089_; 
v_res_3089_ = l_Array_idxOfAux(v_00_u03b1_3084_, v_inst_3085_, v_xs_3086_, v_v_3087_, v_i_3088_);
lean_dec_ref(v_xs_3086_);
return v_res_3089_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg(lean_object* v_inst_3090_, lean_object* v_xs_3091_, lean_object* v_v_3092_){
_start:
{
lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3093_ = lean_unsigned_to_nat(0u);
v___x_3094_ = l_Array_idxOfAux___redArg(v_inst_3090_, v_xs_3091_, v_v_3092_, v___x_3093_);
return v___x_3094_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg___boxed(lean_object* v_inst_3095_, lean_object* v_xs_3096_, lean_object* v_v_3097_){
_start:
{
lean_object* v_res_3098_; 
v_res_3098_ = l_Array_finIdxOf_x3f___redArg(v_inst_3095_, v_xs_3096_, v_v_3097_);
lean_dec_ref(v_xs_3096_);
return v_res_3098_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f(lean_object* v_00_u03b1_3099_, lean_object* v_inst_3100_, lean_object* v_xs_3101_, lean_object* v_v_3102_){
_start:
{
lean_object* v___x_3103_; 
v___x_3103_ = l_Array_finIdxOf_x3f___redArg(v_inst_3100_, v_xs_3101_, v_v_3102_);
return v___x_3103_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___boxed(lean_object* v_00_u03b1_3104_, lean_object* v_inst_3105_, lean_object* v_xs_3106_, lean_object* v_v_3107_){
_start:
{
lean_object* v_res_3108_; 
v_res_3108_ = l_Array_finIdxOf_x3f(v_00_u03b1_3104_, v_inst_3105_, v_xs_3106_, v_v_3107_);
lean_dec_ref(v_xs_3106_);
return v_res_3108_;
}
}
LEAN_EXPORT uint8_t l_Array_idxOf___redArg___lam__0(lean_object* v_inst_3109_, lean_object* v_a_3110_, lean_object* v_x_3111_){
_start:
{
lean_object* v___x_3112_; uint8_t v___x_3113_; 
v___x_3112_ = lean_apply_2(v_inst_3109_, v_x_3111_, v_a_3110_);
v___x_3113_ = lean_unbox(v___x_3112_);
return v___x_3113_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___lam__0___boxed(lean_object* v_inst_3114_, lean_object* v_a_3115_, lean_object* v_x_3116_){
_start:
{
uint8_t v_res_3117_; lean_object* v_r_3118_; 
v_res_3117_ = l_Array_idxOf___redArg___lam__0(v_inst_3114_, v_a_3115_, v_x_3116_);
v_r_3118_ = lean_box(v_res_3117_);
return v_r_3118_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg(lean_object* v_inst_3119_, lean_object* v_a_3120_, lean_object* v_as_3121_){
_start:
{
lean_object* v___f_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; 
v___f_3122_ = lean_alloc_closure((void*)(l_Array_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3122_, 0, v_inst_3119_);
lean_closure_set(v___f_3122_, 1, v_a_3120_);
v___x_3123_ = lean_unsigned_to_nat(0u);
v___x_3124_ = l_Array_findIdx_x3f_loop___redArg(v___f_3122_, v_as_3121_, v___x_3123_);
if (lean_obj_tag(v___x_3124_) == 0)
{
lean_object* v___x_3125_; 
v___x_3125_ = lean_array_get_size(v_as_3121_);
return v___x_3125_;
}
else
{
lean_object* v_val_3126_; 
v_val_3126_ = lean_ctor_get(v___x_3124_, 0);
lean_inc(v_val_3126_);
lean_dec_ref_known(v___x_3124_, 1);
return v_val_3126_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___boxed(lean_object* v_inst_3127_, lean_object* v_a_3128_, lean_object* v_as_3129_){
_start:
{
lean_object* v_res_3130_; 
v_res_3130_ = l_Array_idxOf___redArg(v_inst_3127_, v_a_3128_, v_as_3129_);
lean_dec_ref(v_as_3129_);
return v_res_3130_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf(lean_object* v_00_u03b1_3131_, lean_object* v_inst_3132_, lean_object* v_a_3133_, lean_object* v_as_3134_){
_start:
{
lean_object* v___x_3135_; 
v___x_3135_ = l_Array_idxOf___redArg(v_inst_3132_, v_a_3133_, v_as_3134_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___boxed(lean_object* v_00_u03b1_3136_, lean_object* v_inst_3137_, lean_object* v_a_3138_, lean_object* v_as_3139_){
_start:
{
lean_object* v_res_3140_; 
v_res_3140_ = l_Array_idxOf(v_00_u03b1_3136_, v_inst_3137_, v_a_3138_, v_as_3139_);
lean_dec_ref(v_as_3139_);
return v_res_3140_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg(lean_object* v_inst_3141_, lean_object* v_xs_3142_, lean_object* v_v_3143_){
_start:
{
lean_object* v___x_3144_; 
v___x_3144_ = l_Array_finIdxOf_x3f___redArg(v_inst_3141_, v_xs_3142_, v_v_3143_);
if (lean_obj_tag(v___x_3144_) == 0)
{
lean_object* v___x_3145_; 
v___x_3145_ = lean_box(0);
return v___x_3145_;
}
else
{
lean_object* v_val_3146_; lean_object* v___x_3148_; uint8_t v_isShared_3149_; uint8_t v_isSharedCheck_3153_; 
v_val_3146_ = lean_ctor_get(v___x_3144_, 0);
v_isSharedCheck_3153_ = !lean_is_exclusive(v___x_3144_);
if (v_isSharedCheck_3153_ == 0)
{
v___x_3148_ = v___x_3144_;
v_isShared_3149_ = v_isSharedCheck_3153_;
goto v_resetjp_3147_;
}
else
{
lean_inc(v_val_3146_);
lean_dec(v___x_3144_);
v___x_3148_ = lean_box(0);
v_isShared_3149_ = v_isSharedCheck_3153_;
goto v_resetjp_3147_;
}
v_resetjp_3147_:
{
lean_object* v___x_3151_; 
if (v_isShared_3149_ == 0)
{
v___x_3151_ = v___x_3148_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3152_; 
v_reuseFailAlloc_3152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3152_, 0, v_val_3146_);
v___x_3151_ = v_reuseFailAlloc_3152_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
return v___x_3151_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg___boxed(lean_object* v_inst_3154_, lean_object* v_xs_3155_, lean_object* v_v_3156_){
_start:
{
lean_object* v_res_3157_; 
v_res_3157_ = l_Array_idxOf_x3f___redArg(v_inst_3154_, v_xs_3155_, v_v_3156_);
lean_dec_ref(v_xs_3155_);
return v_res_3157_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f(lean_object* v_00_u03b1_3158_, lean_object* v_inst_3159_, lean_object* v_xs_3160_, lean_object* v_v_3161_){
_start:
{
lean_object* v___x_3162_; 
v___x_3162_ = l_Array_idxOf_x3f___redArg(v_inst_3159_, v_xs_3160_, v_v_3161_);
return v___x_3162_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___boxed(lean_object* v_00_u03b1_3163_, lean_object* v_inst_3164_, lean_object* v_xs_3165_, lean_object* v_v_3166_){
_start:
{
lean_object* v_res_3167_; 
v_res_3167_ = l_Array_idxOf_x3f(v_00_u03b1_3163_, v_inst_3164_, v_xs_3165_, v_v_3166_);
lean_dec_ref(v_xs_3165_);
return v_res_3167_;
}
}
LEAN_EXPORT uint8_t l_Array_any___redArg___lam__0(lean_object* v_p_3168_, lean_object* v_x_3169_){
_start:
{
lean_object* v___x_3170_; uint8_t v___x_3171_; 
v___x_3170_ = lean_apply_1(v_p_3168_, v_x_3169_);
v___x_3171_ = lean_unbox(v___x_3170_);
return v___x_3171_;
}
}
LEAN_EXPORT lean_object* l_Array_any___redArg___lam__0___boxed(lean_object* v_p_3172_, lean_object* v_x_3173_){
_start:
{
uint8_t v_res_3174_; lean_object* v_r_3175_; 
v_res_3174_ = l_Array_any___redArg___lam__0(v_p_3172_, v_x_3173_);
v_r_3175_ = lean_box(v_res_3174_);
return v_r_3175_;
}
}
LEAN_EXPORT uint8_t l_Array_any___redArg(lean_object* v_as_3176_, lean_object* v_p_3177_, lean_object* v_start_3178_, lean_object* v_stop_3179_){
_start:
{
lean_object* v___x_3180_; uint8_t v___x_3181_; 
v___x_3180_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3181_ = lean_nat_dec_lt(v_start_3178_, v_stop_3179_);
if (v___x_3181_ == 0)
{
lean_dec(v_stop_3179_);
lean_dec_ref(v_p_3177_);
lean_dec_ref(v_as_3176_);
return v___x_3181_;
}
else
{
lean_object* v___f_3182_; lean_object* v___y_3184_; lean_object* v___x_3190_; uint8_t v___x_3191_; 
v___f_3182_ = lean_alloc_closure((void*)(l_Array_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3182_, 0, v_p_3177_);
v___x_3190_ = lean_array_get_size(v_as_3176_);
v___x_3191_ = lean_nat_dec_le(v_stop_3179_, v___x_3190_);
if (v___x_3191_ == 0)
{
lean_dec(v_stop_3179_);
v___y_3184_ = v___x_3190_;
goto v___jp_3183_;
}
else
{
v___y_3184_ = v_stop_3179_;
goto v___jp_3183_;
}
v___jp_3183_:
{
uint8_t v___x_3185_; 
v___x_3185_ = lean_nat_dec_lt(v_start_3178_, v___y_3184_);
if (v___x_3185_ == 0)
{
lean_dec(v___y_3184_);
lean_dec_ref(v___f_3182_);
lean_dec_ref(v_as_3176_);
return v___x_3185_;
}
else
{
size_t v___x_3186_; size_t v___x_3187_; lean_object* v___x_3188_; uint8_t v___x_3189_; 
v___x_3186_ = lean_usize_of_nat(v_start_3178_);
v___x_3187_ = lean_usize_of_nat(v___y_3184_);
lean_dec(v___y_3184_);
v___x_3188_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3180_, v___f_3182_, v_as_3176_, v___x_3186_, v___x_3187_);
v___x_3189_ = lean_unbox(v___x_3188_);
lean_dec(v___x_3188_);
return v___x_3189_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_any___redArg___boxed(lean_object* v_as_3192_, lean_object* v_p_3193_, lean_object* v_start_3194_, lean_object* v_stop_3195_){
_start:
{
uint8_t v_res_3196_; lean_object* v_r_3197_; 
v_res_3196_ = l_Array_any___redArg(v_as_3192_, v_p_3193_, v_start_3194_, v_stop_3195_);
lean_dec(v_start_3194_);
v_r_3197_ = lean_box(v_res_3196_);
return v_r_3197_;
}
}
LEAN_EXPORT uint8_t l_Array_any(lean_object* v_00_u03b1_3198_, lean_object* v_as_3199_, lean_object* v_p_3200_, lean_object* v_start_3201_, lean_object* v_stop_3202_){
_start:
{
lean_object* v___x_3203_; uint8_t v___x_3204_; 
v___x_3203_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3204_ = lean_nat_dec_lt(v_start_3201_, v_stop_3202_);
if (v___x_3204_ == 0)
{
lean_dec(v_stop_3202_);
lean_dec_ref(v_p_3200_);
lean_dec_ref(v_as_3199_);
return v___x_3204_;
}
else
{
lean_object* v___f_3205_; lean_object* v___y_3207_; lean_object* v___x_3213_; uint8_t v___x_3214_; 
v___f_3205_ = lean_alloc_closure((void*)(l_Array_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3205_, 0, v_p_3200_);
v___x_3213_ = lean_array_get_size(v_as_3199_);
v___x_3214_ = lean_nat_dec_le(v_stop_3202_, v___x_3213_);
if (v___x_3214_ == 0)
{
lean_dec(v_stop_3202_);
v___y_3207_ = v___x_3213_;
goto v___jp_3206_;
}
else
{
v___y_3207_ = v_stop_3202_;
goto v___jp_3206_;
}
v___jp_3206_:
{
uint8_t v___x_3208_; 
v___x_3208_ = lean_nat_dec_lt(v_start_3201_, v___y_3207_);
if (v___x_3208_ == 0)
{
lean_dec(v___y_3207_);
lean_dec_ref(v___f_3205_);
lean_dec_ref(v_as_3199_);
return v___x_3208_;
}
else
{
size_t v___x_3209_; size_t v___x_3210_; lean_object* v___x_3211_; uint8_t v___x_3212_; 
v___x_3209_ = lean_usize_of_nat(v_start_3201_);
v___x_3210_ = lean_usize_of_nat(v___y_3207_);
lean_dec(v___y_3207_);
v___x_3211_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3203_, v___f_3205_, v_as_3199_, v___x_3209_, v___x_3210_);
v___x_3212_ = lean_unbox(v___x_3211_);
lean_dec(v___x_3211_);
return v___x_3212_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_any___boxed(lean_object* v_00_u03b1_3215_, lean_object* v_as_3216_, lean_object* v_p_3217_, lean_object* v_start_3218_, lean_object* v_stop_3219_){
_start:
{
uint8_t v_res_3220_; lean_object* v_r_3221_; 
v_res_3220_ = l_Array_any(v_00_u03b1_3215_, v_as_3216_, v_p_3217_, v_start_3218_, v_stop_3219_);
lean_dec(v_start_3218_);
v_r_3221_ = lean_box(v_res_3220_);
return v_r_3221_;
}
}
LEAN_EXPORT uint8_t l_Array_all___redArg___lam__0(lean_object* v_p_3222_, uint8_t v___x_3223_, lean_object* v_v_3224_){
_start:
{
lean_object* v___x_3225_; uint8_t v___x_3226_; 
v___x_3225_ = lean_apply_1(v_p_3222_, v_v_3224_);
v___x_3226_ = lean_unbox(v___x_3225_);
if (v___x_3226_ == 0)
{
return v___x_3223_;
}
else
{
uint8_t v___x_3227_; 
v___x_3227_ = 0;
return v___x_3227_;
}
}
}
LEAN_EXPORT lean_object* l_Array_all___redArg___lam__0___boxed(lean_object* v_p_3228_, lean_object* v___x_3229_, lean_object* v_v_3230_){
_start:
{
uint8_t v___x_335__boxed_3231_; uint8_t v_res_3232_; lean_object* v_r_3233_; 
v___x_335__boxed_3231_ = lean_unbox(v___x_3229_);
v_res_3232_ = l_Array_all___redArg___lam__0(v_p_3228_, v___x_335__boxed_3231_, v_v_3230_);
v_r_3233_ = lean_box(v_res_3232_);
return v_r_3233_;
}
}
LEAN_EXPORT uint8_t l_Array_all___redArg(lean_object* v_as_3234_, lean_object* v_p_3235_, lean_object* v_start_3236_, lean_object* v_stop_3237_){
_start:
{
lean_object* v___x_3238_; uint8_t v___x_3239_; 
v___x_3238_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3239_ = lean_nat_dec_lt(v_start_3236_, v_stop_3237_);
if (v___x_3239_ == 0)
{
uint8_t v___x_3240_; 
lean_dec(v_stop_3237_);
lean_dec_ref(v_p_3235_);
lean_dec_ref(v_as_3234_);
v___x_3240_ = 1;
return v___x_3240_;
}
else
{
lean_object* v___x_3241_; lean_object* v___f_3242_; lean_object* v___y_3244_; lean_object* v___x_3251_; uint8_t v___x_3252_; 
v___x_3241_ = lean_box(v___x_3239_);
v___f_3242_ = lean_alloc_closure((void*)(l_Array_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3242_, 0, v_p_3235_);
lean_closure_set(v___f_3242_, 1, v___x_3241_);
v___x_3251_ = lean_array_get_size(v_as_3234_);
v___x_3252_ = lean_nat_dec_le(v_stop_3237_, v___x_3251_);
if (v___x_3252_ == 0)
{
lean_dec(v_stop_3237_);
v___y_3244_ = v___x_3251_;
goto v___jp_3243_;
}
else
{
v___y_3244_ = v_stop_3237_;
goto v___jp_3243_;
}
v___jp_3243_:
{
uint8_t v___x_3245_; 
v___x_3245_ = lean_nat_dec_lt(v_start_3236_, v___y_3244_);
if (v___x_3245_ == 0)
{
lean_dec(v___y_3244_);
lean_dec_ref(v___f_3242_);
lean_dec_ref(v_as_3234_);
return v___x_3239_;
}
else
{
size_t v___x_3246_; size_t v___x_3247_; lean_object* v___x_3248_; uint8_t v___x_3249_; 
v___x_3246_ = lean_usize_of_nat(v_start_3236_);
v___x_3247_ = lean_usize_of_nat(v___y_3244_);
lean_dec(v___y_3244_);
v___x_3248_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3238_, v___f_3242_, v_as_3234_, v___x_3246_, v___x_3247_);
v___x_3249_ = lean_unbox(v___x_3248_);
lean_dec(v___x_3248_);
if (v___x_3249_ == 0)
{
return v___x_3245_;
}
else
{
uint8_t v___x_3250_; 
v___x_3250_ = 0;
return v___x_3250_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_all___redArg___boxed(lean_object* v_as_3253_, lean_object* v_p_3254_, lean_object* v_start_3255_, lean_object* v_stop_3256_){
_start:
{
uint8_t v_res_3257_; lean_object* v_r_3258_; 
v_res_3257_ = l_Array_all___redArg(v_as_3253_, v_p_3254_, v_start_3255_, v_stop_3256_);
lean_dec(v_start_3255_);
v_r_3258_ = lean_box(v_res_3257_);
return v_r_3258_;
}
}
LEAN_EXPORT uint8_t l_Array_all(lean_object* v_00_u03b1_3259_, lean_object* v_as_3260_, lean_object* v_p_3261_, lean_object* v_start_3262_, lean_object* v_stop_3263_){
_start:
{
lean_object* v___x_3264_; uint8_t v___x_3265_; 
v___x_3264_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3265_ = lean_nat_dec_lt(v_start_3262_, v_stop_3263_);
if (v___x_3265_ == 0)
{
uint8_t v___x_3266_; 
lean_dec(v_stop_3263_);
lean_dec_ref(v_p_3261_);
lean_dec_ref(v_as_3260_);
v___x_3266_ = 1;
return v___x_3266_;
}
else
{
lean_object* v___x_3267_; lean_object* v___f_3268_; lean_object* v___y_3270_; lean_object* v___x_3277_; uint8_t v___x_3278_; 
v___x_3267_ = lean_box(v___x_3265_);
v___f_3268_ = lean_alloc_closure((void*)(l_Array_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3268_, 0, v_p_3261_);
lean_closure_set(v___f_3268_, 1, v___x_3267_);
v___x_3277_ = lean_array_get_size(v_as_3260_);
v___x_3278_ = lean_nat_dec_le(v_stop_3263_, v___x_3277_);
if (v___x_3278_ == 0)
{
lean_dec(v_stop_3263_);
v___y_3270_ = v___x_3277_;
goto v___jp_3269_;
}
else
{
v___y_3270_ = v_stop_3263_;
goto v___jp_3269_;
}
v___jp_3269_:
{
uint8_t v___x_3271_; 
v___x_3271_ = lean_nat_dec_lt(v_start_3262_, v___y_3270_);
if (v___x_3271_ == 0)
{
lean_dec(v___y_3270_);
lean_dec_ref(v___f_3268_);
lean_dec_ref(v_as_3260_);
return v___x_3265_;
}
else
{
size_t v___x_3272_; size_t v___x_3273_; lean_object* v___x_3274_; uint8_t v___x_3275_; 
v___x_3272_ = lean_usize_of_nat(v_start_3262_);
v___x_3273_ = lean_usize_of_nat(v___y_3270_);
lean_dec(v___y_3270_);
v___x_3274_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3264_, v___f_3268_, v_as_3260_, v___x_3272_, v___x_3273_);
v___x_3275_ = lean_unbox(v___x_3274_);
lean_dec(v___x_3274_);
if (v___x_3275_ == 0)
{
return v___x_3271_;
}
else
{
uint8_t v___x_3276_; 
v___x_3276_ = 0;
return v___x_3276_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_all___boxed(lean_object* v_00_u03b1_3279_, lean_object* v_as_3280_, lean_object* v_p_3281_, lean_object* v_start_3282_, lean_object* v_stop_3283_){
_start:
{
uint8_t v_res_3284_; lean_object* v_r_3285_; 
v_res_3284_ = l_Array_all(v_00_u03b1_3279_, v_as_3280_, v_p_3281_, v_start_3282_, v_stop_3283_);
lean_dec(v_start_3282_);
v_r_3285_ = lean_box(v_res_3284_);
return v_r_3285_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___redArg___lam__0(lean_object* v_inst_3286_, lean_object* v_a_3287_, lean_object* v_x_3288_){
_start:
{
lean_object* v___x_3289_; uint8_t v___x_3290_; 
v___x_3289_ = lean_apply_2(v_inst_3286_, v_a_3287_, v_x_3288_);
v___x_3290_ = lean_unbox(v___x_3289_);
return v___x_3290_;
}
}
LEAN_EXPORT lean_object* l_Array_contains___redArg___lam__0___boxed(lean_object* v_inst_3291_, lean_object* v_a_3292_, lean_object* v_x_3293_){
_start:
{
uint8_t v_res_3294_; lean_object* v_r_3295_; 
v_res_3294_ = l_Array_contains___redArg___lam__0(v_inst_3291_, v_a_3292_, v_x_3293_);
v_r_3295_ = lean_box(v_res_3294_);
return v_r_3295_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___redArg(lean_object* v_inst_3296_, lean_object* v_as_3297_, lean_object* v_a_3298_){
_start:
{
lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; uint8_t v___x_3302_; 
v___x_3299_ = lean_unsigned_to_nat(0u);
v___x_3300_ = lean_array_get_size(v_as_3297_);
v___x_3301_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3302_ = lean_nat_dec_lt(v___x_3299_, v___x_3300_);
if (v___x_3302_ == 0)
{
lean_dec(v_a_3298_);
lean_dec_ref(v_as_3297_);
lean_dec_ref(v_inst_3296_);
return v___x_3302_;
}
else
{
if (v___x_3302_ == 0)
{
lean_dec(v_a_3298_);
lean_dec_ref(v_as_3297_);
lean_dec_ref(v_inst_3296_);
return v___x_3302_;
}
else
{
lean_object* v___f_3303_; size_t v___x_3304_; size_t v___x_3305_; lean_object* v___x_3306_; uint8_t v___x_3307_; 
v___f_3303_ = lean_alloc_closure((void*)(l_Array_contains___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3303_, 0, v_inst_3296_);
lean_closure_set(v___f_3303_, 1, v_a_3298_);
v___x_3304_ = ((size_t)0ULL);
v___x_3305_ = lean_usize_of_nat(v___x_3300_);
v___x_3306_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3301_, v___f_3303_, v_as_3297_, v___x_3304_, v___x_3305_);
v___x_3307_ = lean_unbox(v___x_3306_);
lean_dec(v___x_3306_);
return v___x_3307_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___redArg___boxed(lean_object* v_inst_3308_, lean_object* v_as_3309_, lean_object* v_a_3310_){
_start:
{
uint8_t v_res_3311_; lean_object* v_r_3312_; 
v_res_3311_ = l_Array_contains___redArg(v_inst_3308_, v_as_3309_, v_a_3310_);
v_r_3312_ = lean_box(v_res_3311_);
return v_r_3312_;
}
}
LEAN_EXPORT uint8_t l_Array_contains(lean_object* v_00_u03b1_3313_, lean_object* v_inst_3314_, lean_object* v_as_3315_, lean_object* v_a_3316_){
_start:
{
uint8_t v___x_3317_; 
v___x_3317_ = l_Array_contains___redArg(v_inst_3314_, v_as_3315_, v_a_3316_);
return v___x_3317_;
}
}
LEAN_EXPORT lean_object* l_Array_contains___boxed(lean_object* v_00_u03b1_3318_, lean_object* v_inst_3319_, lean_object* v_as_3320_, lean_object* v_a_3321_){
_start:
{
uint8_t v_res_3322_; lean_object* v_r_3323_; 
v_res_3322_ = l_Array_contains(v_00_u03b1_3318_, v_inst_3319_, v_as_3320_, v_a_3321_);
v_r_3323_ = lean_box(v_res_3322_);
return v_r_3323_;
}
}
LEAN_EXPORT uint8_t l_Array_elem___redArg(lean_object* v_inst_3324_, lean_object* v_a_3325_, lean_object* v_as_3326_){
_start:
{
uint8_t v___x_3327_; 
v___x_3327_ = l_Array_contains___redArg(v_inst_3324_, v_as_3326_, v_a_3325_);
return v___x_3327_;
}
}
LEAN_EXPORT lean_object* l_Array_elem___redArg___boxed(lean_object* v_inst_3328_, lean_object* v_a_3329_, lean_object* v_as_3330_){
_start:
{
uint8_t v_res_3331_; lean_object* v_r_3332_; 
v_res_3331_ = l_Array_elem___redArg(v_inst_3328_, v_a_3329_, v_as_3330_);
v_r_3332_ = lean_box(v_res_3331_);
return v_r_3332_;
}
}
LEAN_EXPORT uint8_t l_Array_elem(lean_object* v_00_u03b1_3333_, lean_object* v_inst_3334_, lean_object* v_a_3335_, lean_object* v_as_3336_){
_start:
{
uint8_t v___x_3337_; 
v___x_3337_ = l_Array_contains___redArg(v_inst_3334_, v_as_3336_, v_a_3335_);
return v___x_3337_;
}
}
LEAN_EXPORT lean_object* l_Array_elem___boxed(lean_object* v_00_u03b1_3338_, lean_object* v_inst_3339_, lean_object* v_a_3340_, lean_object* v_as_3341_){
_start:
{
uint8_t v_res_3342_; lean_object* v_r_3343_; 
v_res_3342_ = l_Array_elem(v_00_u03b1_3338_, v_inst_3339_, v_a_3340_, v_as_3341_);
v_r_3343_ = lean_box(v_res_3342_);
return v_r_3343_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(lean_object* v_as_3344_, size_t v_i_3345_, size_t v_stop_3346_, lean_object* v_b_3347_){
_start:
{
uint8_t v___x_3348_; 
v___x_3348_ = lean_usize_dec_eq(v_i_3345_, v_stop_3346_);
if (v___x_3348_ == 0)
{
size_t v___x_3349_; size_t v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; 
v___x_3349_ = ((size_t)1ULL);
v___x_3350_ = lean_usize_sub(v_i_3345_, v___x_3349_);
v___x_3351_ = lean_array_uget_borrowed(v_as_3344_, v___x_3350_);
lean_inc(v___x_3351_);
v___x_3352_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3352_, 0, v___x_3351_);
lean_ctor_set(v___x_3352_, 1, v_b_3347_);
v_i_3345_ = v___x_3350_;
v_b_3347_ = v___x_3352_;
goto _start;
}
else
{
return v_b_3347_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg___boxed(lean_object* v_as_3354_, lean_object* v_i_3355_, lean_object* v_stop_3356_, lean_object* v_b_3357_){
_start:
{
size_t v_i_boxed_3358_; size_t v_stop_boxed_3359_; lean_object* v_res_3360_; 
v_i_boxed_3358_ = lean_unbox_usize(v_i_3355_);
lean_dec(v_i_3355_);
v_stop_boxed_3359_ = lean_unbox_usize(v_stop_3356_);
lean_dec(v_stop_3356_);
v_res_3360_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3354_, v_i_boxed_3358_, v_stop_boxed_3359_, v_b_3357_);
lean_dec_ref(v_as_3354_);
return v_res_3360_;
}
}
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg(lean_object* v_as_3361_){
_start:
{
lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; uint8_t v___x_3365_; 
v___x_3362_ = lean_box(0);
v___x_3363_ = lean_array_get_size(v_as_3361_);
v___x_3364_ = lean_unsigned_to_nat(0u);
v___x_3365_ = lean_nat_dec_lt(v___x_3364_, v___x_3363_);
if (v___x_3365_ == 0)
{
return v___x_3362_;
}
else
{
size_t v___x_3366_; size_t v___x_3367_; lean_object* v___x_3368_; 
v___x_3366_ = lean_usize_of_nat(v___x_3363_);
v___x_3367_ = ((size_t)0ULL);
v___x_3368_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3361_, v___x_3366_, v___x_3367_, v___x_3362_);
return v___x_3368_;
}
}
}
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg___boxed(lean_object* v_as_3369_){
_start:
{
lean_object* v_res_3370_; 
v_res_3370_ = l_Array_toListImpl___redArg(v_as_3369_);
lean_dec_ref(v_as_3369_);
return v_res_3370_;
}
}
LEAN_EXPORT lean_object* lean_array_to_list_impl(lean_object* v_00_u03b1_3371_, lean_object* v_as_3372_){
_start:
{
lean_object* v___x_3373_; 
v___x_3373_ = l_Array_toListImpl___redArg(v_as_3372_);
lean_dec_ref(v_as_3372_);
return v___x_3373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0(lean_object* v_00_u03b1_3374_, lean_object* v_as_3375_, size_t v_i_3376_, size_t v_stop_3377_, lean_object* v_b_3378_){
_start:
{
lean_object* v___x_3379_; 
v___x_3379_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3375_, v_i_3376_, v_stop_3377_, v_b_3378_);
return v___x_3379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___boxed(lean_object* v_00_u03b1_3380_, lean_object* v_as_3381_, lean_object* v_i_3382_, lean_object* v_stop_3383_, lean_object* v_b_3384_){
_start:
{
size_t v_i_boxed_3385_; size_t v_stop_boxed_3386_; lean_object* v_res_3387_; 
v_i_boxed_3385_ = lean_unbox_usize(v_i_3382_);
lean_dec(v_i_3382_);
v_stop_boxed_3386_ = lean_unbox_usize(v_stop_3383_);
lean_dec(v_stop_3383_);
v_res_3387_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0(v_00_u03b1_3380_, v_as_3381_, v_i_boxed_3385_, v_stop_boxed_3386_, v_b_3384_);
lean_dec_ref(v_as_3381_);
return v_res_3387_;
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg___lam__0(lean_object* v_x1_3388_, lean_object* v_x2_3389_){
_start:
{
lean_object* v___x_3390_; 
v___x_3390_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3390_, 0, v_x1_3388_);
lean_ctor_set(v___x_3390_, 1, v_x2_3389_);
return v___x_3390_;
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg(lean_object* v_as_3392_, lean_object* v_l_3393_){
_start:
{
lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; uint8_t v___x_3397_; 
v___x_3394_ = lean_array_get_size(v_as_3392_);
v___x_3395_ = lean_unsigned_to_nat(0u);
v___x_3396_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3397_ = lean_nat_dec_lt(v___x_3395_, v___x_3394_);
if (v___x_3397_ == 0)
{
lean_dec_ref(v_as_3392_);
return v_l_3393_;
}
else
{
lean_object* v___f_3398_; size_t v___x_3399_; size_t v___x_3400_; lean_object* v___x_3401_; 
v___f_3398_ = ((lean_object*)(l_Array_toListAppend___redArg___closed__0));
v___x_3399_ = lean_usize_of_nat(v___x_3394_);
v___x_3400_ = ((size_t)0ULL);
v___x_3401_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_3396_, v___f_3398_, v_as_3392_, v___x_3399_, v___x_3400_, v_l_3393_);
return v___x_3401_;
}
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend(lean_object* v_00_u03b1_3402_, lean_object* v_as_3403_, lean_object* v_l_3404_){
_start:
{
lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; uint8_t v___x_3408_; 
v___x_3405_ = lean_array_get_size(v_as_3403_);
v___x_3406_ = lean_unsigned_to_nat(0u);
v___x_3407_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3408_ = lean_nat_dec_lt(v___x_3406_, v___x_3405_);
if (v___x_3408_ == 0)
{
lean_dec_ref(v_as_3403_);
return v_l_3404_;
}
else
{
lean_object* v___f_3409_; size_t v___x_3410_; size_t v___x_3411_; lean_object* v___x_3412_; 
v___f_3409_ = ((lean_object*)(l_Array_toListAppend___redArg___closed__0));
v___x_3410_ = lean_usize_of_nat(v___x_3405_);
v___x_3411_ = ((size_t)0ULL);
v___x_3412_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_3407_, v___f_3409_, v_as_3403_, v___x_3410_, v___x_3411_, v_l_3404_);
return v___x_3412_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(lean_object* v_as_3413_, size_t v_i_3414_, size_t v_stop_3415_, lean_object* v_b_3416_){
_start:
{
uint8_t v___x_3417_; 
v___x_3417_ = lean_usize_dec_eq(v_i_3414_, v_stop_3415_);
if (v___x_3417_ == 0)
{
lean_object* v___x_3418_; lean_object* v___x_3419_; size_t v___x_3420_; size_t v___x_3421_; 
v___x_3418_ = lean_array_uget_borrowed(v_as_3413_, v_i_3414_);
lean_inc(v___x_3418_);
v___x_3419_ = lean_array_push(v_b_3416_, v___x_3418_);
v___x_3420_ = ((size_t)1ULL);
v___x_3421_ = lean_usize_add(v_i_3414_, v___x_3420_);
v_i_3414_ = v___x_3421_;
v_b_3416_ = v___x_3419_;
goto _start;
}
else
{
return v_b_3416_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg___boxed(lean_object* v_as_3423_, lean_object* v_i_3424_, lean_object* v_stop_3425_, lean_object* v_b_3426_){
_start:
{
size_t v_i_boxed_3427_; size_t v_stop_boxed_3428_; lean_object* v_res_3429_; 
v_i_boxed_3427_ = lean_unbox_usize(v_i_3424_);
lean_dec(v_i_3424_);
v_stop_boxed_3428_ = lean_unbox_usize(v_stop_3425_);
lean_dec(v_stop_3425_);
v_res_3429_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_as_3423_, v_i_boxed_3427_, v_stop_boxed_3428_, v_b_3426_);
lean_dec_ref(v_as_3423_);
return v_res_3429_;
}
}
LEAN_EXPORT lean_object* l_Array_append___redArg(lean_object* v_as_3430_, lean_object* v_bs_3431_){
_start:
{
lean_object* v___x_3432_; lean_object* v___x_3433_; uint8_t v___x_3434_; 
v___x_3432_ = lean_unsigned_to_nat(0u);
v___x_3433_ = lean_array_get_size(v_bs_3431_);
v___x_3434_ = lean_nat_dec_lt(v___x_3432_, v___x_3433_);
if (v___x_3434_ == 0)
{
return v_as_3430_;
}
else
{
size_t v___x_3435_; size_t v___x_3436_; lean_object* v___x_3437_; 
v___x_3435_ = ((size_t)0ULL);
v___x_3436_ = lean_usize_of_nat(v___x_3433_);
v___x_3437_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_bs_3431_, v___x_3435_, v___x_3436_, v_as_3430_);
return v___x_3437_;
}
}
}
LEAN_EXPORT lean_object* l_Array_append___redArg___boxed(lean_object* v_as_3438_, lean_object* v_bs_3439_){
_start:
{
lean_object* v_res_3440_; 
v_res_3440_ = l_Array_append___redArg(v_as_3438_, v_bs_3439_);
lean_dec_ref(v_bs_3439_);
return v_res_3440_;
}
}
LEAN_EXPORT lean_object* l_Array_append(lean_object* v_00_u03b1_3441_, lean_object* v_as_3442_, lean_object* v_bs_3443_){
_start:
{
lean_object* v___x_3444_; 
v___x_3444_ = l_Array_append___redArg(v_as_3442_, v_bs_3443_);
return v___x_3444_;
}
}
LEAN_EXPORT lean_object* l_Array_append___boxed(lean_object* v_00_u03b1_3445_, lean_object* v_as_3446_, lean_object* v_bs_3447_){
_start:
{
lean_object* v_res_3448_; 
v_res_3448_ = l_Array_append(v_00_u03b1_3445_, v_as_3446_, v_bs_3447_);
lean_dec_ref(v_bs_3447_);
return v_res_3448_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0(lean_object* v_00_u03b1_3449_, lean_object* v_as_3450_, size_t v_i_3451_, size_t v_stop_3452_, lean_object* v_b_3453_){
_start:
{
lean_object* v___x_3454_; 
v___x_3454_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_as_3450_, v_i_3451_, v_stop_3452_, v_b_3453_);
return v___x_3454_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___boxed(lean_object* v_00_u03b1_3455_, lean_object* v_as_3456_, lean_object* v_i_3457_, lean_object* v_stop_3458_, lean_object* v_b_3459_){
_start:
{
size_t v_i_boxed_3460_; size_t v_stop_boxed_3461_; lean_object* v_res_3462_; 
v_i_boxed_3460_ = lean_unbox_usize(v_i_3457_);
lean_dec(v_i_3457_);
v_stop_boxed_3461_ = lean_unbox_usize(v_stop_3458_);
lean_dec(v_stop_3458_);
v_res_3462_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0(v_00_u03b1_3455_, v_as_3456_, v_i_boxed_3460_, v_stop_boxed_3461_, v_b_3459_);
lean_dec_ref(v_as_3456_);
return v_res_3462_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend___redArg(){
_start:
{
lean_object* v___x_3465_; 
v___x_3465_ = ((lean_object*)(l_Array_instAppend___redArg___closed__0));
return v___x_3465_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend___redArg___boxed(lean_object* v___dummy_3466_){
_start:
{
lean_object* v_res_3467_; 
v_res_3467_ = l_Array_instAppend___redArg();
return v_res_3467_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend(lean_object* v_00_u03b1_3468_){
_start:
{
lean_object* v___x_3469_; 
v___x_3469_ = ((lean_object*)(l_Array_instAppend___redArg___closed__0));
return v___x_3469_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object* v_x_3470_, lean_object* v_x_3471_){
_start:
{
if (lean_obj_tag(v_x_3471_) == 0)
{
return v_x_3470_;
}
else
{
lean_object* v_head_3472_; lean_object* v_tail_3473_; lean_object* v___x_3474_; 
v_head_3472_ = lean_ctor_get(v_x_3471_, 0);
lean_inc(v_head_3472_);
v_tail_3473_ = lean_ctor_get(v_x_3471_, 1);
lean_inc(v_tail_3473_);
lean_dec_ref_known(v_x_3471_, 2);
v___x_3474_ = lean_array_push(v_x_3470_, v_head_3472_);
v_x_3470_ = v___x_3474_;
v_x_3471_ = v_tail_3473_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_appendList___redArg(lean_object* v_as_3476_, lean_object* v_bs_3477_){
_start:
{
lean_object* v___x_3478_; 
v___x_3478_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_as_3476_, v_bs_3477_);
return v___x_3478_;
}
}
LEAN_EXPORT lean_object* l_Array_appendList(lean_object* v_00_u03b1_3479_, lean_object* v_as_3480_, lean_object* v_bs_3481_){
_start:
{
lean_object* v___x_3482_; 
v___x_3482_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_as_3480_, v_bs_3481_);
return v___x_3482_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0(lean_object* v_00_u03b1_3483_, lean_object* v_x_3484_, lean_object* v_x_3485_){
_start:
{
lean_object* v___x_3486_; 
v___x_3486_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_x_3484_, v_x_3485_);
return v___x_3486_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg(){
_start:
{
lean_object* v___x_3489_; 
v___x_3489_ = ((lean_object*)(l_Array_instHAppendList___redArg___closed__0));
return v___x_3489_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg___boxed(lean_object* v___dummy_3490_){
_start:
{
lean_object* v_res_3491_; 
v_res_3491_ = l_Array_instHAppendList___redArg();
return v_res_3491_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList(lean_object* v_00_u03b1_3492_){
_start:
{
lean_object* v___x_3493_; 
v___x_3493_ = ((lean_object*)(l_Array_instHAppendList___redArg___closed__0));
return v___x_3493_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0(lean_object* v_bs_3494_, lean_object* v_toPure_3495_, lean_object* v_____do__lift_3496_){
_start:
{
lean_object* v___x_3497_; lean_object* v___x_3498_; 
v___x_3497_ = l_Array_append___redArg(v_bs_3494_, v_____do__lift_3496_);
v___x_3498_ = lean_apply_2(v_toPure_3495_, lean_box(0), v___x_3497_);
return v___x_3498_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0___boxed(lean_object* v_bs_3499_, lean_object* v_toPure_3500_, lean_object* v_____do__lift_3501_){
_start:
{
lean_object* v_res_3502_; 
v_res_3502_ = l_Array_flatMapM___redArg___lam__0(v_bs_3499_, v_toPure_3500_, v_____do__lift_3501_);
lean_dec_ref(v_____do__lift_3501_);
return v_res_3502_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__1(lean_object* v_toPure_3503_, lean_object* v_f_3504_, lean_object* v_toBind_3505_, lean_object* v_bs_3506_, lean_object* v_a_3507_){
_start:
{
lean_object* v___f_3508_; lean_object* v___x_3509_; lean_object* v___x_3510_; 
v___f_3508_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3508_, 0, v_bs_3506_);
lean_closure_set(v___f_3508_, 1, v_toPure_3503_);
v___x_3509_ = lean_apply_1(v_f_3504_, v_a_3507_);
v___x_3510_ = lean_apply_4(v_toBind_3505_, lean_box(0), lean_box(0), v___x_3509_, v___f_3508_);
return v___x_3510_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg(lean_object* v_inst_3511_, lean_object* v_f_3512_, lean_object* v_as_3513_){
_start:
{
lean_object* v_toApplicative_3514_; lean_object* v_toBind_3515_; lean_object* v_toPure_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; uint8_t v___x_3520_; 
v_toApplicative_3514_ = lean_ctor_get(v_inst_3511_, 0);
v_toBind_3515_ = lean_ctor_get(v_inst_3511_, 1);
v_toPure_3516_ = lean_ctor_get(v_toApplicative_3514_, 1);
v___x_3517_ = lean_unsigned_to_nat(0u);
v___x_3518_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3519_ = lean_array_get_size(v_as_3513_);
v___x_3520_ = lean_nat_dec_lt(v___x_3517_, v___x_3519_);
if (v___x_3520_ == 0)
{
lean_object* v___x_3521_; 
lean_inc(v_toPure_3516_);
lean_dec_ref(v_as_3513_);
lean_dec(v_f_3512_);
lean_dec_ref(v_inst_3511_);
v___x_3521_ = lean_apply_2(v_toPure_3516_, lean_box(0), v___x_3518_);
return v___x_3521_;
}
else
{
lean_object* v___f_3522_; size_t v___x_3523_; size_t v___x_3524_; lean_object* v___x_3525_; 
lean_inc(v_toBind_3515_);
lean_inc(v_toPure_3516_);
v___f_3522_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3522_, 0, v_toPure_3516_);
lean_closure_set(v___f_3522_, 1, v_f_3512_);
lean_closure_set(v___f_3522_, 2, v_toBind_3515_);
v___x_3523_ = ((size_t)0ULL);
v___x_3524_ = lean_usize_of_nat(v___x_3519_);
v___x_3525_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3511_, v___f_3522_, v_as_3513_, v___x_3523_, v___x_3524_, v___x_3518_);
return v___x_3525_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM(lean_object* v_00_u03b1_3526_, lean_object* v_m_3527_, lean_object* v_00_u03b2_3528_, lean_object* v_inst_3529_, lean_object* v_f_3530_, lean_object* v_as_3531_){
_start:
{
lean_object* v_toApplicative_3532_; lean_object* v_toBind_3533_; lean_object* v_toPure_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; uint8_t v___x_3538_; 
v_toApplicative_3532_ = lean_ctor_get(v_inst_3529_, 0);
v_toBind_3533_ = lean_ctor_get(v_inst_3529_, 1);
v_toPure_3534_ = lean_ctor_get(v_toApplicative_3532_, 1);
v___x_3535_ = lean_unsigned_to_nat(0u);
v___x_3536_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3537_ = lean_array_get_size(v_as_3531_);
v___x_3538_ = lean_nat_dec_lt(v___x_3535_, v___x_3537_);
if (v___x_3538_ == 0)
{
lean_object* v___x_3539_; 
lean_inc(v_toPure_3534_);
lean_dec_ref(v_as_3531_);
lean_dec(v_f_3530_);
lean_dec_ref(v_inst_3529_);
v___x_3539_ = lean_apply_2(v_toPure_3534_, lean_box(0), v___x_3536_);
return v___x_3539_;
}
else
{
lean_object* v___f_3540_; size_t v___x_3541_; size_t v___x_3542_; lean_object* v___x_3543_; 
lean_inc(v_toBind_3533_);
lean_inc(v_toPure_3534_);
v___f_3540_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3540_, 0, v_toPure_3534_);
lean_closure_set(v___f_3540_, 1, v_f_3530_);
lean_closure_set(v___f_3540_, 2, v_toBind_3533_);
v___x_3541_ = ((size_t)0ULL);
v___x_3542_ = lean_usize_of_nat(v___x_3537_);
v___x_3543_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3529_, v___f_3540_, v_as_3531_, v___x_3541_, v___x_3542_, v___x_3536_);
return v___x_3543_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMap___redArg___lam__0(lean_object* v_f_3544_, lean_object* v_x1_3545_, lean_object* v_x2_3546_){
_start:
{
lean_object* v___x_3547_; lean_object* v___x_3548_; 
v___x_3547_ = lean_apply_1(v_f_3544_, v_x2_3546_);
v___x_3548_ = l_Array_append___redArg(v_x1_3545_, v___x_3547_);
lean_dec_ref(v___x_3547_);
return v___x_3548_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMap___redArg(lean_object* v_f_3549_, lean_object* v_as_3550_){
_start:
{
lean_object* v___x_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; uint8_t v___x_3555_; 
v___x_3551_ = lean_unsigned_to_nat(0u);
v___x_3552_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3553_ = lean_array_get_size(v_as_3550_);
v___x_3554_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3555_ = lean_nat_dec_lt(v___x_3551_, v___x_3553_);
if (v___x_3555_ == 0)
{
lean_dec_ref(v_as_3550_);
lean_dec_ref(v_f_3549_);
return v___x_3552_;
}
else
{
lean_object* v___f_3556_; size_t v___x_3557_; size_t v___x_3558_; lean_object* v___x_3559_; 
v___f_3556_ = lean_alloc_closure((void*)(l_Array_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3556_, 0, v_f_3549_);
v___x_3557_ = ((size_t)0ULL);
v___x_3558_ = lean_usize_of_nat(v___x_3553_);
v___x_3559_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3554_, v___f_3556_, v_as_3550_, v___x_3557_, v___x_3558_, v___x_3552_);
return v___x_3559_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMap(lean_object* v_00_u03b1_3560_, lean_object* v_00_u03b2_3561_, lean_object* v_f_3562_, lean_object* v_as_3563_){
_start:
{
lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; uint8_t v___x_3568_; 
v___x_3564_ = lean_unsigned_to_nat(0u);
v___x_3565_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3566_ = lean_array_get_size(v_as_3563_);
v___x_3567_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3568_ = lean_nat_dec_lt(v___x_3564_, v___x_3566_);
if (v___x_3568_ == 0)
{
lean_dec_ref(v_as_3563_);
lean_dec_ref(v_f_3562_);
return v___x_3565_;
}
else
{
lean_object* v___f_3569_; size_t v___x_3570_; size_t v___x_3571_; lean_object* v___x_3572_; 
v___f_3569_ = lean_alloc_closure((void*)(l_Array_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3569_, 0, v_f_3562_);
v___x_3570_ = ((size_t)0ULL);
v___x_3571_ = lean_usize_of_nat(v___x_3566_);
v___x_3572_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3567_, v___f_3569_, v_as_3563_, v___x_3570_, v___x_3571_, v___x_3565_);
return v___x_3572_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatten___redArg(lean_object* v_xss_3574_){
_start:
{
lean_object* v___x_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; uint8_t v___x_3579_; 
v___x_3575_ = lean_unsigned_to_nat(0u);
v___x_3576_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3577_ = lean_array_get_size(v_xss_3574_);
v___x_3578_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3579_ = lean_nat_dec_lt(v___x_3575_, v___x_3577_);
if (v___x_3579_ == 0)
{
lean_dec_ref(v_xss_3574_);
return v___x_3576_;
}
else
{
lean_object* v___f_3580_; size_t v___x_3581_; size_t v___x_3582_; lean_object* v___x_3583_; 
v___f_3580_ = ((lean_object*)(l_Array_flatten___redArg___closed__0));
v___x_3581_ = ((size_t)0ULL);
v___x_3582_ = lean_usize_of_nat(v___x_3577_);
v___x_3583_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3578_, v___f_3580_, v_xss_3574_, v___x_3581_, v___x_3582_, v___x_3576_);
return v___x_3583_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatten(lean_object* v_00_u03b1_3584_, lean_object* v_xss_3585_){
_start:
{
lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; uint8_t v___x_3590_; 
v___x_3586_ = lean_unsigned_to_nat(0u);
v___x_3587_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3588_ = lean_array_get_size(v_xss_3585_);
v___x_3589_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3590_ = lean_nat_dec_lt(v___x_3586_, v___x_3588_);
if (v___x_3590_ == 0)
{
lean_dec_ref(v_xss_3585_);
return v___x_3587_;
}
else
{
lean_object* v___f_3591_; size_t v___x_3592_; size_t v___x_3593_; lean_object* v___x_3594_; 
v___f_3591_ = ((lean_object*)(l_Array_flatten___redArg___closed__0));
v___x_3592_ = ((size_t)0ULL);
v___x_3593_ = lean_usize_of_nat(v___x_3588_);
v___x_3594_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3589_, v___f_3591_, v_xss_3585_, v___x_3592_, v___x_3593_, v___x_3587_);
return v___x_3594_;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse_loop___redArg(lean_object* v_as_3595_, lean_object* v_i_3596_, lean_object* v_j_3597_){
_start:
{
uint8_t v___x_3598_; 
v___x_3598_ = lean_nat_dec_lt(v_i_3596_, v_j_3597_);
if (v___x_3598_ == 0)
{
lean_dec(v_j_3597_);
lean_dec(v_i_3596_);
return v_as_3595_;
}
else
{
lean_object* v_as_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; 
v_as_3599_ = lean_array_fswap(v_as_3595_, v_i_3596_, v_j_3597_);
v___x_3600_ = lean_unsigned_to_nat(1u);
v___x_3601_ = lean_nat_add(v_i_3596_, v___x_3600_);
lean_dec(v_i_3596_);
v___x_3602_ = lean_nat_sub(v_j_3597_, v___x_3600_);
lean_dec(v_j_3597_);
v_as_3595_ = v_as_3599_;
v_i_3596_ = v___x_3601_;
v_j_3597_ = v___x_3602_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse_loop(lean_object* v_00_u03b1_3604_, lean_object* v_as_3605_, lean_object* v_i_3606_, lean_object* v_j_3607_){
_start:
{
lean_object* v___x_3608_; 
v___x_3608_ = l_Array_reverse_loop___redArg(v_as_3605_, v_i_3606_, v_j_3607_);
return v___x_3608_;
}
}
LEAN_EXPORT lean_object* l_Array_reverse___redArg(lean_object* v_as_3609_){
_start:
{
lean_object* v___x_3610_; lean_object* v___x_3611_; uint8_t v___x_3612_; 
v___x_3610_ = lean_array_get_size(v_as_3609_);
v___x_3611_ = lean_unsigned_to_nat(1u);
v___x_3612_ = lean_nat_dec_le(v___x_3610_, v___x_3611_);
if (v___x_3612_ == 0)
{
lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; 
v___x_3613_ = lean_unsigned_to_nat(0u);
v___x_3614_ = lean_nat_sub(v___x_3610_, v___x_3611_);
v___x_3615_ = l_Array_reverse_loop___redArg(v_as_3609_, v___x_3613_, v___x_3614_);
return v___x_3615_;
}
else
{
return v_as_3609_;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse(lean_object* v_00_u03b1_3616_, lean_object* v_as_3617_){
_start:
{
lean_object* v___x_3618_; 
v___x_3618_ = l_Array_reverse___redArg(v_as_3617_);
return v___x_3618_;
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg___lam__0(lean_object* v_p_3619_, lean_object* v_x1_3620_, lean_object* v_x2_3621_){
_start:
{
lean_object* v___x_3622_; uint8_t v___x_3623_; 
lean_inc(v_x2_3621_);
v___x_3622_ = lean_apply_1(v_p_3619_, v_x2_3621_);
v___x_3623_ = lean_unbox(v___x_3622_);
if (v___x_3623_ == 0)
{
lean_dec(v_x2_3621_);
return v_x1_3620_;
}
else
{
lean_object* v___x_3624_; 
v___x_3624_ = lean_array_push(v_x1_3620_, v_x2_3621_);
return v___x_3624_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg(lean_object* v_p_3627_, lean_object* v_as_3628_, lean_object* v_start_3629_, lean_object* v_stop_3630_){
_start:
{
lean_object* v___x_3631_; lean_object* v___x_3632_; uint8_t v___x_3633_; 
v___x_3631_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3632_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3633_ = lean_nat_dec_lt(v_start_3629_, v_stop_3630_);
if (v___x_3633_ == 0)
{
lean_dec_ref(v_as_3628_);
lean_dec_ref(v_p_3627_);
return v___x_3631_;
}
else
{
lean_object* v___f_3634_; lean_object* v___x_3635_; uint8_t v___x_3636_; 
v___f_3634_ = lean_alloc_closure((void*)(l_Array_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3634_, 0, v_p_3627_);
v___x_3635_ = lean_array_get_size(v_as_3628_);
v___x_3636_ = lean_nat_dec_le(v_stop_3630_, v___x_3635_);
if (v___x_3636_ == 0)
{
uint8_t v___x_3637_; 
v___x_3637_ = lean_nat_dec_lt(v_start_3629_, v___x_3635_);
if (v___x_3637_ == 0)
{
lean_dec_ref(v___f_3634_);
lean_dec_ref(v_as_3628_);
return v___x_3631_;
}
else
{
size_t v___x_3638_; size_t v___x_3639_; lean_object* v___x_3640_; 
v___x_3638_ = lean_usize_of_nat(v_start_3629_);
v___x_3639_ = lean_usize_of_nat(v___x_3635_);
v___x_3640_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3632_, v___f_3634_, v_as_3628_, v___x_3638_, v___x_3639_, v___x_3631_);
return v___x_3640_;
}
}
else
{
size_t v___x_3641_; size_t v___x_3642_; lean_object* v___x_3643_; 
v___x_3641_ = lean_usize_of_nat(v_start_3629_);
v___x_3642_ = lean_usize_of_nat(v_stop_3630_);
v___x_3643_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3632_, v___f_3634_, v_as_3628_, v___x_3641_, v___x_3642_, v___x_3631_);
return v___x_3643_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg___boxed(lean_object* v_p_3644_, lean_object* v_as_3645_, lean_object* v_start_3646_, lean_object* v_stop_3647_){
_start:
{
lean_object* v_res_3648_; 
v_res_3648_ = l_Array_filter___redArg(v_p_3644_, v_as_3645_, v_start_3646_, v_stop_3647_);
lean_dec(v_stop_3647_);
lean_dec(v_start_3646_);
return v_res_3648_;
}
}
LEAN_EXPORT lean_object* l_Array_filter(lean_object* v_00_u03b1_3649_, lean_object* v_p_3650_, lean_object* v_as_3651_, lean_object* v_start_3652_, lean_object* v_stop_3653_){
_start:
{
lean_object* v___x_3654_; lean_object* v___x_3655_; uint8_t v___x_3656_; 
v___x_3654_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3655_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3656_ = lean_nat_dec_lt(v_start_3652_, v_stop_3653_);
if (v___x_3656_ == 0)
{
lean_dec_ref(v_as_3651_);
lean_dec_ref(v_p_3650_);
return v___x_3654_;
}
else
{
lean_object* v___f_3657_; lean_object* v___x_3658_; uint8_t v___x_3659_; 
v___f_3657_ = lean_alloc_closure((void*)(l_Array_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3657_, 0, v_p_3650_);
v___x_3658_ = lean_array_get_size(v_as_3651_);
v___x_3659_ = lean_nat_dec_le(v_stop_3653_, v___x_3658_);
if (v___x_3659_ == 0)
{
uint8_t v___x_3660_; 
v___x_3660_ = lean_nat_dec_lt(v_start_3652_, v___x_3658_);
if (v___x_3660_ == 0)
{
lean_dec_ref(v___f_3657_);
lean_dec_ref(v_as_3651_);
return v___x_3654_;
}
else
{
size_t v___x_3661_; size_t v___x_3662_; lean_object* v___x_3663_; 
v___x_3661_ = lean_usize_of_nat(v_start_3652_);
v___x_3662_ = lean_usize_of_nat(v___x_3658_);
v___x_3663_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3655_, v___f_3657_, v_as_3651_, v___x_3661_, v___x_3662_, v___x_3654_);
return v___x_3663_;
}
}
else
{
size_t v___x_3664_; size_t v___x_3665_; lean_object* v___x_3666_; 
v___x_3664_ = lean_usize_of_nat(v_start_3652_);
v___x_3665_ = lean_usize_of_nat(v_stop_3653_);
v___x_3666_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3655_, v___f_3657_, v_as_3651_, v___x_3664_, v___x_3665_, v___x_3654_);
return v___x_3666_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___boxed(lean_object* v_00_u03b1_3667_, lean_object* v_p_3668_, lean_object* v_as_3669_, lean_object* v_start_3670_, lean_object* v_stop_3671_){
_start:
{
lean_object* v_res_3672_; 
v_res_3672_ = l_Array_filter(v_00_u03b1_3667_, v_p_3668_, v_as_3669_, v_start_3670_, v_stop_3671_);
lean_dec(v_stop_3671_);
lean_dec(v_start_3670_);
return v_res_3672_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0(lean_object* v_toPure_3673_, lean_object* v_acc_3674_, lean_object* v_a_3675_, uint8_t v_____do__lift_3676_){
_start:
{
if (v_____do__lift_3676_ == 0)
{
lean_object* v___x_3677_; 
lean_dec(v_a_3675_);
v___x_3677_ = lean_apply_2(v_toPure_3673_, lean_box(0), v_acc_3674_);
return v___x_3677_;
}
else
{
lean_object* v___x_3678_; lean_object* v___x_3679_; 
v___x_3678_ = lean_array_push(v_acc_3674_, v_a_3675_);
v___x_3679_ = lean_apply_2(v_toPure_3673_, lean_box(0), v___x_3678_);
return v___x_3679_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0___boxed(lean_object* v_toPure_3680_, lean_object* v_acc_3681_, lean_object* v_a_3682_, lean_object* v_____do__lift_3683_){
_start:
{
uint8_t v_____do__lift_91__boxed_3684_; lean_object* v_res_3685_; 
v_____do__lift_91__boxed_3684_ = lean_unbox(v_____do__lift_3683_);
v_res_3685_ = l_Array_filterM___redArg___lam__0(v_toPure_3680_, v_acc_3681_, v_a_3682_, v_____do__lift_91__boxed_3684_);
return v_res_3685_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__1(lean_object* v_toPure_3686_, lean_object* v_p_3687_, lean_object* v_toBind_3688_, lean_object* v_acc_3689_, lean_object* v_a_3690_){
_start:
{
lean_object* v___f_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; 
lean_inc(v_a_3690_);
v___f_3691_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3691_, 0, v_toPure_3686_);
lean_closure_set(v___f_3691_, 1, v_acc_3689_);
lean_closure_set(v___f_3691_, 2, v_a_3690_);
v___x_3692_ = lean_apply_1(v_p_3687_, v_a_3690_);
v___x_3693_ = lean_apply_4(v_toBind_3688_, lean_box(0), lean_box(0), v___x_3692_, v___f_3691_);
return v___x_3693_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg(lean_object* v_inst_3694_, lean_object* v_p_3695_, lean_object* v_as_3696_, lean_object* v_start_3697_, lean_object* v_stop_3698_){
_start:
{
lean_object* v_toApplicative_3699_; lean_object* v_toBind_3700_; lean_object* v_toPure_3701_; lean_object* v___x_3702_; uint8_t v___x_3703_; 
v_toApplicative_3699_ = lean_ctor_get(v_inst_3694_, 0);
v_toBind_3700_ = lean_ctor_get(v_inst_3694_, 1);
v_toPure_3701_ = lean_ctor_get(v_toApplicative_3699_, 1);
v___x_3702_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3703_ = lean_nat_dec_lt(v_start_3697_, v_stop_3698_);
if (v___x_3703_ == 0)
{
lean_object* v___x_3704_; 
lean_inc(v_toPure_3701_);
lean_dec_ref(v_as_3696_);
lean_dec(v_p_3695_);
lean_dec_ref(v_inst_3694_);
v___x_3704_ = lean_apply_2(v_toPure_3701_, lean_box(0), v___x_3702_);
return v___x_3704_;
}
else
{
lean_object* v___f_3705_; lean_object* v___x_3706_; uint8_t v___x_3707_; 
lean_inc(v_toBind_3700_);
lean_inc(v_toPure_3701_);
v___f_3705_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3705_, 0, v_toPure_3701_);
lean_closure_set(v___f_3705_, 1, v_p_3695_);
lean_closure_set(v___f_3705_, 2, v_toBind_3700_);
v___x_3706_ = lean_array_get_size(v_as_3696_);
v___x_3707_ = lean_nat_dec_le(v_stop_3698_, v___x_3706_);
if (v___x_3707_ == 0)
{
uint8_t v___x_3708_; 
v___x_3708_ = lean_nat_dec_lt(v_start_3697_, v___x_3706_);
if (v___x_3708_ == 0)
{
lean_object* v___x_3709_; 
lean_inc(v_toPure_3701_);
lean_dec_ref(v___f_3705_);
lean_dec_ref(v_as_3696_);
lean_dec_ref(v_inst_3694_);
v___x_3709_ = lean_apply_2(v_toPure_3701_, lean_box(0), v___x_3702_);
return v___x_3709_;
}
else
{
size_t v___x_3710_; size_t v___x_3711_; lean_object* v___x_3712_; 
v___x_3710_ = lean_usize_of_nat(v_start_3697_);
v___x_3711_ = lean_usize_of_nat(v___x_3706_);
v___x_3712_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3694_, v___f_3705_, v_as_3696_, v___x_3710_, v___x_3711_, v___x_3702_);
return v___x_3712_;
}
}
else
{
size_t v___x_3713_; size_t v___x_3714_; lean_object* v___x_3715_; 
v___x_3713_ = lean_usize_of_nat(v_start_3697_);
v___x_3714_ = lean_usize_of_nat(v_stop_3698_);
v___x_3715_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3694_, v___f_3705_, v_as_3696_, v___x_3713_, v___x_3714_, v___x_3702_);
return v___x_3715_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___boxed(lean_object* v_inst_3716_, lean_object* v_p_3717_, lean_object* v_as_3718_, lean_object* v_start_3719_, lean_object* v_stop_3720_){
_start:
{
lean_object* v_res_3721_; 
v_res_3721_ = l_Array_filterM___redArg(v_inst_3716_, v_p_3717_, v_as_3718_, v_start_3719_, v_stop_3720_);
lean_dec(v_stop_3720_);
lean_dec(v_start_3719_);
return v_res_3721_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM(lean_object* v_m_3722_, lean_object* v_00_u03b1_3723_, lean_object* v_inst_3724_, lean_object* v_p_3725_, lean_object* v_as_3726_, lean_object* v_start_3727_, lean_object* v_stop_3728_){
_start:
{
lean_object* v_toApplicative_3729_; lean_object* v_toBind_3730_; lean_object* v_toPure_3731_; lean_object* v___x_3732_; uint8_t v___x_3733_; 
v_toApplicative_3729_ = lean_ctor_get(v_inst_3724_, 0);
v_toBind_3730_ = lean_ctor_get(v_inst_3724_, 1);
v_toPure_3731_ = lean_ctor_get(v_toApplicative_3729_, 1);
v___x_3732_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3733_ = lean_nat_dec_lt(v_start_3727_, v_stop_3728_);
if (v___x_3733_ == 0)
{
lean_object* v___x_3734_; 
lean_inc(v_toPure_3731_);
lean_dec_ref(v_as_3726_);
lean_dec(v_p_3725_);
lean_dec_ref(v_inst_3724_);
v___x_3734_ = lean_apply_2(v_toPure_3731_, lean_box(0), v___x_3732_);
return v___x_3734_;
}
else
{
lean_object* v___f_3735_; lean_object* v___x_3736_; uint8_t v___x_3737_; 
lean_inc(v_toBind_3730_);
lean_inc(v_toPure_3731_);
v___f_3735_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3735_, 0, v_toPure_3731_);
lean_closure_set(v___f_3735_, 1, v_p_3725_);
lean_closure_set(v___f_3735_, 2, v_toBind_3730_);
v___x_3736_ = lean_array_get_size(v_as_3726_);
v___x_3737_ = lean_nat_dec_le(v_stop_3728_, v___x_3736_);
if (v___x_3737_ == 0)
{
uint8_t v___x_3738_; 
v___x_3738_ = lean_nat_dec_lt(v_start_3727_, v___x_3736_);
if (v___x_3738_ == 0)
{
lean_object* v___x_3739_; 
lean_inc(v_toPure_3731_);
lean_dec_ref(v___f_3735_);
lean_dec_ref(v_as_3726_);
lean_dec_ref(v_inst_3724_);
v___x_3739_ = lean_apply_2(v_toPure_3731_, lean_box(0), v___x_3732_);
return v___x_3739_;
}
else
{
size_t v___x_3740_; size_t v___x_3741_; lean_object* v___x_3742_; 
v___x_3740_ = lean_usize_of_nat(v_start_3727_);
v___x_3741_ = lean_usize_of_nat(v___x_3736_);
v___x_3742_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3724_, v___f_3735_, v_as_3726_, v___x_3740_, v___x_3741_, v___x_3732_);
return v___x_3742_;
}
}
else
{
size_t v___x_3743_; size_t v___x_3744_; lean_object* v___x_3745_; 
v___x_3743_ = lean_usize_of_nat(v_start_3727_);
v___x_3744_ = lean_usize_of_nat(v_stop_3728_);
v___x_3745_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3724_, v___f_3735_, v_as_3726_, v___x_3743_, v___x_3744_, v___x_3732_);
return v___x_3745_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___boxed(lean_object* v_m_3746_, lean_object* v_00_u03b1_3747_, lean_object* v_inst_3748_, lean_object* v_p_3749_, lean_object* v_as_3750_, lean_object* v_start_3751_, lean_object* v_stop_3752_){
_start:
{
lean_object* v_res_3753_; 
v_res_3753_ = l_Array_filterM(v_m_3746_, v_00_u03b1_3747_, v_inst_3748_, v_p_3749_, v_as_3750_, v_start_3751_, v_stop_3752_);
lean_dec(v_stop_3752_);
lean_dec(v_start_3751_);
return v_res_3753_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___lam__1(lean_object* v_toPure_3754_, lean_object* v_p_3755_, lean_object* v_toBind_3756_, lean_object* v_a_3757_, lean_object* v_acc_3758_){
_start:
{
lean_object* v___f_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; 
lean_inc(v_a_3757_);
v___f_3759_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3759_, 0, v_toPure_3754_);
lean_closure_set(v___f_3759_, 1, v_acc_3758_);
lean_closure_set(v___f_3759_, 2, v_a_3757_);
v___x_3760_ = lean_apply_1(v_p_3755_, v_a_3757_);
v___x_3761_ = lean_apply_4(v_toBind_3756_, lean_box(0), lean_box(0), v___x_3760_, v___f_3759_);
return v___x_3761_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg(lean_object* v_inst_3763_, lean_object* v_p_3764_, lean_object* v_as_3765_, lean_object* v_start_3766_, lean_object* v_stop_3767_){
_start:
{
lean_object* v_toApplicative_3768_; lean_object* v_toFunctor_3769_; lean_object* v_toBind_3770_; lean_object* v_toPure_3771_; lean_object* v_map_3772_; lean_object* v___f_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; uint8_t v___x_3777_; 
v_toApplicative_3768_ = lean_ctor_get(v_inst_3763_, 0);
v_toFunctor_3769_ = lean_ctor_get(v_toApplicative_3768_, 0);
v_toBind_3770_ = lean_ctor_get(v_inst_3763_, 1);
v_toPure_3771_ = lean_ctor_get(v_toApplicative_3768_, 1);
v_map_3772_ = lean_ctor_get(v_toFunctor_3769_, 0);
lean_inc(v_map_3772_);
lean_inc(v_toBind_3770_);
lean_inc(v_toPure_3771_);
v___f_3773_ = lean_alloc_closure((void*)(l_Array_filterRevM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3773_, 0, v_toPure_3771_);
lean_closure_set(v___f_3773_, 1, v_p_3764_);
lean_closure_set(v___f_3773_, 2, v_toBind_3770_);
v___x_3774_ = ((lean_object*)(l_Array_filterRevM___redArg___closed__0));
v___x_3775_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3776_ = lean_array_get_size(v_as_3765_);
v___x_3777_ = lean_nat_dec_le(v_start_3766_, v___x_3776_);
if (v___x_3777_ == 0)
{
uint8_t v___x_3778_; 
v___x_3778_ = lean_nat_dec_lt(v_stop_3767_, v___x_3776_);
if (v___x_3778_ == 0)
{
lean_object* v___x_3779_; lean_object* v___x_3780_; 
lean_inc(v_toPure_3771_);
lean_dec_ref(v___f_3773_);
lean_dec_ref(v_as_3765_);
lean_dec_ref(v_inst_3763_);
v___x_3779_ = lean_apply_2(v_toPure_3771_, lean_box(0), v___x_3775_);
v___x_3780_ = lean_apply_4(v_map_3772_, lean_box(0), lean_box(0), v___x_3774_, v___x_3779_);
return v___x_3780_;
}
else
{
size_t v___x_3781_; size_t v___x_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; 
v___x_3781_ = lean_usize_of_nat(v___x_3776_);
v___x_3782_ = lean_usize_of_nat(v_stop_3767_);
v___x_3783_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3763_, v___f_3773_, v_as_3765_, v___x_3781_, v___x_3782_, v___x_3775_);
v___x_3784_ = lean_apply_4(v_map_3772_, lean_box(0), lean_box(0), v___x_3774_, v___x_3783_);
return v___x_3784_;
}
}
else
{
uint8_t v___x_3785_; 
v___x_3785_ = lean_nat_dec_lt(v_stop_3767_, v_start_3766_);
if (v___x_3785_ == 0)
{
lean_object* v___x_3786_; lean_object* v___x_3787_; 
lean_inc(v_toPure_3771_);
lean_dec_ref(v___f_3773_);
lean_dec_ref(v_as_3765_);
lean_dec_ref(v_inst_3763_);
v___x_3786_ = lean_apply_2(v_toPure_3771_, lean_box(0), v___x_3775_);
v___x_3787_ = lean_apply_4(v_map_3772_, lean_box(0), lean_box(0), v___x_3774_, v___x_3786_);
return v___x_3787_;
}
else
{
size_t v___x_3788_; size_t v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; 
v___x_3788_ = lean_usize_of_nat(v_start_3766_);
v___x_3789_ = lean_usize_of_nat(v_stop_3767_);
v___x_3790_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3763_, v___f_3773_, v_as_3765_, v___x_3788_, v___x_3789_, v___x_3775_);
v___x_3791_ = lean_apply_4(v_map_3772_, lean_box(0), lean_box(0), v___x_3774_, v___x_3790_);
return v___x_3791_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___boxed(lean_object* v_inst_3792_, lean_object* v_p_3793_, lean_object* v_as_3794_, lean_object* v_start_3795_, lean_object* v_stop_3796_){
_start:
{
lean_object* v_res_3797_; 
v_res_3797_ = l_Array_filterRevM___redArg(v_inst_3792_, v_p_3793_, v_as_3794_, v_start_3795_, v_stop_3796_);
lean_dec(v_stop_3796_);
lean_dec(v_start_3795_);
return v_res_3797_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM(lean_object* v_m_3798_, lean_object* v_00_u03b1_3799_, lean_object* v_inst_3800_, lean_object* v_p_3801_, lean_object* v_as_3802_, lean_object* v_start_3803_, lean_object* v_stop_3804_){
_start:
{
lean_object* v_toApplicative_3805_; lean_object* v_toFunctor_3806_; lean_object* v_toBind_3807_; lean_object* v_toPure_3808_; lean_object* v_map_3809_; lean_object* v___f_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; uint8_t v___x_3814_; 
v_toApplicative_3805_ = lean_ctor_get(v_inst_3800_, 0);
v_toFunctor_3806_ = lean_ctor_get(v_toApplicative_3805_, 0);
v_toBind_3807_ = lean_ctor_get(v_inst_3800_, 1);
v_toPure_3808_ = lean_ctor_get(v_toApplicative_3805_, 1);
v_map_3809_ = lean_ctor_get(v_toFunctor_3806_, 0);
lean_inc(v_map_3809_);
lean_inc(v_toBind_3807_);
lean_inc(v_toPure_3808_);
v___f_3810_ = lean_alloc_closure((void*)(l_Array_filterRevM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3810_, 0, v_toPure_3808_);
lean_closure_set(v___f_3810_, 1, v_p_3801_);
lean_closure_set(v___f_3810_, 2, v_toBind_3807_);
v___x_3811_ = ((lean_object*)(l_Array_filterRevM___redArg___closed__0));
v___x_3812_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3813_ = lean_array_get_size(v_as_3802_);
v___x_3814_ = lean_nat_dec_le(v_start_3803_, v___x_3813_);
if (v___x_3814_ == 0)
{
uint8_t v___x_3815_; 
v___x_3815_ = lean_nat_dec_lt(v_stop_3804_, v___x_3813_);
if (v___x_3815_ == 0)
{
lean_object* v___x_3816_; lean_object* v___x_3817_; 
lean_inc(v_toPure_3808_);
lean_dec_ref(v___f_3810_);
lean_dec_ref(v_as_3802_);
lean_dec_ref(v_inst_3800_);
v___x_3816_ = lean_apply_2(v_toPure_3808_, lean_box(0), v___x_3812_);
v___x_3817_ = lean_apply_4(v_map_3809_, lean_box(0), lean_box(0), v___x_3811_, v___x_3816_);
return v___x_3817_;
}
else
{
size_t v___x_3818_; size_t v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; 
v___x_3818_ = lean_usize_of_nat(v___x_3813_);
v___x_3819_ = lean_usize_of_nat(v_stop_3804_);
v___x_3820_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3800_, v___f_3810_, v_as_3802_, v___x_3818_, v___x_3819_, v___x_3812_);
v___x_3821_ = lean_apply_4(v_map_3809_, lean_box(0), lean_box(0), v___x_3811_, v___x_3820_);
return v___x_3821_;
}
}
else
{
uint8_t v___x_3822_; 
v___x_3822_ = lean_nat_dec_lt(v_stop_3804_, v_start_3803_);
if (v___x_3822_ == 0)
{
lean_object* v___x_3823_; lean_object* v___x_3824_; 
lean_inc(v_toPure_3808_);
lean_dec_ref(v___f_3810_);
lean_dec_ref(v_as_3802_);
lean_dec_ref(v_inst_3800_);
v___x_3823_ = lean_apply_2(v_toPure_3808_, lean_box(0), v___x_3812_);
v___x_3824_ = lean_apply_4(v_map_3809_, lean_box(0), lean_box(0), v___x_3811_, v___x_3823_);
return v___x_3824_;
}
else
{
size_t v___x_3825_; size_t v___x_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; 
v___x_3825_ = lean_usize_of_nat(v_start_3803_);
v___x_3826_ = lean_usize_of_nat(v_stop_3804_);
v___x_3827_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3800_, v___f_3810_, v_as_3802_, v___x_3825_, v___x_3826_, v___x_3812_);
v___x_3828_ = lean_apply_4(v_map_3809_, lean_box(0), lean_box(0), v___x_3811_, v___x_3827_);
return v___x_3828_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___boxed(lean_object* v_m_3829_, lean_object* v_00_u03b1_3830_, lean_object* v_inst_3831_, lean_object* v_p_3832_, lean_object* v_as_3833_, lean_object* v_start_3834_, lean_object* v_stop_3835_){
_start:
{
lean_object* v_res_3836_; 
v_res_3836_ = l_Array_filterRevM(v_m_3829_, v_00_u03b1_3830_, v_inst_3831_, v_p_3832_, v_as_3833_, v_start_3834_, v_stop_3835_);
lean_dec(v_stop_3835_);
lean_dec(v_start_3834_);
return v_res_3836_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__0(lean_object* v_toPure_3837_, lean_object* v_bs_3838_, lean_object* v_____do__lift_3839_){
_start:
{
if (lean_obj_tag(v_____do__lift_3839_) == 0)
{
lean_object* v___x_3840_; 
v___x_3840_ = lean_apply_2(v_toPure_3837_, lean_box(0), v_bs_3838_);
return v___x_3840_;
}
else
{
lean_object* v_val_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; 
v_val_3841_ = lean_ctor_get(v_____do__lift_3839_, 0);
lean_inc(v_val_3841_);
lean_dec_ref_known(v_____do__lift_3839_, 1);
v___x_3842_ = lean_array_push(v_bs_3838_, v_val_3841_);
v___x_3843_ = lean_apply_2(v_toPure_3837_, lean_box(0), v___x_3842_);
return v___x_3843_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__1(lean_object* v_toPure_3844_, lean_object* v_f_3845_, lean_object* v_toBind_3846_, lean_object* v_bs_3847_, lean_object* v_a_3848_){
_start:
{
lean_object* v___f_3849_; lean_object* v___x_3850_; lean_object* v___x_3851_; 
v___f_3849_ = lean_alloc_closure((void*)(l_Array_filterMapM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3849_, 0, v_toPure_3844_);
lean_closure_set(v___f_3849_, 1, v_bs_3847_);
v___x_3850_ = lean_apply_1(v_f_3845_, v_a_3848_);
v___x_3851_ = lean_apply_4(v_toBind_3846_, lean_box(0), lean_box(0), v___x_3850_, v___f_3849_);
return v___x_3851_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg(lean_object* v_inst_3852_, lean_object* v_f_3853_, lean_object* v_as_3854_, lean_object* v_start_3855_, lean_object* v_stop_3856_){
_start:
{
lean_object* v_toApplicative_3857_; lean_object* v_toBind_3858_; lean_object* v_toPure_3859_; lean_object* v___x_3860_; uint8_t v___x_3861_; 
v_toApplicative_3857_ = lean_ctor_get(v_inst_3852_, 0);
v_toBind_3858_ = lean_ctor_get(v_inst_3852_, 1);
v_toPure_3859_ = lean_ctor_get(v_toApplicative_3857_, 1);
v___x_3860_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3861_ = lean_nat_dec_lt(v_start_3855_, v_stop_3856_);
if (v___x_3861_ == 0)
{
lean_object* v___x_3862_; 
lean_inc(v_toPure_3859_);
lean_dec_ref(v_as_3854_);
lean_dec(v_f_3853_);
lean_dec_ref(v_inst_3852_);
v___x_3862_ = lean_apply_2(v_toPure_3859_, lean_box(0), v___x_3860_);
return v___x_3862_;
}
else
{
lean_object* v___f_3863_; lean_object* v___x_3864_; uint8_t v___x_3865_; 
lean_inc(v_toBind_3858_);
lean_inc(v_toPure_3859_);
v___f_3863_ = lean_alloc_closure((void*)(l_Array_filterMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3863_, 0, v_toPure_3859_);
lean_closure_set(v___f_3863_, 1, v_f_3853_);
lean_closure_set(v___f_3863_, 2, v_toBind_3858_);
v___x_3864_ = lean_array_get_size(v_as_3854_);
v___x_3865_ = lean_nat_dec_le(v_stop_3856_, v___x_3864_);
if (v___x_3865_ == 0)
{
uint8_t v___x_3866_; 
v___x_3866_ = lean_nat_dec_lt(v_start_3855_, v___x_3864_);
if (v___x_3866_ == 0)
{
lean_object* v___x_3867_; 
lean_inc(v_toPure_3859_);
lean_dec_ref(v___f_3863_);
lean_dec_ref(v_as_3854_);
lean_dec_ref(v_inst_3852_);
v___x_3867_ = lean_apply_2(v_toPure_3859_, lean_box(0), v___x_3860_);
return v___x_3867_;
}
else
{
size_t v___x_3868_; size_t v___x_3869_; lean_object* v___x_3870_; 
v___x_3868_ = lean_usize_of_nat(v_start_3855_);
v___x_3869_ = lean_usize_of_nat(v___x_3864_);
v___x_3870_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3852_, v___f_3863_, v_as_3854_, v___x_3868_, v___x_3869_, v___x_3860_);
return v___x_3870_;
}
}
else
{
size_t v___x_3871_; size_t v___x_3872_; lean_object* v___x_3873_; 
v___x_3871_ = lean_usize_of_nat(v_start_3855_);
v___x_3872_ = lean_usize_of_nat(v_stop_3856_);
v___x_3873_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3852_, v___f_3863_, v_as_3854_, v___x_3871_, v___x_3872_, v___x_3860_);
return v___x_3873_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___boxed(lean_object* v_inst_3874_, lean_object* v_f_3875_, lean_object* v_as_3876_, lean_object* v_start_3877_, lean_object* v_stop_3878_){
_start:
{
lean_object* v_res_3879_; 
v_res_3879_ = l_Array_filterMapM___redArg(v_inst_3874_, v_f_3875_, v_as_3876_, v_start_3877_, v_stop_3878_);
lean_dec(v_stop_3878_);
lean_dec(v_start_3877_);
return v_res_3879_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM(lean_object* v_00_u03b1_3880_, lean_object* v_m_3881_, lean_object* v_00_u03b2_3882_, lean_object* v_inst_3883_, lean_object* v_f_3884_, lean_object* v_as_3885_, lean_object* v_start_3886_, lean_object* v_stop_3887_){
_start:
{
lean_object* v___x_3888_; 
v___x_3888_ = l_Array_filterMapM___redArg(v_inst_3883_, v_f_3884_, v_as_3885_, v_start_3886_, v_stop_3887_);
return v___x_3888_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___boxed(lean_object* v_00_u03b1_3889_, lean_object* v_m_3890_, lean_object* v_00_u03b2_3891_, lean_object* v_inst_3892_, lean_object* v_f_3893_, lean_object* v_as_3894_, lean_object* v_start_3895_, lean_object* v_stop_3896_){
_start:
{
lean_object* v_res_3897_; 
v_res_3897_ = l_Array_filterMapM(v_00_u03b1_3889_, v_m_3890_, v_00_u03b2_3891_, v_inst_3892_, v_f_3893_, v_as_3894_, v_start_3895_, v_stop_3896_);
lean_dec(v_stop_3896_);
lean_dec(v_start_3895_);
return v_res_3897_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___redArg(lean_object* v_f_3898_, lean_object* v_as_3899_, lean_object* v_start_3900_, lean_object* v_stop_3901_){
_start:
{
lean_object* v___f_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; 
v___f_3902_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3902_, 0, v_f_3898_);
v___x_3903_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3904_ = l_Array_filterMapM___redArg(v___x_3903_, v___f_3902_, v_as_3899_, v_start_3900_, v_stop_3901_);
return v___x_3904_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___redArg___boxed(lean_object* v_f_3905_, lean_object* v_as_3906_, lean_object* v_start_3907_, lean_object* v_stop_3908_){
_start:
{
lean_object* v_res_3909_; 
v_res_3909_ = l_Array_filterMap___redArg(v_f_3905_, v_as_3906_, v_start_3907_, v_stop_3908_);
lean_dec(v_stop_3908_);
lean_dec(v_start_3907_);
return v_res_3909_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap(lean_object* v_00_u03b1_3910_, lean_object* v_00_u03b2_3911_, lean_object* v_f_3912_, lean_object* v_as_3913_, lean_object* v_start_3914_, lean_object* v_stop_3915_){
_start:
{
lean_object* v___f_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; 
v___f_3916_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3916_, 0, v_f_3912_);
v___x_3917_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3918_ = l_Array_filterMapM___redArg(v___x_3917_, v___f_3916_, v_as_3913_, v_start_3914_, v_stop_3915_);
return v___x_3918_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___boxed(lean_object* v_00_u03b1_3919_, lean_object* v_00_u03b2_3920_, lean_object* v_f_3921_, lean_object* v_as_3922_, lean_object* v_start_3923_, lean_object* v_stop_3924_){
_start:
{
lean_object* v_res_3925_; 
v_res_3925_ = l_Array_filterMap(v_00_u03b1_3919_, v_00_u03b2_3920_, v_f_3921_, v_as_3922_, v_start_3923_, v_stop_3924_);
lean_dec(v_stop_3924_);
lean_dec(v_start_3923_);
return v_res_3925_;
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg___lam__0(lean_object* v_lt_3926_, lean_object* v_x1_3927_, lean_object* v_x2_3928_){
_start:
{
lean_object* v___x_3929_; uint8_t v___x_3930_; 
lean_inc(v_x2_3928_);
lean_inc(v_x1_3927_);
v___x_3929_ = lean_apply_2(v_lt_3926_, v_x1_3927_, v_x2_3928_);
v___x_3930_ = lean_unbox(v___x_3929_);
if (v___x_3930_ == 0)
{
lean_dec(v_x2_3928_);
return v_x1_3927_;
}
else
{
lean_dec(v_x1_3927_);
return v_x2_3928_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg(lean_object* v_as_3931_, lean_object* v_lt_3932_){
_start:
{
lean_object* v___x_3933_; lean_object* v___x_3934_; uint8_t v___x_3935_; 
v___x_3933_ = lean_unsigned_to_nat(0u);
v___x_3934_ = lean_array_get_size(v_as_3931_);
v___x_3935_ = lean_nat_dec_lt(v___x_3933_, v___x_3934_);
if (v___x_3935_ == 0)
{
lean_object* v___x_3936_; 
lean_dec_ref(v_lt_3932_);
lean_dec_ref(v_as_3931_);
v___x_3936_ = lean_box(0);
return v___x_3936_;
}
else
{
lean_object* v_a0_3937_; lean_object* v___x_3938_; lean_object* v___x_3939_; uint8_t v___x_3940_; 
v_a0_3937_ = lean_array_fget(v_as_3931_, v___x_3933_);
v___x_3938_ = lean_unsigned_to_nat(1u);
v___x_3939_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3940_ = lean_nat_dec_lt(v___x_3938_, v___x_3934_);
if (v___x_3940_ == 0)
{
lean_object* v___x_3941_; 
lean_dec_ref(v_lt_3932_);
lean_dec_ref(v_as_3931_);
v___x_3941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3941_, 0, v_a0_3937_);
return v___x_3941_;
}
else
{
lean_object* v___f_3942_; size_t v___x_3943_; size_t v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; 
v___f_3942_ = lean_alloc_closure((void*)(l_Array_getMax_x3f___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3942_, 0, v_lt_3932_);
v___x_3943_ = ((size_t)1ULL);
v___x_3944_ = lean_usize_of_nat(v___x_3934_);
v___x_3945_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3939_, v___f_3942_, v_as_3931_, v___x_3943_, v___x_3944_, v_a0_3937_);
v___x_3946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3946_, 0, v___x_3945_);
return v___x_3946_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f(lean_object* v_00_u03b1_3947_, lean_object* v_as_3948_, lean_object* v_lt_3949_){
_start:
{
lean_object* v___x_3950_; 
v___x_3950_ = l_Array_getMax_x3f___redArg(v_as_3948_, v_lt_3949_);
return v___x_3950_;
}
}
LEAN_EXPORT lean_object* l_Array_partition___redArg___lam__0(lean_object* v_p_3951_, lean_object* v_a_3952_, lean_object* v_x_3953_, lean_object* v___y_3954_){
_start:
{
lean_object* v_fst_3955_; lean_object* v_snd_3956_; lean_object* v___x_3958_; uint8_t v_isShared_3959_; uint8_t v_isSharedCheck_3972_; 
v_fst_3955_ = lean_ctor_get(v___y_3954_, 0);
v_snd_3956_ = lean_ctor_get(v___y_3954_, 1);
v_isSharedCheck_3972_ = !lean_is_exclusive(v___y_3954_);
if (v_isSharedCheck_3972_ == 0)
{
v___x_3958_ = v___y_3954_;
v_isShared_3959_ = v_isSharedCheck_3972_;
goto v_resetjp_3957_;
}
else
{
lean_inc(v_snd_3956_);
lean_inc(v_fst_3955_);
lean_dec(v___y_3954_);
v___x_3958_ = lean_box(0);
v_isShared_3959_ = v_isSharedCheck_3972_;
goto v_resetjp_3957_;
}
v_resetjp_3957_:
{
lean_object* v___x_3960_; uint8_t v___x_3961_; 
lean_inc(v_a_3952_);
v___x_3960_ = lean_apply_1(v_p_3951_, v_a_3952_);
v___x_3961_ = lean_unbox(v___x_3960_);
if (v___x_3961_ == 0)
{
lean_object* v___x_3962_; lean_object* v___x_3964_; 
v___x_3962_ = lean_array_push(v_snd_3956_, v_a_3952_);
if (v_isShared_3959_ == 0)
{
lean_ctor_set(v___x_3958_, 1, v___x_3962_);
v___x_3964_ = v___x_3958_;
goto v_reusejp_3963_;
}
else
{
lean_object* v_reuseFailAlloc_3966_; 
v_reuseFailAlloc_3966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3966_, 0, v_fst_3955_);
lean_ctor_set(v_reuseFailAlloc_3966_, 1, v___x_3962_);
v___x_3964_ = v_reuseFailAlloc_3966_;
goto v_reusejp_3963_;
}
v_reusejp_3963_:
{
lean_object* v___x_3965_; 
v___x_3965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3965_, 0, v___x_3964_);
return v___x_3965_;
}
}
else
{
lean_object* v___x_3967_; lean_object* v___x_3969_; 
v___x_3967_ = lean_array_push(v_fst_3955_, v_a_3952_);
if (v_isShared_3959_ == 0)
{
lean_ctor_set(v___x_3958_, 0, v___x_3967_);
v___x_3969_ = v___x_3958_;
goto v_reusejp_3968_;
}
else
{
lean_object* v_reuseFailAlloc_3971_; 
v_reuseFailAlloc_3971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3971_, 0, v___x_3967_);
lean_ctor_set(v_reuseFailAlloc_3971_, 1, v_snd_3956_);
v___x_3969_ = v_reuseFailAlloc_3971_;
goto v_reusejp_3968_;
}
v_reusejp_3968_:
{
lean_object* v___x_3970_; 
v___x_3970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3970_, 0, v___x_3969_);
return v___x_3970_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_partition___redArg(lean_object* v_p_3975_, lean_object* v_as_3976_){
_start:
{
lean_object* v___f_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; size_t v_sz_3980_; size_t v___x_3981_; lean_object* v___x_3982_; lean_object* v_fst_3983_; lean_object* v_snd_3984_; lean_object* v___x_3986_; uint8_t v_isShared_3987_; uint8_t v_isSharedCheck_3991_; 
v___f_3977_ = lean_alloc_closure((void*)(l_Array_partition___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3977_, 0, v_p_3975_);
v___x_3978_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3979_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v_sz_3980_ = lean_array_size(v_as_3976_);
v___x_3981_ = ((size_t)0ULL);
v___x_3982_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_3978_, v_as_3976_, v___f_3977_, v_sz_3980_, v___x_3981_, v___x_3979_);
v_fst_3983_ = lean_ctor_get(v___x_3982_, 0);
v_snd_3984_ = lean_ctor_get(v___x_3982_, 1);
v_isSharedCheck_3991_ = !lean_is_exclusive(v___x_3982_);
if (v_isSharedCheck_3991_ == 0)
{
v___x_3986_ = v___x_3982_;
v_isShared_3987_ = v_isSharedCheck_3991_;
goto v_resetjp_3985_;
}
else
{
lean_inc(v_snd_3984_);
lean_inc(v_fst_3983_);
lean_dec(v___x_3982_);
v___x_3986_ = lean_box(0);
v_isShared_3987_ = v_isSharedCheck_3991_;
goto v_resetjp_3985_;
}
v_resetjp_3985_:
{
lean_object* v___x_3989_; 
if (v_isShared_3987_ == 0)
{
v___x_3989_ = v___x_3986_;
goto v_reusejp_3988_;
}
else
{
lean_object* v_reuseFailAlloc_3990_; 
v_reuseFailAlloc_3990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3990_, 0, v_fst_3983_);
lean_ctor_set(v_reuseFailAlloc_3990_, 1, v_snd_3984_);
v___x_3989_ = v_reuseFailAlloc_3990_;
goto v_reusejp_3988_;
}
v_reusejp_3988_:
{
return v___x_3989_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_partition(lean_object* v_00_u03b1_3992_, lean_object* v_p_3993_, lean_object* v_as_3994_){
_start:
{
lean_object* v___f_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; size_t v_sz_3998_; size_t v___x_3999_; lean_object* v___x_4000_; lean_object* v_fst_4001_; lean_object* v_snd_4002_; lean_object* v___x_4004_; uint8_t v_isShared_4005_; uint8_t v_isSharedCheck_4009_; 
v___f_3995_ = lean_alloc_closure((void*)(l_Array_partition___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3995_, 0, v_p_3993_);
v___x_3996_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3997_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v_sz_3998_ = lean_array_size(v_as_3994_);
v___x_3999_ = ((size_t)0ULL);
v___x_4000_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_3996_, v_as_3994_, v___f_3995_, v_sz_3998_, v___x_3999_, v___x_3997_);
v_fst_4001_ = lean_ctor_get(v___x_4000_, 0);
v_snd_4002_ = lean_ctor_get(v___x_4000_, 1);
v_isSharedCheck_4009_ = !lean_is_exclusive(v___x_4000_);
if (v_isSharedCheck_4009_ == 0)
{
v___x_4004_ = v___x_4000_;
v_isShared_4005_ = v_isSharedCheck_4009_;
goto v_resetjp_4003_;
}
else
{
lean_inc(v_snd_4002_);
lean_inc(v_fst_4001_);
lean_dec(v___x_4000_);
v___x_4004_ = lean_box(0);
v_isShared_4005_ = v_isSharedCheck_4009_;
goto v_resetjp_4003_;
}
v_resetjp_4003_:
{
lean_object* v___x_4007_; 
if (v_isShared_4005_ == 0)
{
v___x_4007_ = v___x_4004_;
goto v_reusejp_4006_;
}
else
{
lean_object* v_reuseFailAlloc_4008_; 
v_reuseFailAlloc_4008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4008_, 0, v_fst_4001_);
lean_ctor_set(v_reuseFailAlloc_4008_, 1, v_snd_4002_);
v___x_4007_ = v_reuseFailAlloc_4008_;
goto v_reusejp_4006_;
}
v_reusejp_4006_:
{
return v___x_4007_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_popWhile___redArg(lean_object* v_p_4010_, lean_object* v_as_4011_){
_start:
{
lean_object* v___x_4012_; lean_object* v___x_4013_; uint8_t v___x_4014_; 
v___x_4012_ = lean_unsigned_to_nat(0u);
v___x_4013_ = lean_array_get_size(v_as_4011_);
v___x_4014_ = lean_nat_dec_lt(v___x_4012_, v___x_4013_);
if (v___x_4014_ == 0)
{
lean_dec_ref(v_p_4010_);
return v_as_4011_;
}
else
{
lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; uint8_t v___x_4019_; 
v___x_4015_ = lean_unsigned_to_nat(1u);
v___x_4016_ = lean_nat_sub(v___x_4013_, v___x_4015_);
v___x_4017_ = lean_array_fget_borrowed(v_as_4011_, v___x_4016_);
lean_dec(v___x_4016_);
lean_inc_ref(v_p_4010_);
lean_inc(v___x_4017_);
v___x_4018_ = lean_apply_1(v_p_4010_, v___x_4017_);
v___x_4019_ = lean_unbox(v___x_4018_);
if (v___x_4019_ == 0)
{
lean_dec_ref(v_p_4010_);
return v_as_4011_;
}
else
{
lean_object* v___x_4020_; 
v___x_4020_ = lean_array_pop(v_as_4011_);
v_as_4011_ = v___x_4020_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_popWhile(lean_object* v_00_u03b1_4022_, lean_object* v_p_4023_, lean_object* v_as_4024_){
_start:
{
lean_object* v___x_4025_; 
v___x_4025_ = l_Array_popWhile___redArg(v_p_4023_, v_as_4024_);
return v___x_4025_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(lean_object* v_p_4026_, lean_object* v_as_4027_, lean_object* v_i_4028_, lean_object* v_acc_4029_){
_start:
{
lean_object* v___x_4030_; uint8_t v___x_4031_; 
v___x_4030_ = lean_array_get_size(v_as_4027_);
v___x_4031_ = lean_nat_dec_lt(v_i_4028_, v___x_4030_);
if (v___x_4031_ == 0)
{
lean_dec(v_i_4028_);
lean_dec_ref(v_p_4026_);
return v_acc_4029_;
}
else
{
lean_object* v_a_4032_; lean_object* v___x_4033_; uint8_t v___x_4034_; 
v_a_4032_ = lean_array_fget_borrowed(v_as_4027_, v_i_4028_);
lean_inc_ref(v_p_4026_);
lean_inc(v_a_4032_);
v___x_4033_ = lean_apply_1(v_p_4026_, v_a_4032_);
v___x_4034_ = lean_unbox(v___x_4033_);
if (v___x_4034_ == 0)
{
lean_dec(v_i_4028_);
lean_dec_ref(v_p_4026_);
return v_acc_4029_;
}
else
{
lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; 
v___x_4035_ = lean_unsigned_to_nat(1u);
v___x_4036_ = lean_nat_add(v_i_4028_, v___x_4035_);
lean_dec(v_i_4028_);
lean_inc(v_a_4032_);
v___x_4037_ = lean_array_push(v_acc_4029_, v_a_4032_);
v_i_4028_ = v___x_4036_;
v_acc_4029_ = v___x_4037_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg___boxed(lean_object* v_p_4039_, lean_object* v_as_4040_, lean_object* v_i_4041_, lean_object* v_acc_4042_){
_start:
{
lean_object* v_res_4043_; 
v_res_4043_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4039_, v_as_4040_, v_i_4041_, v_acc_4042_);
lean_dec_ref(v_as_4040_);
return v_res_4043_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go(lean_object* v_00_u03b1_4044_, lean_object* v_p_4045_, lean_object* v_as_4046_, lean_object* v_i_4047_, lean_object* v_acc_4048_){
_start:
{
lean_object* v___x_4049_; 
v___x_4049_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4045_, v_as_4046_, v_i_4047_, v_acc_4048_);
return v___x_4049_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___boxed(lean_object* v_00_u03b1_4050_, lean_object* v_p_4051_, lean_object* v_as_4052_, lean_object* v_i_4053_, lean_object* v_acc_4054_){
_start:
{
lean_object* v_res_4055_; 
v_res_4055_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go(v_00_u03b1_4050_, v_p_4051_, v_as_4052_, v_i_4053_, v_acc_4054_);
lean_dec_ref(v_as_4052_);
return v_res_4055_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg(lean_object* v_p_4056_, lean_object* v_as_4057_){
_start:
{
lean_object* v___x_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; 
v___x_4058_ = lean_unsigned_to_nat(0u);
v___x_4059_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4060_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4056_, v_as_4057_, v___x_4058_, v___x_4059_);
return v___x_4060_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg___boxed(lean_object* v_p_4061_, lean_object* v_as_4062_){
_start:
{
lean_object* v_res_4063_; 
v_res_4063_ = l_Array_takeWhile___redArg(v_p_4061_, v_as_4062_);
lean_dec_ref(v_as_4062_);
return v_res_4063_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile(lean_object* v_00_u03b1_4064_, lean_object* v_p_4065_, lean_object* v_as_4066_){
_start:
{
lean_object* v___x_4067_; 
v___x_4067_ = l_Array_takeWhile___redArg(v_p_4065_, v_as_4066_);
return v___x_4067_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___boxed(lean_object* v_00_u03b1_4068_, lean_object* v_p_4069_, lean_object* v_as_4070_){
_start:
{
lean_object* v_res_4071_; 
v_res_4071_ = l_Array_takeWhile(v_00_u03b1_4068_, v_p_4069_, v_as_4070_);
lean_dec_ref(v_as_4070_);
return v_res_4071_;
}
}
static lean_object* _init_l_Array_eraseIdx___auto__1(void){
_start:
{
lean_object* v___x_4072_; 
v___x_4072_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_4072_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx___redArg(lean_object* v_xs_4073_, lean_object* v_i_4074_){
_start:
{
lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; uint8_t v___x_4078_; 
v___x_4075_ = lean_unsigned_to_nat(1u);
v___x_4076_ = lean_nat_add(v_i_4074_, v___x_4075_);
v___x_4077_ = lean_array_get_size(v_xs_4073_);
v___x_4078_ = lean_nat_dec_lt(v___x_4076_, v___x_4077_);
if (v___x_4078_ == 0)
{
lean_object* v___x_4079_; 
lean_dec(v___x_4076_);
lean_dec(v_i_4074_);
v___x_4079_ = lean_array_pop(v_xs_4073_);
return v___x_4079_;
}
else
{
lean_object* v_xs_x27_4080_; 
v_xs_x27_4080_ = lean_array_fswap(v_xs_4073_, v___x_4076_, v_i_4074_);
lean_dec(v_i_4074_);
v_xs_4073_ = v_xs_x27_4080_;
v_i_4074_ = v___x_4076_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx(lean_object* v_00_u03b1_4082_, lean_object* v_xs_4083_, lean_object* v_i_4084_, lean_object* v_h_4085_){
_start:
{
lean_object* v___x_4086_; 
v___x_4086_ = l_Array_eraseIdx___redArg(v_xs_4083_, v_i_4084_);
return v___x_4086_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds___redArg(lean_object* v_xs_4087_, lean_object* v_i_4088_){
_start:
{
lean_object* v___x_4089_; uint8_t v___x_4090_; 
v___x_4089_ = lean_array_get_size(v_xs_4087_);
v___x_4090_ = lean_nat_dec_lt(v_i_4088_, v___x_4089_);
if (v___x_4090_ == 0)
{
lean_dec(v_i_4088_);
return v_xs_4087_;
}
else
{
lean_object* v___x_4091_; 
v___x_4091_ = l_Array_eraseIdx___redArg(v_xs_4087_, v_i_4088_);
return v___x_4091_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds(lean_object* v_00_u03b1_4092_, lean_object* v_xs_4093_, lean_object* v_i_4094_){
_start:
{
lean_object* v___x_4095_; 
v___x_4095_ = l_Array_eraseIdxIfInBounds___redArg(v_xs_4093_, v_i_4094_);
return v___x_4095_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(lean_object* v_msg_4096_){
_start:
{
lean_object* v___x_4097_; lean_object* v___x_4098_; 
v___x_4097_ = lean_obj_once(&l_Array_instInhabited___closed__0, &l_Array_instInhabited___closed__0_once, _init_l_Array_instInhabited___closed__0);
v___x_4098_ = lean_panic_fn_borrowed(v___x_4097_, v_msg_4096_);
return v___x_4098_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0(lean_object* v_00_u03b1_4099_, lean_object* v_msg_4100_){
_start:
{
lean_object* v___x_4101_; 
v___x_4101_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v_msg_4100_);
return v___x_4101_;
}
}
static lean_object* _init_l_Array_eraseIdx_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_4104_; lean_object* v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4107_; lean_object* v___x_4108_; lean_object* v___x_4109_; 
v___x_4104_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__1));
v___x_4105_ = lean_unsigned_to_nat(47u);
v___x_4106_ = lean_unsigned_to_nat(1879u);
v___x_4107_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__0));
v___x_4108_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_4109_ = l_mkPanicMessageWithDecl(v___x_4108_, v___x_4107_, v___x_4106_, v___x_4105_, v___x_4104_);
return v___x_4109_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21___redArg(lean_object* v_xs_4110_, lean_object* v_i_4111_){
_start:
{
lean_object* v___x_4112_; uint8_t v___x_4113_; 
v___x_4112_ = lean_array_get_size(v_xs_4110_);
v___x_4113_ = lean_nat_dec_lt(v_i_4111_, v___x_4112_);
if (v___x_4113_ == 0)
{
lean_object* v___x_4114_; lean_object* v___x_4115_; 
lean_dec(v_i_4111_);
lean_dec_ref(v_xs_4110_);
v___x_4114_ = lean_obj_once(&l_Array_eraseIdx_x21___redArg___closed__2, &l_Array_eraseIdx_x21___redArg___closed__2_once, _init_l_Array_eraseIdx_x21___redArg___closed__2);
v___x_4115_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v___x_4114_);
return v___x_4115_;
}
else
{
lean_object* v___x_4116_; 
v___x_4116_ = l_Array_eraseIdx___redArg(v_xs_4110_, v_i_4111_);
return v___x_4116_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21(lean_object* v_00_u03b1_4117_, lean_object* v_xs_4118_, lean_object* v_i_4119_){
_start:
{
lean_object* v___x_4120_; 
v___x_4120_ = l_Array_eraseIdx_x21___redArg(v_xs_4118_, v_i_4119_);
return v___x_4120_;
}
}
LEAN_EXPORT lean_object* l_Array_erase___redArg(lean_object* v_inst_4121_, lean_object* v_as_4122_, lean_object* v_a_4123_){
_start:
{
lean_object* v___x_4124_; 
v___x_4124_ = l_Array_finIdxOf_x3f___redArg(v_inst_4121_, v_as_4122_, v_a_4123_);
if (lean_obj_tag(v___x_4124_) == 0)
{
return v_as_4122_;
}
else
{
lean_object* v_val_4125_; lean_object* v___x_4126_; 
v_val_4125_ = lean_ctor_get(v___x_4124_, 0);
lean_inc(v_val_4125_);
lean_dec_ref_known(v___x_4124_, 1);
v___x_4126_ = l_Array_eraseIdx___redArg(v_as_4122_, v_val_4125_);
return v___x_4126_;
}
}
}
LEAN_EXPORT lean_object* l_Array_erase(lean_object* v_00_u03b1_4127_, lean_object* v_inst_4128_, lean_object* v_as_4129_, lean_object* v_a_4130_){
_start:
{
lean_object* v___x_4131_; 
v___x_4131_ = l_Array_erase___redArg(v_inst_4128_, v_as_4129_, v_a_4130_);
return v___x_4131_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseP___redArg(lean_object* v_as_4132_, lean_object* v_p_4133_){
_start:
{
lean_object* v___x_4134_; lean_object* v___x_4135_; 
v___x_4134_ = lean_unsigned_to_nat(0u);
v___x_4135_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_4133_, v_as_4132_, v___x_4134_);
if (lean_obj_tag(v___x_4135_) == 0)
{
return v_as_4132_;
}
else
{
lean_object* v_val_4136_; lean_object* v___x_4137_; 
v_val_4136_ = lean_ctor_get(v___x_4135_, 0);
lean_inc(v_val_4136_);
lean_dec_ref_known(v___x_4135_, 1);
v___x_4137_ = l_Array_eraseIdx___redArg(v_as_4132_, v_val_4136_);
return v___x_4137_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseP(lean_object* v_00_u03b1_4138_, lean_object* v_as_4139_, lean_object* v_p_4140_){
_start:
{
lean_object* v___x_4141_; 
v___x_4141_ = l_Array_eraseP___redArg(v_as_4139_, v_p_4140_);
return v___x_4141_;
}
}
static lean_object* _init_l_Array_insertIdx___auto__1(void){
_start:
{
lean_object* v___x_4142_; 
v___x_4142_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_4142_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(lean_object* v_i_4143_, lean_object* v_as_4144_, lean_object* v_j_4145_){
_start:
{
uint8_t v___x_4146_; 
v___x_4146_ = lean_nat_dec_lt(v_i_4143_, v_j_4145_);
if (v___x_4146_ == 0)
{
lean_dec(v_j_4145_);
return v_as_4144_;
}
else
{
lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v_as_4149_; 
v___x_4147_ = lean_unsigned_to_nat(1u);
v___x_4148_ = lean_nat_sub(v_j_4145_, v___x_4147_);
v_as_4149_ = lean_array_fswap(v_as_4144_, v___x_4148_, v_j_4145_);
lean_dec(v_j_4145_);
v_as_4144_ = v_as_4149_;
v_j_4145_ = v___x_4148_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg___boxed(lean_object* v_i_4151_, lean_object* v_as_4152_, lean_object* v_j_4153_){
_start:
{
lean_object* v_res_4154_; 
v_res_4154_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4151_, v_as_4152_, v_j_4153_);
lean_dec(v_i_4151_);
return v_res_4154_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_object* v_00_u03b1_4155_, lean_object* v_i_4156_, lean_object* v_as_4157_, lean_object* v_j_4158_){
_start:
{
lean_object* v___x_4159_; 
v___x_4159_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4156_, v_as_4157_, v_j_4158_);
return v___x_4159_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___boxed(lean_object* v_00_u03b1_4160_, lean_object* v_i_4161_, lean_object* v_as_4162_, lean_object* v_j_4163_){
_start:
{
lean_object* v_res_4164_; 
v_res_4164_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(v_00_u03b1_4160_, v_i_4161_, v_as_4162_, v_j_4163_);
lean_dec(v_i_4161_);
return v_res_4164_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg(lean_object* v_as_4165_, lean_object* v_i_4166_, lean_object* v_a_4167_){
_start:
{
lean_object* v_j_4168_; lean_object* v_as_4169_; lean_object* v___x_4170_; 
v_j_4168_ = lean_array_get_size(v_as_4165_);
v_as_4169_ = lean_array_push(v_as_4165_, v_a_4167_);
v___x_4170_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4166_, v_as_4169_, v_j_4168_);
return v___x_4170_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg___boxed(lean_object* v_as_4171_, lean_object* v_i_4172_, lean_object* v_a_4173_){
_start:
{
lean_object* v_res_4174_; 
v_res_4174_ = l_Array_insertIdx___redArg(v_as_4171_, v_i_4172_, v_a_4173_);
lean_dec(v_i_4172_);
return v_res_4174_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx(lean_object* v_00_u03b1_4175_, lean_object* v_as_4176_, lean_object* v_i_4177_, lean_object* v_a_4178_, lean_object* v_x_4179_){
_start:
{
lean_object* v_j_4180_; lean_object* v_as_4181_; lean_object* v___x_4182_; 
v_j_4180_ = lean_array_get_size(v_as_4176_);
v_as_4181_ = lean_array_push(v_as_4176_, v_a_4178_);
v___x_4182_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4177_, v_as_4181_, v_j_4180_);
return v___x_4182_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___boxed(lean_object* v_00_u03b1_4183_, lean_object* v_as_4184_, lean_object* v_i_4185_, lean_object* v_a_4186_, lean_object* v_x_4187_){
_start:
{
lean_object* v_res_4188_; 
v_res_4188_ = l_Array_insertIdx(v_00_u03b1_4183_, v_as_4184_, v_i_4185_, v_a_4186_, v_x_4187_);
lean_dec(v_i_4185_);
return v_res_4188_;
}
}
static lean_object* _init_l_Array_insertIdx_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; 
v___x_4190_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__1));
v___x_4191_ = lean_unsigned_to_nat(7u);
v___x_4192_ = lean_unsigned_to_nat(1961u);
v___x_4193_ = ((lean_object*)(l_Array_insertIdx_x21___redArg___closed__0));
v___x_4194_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_4195_ = l_mkPanicMessageWithDecl(v___x_4194_, v___x_4193_, v___x_4192_, v___x_4191_, v___x_4190_);
return v___x_4195_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg(lean_object* v_as_4196_, lean_object* v_i_4197_, lean_object* v_a_4198_){
_start:
{
lean_object* v___x_4199_; uint8_t v___x_4200_; 
v___x_4199_ = lean_array_get_size(v_as_4196_);
v___x_4200_ = lean_nat_dec_le(v_i_4197_, v___x_4199_);
if (v___x_4200_ == 0)
{
lean_object* v___x_4201_; lean_object* v___x_4202_; 
lean_dec(v_a_4198_);
lean_dec_ref(v_as_4196_);
v___x_4201_ = lean_obj_once(&l_Array_insertIdx_x21___redArg___closed__1, &l_Array_insertIdx_x21___redArg___closed__1_once, _init_l_Array_insertIdx_x21___redArg___closed__1);
v___x_4202_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v___x_4201_);
return v___x_4202_;
}
else
{
lean_object* v_as_4203_; lean_object* v___x_4204_; 
v_as_4203_ = lean_array_push(v_as_4196_, v_a_4198_);
v___x_4204_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4197_, v_as_4203_, v___x_4199_);
return v___x_4204_;
}
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg___boxed(lean_object* v_as_4205_, lean_object* v_i_4206_, lean_object* v_a_4207_){
_start:
{
lean_object* v_res_4208_; 
v_res_4208_ = l_Array_insertIdx_x21___redArg(v_as_4205_, v_i_4206_, v_a_4207_);
lean_dec(v_i_4206_);
return v_res_4208_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21(lean_object* v_00_u03b1_4209_, lean_object* v_as_4210_, lean_object* v_i_4211_, lean_object* v_a_4212_){
_start:
{
lean_object* v___x_4213_; 
v___x_4213_ = l_Array_insertIdx_x21___redArg(v_as_4210_, v_i_4211_, v_a_4212_);
return v___x_4213_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___boxed(lean_object* v_00_u03b1_4214_, lean_object* v_as_4215_, lean_object* v_i_4216_, lean_object* v_a_4217_){
_start:
{
lean_object* v_res_4218_; 
v_res_4218_ = l_Array_insertIdx_x21(v_00_u03b1_4214_, v_as_4215_, v_i_4216_, v_a_4217_);
lean_dec(v_i_4216_);
return v_res_4218_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg(lean_object* v_as_4219_, lean_object* v_i_4220_, lean_object* v_a_4221_){
_start:
{
lean_object* v___x_4222_; uint8_t v___x_4223_; 
v___x_4222_ = lean_array_get_size(v_as_4219_);
v___x_4223_ = lean_nat_dec_le(v_i_4220_, v___x_4222_);
if (v___x_4223_ == 0)
{
lean_dec(v_a_4221_);
return v_as_4219_;
}
else
{
lean_object* v_as_4224_; lean_object* v___x_4225_; 
v_as_4224_ = lean_array_push(v_as_4219_, v_a_4221_);
v___x_4225_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4220_, v_as_4224_, v___x_4222_);
return v___x_4225_;
}
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg___boxed(lean_object* v_as_4226_, lean_object* v_i_4227_, lean_object* v_a_4228_){
_start:
{
lean_object* v_res_4229_; 
v_res_4229_ = l_Array_insertIdxIfInBounds___redArg(v_as_4226_, v_i_4227_, v_a_4228_);
lean_dec(v_i_4227_);
return v_res_4229_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds(lean_object* v_00_u03b1_4230_, lean_object* v_as_4231_, lean_object* v_i_4232_, lean_object* v_a_4233_){
_start:
{
lean_object* v___x_4234_; 
v___x_4234_ = l_Array_insertIdxIfInBounds___redArg(v_as_4231_, v_i_4232_, v_a_4233_);
return v___x_4234_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___boxed(lean_object* v_00_u03b1_4235_, lean_object* v_as_4236_, lean_object* v_i_4237_, lean_object* v_a_4238_){
_start:
{
lean_object* v_res_4239_; 
v_res_4239_ = l_Array_insertIdxIfInBounds(v_00_u03b1_4235_, v_as_4236_, v_i_4237_, v_a_4238_);
lean_dec(v_i_4237_);
return v_res_4239_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux___redArg(lean_object* v_inst_4240_, lean_object* v_as_4241_, lean_object* v_bs_4242_, lean_object* v_i_4243_){
_start:
{
lean_object* v___x_4244_; uint8_t v___x_4245_; 
v___x_4244_ = lean_array_get_size(v_as_4241_);
v___x_4245_ = lean_nat_dec_lt(v_i_4243_, v___x_4244_);
if (v___x_4245_ == 0)
{
uint8_t v___x_4246_; 
lean_dec(v_i_4243_);
lean_dec_ref(v_inst_4240_);
v___x_4246_ = 1;
return v___x_4246_;
}
else
{
lean_object* v_a_4247_; lean_object* v_b_4248_; lean_object* v___x_4249_; uint8_t v___x_4250_; 
v_a_4247_ = lean_array_fget_borrowed(v_as_4241_, v_i_4243_);
v_b_4248_ = lean_array_fget_borrowed(v_bs_4242_, v_i_4243_);
lean_inc_ref(v_inst_4240_);
lean_inc(v_b_4248_);
lean_inc(v_a_4247_);
v___x_4249_ = lean_apply_2(v_inst_4240_, v_a_4247_, v_b_4248_);
v___x_4250_ = lean_unbox(v___x_4249_);
if (v___x_4250_ == 0)
{
uint8_t v___x_4251_; 
lean_dec(v_i_4243_);
lean_dec_ref(v_inst_4240_);
v___x_4251_ = lean_unbox(v___x_4249_);
return v___x_4251_;
}
else
{
lean_object* v___x_4252_; lean_object* v___x_4253_; 
v___x_4252_ = lean_unsigned_to_nat(1u);
v___x_4253_ = lean_nat_add(v_i_4243_, v___x_4252_);
lean_dec(v_i_4243_);
v_i_4243_ = v___x_4253_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___redArg___boxed(lean_object* v_inst_4255_, lean_object* v_as_4256_, lean_object* v_bs_4257_, lean_object* v_i_4258_){
_start:
{
uint8_t v_res_4259_; lean_object* v_r_4260_; 
v_res_4259_ = l_Array_isPrefixOfAux___redArg(v_inst_4255_, v_as_4256_, v_bs_4257_, v_i_4258_);
lean_dec_ref(v_bs_4257_);
lean_dec_ref(v_as_4256_);
v_r_4260_ = lean_box(v_res_4259_);
return v_r_4260_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux(lean_object* v_00_u03b1_4261_, lean_object* v_inst_4262_, lean_object* v_as_4263_, lean_object* v_bs_4264_, lean_object* v_hle_4265_, lean_object* v_i_4266_){
_start:
{
uint8_t v___x_4267_; 
v___x_4267_ = l_Array_isPrefixOfAux___redArg(v_inst_4262_, v_as_4263_, v_bs_4264_, v_i_4266_);
return v___x_4267_;
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___boxed(lean_object* v_00_u03b1_4268_, lean_object* v_inst_4269_, lean_object* v_as_4270_, lean_object* v_bs_4271_, lean_object* v_hle_4272_, lean_object* v_i_4273_){
_start:
{
uint8_t v_res_4274_; lean_object* v_r_4275_; 
v_res_4274_ = l_Array_isPrefixOfAux(v_00_u03b1_4268_, v_inst_4269_, v_as_4270_, v_bs_4271_, v_hle_4272_, v_i_4273_);
lean_dec_ref(v_bs_4271_);
lean_dec_ref(v_as_4270_);
v_r_4275_ = lean_box(v_res_4274_);
return v_r_4275_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOf___redArg(lean_object* v_inst_4276_, lean_object* v_as_4277_, lean_object* v_bs_4278_){
_start:
{
lean_object* v___x_4279_; lean_object* v___x_4280_; uint8_t v___x_4281_; 
v___x_4279_ = lean_array_get_size(v_as_4277_);
v___x_4280_ = lean_array_get_size(v_bs_4278_);
v___x_4281_ = lean_nat_dec_le(v___x_4279_, v___x_4280_);
if (v___x_4281_ == 0)
{
lean_dec_ref(v_inst_4276_);
return v___x_4281_;
}
else
{
lean_object* v___x_4282_; uint8_t v___x_4283_; 
v___x_4282_ = lean_unsigned_to_nat(0u);
v___x_4283_ = l_Array_isPrefixOfAux___redArg(v_inst_4276_, v_as_4277_, v_bs_4278_, v___x_4282_);
return v___x_4283_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOf___redArg___boxed(lean_object* v_inst_4284_, lean_object* v_as_4285_, lean_object* v_bs_4286_){
_start:
{
uint8_t v_res_4287_; lean_object* v_r_4288_; 
v_res_4287_ = l_Array_isPrefixOf___redArg(v_inst_4284_, v_as_4285_, v_bs_4286_);
lean_dec_ref(v_bs_4286_);
lean_dec_ref(v_as_4285_);
v_r_4288_ = lean_box(v_res_4287_);
return v_r_4288_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOf(lean_object* v_00_u03b1_4289_, lean_object* v_inst_4290_, lean_object* v_as_4291_, lean_object* v_bs_4292_){
_start:
{
uint8_t v___x_4293_; 
v___x_4293_ = l_Array_isPrefixOf___redArg(v_inst_4290_, v_as_4291_, v_bs_4292_);
return v___x_4293_;
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOf___boxed(lean_object* v_00_u03b1_4294_, lean_object* v_inst_4295_, lean_object* v_as_4296_, lean_object* v_bs_4297_){
_start:
{
uint8_t v_res_4298_; lean_object* v_r_4299_; 
v_res_4298_ = l_Array_isPrefixOf(v_00_u03b1_4294_, v_inst_4295_, v_as_4296_, v_bs_4297_);
lean_dec_ref(v_bs_4297_);
lean_dec_ref(v_as_4296_);
v_r_4299_ = lean_box(v_res_4298_);
return v_r_4299_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0___boxed(lean_object* v_i_4300_, lean_object* v_cs_4301_, lean_object* v_inst_4302_, lean_object* v_as_4303_, lean_object* v_bs_4304_, lean_object* v_f_4305_, lean_object* v_____do__lift_4306_){
_start:
{
lean_object* v_res_4307_; 
v_res_4307_ = l_Array_zipWithMAux___redArg___lam__0(v_i_4300_, v_cs_4301_, v_inst_4302_, v_as_4303_, v_bs_4304_, v_f_4305_, v_____do__lift_4306_);
lean_dec(v_i_4300_);
return v_res_4307_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg(lean_object* v_inst_4308_, lean_object* v_as_4309_, lean_object* v_bs_4310_, lean_object* v_f_4311_, lean_object* v_i_4312_, lean_object* v_cs_4313_){
_start:
{
lean_object* v_toApplicative_4314_; lean_object* v_toBind_4315_; lean_object* v_toPure_4316_; lean_object* v___x_4317_; uint8_t v___x_4318_; 
v_toApplicative_4314_ = lean_ctor_get(v_inst_4308_, 0);
v_toBind_4315_ = lean_ctor_get(v_inst_4308_, 1);
lean_inc(v_toBind_4315_);
v_toPure_4316_ = lean_ctor_get(v_toApplicative_4314_, 1);
v___x_4317_ = lean_array_get_size(v_as_4309_);
v___x_4318_ = lean_nat_dec_lt(v_i_4312_, v___x_4317_);
if (v___x_4318_ == 0)
{
lean_object* v___x_4319_; 
lean_inc(v_toPure_4316_);
lean_dec(v_toBind_4315_);
lean_dec(v_i_4312_);
lean_dec(v_f_4311_);
lean_dec_ref(v_bs_4310_);
lean_dec_ref(v_as_4309_);
lean_dec_ref(v_inst_4308_);
v___x_4319_ = lean_apply_2(v_toPure_4316_, lean_box(0), v_cs_4313_);
return v___x_4319_;
}
else
{
lean_object* v___x_4320_; uint8_t v___x_4321_; 
v___x_4320_ = lean_array_get_size(v_bs_4310_);
v___x_4321_ = lean_nat_dec_lt(v_i_4312_, v___x_4320_);
if (v___x_4321_ == 0)
{
lean_object* v___x_4322_; 
lean_inc(v_toPure_4316_);
lean_dec(v_toBind_4315_);
lean_dec(v_i_4312_);
lean_dec(v_f_4311_);
lean_dec_ref(v_bs_4310_);
lean_dec_ref(v_as_4309_);
lean_dec_ref(v_inst_4308_);
v___x_4322_ = lean_apply_2(v_toPure_4316_, lean_box(0), v_cs_4313_);
return v___x_4322_;
}
else
{
lean_object* v___f_4323_; lean_object* v_a_4324_; lean_object* v_b_4325_; lean_object* v___x_4326_; lean_object* v___x_4327_; 
lean_inc(v_f_4311_);
lean_inc_ref(v_bs_4310_);
lean_inc_ref(v_as_4309_);
lean_inc(v_i_4312_);
v___f_4323_ = lean_alloc_closure((void*)(l_Array_zipWithMAux___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_4323_, 0, v_i_4312_);
lean_closure_set(v___f_4323_, 1, v_cs_4313_);
lean_closure_set(v___f_4323_, 2, v_inst_4308_);
lean_closure_set(v___f_4323_, 3, v_as_4309_);
lean_closure_set(v___f_4323_, 4, v_bs_4310_);
lean_closure_set(v___f_4323_, 5, v_f_4311_);
v_a_4324_ = lean_array_fget(v_as_4309_, v_i_4312_);
lean_dec_ref(v_as_4309_);
v_b_4325_ = lean_array_fget(v_bs_4310_, v_i_4312_);
lean_dec(v_i_4312_);
lean_dec_ref(v_bs_4310_);
v___x_4326_ = lean_apply_2(v_f_4311_, v_a_4324_, v_b_4325_);
v___x_4327_ = lean_apply_4(v_toBind_4315_, lean_box(0), lean_box(0), v___x_4326_, v___f_4323_);
return v___x_4327_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0(lean_object* v_i_4328_, lean_object* v_cs_4329_, lean_object* v_inst_4330_, lean_object* v_as_4331_, lean_object* v_bs_4332_, lean_object* v_f_4333_, lean_object* v_____do__lift_4334_){
_start:
{
lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v___x_4338_; 
v___x_4335_ = lean_unsigned_to_nat(1u);
v___x_4336_ = lean_nat_add(v_i_4328_, v___x_4335_);
v___x_4337_ = lean_array_push(v_cs_4329_, v_____do__lift_4334_);
v___x_4338_ = l_Array_zipWithMAux___redArg(v_inst_4330_, v_as_4331_, v_bs_4332_, v_f_4333_, v___x_4336_, v___x_4337_);
return v___x_4338_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux(lean_object* v_00_u03b1_4339_, lean_object* v_00_u03b2_4340_, lean_object* v_00_u03b3_4341_, lean_object* v_m_4342_, lean_object* v_inst_4343_, lean_object* v_as_4344_, lean_object* v_bs_4345_, lean_object* v_f_4346_, lean_object* v_i_4347_, lean_object* v_cs_4348_){
_start:
{
lean_object* v___x_4349_; 
v___x_4349_ = l_Array_zipWithMAux___redArg(v_inst_4343_, v_as_4344_, v_bs_4345_, v_f_4346_, v_i_4347_, v_cs_4348_);
return v___x_4349_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWith___redArg(lean_object* v_f_4350_, lean_object* v_as_4351_, lean_object* v_bs_4352_){
_start:
{
lean_object* v___f_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; lean_object* v___x_4357_; 
v___f_4353_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4353_, 0, v_f_4350_);
v___x_4354_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4355_ = lean_unsigned_to_nat(0u);
v___x_4356_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4357_ = l_Array_zipWithMAux___redArg(v___x_4354_, v_as_4351_, v_bs_4352_, v___f_4353_, v___x_4355_, v___x_4356_);
return v___x_4357_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWith(lean_object* v_00_u03b1_4358_, lean_object* v_00_u03b2_4359_, lean_object* v_00_u03b3_4360_, lean_object* v_f_4361_, lean_object* v_as_4362_, lean_object* v_bs_4363_){
_start:
{
lean_object* v___f_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; lean_object* v___x_4368_; 
v___f_4364_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4364_, 0, v_f_4361_);
v___x_4365_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4366_ = lean_unsigned_to_nat(0u);
v___x_4367_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4368_ = l_Array_zipWithMAux___redArg(v___x_4365_, v_as_4362_, v_bs_4363_, v___f_4364_, v___x_4366_, v___x_4367_);
return v___x_4368_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(lean_object* v_as_4369_, lean_object* v_bs_4370_, lean_object* v_i_4371_, lean_object* v_cs_4372_){
_start:
{
lean_object* v___x_4373_; uint8_t v___x_4374_; 
v___x_4373_ = lean_array_get_size(v_as_4369_);
v___x_4374_ = lean_nat_dec_lt(v_i_4371_, v___x_4373_);
if (v___x_4374_ == 0)
{
lean_dec(v_i_4371_);
return v_cs_4372_;
}
else
{
lean_object* v___x_4375_; uint8_t v___x_4376_; 
v___x_4375_ = lean_array_get_size(v_bs_4370_);
v___x_4376_ = lean_nat_dec_lt(v_i_4371_, v___x_4375_);
if (v___x_4376_ == 0)
{
lean_dec(v_i_4371_);
return v_cs_4372_;
}
else
{
lean_object* v_a_4377_; lean_object* v_b_4378_; lean_object* v___x_4379_; lean_object* v___x_4380_; lean_object* v___x_4381_; lean_object* v___x_4382_; 
v_a_4377_ = lean_array_fget_borrowed(v_as_4369_, v_i_4371_);
v_b_4378_ = lean_array_fget_borrowed(v_bs_4370_, v_i_4371_);
lean_inc(v_b_4378_);
lean_inc(v_a_4377_);
v___x_4379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4379_, 0, v_a_4377_);
lean_ctor_set(v___x_4379_, 1, v_b_4378_);
v___x_4380_ = lean_unsigned_to_nat(1u);
v___x_4381_ = lean_nat_add(v_i_4371_, v___x_4380_);
lean_dec(v_i_4371_);
v___x_4382_ = lean_array_push(v_cs_4372_, v___x_4379_);
v_i_4371_ = v___x_4381_;
v_cs_4372_ = v___x_4382_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg___boxed(lean_object* v_as_4384_, lean_object* v_bs_4385_, lean_object* v_i_4386_, lean_object* v_cs_4387_){
_start:
{
lean_object* v_res_4388_; 
v_res_4388_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4384_, v_bs_4385_, v_i_4386_, v_cs_4387_);
lean_dec_ref(v_bs_4385_);
lean_dec_ref(v_as_4384_);
return v_res_4388_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___redArg(lean_object* v_as_4391_, lean_object* v_bs_4392_){
_start:
{
lean_object* v___x_4393_; lean_object* v___x_4394_; lean_object* v___x_4395_; 
v___x_4393_ = lean_unsigned_to_nat(0u);
v___x_4394_ = ((lean_object*)(l_Array_zip___redArg___closed__0));
v___x_4395_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4391_, v_bs_4392_, v___x_4393_, v___x_4394_);
return v___x_4395_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___redArg___boxed(lean_object* v_as_4396_, lean_object* v_bs_4397_){
_start:
{
lean_object* v_res_4398_; 
v_res_4398_ = l_Array_zip___redArg(v_as_4396_, v_bs_4397_);
lean_dec_ref(v_bs_4397_);
lean_dec_ref(v_as_4396_);
return v_res_4398_;
}
}
LEAN_EXPORT lean_object* l_Array_zip(lean_object* v_00_u03b1_4399_, lean_object* v_00_u03b2_4400_, lean_object* v_as_4401_, lean_object* v_bs_4402_){
_start:
{
lean_object* v___x_4403_; 
v___x_4403_ = l_Array_zip___redArg(v_as_4401_, v_bs_4402_);
return v___x_4403_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___boxed(lean_object* v_00_u03b1_4404_, lean_object* v_00_u03b2_4405_, lean_object* v_as_4406_, lean_object* v_bs_4407_){
_start:
{
lean_object* v_res_4408_; 
v_res_4408_ = l_Array_zip(v_00_u03b1_4404_, v_00_u03b2_4405_, v_as_4406_, v_bs_4407_);
lean_dec_ref(v_bs_4407_);
lean_dec_ref(v_as_4406_);
return v_res_4408_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0(lean_object* v_00_u03b1_4409_, lean_object* v_00_u03b2_4410_, lean_object* v_as_4411_, lean_object* v_bs_4412_, lean_object* v_i_4413_, lean_object* v_cs_4414_){
_start:
{
lean_object* v___x_4415_; 
v___x_4415_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4411_, v_bs_4412_, v_i_4413_, v_cs_4414_);
return v___x_4415_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___boxed(lean_object* v_00_u03b1_4416_, lean_object* v_00_u03b2_4417_, lean_object* v_as_4418_, lean_object* v_bs_4419_, lean_object* v_i_4420_, lean_object* v_cs_4421_){
_start:
{
lean_object* v_res_4422_; 
v_res_4422_ = l_Array_zipWithMAux___at___00Array_zip_spec__0(v_00_u03b1_4416_, v_00_u03b2_4417_, v_as_4418_, v_bs_4419_, v_i_4420_, v_cs_4421_);
lean_dec_ref(v_bs_4419_);
lean_dec_ref(v_as_4418_);
return v_res_4422_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(lean_object* v_f_4423_, lean_object* v_as_4424_, lean_object* v_bs_4425_, lean_object* v_i_4426_, lean_object* v_cs_4427_){
_start:
{
lean_object* v___y_4429_; lean_object* v___y_4430_; lean_object* v___y_4437_; lean_object* v___y_4444_; lean_object* v___x_4451_; lean_object* v___x_4452_; uint8_t v___x_4453_; 
v___x_4451_ = lean_array_get_size(v_as_4424_);
v___x_4452_ = lean_array_get_size(v_bs_4425_);
v___x_4453_ = lean_nat_dec_le(v___x_4451_, v___x_4452_);
if (v___x_4453_ == 0)
{
v___y_4444_ = v___x_4451_;
goto v___jp_4443_;
}
else
{
v___y_4444_ = v___x_4452_;
goto v___jp_4443_;
}
v___jp_4428_:
{
lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; 
v___x_4431_ = lean_unsigned_to_nat(1u);
v___x_4432_ = lean_nat_add(v_i_4426_, v___x_4431_);
lean_dec(v_i_4426_);
lean_inc(v_f_4423_);
v___x_4433_ = lean_apply_2(v_f_4423_, v___y_4429_, v___y_4430_);
v___x_4434_ = lean_array_push(v_cs_4427_, v___x_4433_);
v_i_4426_ = v___x_4432_;
v_cs_4427_ = v___x_4434_;
goto _start;
}
v___jp_4436_:
{
lean_object* v___x_4438_; uint8_t v___x_4439_; 
v___x_4438_ = lean_array_get_size(v_bs_4425_);
v___x_4439_ = lean_nat_dec_lt(v_i_4426_, v___x_4438_);
if (v___x_4439_ == 0)
{
lean_object* v___x_4440_; 
v___x_4440_ = lean_box(0);
v___y_4429_ = v___y_4437_;
v___y_4430_ = v___x_4440_;
goto v___jp_4428_;
}
else
{
lean_object* v___x_4441_; lean_object* v___x_4442_; 
v___x_4441_ = lean_array_fget_borrowed(v_bs_4425_, v_i_4426_);
lean_inc(v___x_4441_);
v___x_4442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4442_, 0, v___x_4441_);
v___y_4429_ = v___y_4437_;
v___y_4430_ = v___x_4442_;
goto v___jp_4428_;
}
}
v___jp_4443_:
{
uint8_t v___x_4445_; 
v___x_4445_ = lean_nat_dec_lt(v_i_4426_, v___y_4444_);
lean_dec(v___y_4444_);
if (v___x_4445_ == 0)
{
lean_dec(v_i_4426_);
lean_dec(v_f_4423_);
return v_cs_4427_;
}
else
{
lean_object* v___x_4446_; uint8_t v___x_4447_; 
v___x_4446_ = lean_array_get_size(v_as_4424_);
v___x_4447_ = lean_nat_dec_lt(v_i_4426_, v___x_4446_);
if (v___x_4447_ == 0)
{
lean_object* v___x_4448_; 
v___x_4448_ = lean_box(0);
v___y_4437_ = v___x_4448_;
goto v___jp_4436_;
}
else
{
lean_object* v___x_4449_; lean_object* v___x_4450_; 
v___x_4449_ = lean_array_fget_borrowed(v_as_4424_, v_i_4426_);
lean_inc(v___x_4449_);
v___x_4450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4450_, 0, v___x_4449_);
v___y_4437_ = v___x_4450_;
goto v___jp_4436_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg___boxed(lean_object* v_f_4454_, lean_object* v_as_4455_, lean_object* v_bs_4456_, lean_object* v_i_4457_, lean_object* v_cs_4458_){
_start:
{
lean_object* v_res_4459_; 
v_res_4459_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4454_, v_as_4455_, v_bs_4456_, v_i_4457_, v_cs_4458_);
lean_dec_ref(v_bs_4456_);
lean_dec_ref(v_as_4455_);
return v_res_4459_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go(lean_object* v_00_u03b1_4460_, lean_object* v_00_u03b2_4461_, lean_object* v_00_u03b3_4462_, lean_object* v_f_4463_, lean_object* v_as_4464_, lean_object* v_bs_4465_, lean_object* v_i_4466_, lean_object* v_cs_4467_){
_start:
{
lean_object* v___x_4468_; 
v___x_4468_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4463_, v_as_4464_, v_bs_4465_, v_i_4466_, v_cs_4467_);
return v___x_4468_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___boxed(lean_object* v_00_u03b1_4469_, lean_object* v_00_u03b2_4470_, lean_object* v_00_u03b3_4471_, lean_object* v_f_4472_, lean_object* v_as_4473_, lean_object* v_bs_4474_, lean_object* v_i_4475_, lean_object* v_cs_4476_){
_start:
{
lean_object* v_res_4477_; 
v_res_4477_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go(v_00_u03b1_4469_, v_00_u03b2_4470_, v_00_u03b3_4471_, v_f_4472_, v_as_4473_, v_bs_4474_, v_i_4475_, v_cs_4476_);
lean_dec_ref(v_bs_4474_);
lean_dec_ref(v_as_4473_);
return v_res_4477_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg(lean_object* v_f_4478_, lean_object* v_as_4479_, lean_object* v_bs_4480_){
_start:
{
lean_object* v___x_4481_; lean_object* v___x_4482_; lean_object* v___x_4483_; 
v___x_4481_ = lean_unsigned_to_nat(0u);
v___x_4482_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4483_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4478_, v_as_4479_, v_bs_4480_, v___x_4481_, v___x_4482_);
return v___x_4483_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg___boxed(lean_object* v_f_4484_, lean_object* v_as_4485_, lean_object* v_bs_4486_){
_start:
{
lean_object* v_res_4487_; 
v_res_4487_ = l_Array_zipWithAll___redArg(v_f_4484_, v_as_4485_, v_bs_4486_);
lean_dec_ref(v_bs_4486_);
lean_dec_ref(v_as_4485_);
return v_res_4487_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll(lean_object* v_00_u03b1_4488_, lean_object* v_00_u03b2_4489_, lean_object* v_00_u03b3_4490_, lean_object* v_f_4491_, lean_object* v_as_4492_, lean_object* v_bs_4493_){
_start:
{
lean_object* v___x_4494_; 
v___x_4494_ = l_Array_zipWithAll___redArg(v_f_4491_, v_as_4492_, v_bs_4493_);
return v___x_4494_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___boxed(lean_object* v_00_u03b1_4495_, lean_object* v_00_u03b2_4496_, lean_object* v_00_u03b3_4497_, lean_object* v_f_4498_, lean_object* v_as_4499_, lean_object* v_bs_4500_){
_start:
{
lean_object* v_res_4501_; 
v_res_4501_ = l_Array_zipWithAll(v_00_u03b1_4495_, v_00_u03b2_4496_, v_00_u03b3_4497_, v_f_4498_, v_as_4499_, v_bs_4500_);
lean_dec_ref(v_bs_4500_);
lean_dec_ref(v_as_4499_);
return v_res_4501_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithM___redArg(lean_object* v_inst_4502_, lean_object* v_f_4503_, lean_object* v_as_4504_, lean_object* v_bs_4505_){
_start:
{
lean_object* v___x_4506_; lean_object* v___x_4507_; lean_object* v___x_4508_; 
v___x_4506_ = lean_unsigned_to_nat(0u);
v___x_4507_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4508_ = l_Array_zipWithMAux___redArg(v_inst_4502_, v_as_4504_, v_bs_4505_, v_f_4503_, v___x_4506_, v___x_4507_);
return v___x_4508_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithM(lean_object* v_00_u03b1_4509_, lean_object* v_00_u03b2_4510_, lean_object* v_00_u03b3_4511_, lean_object* v_m_4512_, lean_object* v_inst_4513_, lean_object* v_f_4514_, lean_object* v_as_4515_, lean_object* v_bs_4516_){
_start:
{
lean_object* v___x_4517_; lean_object* v___x_4518_; lean_object* v___x_4519_; 
v___x_4517_ = lean_unsigned_to_nat(0u);
v___x_4518_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4519_ = l_Array_zipWithMAux___redArg(v_inst_4513_, v_as_4515_, v_bs_4516_, v_f_4514_, v___x_4517_, v___x_4518_);
return v___x_4519_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(lean_object* v_as_4520_, size_t v_i_4521_, size_t v_stop_4522_, lean_object* v_b_4523_){
_start:
{
uint8_t v___x_4524_; 
v___x_4524_ = lean_usize_dec_eq(v_i_4521_, v_stop_4522_);
if (v___x_4524_ == 0)
{
lean_object* v_fst_4525_; lean_object* v_snd_4526_; lean_object* v___x_4527_; lean_object* v_fst_4528_; lean_object* v_snd_4529_; lean_object* v___x_4531_; uint8_t v_isShared_4532_; uint8_t v_isSharedCheck_4541_; 
v_fst_4525_ = lean_ctor_get(v_b_4523_, 0);
lean_inc(v_fst_4525_);
v_snd_4526_ = lean_ctor_get(v_b_4523_, 1);
lean_inc(v_snd_4526_);
lean_dec_ref(v_b_4523_);
v___x_4527_ = lean_array_uget(v_as_4520_, v_i_4521_);
v_fst_4528_ = lean_ctor_get(v___x_4527_, 0);
v_snd_4529_ = lean_ctor_get(v___x_4527_, 1);
v_isSharedCheck_4541_ = !lean_is_exclusive(v___x_4527_);
if (v_isSharedCheck_4541_ == 0)
{
v___x_4531_ = v___x_4527_;
v_isShared_4532_ = v_isSharedCheck_4541_;
goto v_resetjp_4530_;
}
else
{
lean_inc(v_snd_4529_);
lean_inc(v_fst_4528_);
lean_dec(v___x_4527_);
v___x_4531_ = lean_box(0);
v_isShared_4532_ = v_isSharedCheck_4541_;
goto v_resetjp_4530_;
}
v_resetjp_4530_:
{
lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4536_; 
v___x_4533_ = lean_array_push(v_fst_4525_, v_fst_4528_);
v___x_4534_ = lean_array_push(v_snd_4526_, v_snd_4529_);
if (v_isShared_4532_ == 0)
{
lean_ctor_set(v___x_4531_, 1, v___x_4534_);
lean_ctor_set(v___x_4531_, 0, v___x_4533_);
v___x_4536_ = v___x_4531_;
goto v_reusejp_4535_;
}
else
{
lean_object* v_reuseFailAlloc_4540_; 
v_reuseFailAlloc_4540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4540_, 0, v___x_4533_);
lean_ctor_set(v_reuseFailAlloc_4540_, 1, v___x_4534_);
v___x_4536_ = v_reuseFailAlloc_4540_;
goto v_reusejp_4535_;
}
v_reusejp_4535_:
{
size_t v___x_4537_; size_t v___x_4538_; 
v___x_4537_ = ((size_t)1ULL);
v___x_4538_ = lean_usize_add(v_i_4521_, v___x_4537_);
v_i_4521_ = v___x_4538_;
v_b_4523_ = v___x_4536_;
goto _start;
}
}
}
else
{
return v_b_4523_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg___boxed(lean_object* v_as_4542_, lean_object* v_i_4543_, lean_object* v_stop_4544_, lean_object* v_b_4545_){
_start:
{
size_t v_i_boxed_4546_; size_t v_stop_boxed_4547_; lean_object* v_res_4548_; 
v_i_boxed_4546_ = lean_unbox_usize(v_i_4543_);
lean_dec(v_i_4543_);
v_stop_boxed_4547_ = lean_unbox_usize(v_stop_4544_);
lean_dec(v_stop_4544_);
v_res_4548_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4542_, v_i_boxed_4546_, v_stop_boxed_4547_, v_b_4545_);
lean_dec_ref(v_as_4542_);
return v_res_4548_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip___redArg(lean_object* v_as_4549_){
_start:
{
lean_object* v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4552_; uint8_t v___x_4553_; 
v___x_4550_ = lean_unsigned_to_nat(0u);
v___x_4551_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v___x_4552_ = lean_array_get_size(v_as_4549_);
v___x_4553_ = lean_nat_dec_lt(v___x_4550_, v___x_4552_);
if (v___x_4553_ == 0)
{
return v___x_4551_;
}
else
{
size_t v___x_4554_; size_t v___x_4555_; lean_object* v___x_4556_; 
v___x_4554_ = ((size_t)0ULL);
v___x_4555_ = lean_usize_of_nat(v___x_4552_);
v___x_4556_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4549_, v___x_4554_, v___x_4555_, v___x_4551_);
return v___x_4556_;
}
}
}
LEAN_EXPORT lean_object* l_Array_unzip___redArg___boxed(lean_object* v_as_4557_){
_start:
{
lean_object* v_res_4558_; 
v_res_4558_ = l_Array_unzip___redArg(v_as_4557_);
lean_dec_ref(v_as_4557_);
return v_res_4558_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip(lean_object* v_00_u03b1_4559_, lean_object* v_00_u03b2_4560_, lean_object* v_as_4561_){
_start:
{
lean_object* v___x_4562_; 
v___x_4562_ = l_Array_unzip___redArg(v_as_4561_);
return v___x_4562_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip___boxed(lean_object* v_00_u03b1_4563_, lean_object* v_00_u03b2_4564_, lean_object* v_as_4565_){
_start:
{
lean_object* v_res_4566_; 
v_res_4566_ = l_Array_unzip(v_00_u03b1_4563_, v_00_u03b2_4564_, v_as_4565_);
lean_dec_ref(v_as_4565_);
return v_res_4566_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0(lean_object* v_00_u03b1_4567_, lean_object* v_00_u03b2_4568_, lean_object* v_as_4569_, size_t v_i_4570_, size_t v_stop_4571_, lean_object* v_b_4572_){
_start:
{
lean_object* v___x_4573_; 
v___x_4573_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4569_, v_i_4570_, v_stop_4571_, v_b_4572_);
return v___x_4573_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___boxed(lean_object* v_00_u03b1_4574_, lean_object* v_00_u03b2_4575_, lean_object* v_as_4576_, lean_object* v_i_4577_, lean_object* v_stop_4578_, lean_object* v_b_4579_){
_start:
{
size_t v_i_boxed_4580_; size_t v_stop_boxed_4581_; lean_object* v_res_4582_; 
v_i_boxed_4580_ = lean_unbox_usize(v_i_4577_);
lean_dec(v_i_4577_);
v_stop_boxed_4581_ = lean_unbox_usize(v_stop_4578_);
lean_dec(v_stop_4578_);
v_res_4582_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0(v_00_u03b1_4574_, v_00_u03b2_4575_, v_as_4576_, v_i_boxed_4580_, v_stop_boxed_4581_, v_b_4579_);
lean_dec_ref(v_as_4576_);
return v_res_4582_;
}
}
LEAN_EXPORT lean_object* l_Array_replace___redArg(lean_object* v_inst_4583_, lean_object* v_xs_4584_, lean_object* v_a_4585_, lean_object* v_b_4586_){
_start:
{
lean_object* v___x_4587_; 
v___x_4587_ = l_Array_finIdxOf_x3f___redArg(v_inst_4583_, v_xs_4584_, v_a_4585_);
if (lean_obj_tag(v___x_4587_) == 0)
{
lean_dec(v_b_4586_);
return v_xs_4584_;
}
else
{
lean_object* v_val_4588_; lean_object* v___x_4589_; 
v_val_4588_ = lean_ctor_get(v___x_4587_, 0);
lean_inc(v_val_4588_);
lean_dec_ref_known(v___x_4587_, 1);
v___x_4589_ = lean_array_fset(v_xs_4584_, v_val_4588_, v_b_4586_);
lean_dec(v_val_4588_);
return v___x_4589_;
}
}
}
LEAN_EXPORT lean_object* l_Array_replace(lean_object* v_00_u03b1_4590_, lean_object* v_inst_4591_, lean_object* v_xs_4592_, lean_object* v_a_4593_, lean_object* v_b_4594_){
_start:
{
lean_object* v___x_4595_; 
v___x_4595_ = l_Array_replace___redArg(v_inst_4591_, v_xs_4592_, v_a_4593_, v_b_4594_);
return v___x_4595_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT___redArg(){
_start:
{
lean_object* v___x_4597_; 
v___x_4597_ = lean_box(0);
return v___x_4597_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT___redArg___boxed(lean_object* v___dummy_4598_){
_start:
{
lean_object* v_res_4599_; 
v_res_4599_ = l_Array_instLT___redArg();
return v_res_4599_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT(lean_object* v_00_u03b1_4600_, lean_object* v_inst_4601_){
_start:
{
lean_object* v___x_4602_; 
v___x_4602_ = lean_box(0);
return v___x_4602_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE___redArg(){
_start:
{
lean_object* v___x_4604_; 
v___x_4604_ = lean_box(0);
return v___x_4604_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE___redArg___boxed(lean_object* v___dummy_4605_){
_start:
{
lean_object* v_res_4606_; 
v_res_4606_ = l_Array_instLE___redArg();
return v_res_4606_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE(lean_object* v_00_u03b1_4607_, lean_object* v_inst_4608_){
_start:
{
lean_object* v___x_4609_; 
v___x_4609_ = lean_box(0);
return v___x_4609_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___redArg(lean_object* v_n_4610_, lean_object* v_a_4611_, lean_object* v_xs_4612_){
_start:
{
lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___x_4616_; 
v___x_4613_ = lean_array_get_size(v_xs_4612_);
v___x_4614_ = lean_nat_sub(v_n_4610_, v___x_4613_);
v___x_4615_ = lean_mk_array(v___x_4614_, v_a_4611_);
v___x_4616_ = l_Array_append___redArg(v___x_4615_, v_xs_4612_);
return v___x_4616_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___redArg___boxed(lean_object* v_n_4617_, lean_object* v_a_4618_, lean_object* v_xs_4619_){
_start:
{
lean_object* v_res_4620_; 
v_res_4620_ = l_Array_leftpad___redArg(v_n_4617_, v_a_4618_, v_xs_4619_);
lean_dec_ref(v_xs_4619_);
lean_dec(v_n_4617_);
return v_res_4620_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad(lean_object* v_00_u03b1_4621_, lean_object* v_n_4622_, lean_object* v_a_4623_, lean_object* v_xs_4624_){
_start:
{
lean_object* v___x_4625_; 
v___x_4625_ = l_Array_leftpad___redArg(v_n_4622_, v_a_4623_, v_xs_4624_);
return v___x_4625_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___boxed(lean_object* v_00_u03b1_4626_, lean_object* v_n_4627_, lean_object* v_a_4628_, lean_object* v_xs_4629_){
_start:
{
lean_object* v_res_4630_; 
v_res_4630_ = l_Array_leftpad(v_00_u03b1_4626_, v_n_4627_, v_a_4628_, v_xs_4629_);
lean_dec_ref(v_xs_4629_);
lean_dec(v_n_4627_);
return v_res_4630_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___redArg(lean_object* v_n_4631_, lean_object* v_a_4632_, lean_object* v_xs_4633_){
_start:
{
lean_object* v___x_4634_; lean_object* v___x_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; 
v___x_4634_ = lean_array_get_size(v_xs_4633_);
v___x_4635_ = lean_nat_sub(v_n_4631_, v___x_4634_);
v___x_4636_ = lean_mk_array(v___x_4635_, v_a_4632_);
v___x_4637_ = l_Array_append___redArg(v_xs_4633_, v___x_4636_);
lean_dec_ref(v___x_4636_);
return v___x_4637_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___redArg___boxed(lean_object* v_n_4638_, lean_object* v_a_4639_, lean_object* v_xs_4640_){
_start:
{
lean_object* v_res_4641_; 
v_res_4641_ = l_Array_rightpad___redArg(v_n_4638_, v_a_4639_, v_xs_4640_);
lean_dec(v_n_4638_);
return v_res_4641_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad(lean_object* v_00_u03b1_4642_, lean_object* v_n_4643_, lean_object* v_a_4644_, lean_object* v_xs_4645_){
_start:
{
lean_object* v___x_4646_; 
v___x_4646_ = l_Array_rightpad___redArg(v_n_4643_, v_a_4644_, v_xs_4645_);
return v___x_4646_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___boxed(lean_object* v_00_u03b1_4647_, lean_object* v_n_4648_, lean_object* v_a_4649_, lean_object* v_xs_4650_){
_start:
{
lean_object* v_res_4651_; 
v_res_4651_ = l_Array_rightpad(v_00_u03b1_4647_, v_n_4648_, v_a_4649_, v_xs_4650_);
lean_dec(v_n_4648_);
return v_res_4651_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0(lean_object* v_x_4652_){
_start:
{
lean_inc(v_x_4652_);
return v_x_4652_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0___boxed(lean_object* v_x_4653_){
_start:
{
lean_object* v_res_4654_; 
v_res_4654_ = l_Array_reduceOption___redArg___lam__0(v_x_4653_);
lean_dec(v_x_4653_);
return v_res_4654_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg(lean_object* v_as_4656_){
_start:
{
lean_object* v___f_4657_; lean_object* v___x_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; 
v___f_4657_ = ((lean_object*)(l_Array_reduceOption___redArg___closed__0));
v___x_4658_ = lean_unsigned_to_nat(0u);
v___x_4659_ = lean_array_get_size(v_as_4656_);
v___x_4660_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4661_ = l_Array_filterMapM___redArg(v___x_4660_, v___f_4657_, v_as_4656_, v___x_4658_, v___x_4659_);
return v___x_4661_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption(lean_object* v_00_u03b1_4662_, lean_object* v_as_4663_){
_start:
{
lean_object* v___f_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; lean_object* v___x_4668_; 
v___f_4664_ = ((lean_object*)(l_Array_reduceOption___redArg___closed__0));
v___x_4665_ = lean_unsigned_to_nat(0u);
v___x_4666_ = lean_array_get_size(v_as_4663_);
v___x_4667_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4668_ = l_Array_filterMapM___redArg(v___x_4667_, v___f_4664_, v_as_4663_, v___x_4665_, v___x_4666_);
return v___x_4668_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg___lam__0(lean_object* v_inst_4669_, lean_object* v_x1_4670_, lean_object* v_x2_4671_){
_start:
{
lean_object* v_fst_4672_; lean_object* v_snd_4673_; lean_object* v___x_4674_; uint8_t v___x_4675_; 
v_fst_4672_ = lean_ctor_get(v_x1_4670_, 0);
v_snd_4673_ = lean_ctor_get(v_x1_4670_, 1);
lean_inc(v_fst_4672_);
lean_inc(v_x2_4671_);
v___x_4674_ = lean_apply_2(v_inst_4669_, v_x2_4671_, v_fst_4672_);
v___x_4675_ = lean_unbox(v___x_4674_);
if (v___x_4675_ == 0)
{
lean_object* v___x_4677_; uint8_t v_isShared_4678_; uint8_t v_isSharedCheck_4683_; 
lean_inc(v_snd_4673_);
lean_inc(v_fst_4672_);
v_isSharedCheck_4683_ = !lean_is_exclusive(v_x1_4670_);
if (v_isSharedCheck_4683_ == 0)
{
lean_object* v_unused_4684_; lean_object* v_unused_4685_; 
v_unused_4684_ = lean_ctor_get(v_x1_4670_, 1);
lean_dec(v_unused_4684_);
v_unused_4685_ = lean_ctor_get(v_x1_4670_, 0);
lean_dec(v_unused_4685_);
v___x_4677_ = v_x1_4670_;
v_isShared_4678_ = v_isSharedCheck_4683_;
goto v_resetjp_4676_;
}
else
{
lean_dec(v_x1_4670_);
v___x_4677_ = lean_box(0);
v_isShared_4678_ = v_isSharedCheck_4683_;
goto v_resetjp_4676_;
}
v_resetjp_4676_:
{
lean_object* v___x_4679_; lean_object* v___x_4681_; 
v___x_4679_ = lean_array_push(v_snd_4673_, v_fst_4672_);
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 1, v___x_4679_);
lean_ctor_set(v___x_4677_, 0, v_x2_4671_);
v___x_4681_ = v___x_4677_;
goto v_reusejp_4680_;
}
else
{
lean_object* v_reuseFailAlloc_4682_; 
v_reuseFailAlloc_4682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4682_, 0, v_x2_4671_);
lean_ctor_set(v_reuseFailAlloc_4682_, 1, v___x_4679_);
v___x_4681_ = v_reuseFailAlloc_4682_;
goto v_reusejp_4680_;
}
v_reusejp_4680_:
{
return v___x_4681_;
}
}
}
else
{
lean_dec(v_x2_4671_);
return v_x1_4670_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg(lean_object* v_inst_4686_, lean_object* v_as_4687_){
_start:
{
lean_object* v___x_4688_; lean_object* v___x_4689_; uint8_t v___x_4690_; 
v___x_4688_ = lean_unsigned_to_nat(0u);
v___x_4689_ = lean_array_get_size(v_as_4687_);
v___x_4690_ = lean_nat_dec_lt(v___x_4688_, v___x_4689_);
if (v___x_4690_ == 0)
{
lean_object* v___x_4691_; 
lean_dec_ref(v_as_4687_);
lean_dec_ref(v_inst_4686_);
v___x_4691_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
return v___x_4691_;
}
else
{
lean_object* v___f_4692_; lean_object* v___x_4693_; lean_object* v___x_4694_; lean_object* v___x_4695_; lean_object* v___x_4696_; size_t v___x_4697_; size_t v___x_4698_; lean_object* v___x_4699_; lean_object* v_fst_4700_; lean_object* v_snd_4701_; lean_object* v___x_4702_; 
v___f_4692_ = lean_alloc_closure((void*)(l_Array_eraseReps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4692_, 0, v_inst_4686_);
v___x_4693_ = lean_array_fget_borrowed(v_as_4687_, v___x_4688_);
v___x_4694_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4695_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
lean_inc(v___x_4693_);
v___x_4696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4696_, 0, v___x_4693_);
lean_ctor_set(v___x_4696_, 1, v___x_4694_);
v___x_4697_ = ((size_t)0ULL);
v___x_4698_ = lean_usize_of_nat(v___x_4689_);
v___x_4699_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4695_, v___f_4692_, v_as_4687_, v___x_4697_, v___x_4698_, v___x_4696_);
v_fst_4700_ = lean_ctor_get(v___x_4699_, 0);
lean_inc(v_fst_4700_);
v_snd_4701_ = lean_ctor_get(v___x_4699_, 1);
lean_inc(v_snd_4701_);
lean_dec(v___x_4699_);
v___x_4702_ = lean_array_push(v_snd_4701_, v_fst_4700_);
return v___x_4702_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps(lean_object* v_00_u03b1_4703_, lean_object* v_inst_4704_, lean_object* v_as_4705_){
_start:
{
lean_object* v___x_4706_; 
v___x_4706_ = l_Array_eraseReps___redArg(v_inst_4704_, v_as_4705_);
return v___x_4706_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(lean_object* v_inst_4707_, lean_object* v_as_4708_, lean_object* v_a_4709_, lean_object* v_x_4710_){
_start:
{
lean_object* v_zero_4711_; uint8_t v_isZero_4712_; 
v_zero_4711_ = lean_unsigned_to_nat(0u);
v_isZero_4712_ = lean_nat_dec_eq(v_x_4710_, v_zero_4711_);
if (v_isZero_4712_ == 1)
{
lean_dec(v_x_4710_);
lean_dec(v_a_4709_);
lean_dec_ref(v_inst_4707_);
return v_isZero_4712_;
}
else
{
lean_object* v_one_4713_; lean_object* v_n_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; uint8_t v___x_4717_; 
v_one_4713_ = lean_unsigned_to_nat(1u);
v_n_4714_ = lean_nat_sub(v_x_4710_, v_one_4713_);
lean_dec(v_x_4710_);
v___x_4715_ = lean_array_fget_borrowed(v_as_4708_, v_n_4714_);
lean_inc_ref(v_inst_4707_);
lean_inc(v___x_4715_);
lean_inc(v_a_4709_);
v___x_4716_ = lean_apply_2(v_inst_4707_, v_a_4709_, v___x_4715_);
v___x_4717_ = lean_unbox(v___x_4716_);
if (v___x_4717_ == 0)
{
v_x_4710_ = v_n_4714_;
goto _start;
}
else
{
lean_dec(v_n_4714_);
lean_dec(v_a_4709_);
lean_dec_ref(v_inst_4707_);
return v_isZero_4712_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg___boxed(lean_object* v_inst_4719_, lean_object* v_as_4720_, lean_object* v_a_4721_, lean_object* v_x_4722_){
_start:
{
uint8_t v_res_4723_; lean_object* v_r_4724_; 
v_res_4723_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4719_, v_as_4720_, v_a_4721_, v_x_4722_);
lean_dec_ref(v_as_4720_);
v_r_4724_ = lean_box(v_res_4723_);
return v_r_4724_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux(lean_object* v_00_u03b1_4725_, lean_object* v_inst_4726_, lean_object* v_as_4727_, lean_object* v_a_4728_, lean_object* v_x_4729_, lean_object* v_x_4730_){
_start:
{
uint8_t v___x_4731_; 
v___x_4731_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4726_, v_as_4727_, v_a_4728_, v_x_4729_);
return v___x_4731_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___boxed(lean_object* v_00_u03b1_4732_, lean_object* v_inst_4733_, lean_object* v_as_4734_, lean_object* v_a_4735_, lean_object* v_x_4736_, lean_object* v_x_4737_){
_start:
{
uint8_t v_res_4738_; lean_object* v_r_4739_; 
v_res_4738_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux(v_00_u03b1_4732_, v_inst_4733_, v_as_4734_, v_a_4735_, v_x_4736_, v_x_4737_);
lean_dec_ref(v_as_4734_);
v_r_4739_ = lean_box(v_res_4738_);
return v_r_4739_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(lean_object* v_inst_4740_, lean_object* v_as_4741_, lean_object* v_i_4742_){
_start:
{
lean_object* v___x_4743_; uint8_t v___x_4744_; 
v___x_4743_ = lean_array_get_size(v_as_4741_);
v___x_4744_ = lean_nat_dec_lt(v_i_4742_, v___x_4743_);
if (v___x_4744_ == 0)
{
uint8_t v___x_4745_; 
lean_dec(v_i_4742_);
lean_dec_ref(v_inst_4740_);
v___x_4745_ = 1;
return v___x_4745_;
}
else
{
lean_object* v___x_4746_; uint8_t v___x_4747_; 
v___x_4746_ = lean_array_fget_borrowed(v_as_4741_, v_i_4742_);
lean_inc(v_i_4742_);
lean_inc(v___x_4746_);
lean_inc_ref(v_inst_4740_);
v___x_4747_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4740_, v_as_4741_, v___x_4746_, v_i_4742_);
if (v___x_4747_ == 0)
{
lean_dec(v_i_4742_);
lean_dec_ref(v_inst_4740_);
return v___x_4747_;
}
else
{
lean_object* v___x_4748_; lean_object* v___x_4749_; 
v___x_4748_ = lean_unsigned_to_nat(1u);
v___x_4749_ = lean_nat_add(v_i_4742_, v___x_4748_);
lean_dec(v_i_4742_);
v_i_4742_ = v___x_4749_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg___boxed(lean_object* v_inst_4751_, lean_object* v_as_4752_, lean_object* v_i_4753_){
_start:
{
uint8_t v_res_4754_; lean_object* v_r_4755_; 
v_res_4754_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4751_, v_as_4752_, v_i_4753_);
lean_dec_ref(v_as_4752_);
v_r_4755_ = lean_box(v_res_4754_);
return v_r_4755_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux(lean_object* v_00_u03b1_4756_, lean_object* v_inst_4757_, lean_object* v_as_4758_, lean_object* v_i_4759_){
_start:
{
uint8_t v___x_4760_; 
v___x_4760_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4757_, v_as_4758_, v_i_4759_);
return v___x_4760_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___boxed(lean_object* v_00_u03b1_4761_, lean_object* v_inst_4762_, lean_object* v_as_4763_, lean_object* v_i_4764_){
_start:
{
uint8_t v_res_4765_; lean_object* v_r_4766_; 
v_res_4765_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux(v_00_u03b1_4761_, v_inst_4762_, v_as_4763_, v_i_4764_);
lean_dec_ref(v_as_4763_);
v_r_4766_ = lean_box(v_res_4765_);
return v_r_4766_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff___redArg(lean_object* v_inst_4767_, lean_object* v_as_4768_){
_start:
{
lean_object* v___x_4769_; uint8_t v___x_4770_; 
v___x_4769_ = lean_unsigned_to_nat(0u);
v___x_4770_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4767_, v_as_4768_, v___x_4769_);
return v___x_4770_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___redArg___boxed(lean_object* v_inst_4771_, lean_object* v_as_4772_){
_start:
{
uint8_t v_res_4773_; lean_object* v_r_4774_; 
v_res_4773_ = l_Array_allDiff___redArg(v_inst_4771_, v_as_4772_);
lean_dec_ref(v_as_4772_);
v_r_4774_ = lean_box(v_res_4773_);
return v_r_4774_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff(lean_object* v_00_u03b1_4775_, lean_object* v_inst_4776_, lean_object* v_as_4777_){
_start:
{
uint8_t v___x_4778_; 
v___x_4778_ = l_Array_allDiff___redArg(v_inst_4776_, v_as_4777_);
return v___x_4778_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___boxed(lean_object* v_00_u03b1_4779_, lean_object* v_inst_4780_, lean_object* v_as_4781_){
_start:
{
uint8_t v_res_4782_; lean_object* v_r_4783_; 
v_res_4782_ = l_Array_allDiff(v_00_u03b1_4779_, v_inst_4780_, v_as_4781_);
lean_dec_ref(v_as_4781_);
v_r_4783_ = lean_box(v_res_4782_);
return v_r_4783_;
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0(uint8_t v___x_4784_, lean_object* v_x1_4785_, lean_object* v_x2_4786_){
_start:
{
lean_object* v_fst_4787_; uint8_t v___x_4788_; 
v_fst_4787_ = lean_ctor_get(v_x1_4785_, 0);
v___x_4788_ = lean_unbox(v_fst_4787_);
if (v___x_4788_ == 0)
{
lean_object* v_snd_4789_; lean_object* v___x_4791_; uint8_t v_isShared_4792_; uint8_t v_isSharedCheck_4797_; 
lean_dec(v_x2_4786_);
v_snd_4789_ = lean_ctor_get(v_x1_4785_, 1);
v_isSharedCheck_4797_ = !lean_is_exclusive(v_x1_4785_);
if (v_isSharedCheck_4797_ == 0)
{
lean_object* v_unused_4798_; 
v_unused_4798_ = lean_ctor_get(v_x1_4785_, 0);
lean_dec(v_unused_4798_);
v___x_4791_ = v_x1_4785_;
v_isShared_4792_ = v_isSharedCheck_4797_;
goto v_resetjp_4790_;
}
else
{
lean_inc(v_snd_4789_);
lean_dec(v_x1_4785_);
v___x_4791_ = lean_box(0);
v_isShared_4792_ = v_isSharedCheck_4797_;
goto v_resetjp_4790_;
}
v_resetjp_4790_:
{
lean_object* v___x_4793_; lean_object* v___x_4795_; 
v___x_4793_ = lean_box(v___x_4784_);
if (v_isShared_4792_ == 0)
{
lean_ctor_set(v___x_4791_, 0, v___x_4793_);
v___x_4795_ = v___x_4791_;
goto v_reusejp_4794_;
}
else
{
lean_object* v_reuseFailAlloc_4796_; 
v_reuseFailAlloc_4796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4796_, 0, v___x_4793_);
lean_ctor_set(v_reuseFailAlloc_4796_, 1, v_snd_4789_);
v___x_4795_ = v_reuseFailAlloc_4796_;
goto v_reusejp_4794_;
}
v_reusejp_4794_:
{
return v___x_4795_;
}
}
}
else
{
lean_object* v_snd_4799_; lean_object* v___x_4801_; uint8_t v_isShared_4802_; uint8_t v_isSharedCheck_4809_; 
v_snd_4799_ = lean_ctor_get(v_x1_4785_, 1);
v_isSharedCheck_4809_ = !lean_is_exclusive(v_x1_4785_);
if (v_isSharedCheck_4809_ == 0)
{
lean_object* v_unused_4810_; 
v_unused_4810_ = lean_ctor_get(v_x1_4785_, 0);
lean_dec(v_unused_4810_);
v___x_4801_ = v_x1_4785_;
v_isShared_4802_ = v_isSharedCheck_4809_;
goto v_resetjp_4800_;
}
else
{
lean_inc(v_snd_4799_);
lean_dec(v_x1_4785_);
v___x_4801_ = lean_box(0);
v_isShared_4802_ = v_isSharedCheck_4809_;
goto v_resetjp_4800_;
}
v_resetjp_4800_:
{
uint8_t v___x_4803_; lean_object* v___x_4804_; lean_object* v___x_4805_; lean_object* v___x_4807_; 
v___x_4803_ = 0;
v___x_4804_ = lean_array_push(v_snd_4799_, v_x2_4786_);
v___x_4805_ = lean_box(v___x_4803_);
if (v_isShared_4802_ == 0)
{
lean_ctor_set(v___x_4801_, 1, v___x_4804_);
lean_ctor_set(v___x_4801_, 0, v___x_4805_);
v___x_4807_ = v___x_4801_;
goto v_reusejp_4806_;
}
else
{
lean_object* v_reuseFailAlloc_4808_; 
v_reuseFailAlloc_4808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4808_, 0, v___x_4805_);
lean_ctor_set(v_reuseFailAlloc_4808_, 1, v___x_4804_);
v___x_4807_ = v_reuseFailAlloc_4808_;
goto v_reusejp_4806_;
}
v_reusejp_4806_:
{
return v___x_4807_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0___boxed(lean_object* v___x_4811_, lean_object* v_x1_4812_, lean_object* v_x2_4813_){
_start:
{
uint8_t v___x_137__boxed_4814_; lean_object* v_res_4815_; 
v___x_137__boxed_4814_ = lean_unbox(v___x_4811_);
v_res_4815_ = l_Array_getEvenElems___redArg___lam__0(v___x_137__boxed_4814_, v_x1_4812_, v_x2_4813_);
return v_res_4815_;
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg(lean_object* v_as_4816_){
_start:
{
lean_object* v___x_4817_; lean_object* v___x_4818_; lean_object* v___x_4819_; lean_object* v___x_4820_; uint8_t v___x_4821_; 
v___x_4817_ = lean_unsigned_to_nat(0u);
v___x_4818_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_4819_ = lean_array_get_size(v_as_4816_);
v___x_4820_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4821_ = lean_nat_dec_lt(v___x_4817_, v___x_4819_);
if (v___x_4821_ == 0)
{
lean_dec_ref(v_as_4816_);
return v___x_4818_;
}
else
{
lean_object* v___x_4822_; lean_object* v___f_4823_; lean_object* v___x_4824_; lean_object* v___x_4825_; size_t v___x_4826_; size_t v___x_4827_; lean_object* v___x_4828_; lean_object* v_snd_4829_; 
v___x_4822_ = lean_box(v___x_4821_);
v___f_4823_ = lean_alloc_closure((void*)(l_Array_getEvenElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4823_, 0, v___x_4822_);
v___x_4824_ = lean_box(v___x_4821_);
v___x_4825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4825_, 0, v___x_4824_);
lean_ctor_set(v___x_4825_, 1, v___x_4818_);
v___x_4826_ = ((size_t)0ULL);
v___x_4827_ = lean_usize_of_nat(v___x_4819_);
v___x_4828_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4820_, v___f_4823_, v_as_4816_, v___x_4826_, v___x_4827_, v___x_4825_);
v_snd_4829_ = lean_ctor_get(v___x_4828_, 1);
lean_inc(v_snd_4829_);
lean_dec(v___x_4828_);
return v_snd_4829_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems(lean_object* v_00_u03b1_4830_, lean_object* v_as_4831_){
_start:
{
lean_object* v___x_4832_; lean_object* v___x_4833_; lean_object* v___x_4834_; lean_object* v___x_4835_; uint8_t v___x_4836_; 
v___x_4832_ = lean_unsigned_to_nat(0u);
v___x_4833_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_4834_ = lean_array_get_size(v_as_4831_);
v___x_4835_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4836_ = lean_nat_dec_lt(v___x_4832_, v___x_4834_);
if (v___x_4836_ == 0)
{
lean_dec_ref(v_as_4831_);
return v___x_4833_;
}
else
{
lean_object* v___x_4837_; lean_object* v___f_4838_; lean_object* v___x_4839_; lean_object* v___x_4840_; size_t v___x_4841_; size_t v___x_4842_; lean_object* v___x_4843_; lean_object* v_snd_4844_; 
v___x_4837_ = lean_box(v___x_4836_);
v___f_4838_ = lean_alloc_closure((void*)(l_Array_getEvenElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4838_, 0, v___x_4837_);
v___x_4839_ = lean_box(v___x_4836_);
v___x_4840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4840_, 0, v___x_4839_);
lean_ctor_set(v___x_4840_, 1, v___x_4833_);
v___x_4841_ = ((size_t)0ULL);
v___x_4842_ = lean_usize_of_nat(v___x_4834_);
v___x_4843_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4835_, v___f_4838_, v_as_4831_, v___x_4841_, v___x_4842_, v___x_4840_);
v_snd_4844_ = lean_ctor_get(v___x_4843_, 1);
lean_inc(v_snd_4844_);
lean_dec(v___x_4843_);
return v_snd_4844_;
}
}
}
static lean_object* _init_l_Array_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_4850_; lean_object* v___x_4851_; 
v___x_4850_ = ((lean_object*)(l_term_x23_x5b___x2c_x5d___closed__4));
v___x_4851_ = lean_string_length(v___x_4850_);
return v___x_4851_;
}
}
static lean_object* _init_l_Array_repr___redArg___closed__3(void){
_start:
{
lean_object* v___x_4852_; lean_object* v___x_4853_; 
v___x_4852_ = lean_obj_once(&l_Array_repr___redArg___closed__2, &l_Array_repr___redArg___closed__2_once, _init_l_Array_repr___redArg___closed__2);
v___x_4853_ = lean_nat_to_int(v___x_4852_);
return v___x_4853_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___redArg(lean_object* v_inst_4861_, lean_object* v_xs_4862_){
_start:
{
lean_object* v___x_4863_; lean_object* v___x_4864_; uint8_t v___x_4865_; 
v___x_4863_ = lean_array_get_size(v_xs_4862_);
v___x_4864_ = lean_unsigned_to_nat(0u);
v___x_4865_ = lean_nat_dec_eq(v___x_4863_, v___x_4864_);
if (v___x_4865_ == 0)
{
lean_object* v_x_4866_; lean_object* v___x_4867_; lean_object* v___x_4868_; lean_object* v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4871_; lean_object* v___x_4872_; lean_object* v___x_4873_; lean_object* v___x_4874_; lean_object* v___x_4875_; lean_object* v___x_4876_; 
v_x_4866_ = lean_alloc_closure((void*)(l_repr), 3, 2);
lean_closure_set(v_x_4866_, 0, lean_box(0));
lean_closure_set(v_x_4866_, 1, v_inst_4861_);
v___x_4867_ = lean_array_to_list(v_xs_4862_);
v___x_4868_ = ((lean_object*)(l_Array_repr___redArg___closed__1));
v___x_4869_ = l_Std_Format_joinSep___redArg(v_x_4866_, v___x_4867_, v___x_4868_);
v___x_4870_ = lean_obj_once(&l_Array_repr___redArg___closed__3, &l_Array_repr___redArg___closed__3_once, _init_l_Array_repr___redArg___closed__3);
v___x_4871_ = ((lean_object*)(l_Array_repr___redArg___closed__4));
v___x_4872_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4872_, 0, v___x_4871_);
lean_ctor_set(v___x_4872_, 1, v___x_4869_);
v___x_4873_ = ((lean_object*)(l_Array_repr___redArg___closed__5));
v___x_4874_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4874_, 0, v___x_4872_);
lean_ctor_set(v___x_4874_, 1, v___x_4873_);
v___x_4875_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4875_, 0, v___x_4870_);
lean_ctor_set(v___x_4875_, 1, v___x_4874_);
v___x_4876_ = l_Std_Format_fill(v___x_4875_);
return v___x_4876_;
}
else
{
lean_object* v___x_4877_; 
lean_dec_ref(v_xs_4862_);
lean_dec_ref(v_inst_4861_);
v___x_4877_ = ((lean_object*)(l_Array_repr___redArg___closed__7));
return v___x_4877_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr(lean_object* v_00_u03b1_4878_, lean_object* v_inst_4879_, lean_object* v_xs_4880_){
_start:
{
lean_object* v___x_4881_; 
v___x_4881_ = l_Array_repr___redArg(v_inst_4879_, v_xs_4880_);
return v___x_4881_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0(lean_object* v_inst_4882_, lean_object* v_xs_4883_, lean_object* v_x_4884_){
_start:
{
lean_object* v___x_4885_; 
v___x_4885_ = l_Array_repr___redArg(v_inst_4882_, v_xs_4883_);
return v___x_4885_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0___boxed(lean_object* v_inst_4886_, lean_object* v_xs_4887_, lean_object* v_x_4888_){
_start:
{
lean_object* v_res_4889_; 
v_res_4889_ = l_Array_instRepr___redArg___lam__0(v_inst_4886_, v_xs_4887_, v_x_4888_);
lean_dec(v_x_4888_);
return v_res_4889_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg(lean_object* v_inst_4890_){
_start:
{
lean_object* v___f_4891_; 
v___f_4891_ = lean_alloc_closure((void*)(l_Array_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4891_, 0, v_inst_4890_);
return v___f_4891_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr(lean_object* v_00_u03b1_4892_, lean_object* v_inst_4893_){
_start:
{
lean_object* v___f_4894_; 
v___f_4894_ = lean_alloc_closure((void*)(l_Array_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4894_, 0, v_inst_4893_);
return v___f_4894_;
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
