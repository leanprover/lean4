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
LEAN_EXPORT lean_object* l_Array_pop___boxed(lean_object* v_00_u03b1_162_, lean_object* v_xs_163_){
_start:
{
lean_object* v_res_164_; 
v_res_164_ = lean_array_pop(v_xs_163_);
return v_res_164_;
}
}
LEAN_EXPORT lean_object* l_Array_markLinear___boxed(lean_object* v_00_u03b1_167_, lean_object* v_xs_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = lean_array_mark_linear(v_xs_168_);
return v_res_169_;
}
}
LEAN_EXPORT lean_object* l_Array_propagateMark___boxed(lean_object* v_00_u03b1_174_, lean_object* v_00_u03b2_175_, lean_object* v_xs_176_, lean_object* v_ys_177_){
_start:
{
lean_object* v_res_178_; 
v_res_178_ = lean_array_propagate_mark(v_xs_176_, v_ys_177_);
lean_dec_ref(v_xs_176_);
return v_res_178_;
}
}
LEAN_EXPORT lean_object* l_Array_replicate___boxed(lean_object* v_00_u03b1_182_, lean_object* v_n_183_, lean_object* v_v_184_){
_start:
{
lean_object* v_res_185_; 
v_res_185_ = lean_mk_array(v_n_183_, v_v_184_);
return v_res_185_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__9(void){
_start:
{
lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_205_ = ((lean_object*)(l_Array_swap___auto__1___closed__8));
v___x_206_ = l_Lean_mkAtom(v___x_205_);
return v___x_206_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__10(void){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_207_ = lean_obj_once(&l_Array_swap___auto__1___closed__9, &l_Array_swap___auto__1___closed__9_once, _init_l_Array_swap___auto__1___closed__9);
v___x_208_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_209_ = lean_array_push(v___x_208_, v___x_207_);
return v___x_209_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__11(void){
_start:
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_210_ = lean_obj_once(&l_Array_swap___auto__1___closed__10, &l_Array_swap___auto__1___closed__10_once, _init_l_Array_swap___auto__1___closed__10);
v___x_211_ = ((lean_object*)(l_Array_swap___auto__1___closed__7));
v___x_212_ = lean_box(2);
v___x_213_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
lean_ctor_set(v___x_213_, 1, v___x_211_);
lean_ctor_set(v___x_213_, 2, v___x_210_);
return v___x_213_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__12(void){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_214_ = lean_obj_once(&l_Array_swap___auto__1___closed__11, &l_Array_swap___auto__1___closed__11_once, _init_l_Array_swap___auto__1___closed__11);
v___x_215_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_216_ = lean_array_push(v___x_215_, v___x_214_);
return v___x_216_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__13(void){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_217_ = lean_obj_once(&l_Array_swap___auto__1___closed__12, &l_Array_swap___auto__1___closed__12_once, _init_l_Array_swap___auto__1___closed__12);
v___x_218_ = ((lean_object*)(l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__13));
v___x_219_ = lean_box(2);
v___x_220_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_220_, 0, v___x_219_);
lean_ctor_set(v___x_220_, 1, v___x_218_);
lean_ctor_set(v___x_220_, 2, v___x_217_);
return v___x_220_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__14(void){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_221_ = lean_obj_once(&l_Array_swap___auto__1___closed__13, &l_Array_swap___auto__1___closed__13_once, _init_l_Array_swap___auto__1___closed__13);
v___x_222_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_223_ = lean_array_push(v___x_222_, v___x_221_);
return v___x_223_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__15(void){
_start:
{
lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_224_ = lean_obj_once(&l_Array_swap___auto__1___closed__14, &l_Array_swap___auto__1___closed__14_once, _init_l_Array_swap___auto__1___closed__14);
v___x_225_ = ((lean_object*)(l_Array_swap___auto__1___closed__5));
v___x_226_ = lean_box(2);
v___x_227_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_227_, 0, v___x_226_);
lean_ctor_set(v___x_227_, 1, v___x_225_);
lean_ctor_set(v___x_227_, 2, v___x_224_);
return v___x_227_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__16(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_228_ = lean_obj_once(&l_Array_swap___auto__1___closed__15, &l_Array_swap___auto__1___closed__15_once, _init_l_Array_swap___auto__1___closed__15);
v___x_229_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_230_ = lean_array_push(v___x_229_, v___x_228_);
return v___x_230_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__17(void){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_231_ = lean_obj_once(&l_Array_swap___auto__1___closed__16, &l_Array_swap___auto__1___closed__16_once, _init_l_Array_swap___auto__1___closed__16);
v___x_232_ = ((lean_object*)(l_Array_swap___auto__1___closed__2));
v___x_233_ = lean_box(2);
v___x_234_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_234_, 0, v___x_233_);
lean_ctor_set(v___x_234_, 1, v___x_232_);
lean_ctor_set(v___x_234_, 2, v___x_231_);
return v___x_234_;
}
}
static lean_object* _init_l_Array_swap___auto__1(void){
_start:
{
lean_object* v___x_235_; 
v___x_235_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_235_;
}
}
static lean_object* _init_l_Array_swap___auto__3(void){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Array_swap___boxed(lean_object* v_00_u03b1_243_, lean_object* v_xs_244_, lean_object* v_i_245_, lean_object* v_j_246_, lean_object* v_hi_247_, lean_object* v_hj_248_){
_start:
{
lean_object* v_res_249_; 
v_res_249_ = lean_array_fswap(v_xs_244_, v_i_245_, v_j_246_);
lean_dec(v_j_246_);
lean_dec(v_i_245_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l_Array_swapIfInBounds___boxed(lean_object* v_00_u03b1_254_, lean_object* v_xs_255_, lean_object* v_i_256_, lean_object* v_j_257_){
_start:
{
lean_object* v_res_258_; 
v_res_258_ = lean_array_swap(v_xs_255_, v_i_256_, v_j_257_);
lean_dec(v_j_257_);
lean_dec(v_i_256_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0(lean_object* v_xs_259_, size_t v_i_260_, lean_object* v_h_261_){
_start:
{
lean_object* v___x_262_; 
v___x_262_ = lean_array_uget_borrowed(v_xs_259_, v_i_260_);
lean_inc(v___x_262_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0___boxed(lean_object* v_xs_263_, lean_object* v_i_264_, lean_object* v_h_265_){
_start:
{
size_t v_i_boxed_266_; lean_object* v_res_267_; 
v_i_boxed_266_ = lean_unbox_usize(v_i_264_);
lean_dec(v_i_264_);
v_res_267_ = l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0(v_xs_263_, v_i_boxed_266_, v_h_265_);
lean_dec_ref(v_xs_263_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg(){
_start:
{
lean_object* v___f_270_; 
v___f_270_ = ((lean_object*)(l_Array_instGetElemUSizeLtNatToNatSize___redArg___closed__0));
return v___f_270_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___boxed(lean_object* v___dummy_271_){
_start:
{
lean_object* v_res_272_; 
v_res_272_ = l_Array_instGetElemUSizeLtNatToNatSize___redArg();
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize(lean_object* v_00_u03b1_273_){
_start:
{
lean_object* v___f_274_; 
v___f_274_ = ((lean_object*)(l_Array_instGetElemUSizeLtNatToNatSize___redArg___closed__0));
return v___f_274_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_278_; 
v___x_278_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection___redArg___boxed(lean_object* v___dummy_279_){
_start:
{
lean_object* v_res_280_; 
v_res_280_ = l_Array_instEmptyCollection___redArg();
return v_res_280_;
}
}
static lean_object* _init_l_Array_instEmptyCollection___closed__0(void){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = l_Array_instEmptyCollection___redArg();
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection(lean_object* v_00_u03b1_282_){
_start:
{
lean_object* v___x_283_; 
v___x_283_ = lean_obj_once(&l_Array_instEmptyCollection___closed__0, &l_Array_instEmptyCollection___closed__0_once, _init_l_Array_instEmptyCollection___closed__0);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited___redArg(){
_start:
{
lean_object* v___x_285_; 
v___x_285_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
return v___x_285_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited___redArg___boxed(lean_object* v___dummy_286_){
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l_Array_instInhabited___redArg();
return v_res_287_;
}
}
static lean_object* _init_l_Array_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_288_; 
v___x_288_ = l_Array_instInhabited___redArg();
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited(lean_object* v_00_u03b1_289_){
_start:
{
lean_object* v___x_290_; 
v___x_290_ = lean_obj_once(&l_Array_instInhabited___closed__0, &l_Array_instInhabited___closed__0_once, _init_l_Array_instInhabited___closed__0);
return v___x_290_;
}
}
LEAN_EXPORT uint8_t l_Array_isEmpty___redArg(lean_object* v_xs_291_){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_292_ = lean_array_get_size(v_xs_291_);
v___x_293_ = lean_unsigned_to_nat(0u);
v___x_294_ = lean_nat_dec_eq(v___x_292_, v___x_293_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l_Array_isEmpty___redArg___boxed(lean_object* v_xs_295_){
_start:
{
uint8_t v_res_296_; lean_object* v_r_297_; 
v_res_296_ = l_Array_isEmpty___redArg(v_xs_295_);
lean_dec_ref(v_xs_295_);
v_r_297_ = lean_box(v_res_296_);
return v_r_297_;
}
}
LEAN_EXPORT uint8_t l_Array_isEmpty(lean_object* v_00_u03b1_298_, lean_object* v_xs_299_){
_start:
{
lean_object* v___x_300_; lean_object* v___x_301_; uint8_t v___x_302_; 
v___x_300_ = lean_array_get_size(v_xs_299_);
v___x_301_ = lean_unsigned_to_nat(0u);
v___x_302_ = lean_nat_dec_eq(v___x_300_, v___x_301_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l_Array_isEmpty___boxed(lean_object* v_00_u03b1_303_, lean_object* v_xs_304_){
_start:
{
uint8_t v_res_305_; lean_object* v_r_306_; 
v_res_305_ = l_Array_isEmpty(v_00_u03b1_303_, v_xs_304_);
lean_dec_ref(v_xs_304_);
v_r_306_ = lean_box(v_res_305_);
return v_r_306_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___redArg(lean_object* v_xs_307_, lean_object* v_ys_308_, lean_object* v_p_309_, lean_object* v_x_310_){
_start:
{
lean_object* v_zero_311_; uint8_t v_isZero_312_; 
v_zero_311_ = lean_unsigned_to_nat(0u);
v_isZero_312_ = lean_nat_dec_eq(v_x_310_, v_zero_311_);
if (v_isZero_312_ == 1)
{
lean_dec(v_x_310_);
lean_dec_ref(v_p_309_);
return v_isZero_312_;
}
else
{
lean_object* v_one_313_; lean_object* v_n_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; uint8_t v___x_318_; 
v_one_313_ = lean_unsigned_to_nat(1u);
v_n_314_ = lean_nat_sub(v_x_310_, v_one_313_);
lean_dec(v_x_310_);
v___x_315_ = lean_array_fget_borrowed(v_xs_307_, v_n_314_);
v___x_316_ = lean_array_fget_borrowed(v_ys_308_, v_n_314_);
lean_inc_ref(v_p_309_);
lean_inc(v___x_316_);
lean_inc(v___x_315_);
v___x_317_ = lean_apply_2(v_p_309_, v___x_315_, v___x_316_);
v___x_318_ = lean_unbox(v___x_317_);
if (v___x_318_ == 0)
{
uint8_t v___x_319_; 
lean_dec(v_n_314_);
lean_dec_ref(v_p_309_);
v___x_319_ = lean_unbox(v___x_317_);
return v___x_319_;
}
else
{
v_x_310_ = v_n_314_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___redArg___boxed(lean_object* v_xs_321_, lean_object* v_ys_322_, lean_object* v_p_323_, lean_object* v_x_324_){
_start:
{
uint8_t v_res_325_; lean_object* v_r_326_; 
v_res_325_ = l_Array_isEqvAux___redArg(v_xs_321_, v_ys_322_, v_p_323_, v_x_324_);
lean_dec_ref(v_ys_322_);
lean_dec_ref(v_xs_321_);
v_r_326_ = lean_box(v_res_325_);
return v_r_326_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux(lean_object* v_00_u03b1_327_, lean_object* v_xs_328_, lean_object* v_ys_329_, lean_object* v_hsz_330_, lean_object* v_p_331_, lean_object* v_x_332_, lean_object* v_x_333_){
_start:
{
uint8_t v___x_334_; 
v___x_334_ = l_Array_isEqvAux___redArg(v_xs_328_, v_ys_329_, v_p_331_, v_x_332_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___boxed(lean_object* v_00_u03b1_335_, lean_object* v_xs_336_, lean_object* v_ys_337_, lean_object* v_hsz_338_, lean_object* v_p_339_, lean_object* v_x_340_, lean_object* v_x_341_){
_start:
{
uint8_t v_res_342_; lean_object* v_r_343_; 
v_res_342_ = l_Array_isEqvAux(v_00_u03b1_335_, v_xs_336_, v_ys_337_, v_hsz_338_, v_p_339_, v_x_340_, v_x_341_);
lean_dec_ref(v_ys_337_);
lean_dec_ref(v_xs_336_);
v_r_343_ = lean_box(v_res_342_);
return v_r_343_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqv___redArg(lean_object* v_xs_344_, lean_object* v_ys_345_, lean_object* v_p_346_){
_start:
{
lean_object* v___x_347_; lean_object* v___x_348_; uint8_t v___x_349_; 
v___x_347_ = lean_array_get_size(v_xs_344_);
v___x_348_ = lean_array_get_size(v_ys_345_);
v___x_349_ = lean_nat_dec_eq(v___x_347_, v___x_348_);
if (v___x_349_ == 0)
{
lean_dec_ref(v_p_346_);
return v___x_349_;
}
else
{
uint8_t v___x_350_; 
v___x_350_ = l_Array_isEqvAux___redArg(v_xs_344_, v_ys_345_, v_p_346_, v___x_347_);
return v___x_350_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqv___redArg___boxed(lean_object* v_xs_351_, lean_object* v_ys_352_, lean_object* v_p_353_){
_start:
{
uint8_t v_res_354_; lean_object* v_r_355_; 
v_res_354_ = l_Array_isEqv___redArg(v_xs_351_, v_ys_352_, v_p_353_);
lean_dec_ref(v_ys_352_);
lean_dec_ref(v_xs_351_);
v_r_355_ = lean_box(v_res_354_);
return v_r_355_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqv(lean_object* v_00_u03b1_356_, lean_object* v_xs_357_, lean_object* v_ys_358_, lean_object* v_p_359_){
_start:
{
lean_object* v___x_360_; lean_object* v___x_361_; uint8_t v___x_362_; 
v___x_360_ = lean_array_get_size(v_xs_357_);
v___x_361_ = lean_array_get_size(v_ys_358_);
v___x_362_ = lean_nat_dec_eq(v___x_360_, v___x_361_);
if (v___x_362_ == 0)
{
lean_dec_ref(v_p_359_);
return v___x_362_;
}
else
{
uint8_t v___x_363_; 
v___x_363_ = l_Array_isEqvAux___redArg(v_xs_357_, v_ys_358_, v_p_359_, v___x_360_);
return v___x_363_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqv___boxed(lean_object* v_00_u03b1_364_, lean_object* v_xs_365_, lean_object* v_ys_366_, lean_object* v_p_367_){
_start:
{
uint8_t v_res_368_; lean_object* v_r_369_; 
v_res_368_ = l_Array_isEqv(v_00_u03b1_364_, v_xs_365_, v_ys_366_, v_p_367_);
lean_dec_ref(v_ys_366_);
lean_dec_ref(v_xs_365_);
v_r_369_ = lean_box(v_res_368_);
return v_r_369_;
}
}
LEAN_EXPORT uint8_t l_Array_instBEq___redArg___lam__0(lean_object* v_inst_370_, lean_object* v_xs_371_, lean_object* v_ys_372_){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; uint8_t v___x_375_; 
v___x_373_ = lean_array_get_size(v_xs_371_);
v___x_374_ = lean_array_get_size(v_ys_372_);
v___x_375_ = lean_nat_dec_eq(v___x_373_, v___x_374_);
if (v___x_375_ == 0)
{
lean_dec_ref(v_inst_370_);
return v___x_375_;
}
else
{
uint8_t v___x_376_; 
v___x_376_ = l_Array_isEqvAux___redArg(v_xs_371_, v_ys_372_, v_inst_370_, v___x_373_);
return v___x_376_;
}
}
}
LEAN_EXPORT lean_object* l_Array_instBEq___redArg___lam__0___boxed(lean_object* v_inst_377_, lean_object* v_xs_378_, lean_object* v_ys_379_){
_start:
{
uint8_t v_res_380_; lean_object* v_r_381_; 
v_res_380_ = l_Array_instBEq___redArg___lam__0(v_inst_377_, v_xs_378_, v_ys_379_);
lean_dec_ref(v_ys_379_);
lean_dec_ref(v_xs_378_);
v_r_381_ = lean_box(v_res_380_);
return v_r_381_;
}
}
LEAN_EXPORT lean_object* l_Array_instBEq___redArg(lean_object* v_inst_382_){
_start:
{
lean_object* v___f_383_; 
v___f_383_ = lean_alloc_closure((void*)(l_Array_instBEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_383_, 0, v_inst_382_);
return v___f_383_;
}
}
LEAN_EXPORT lean_object* l_Array_instBEq(lean_object* v_00_u03b1_384_, lean_object* v_inst_385_){
_start:
{
lean_object* v___f_386_; 
v___f_386_ = lean_alloc_closure((void*)(l_Array_instBEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_386_, 0, v_inst_385_);
return v___f_386_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___redArg(lean_object* v_n_387_, lean_object* v_f_388_, lean_object* v_acc_389_, lean_object* v_i_390_){
_start:
{
lean_object* v_zero_391_; uint8_t v_isZero_392_; 
v_zero_391_ = lean_unsigned_to_nat(0u);
v_isZero_392_ = lean_nat_dec_eq(v_i_390_, v_zero_391_);
if (v_isZero_392_ == 1)
{
lean_dec(v_i_390_);
lean_dec(v_f_388_);
return v_acc_389_;
}
else
{
lean_object* v_one_393_; lean_object* v_n_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v_one_393_ = lean_unsigned_to_nat(1u);
v_n_394_ = lean_nat_sub(v_i_390_, v_one_393_);
lean_dec(v_i_390_);
v___x_395_ = lean_nat_sub(v_n_387_, v_n_394_);
v___x_396_ = lean_nat_sub(v___x_395_, v_one_393_);
lean_dec(v___x_395_);
lean_inc(v_f_388_);
v___x_397_ = lean_apply_1(v_f_388_, v___x_396_);
v___x_398_ = lean_array_push(v_acc_389_, v___x_397_);
v_acc_389_ = v___x_398_;
v_i_390_ = v_n_394_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___redArg___boxed(lean_object* v_n_400_, lean_object* v_f_401_, lean_object* v_acc_402_, lean_object* v_i_403_){
_start:
{
lean_object* v_res_404_; 
v_res_404_ = l_Array_ofFn_go___redArg(v_n_400_, v_f_401_, v_acc_402_, v_i_403_);
lean_dec(v_n_400_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go(lean_object* v_00_u03b1_405_, lean_object* v_n_406_, lean_object* v_f_407_, lean_object* v_acc_408_, lean_object* v_i_409_, lean_object* v_a_410_){
_start:
{
lean_object* v___x_411_; 
v___x_411_ = l_Array_ofFn_go___redArg(v_n_406_, v_f_407_, v_acc_408_, v_i_409_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___boxed(lean_object* v_00_u03b1_412_, lean_object* v_n_413_, lean_object* v_f_414_, lean_object* v_acc_415_, lean_object* v_i_416_, lean_object* v_a_417_){
_start:
{
lean_object* v_res_418_; 
v_res_418_ = l_Array_ofFn_go(v_00_u03b1_412_, v_n_413_, v_f_414_, v_acc_415_, v_i_416_, v_a_417_);
lean_dec(v_n_413_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn___redArg(lean_object* v_n_419_, lean_object* v_f_420_){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_421_ = lean_mk_empty_array_with_capacity(v_n_419_);
lean_inc(v_n_419_);
v___x_422_ = l_Array_ofFn_go___redArg(v_n_419_, v_f_420_, v___x_421_, v_n_419_);
lean_dec(v_n_419_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn(lean_object* v_00_u03b1_423_, lean_object* v_n_424_, lean_object* v_f_425_){
_start:
{
lean_object* v___x_426_; 
v___x_426_ = l_Array_ofFn___redArg(v_n_424_, v_f_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Array_range___lam__0(lean_object* v_i_427_){
_start:
{
lean_inc(v_i_427_);
return v_i_427_;
}
}
LEAN_EXPORT lean_object* l_Array_range___lam__0___boxed(lean_object* v_i_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = l_Array_range___lam__0(v_i_428_);
lean_dec(v_i_428_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Array_range(lean_object* v_n_431_){
_start:
{
lean_object* v___f_432_; lean_object* v___x_433_; 
v___f_432_ = ((lean_object*)(l_Array_range___closed__0));
v___x_433_ = l_Array_ofFn___redArg(v_n_431_, v___f_432_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27___lam__0(lean_object* v_step_434_, lean_object* v_start_435_, lean_object* v_i_436_){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_437_ = lean_nat_mul(v_step_434_, v_i_436_);
v___x_438_ = lean_nat_add(v_start_435_, v___x_437_);
lean_dec(v___x_437_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27___lam__0___boxed(lean_object* v_step_439_, lean_object* v_start_440_, lean_object* v_i_441_){
_start:
{
lean_object* v_res_442_; 
v_res_442_ = l_Array_range_x27___lam__0(v_step_439_, v_start_440_, v_i_441_);
lean_dec(v_i_441_);
lean_dec(v_start_440_);
lean_dec(v_step_439_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27(lean_object* v_start_443_, lean_object* v_size_444_, lean_object* v_step_445_){
_start:
{
lean_object* v___f_446_; lean_object* v___x_447_; 
v___f_446_ = lean_alloc_closure((void*)(l_Array_range_x27___lam__0___boxed), 3, 2);
lean_closure_set(v___f_446_, 0, v_step_445_);
lean_closure_set(v___f_446_, 1, v_start_443_);
v___x_447_ = l_Array_ofFn___redArg(v_size_444_, v___f_446_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l_Array_singleton___redArg(lean_object* v_v_448_){
_start:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_449_ = lean_unsigned_to_nat(1u);
v___x_450_ = lean_mk_empty_array_with_capacity(v___x_449_);
v___x_451_ = lean_array_push(v___x_450_, v_v_448_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Array_singleton(lean_object* v_00_u03b1_452_, lean_object* v_v_453_){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_454_ = lean_unsigned_to_nat(1u);
v___x_455_ = lean_mk_empty_array_with_capacity(v___x_454_);
v___x_456_ = lean_array_push(v___x_455_, v_v_453_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___redArg(lean_object* v_inst_457_, lean_object* v_xs_458_){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_459_ = lean_array_get_size(v_xs_458_);
v___x_460_ = lean_unsigned_to_nat(1u);
v___x_461_ = lean_nat_sub(v___x_459_, v___x_460_);
v___x_462_ = lean_array_get_borrowed(v_inst_457_, v_xs_458_, v___x_461_);
lean_dec(v___x_461_);
lean_inc(v___x_462_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___redArg___boxed(lean_object* v_inst_463_, lean_object* v_xs_464_){
_start:
{
lean_object* v_res_465_; 
v_res_465_ = l_Array_back_x21___redArg(v_inst_463_, v_xs_464_);
lean_dec_ref(v_xs_464_);
lean_dec(v_inst_463_);
return v_res_465_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21(lean_object* v_00_u03b1_466_, lean_object* v_inst_467_, lean_object* v_xs_468_){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_469_ = lean_array_get_size(v_xs_468_);
v___x_470_ = lean_unsigned_to_nat(1u);
v___x_471_ = lean_nat_sub(v___x_469_, v___x_470_);
v___x_472_ = lean_array_get_borrowed(v_inst_467_, v_xs_468_, v___x_471_);
lean_dec(v___x_471_);
lean_inc(v___x_472_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___boxed(lean_object* v_00_u03b1_473_, lean_object* v_inst_474_, lean_object* v_xs_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l_Array_back_x21(v_00_u03b1_473_, v_inst_474_, v_xs_475_);
lean_dec_ref(v_xs_475_);
lean_dec(v_inst_474_);
return v_res_476_;
}
}
static lean_object* _init_l_Array_back___auto__1(void){
_start:
{
lean_object* v___x_477_; 
v___x_477_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_Array_back___redArg(lean_object* v_xs_478_){
_start:
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_479_ = lean_array_get_size(v_xs_478_);
v___x_480_ = lean_unsigned_to_nat(1u);
v___x_481_ = lean_nat_sub(v___x_479_, v___x_480_);
v___x_482_ = lean_array_fget_borrowed(v_xs_478_, v___x_481_);
lean_dec(v___x_481_);
lean_inc(v___x_482_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Array_back___redArg___boxed(lean_object* v_xs_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_Array_back___redArg(v_xs_483_);
lean_dec_ref(v_xs_483_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l_Array_back(lean_object* v_00_u03b1_485_, lean_object* v_xs_486_, lean_object* v_h_487_){
_start:
{
lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_488_ = lean_array_get_size(v_xs_486_);
v___x_489_ = lean_unsigned_to_nat(1u);
v___x_490_ = lean_nat_sub(v___x_488_, v___x_489_);
v___x_491_ = lean_array_fget_borrowed(v_xs_486_, v___x_490_);
lean_dec(v___x_490_);
lean_inc(v___x_491_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l_Array_back___boxed(lean_object* v_00_u03b1_492_, lean_object* v_xs_493_, lean_object* v_h_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l_Array_back(v_00_u03b1_492_, v_xs_493_, v_h_494_);
lean_dec_ref(v_xs_493_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___redArg(lean_object* v_xs_496_){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v___x_500_; 
v___x_497_ = lean_array_get_size(v_xs_496_);
v___x_498_ = lean_unsigned_to_nat(1u);
v___x_499_ = lean_nat_sub(v___x_497_, v___x_498_);
v___x_500_ = lean_nat_dec_lt(v___x_499_, v___x_497_);
if (v___x_500_ == 0)
{
lean_object* v___x_501_; 
lean_dec(v___x_499_);
v___x_501_ = lean_box(0);
return v___x_501_;
}
else
{
lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_502_ = lean_array_fget_borrowed(v_xs_496_, v___x_499_);
lean_dec(v___x_499_);
lean_inc(v___x_502_);
v___x_503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_503_, 0, v___x_502_);
return v___x_503_;
}
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___redArg___boxed(lean_object* v_xs_504_){
_start:
{
lean_object* v_res_505_; 
v_res_505_ = l_Array_back_x3f___redArg(v_xs_504_);
lean_dec_ref(v_xs_504_);
return v_res_505_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f(lean_object* v_00_u03b1_506_, lean_object* v_xs_507_){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; uint8_t v___x_511_; 
v___x_508_ = lean_array_get_size(v_xs_507_);
v___x_509_ = lean_unsigned_to_nat(1u);
v___x_510_ = lean_nat_sub(v___x_508_, v___x_509_);
v___x_511_ = lean_nat_dec_lt(v___x_510_, v___x_508_);
if (v___x_511_ == 0)
{
lean_object* v___x_512_; 
lean_dec(v___x_510_);
v___x_512_ = lean_box(0);
return v___x_512_;
}
else
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = lean_array_fget_borrowed(v_xs_507_, v___x_510_);
lean_dec(v___x_510_);
lean_inc(v___x_513_);
v___x_514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_514_, 0, v___x_513_);
return v___x_514_;
}
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___boxed(lean_object* v_00_u03b1_515_, lean_object* v_xs_516_){
_start:
{
lean_object* v_res_517_; 
v_res_517_ = l_Array_back_x3f(v_00_u03b1_515_, v_xs_516_);
lean_dec_ref(v_xs_516_);
return v_res_517_;
}
}
static lean_object* _init_l_Array_swapAt___auto__1(void){
_start:
{
lean_object* v___x_518_; 
v___x_518_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___redArg(lean_object* v_xs_519_, lean_object* v_i_520_, lean_object* v_v_521_){
_start:
{
lean_object* v_e_522_; lean_object* v_xs_x27_523_; lean_object* v___x_524_; 
v_e_522_ = lean_array_fget(v_xs_519_, v_i_520_);
v_xs_x27_523_ = lean_array_fset(v_xs_519_, v_i_520_, v_v_521_);
v___x_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_524_, 0, v_e_522_);
lean_ctor_set(v___x_524_, 1, v_xs_x27_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___redArg___boxed(lean_object* v_xs_525_, lean_object* v_i_526_, lean_object* v_v_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l_Array_swapAt___redArg(v_xs_525_, v_i_526_, v_v_527_);
lean_dec(v_i_526_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt(lean_object* v_00_u03b1_529_, lean_object* v_xs_530_, lean_object* v_i_531_, lean_object* v_v_532_, lean_object* v_hi_533_){
_start:
{
lean_object* v_e_534_; lean_object* v_xs_x27_535_; lean_object* v___x_536_; 
v_e_534_ = lean_array_fget(v_xs_530_, v_i_531_);
v_xs_x27_535_ = lean_array_fset(v_xs_530_, v_i_531_, v_v_532_);
v___x_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_536_, 0, v_e_534_);
lean_ctor_set(v___x_536_, 1, v_xs_x27_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___boxed(lean_object* v_00_u03b1_537_, lean_object* v_xs_538_, lean_object* v_i_539_, lean_object* v_v_540_, lean_object* v_hi_541_){
_start:
{
lean_object* v_res_542_; 
v_res_542_ = l_Array_swapAt(v_00_u03b1_537_, v_xs_538_, v_i_539_, v_v_540_, v_hi_541_);
lean_dec(v_i_539_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg(lean_object* v_xs_547_, lean_object* v_i_548_, lean_object* v_v_549_){
_start:
{
lean_object* v___x_550_; uint8_t v___x_551_; 
v___x_550_ = lean_array_get_size(v_xs_547_);
v___x_551_ = lean_nat_dec_lt(v_i_548_, v___x_550_);
if (v___x_551_ == 0)
{
lean_object* v_this_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v_this_552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_552_, 0, v_v_549_);
lean_ctor_set(v_this_552_, 1, v_xs_547_);
v___x_553_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_554_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__1));
v___x_555_ = lean_unsigned_to_nat(463u);
v___x_556_ = lean_unsigned_to_nat(4u);
v___x_557_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__2));
v___x_558_ = l_Nat_reprFast(v_i_548_);
v___x_559_ = lean_string_append(v___x_557_, v___x_558_);
lean_dec_ref(v___x_558_);
v___x_560_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__3));
v___x_561_ = lean_string_append(v___x_559_, v___x_560_);
v___x_562_ = l_mkPanicMessageWithDecl(v___x_553_, v___x_554_, v___x_555_, v___x_556_, v___x_561_);
lean_dec_ref(v___x_561_);
v___x_563_ = l_panic___redArg(v_this_552_, v___x_562_);
lean_dec_ref_known(v_this_552_, 2);
return v___x_563_;
}
else
{
lean_object* v_e_564_; lean_object* v_xs_x27_565_; lean_object* v___x_566_; 
v_e_564_ = lean_array_fget(v_xs_547_, v_i_548_);
v_xs_x27_565_ = lean_array_fset(v_xs_547_, v_i_548_, v_v_549_);
v___x_566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_566_, 0, v_e_564_);
lean_ctor_set(v___x_566_, 1, v_xs_x27_565_);
return v___x_566_;
}
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg___boxed(lean_object* v_xs_567_, lean_object* v_i_568_, lean_object* v_v_569_){
_start:
{
lean_object* v_res_570_; 
v_res_570_ = l_Array_swapAt_x21___redArg(v_xs_567_, v_i_568_, v_v_569_);
lean_dec(v_i_568_);
return v_res_570_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21(lean_object* v_00_u03b1_571_, lean_object* v_xs_572_, lean_object* v_i_573_, lean_object* v_v_574_){
_start:
{
lean_object* v___x_575_; uint8_t v___x_576_; 
v___x_575_ = lean_array_get_size(v_xs_572_);
v___x_576_ = lean_nat_dec_lt(v_i_573_, v___x_575_);
if (v___x_576_ == 0)
{
lean_object* v_this_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
v_this_577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_577_, 0, v_v_574_);
lean_ctor_set(v_this_577_, 1, v_xs_572_);
v___x_578_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_579_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__1));
v___x_580_ = lean_unsigned_to_nat(463u);
v___x_581_ = lean_unsigned_to_nat(4u);
v___x_582_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__2));
v___x_583_ = l_Nat_reprFast(v_i_573_);
v___x_584_ = lean_string_append(v___x_582_, v___x_583_);
lean_dec_ref(v___x_583_);
v___x_585_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__3));
v___x_586_ = lean_string_append(v___x_584_, v___x_585_);
v___x_587_ = l_mkPanicMessageWithDecl(v___x_578_, v___x_579_, v___x_580_, v___x_581_, v___x_586_);
lean_dec_ref(v___x_586_);
v___x_588_ = l_panic___redArg(v_this_577_, v___x_587_);
lean_dec_ref_known(v_this_577_, 2);
return v___x_588_;
}
else
{
lean_object* v_e_589_; lean_object* v_xs_x27_590_; lean_object* v___x_591_; 
v_e_589_ = lean_array_fget(v_xs_572_, v_i_573_);
v_xs_x27_590_ = lean_array_fset(v_xs_572_, v_i_573_, v_v_574_);
v___x_591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_591_, 0, v_e_589_);
lean_ctor_set(v___x_591_, 1, v_xs_x27_590_);
return v___x_591_;
}
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___boxed(lean_object* v_00_u03b1_592_, lean_object* v_xs_593_, lean_object* v_i_594_, lean_object* v_v_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_Array_swapAt_x21(v_00_u03b1_592_, v_xs_593_, v_i_594_, v_v_595_);
lean_dec(v_i_594_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(lean_object* v_x_597_, lean_object* v_x_598_){
_start:
{
lean_object* v_zero_599_; uint8_t v_isZero_600_; 
v_zero_599_ = lean_unsigned_to_nat(0u);
v_isZero_600_ = lean_nat_dec_eq(v_x_597_, v_zero_599_);
if (v_isZero_600_ == 1)
{
lean_dec(v_x_597_);
return v_x_598_;
}
else
{
lean_object* v_one_601_; lean_object* v_n_602_; lean_object* v___x_603_; 
v_one_601_ = lean_unsigned_to_nat(1u);
v_n_602_ = lean_nat_sub(v_x_597_, v_one_601_);
lean_dec(v_x_597_);
v___x_603_ = lean_array_pop(v_x_598_);
v_x_597_ = v_n_602_;
v_x_598_ = v___x_603_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop(lean_object* v_00_u03b1_605_, lean_object* v_x_606_, lean_object* v_x_607_){
_start:
{
lean_object* v___x_608_; 
v___x_608_ = l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(v_x_606_, v_x_607_);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___redArg(lean_object* v_xs_609_, lean_object* v_n_610_){
_start:
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; 
v___x_611_ = lean_array_get_size(v_xs_609_);
v___x_612_ = lean_nat_sub(v___x_611_, v_n_610_);
v___x_613_ = l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(v___x_612_, v_xs_609_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___redArg___boxed(lean_object* v_xs_614_, lean_object* v_n_615_){
_start:
{
lean_object* v_res_616_; 
v_res_616_ = l_Array_shrink___redArg(v_xs_614_, v_n_615_);
lean_dec(v_n_615_);
return v_res_616_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink(lean_object* v_00_u03b1_617_, lean_object* v_xs_618_, lean_object* v_n_619_){
_start:
{
lean_object* v___x_620_; 
v___x_620_ = l_Array_shrink___redArg(v_xs_618_, v_n_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___boxed(lean_object* v_00_u03b1_621_, lean_object* v_xs_622_, lean_object* v_n_623_){
_start:
{
lean_object* v_res_624_; 
v_res_624_ = l_Array_shrink(v_00_u03b1_621_, v_xs_622_, v_n_623_);
lean_dec(v_n_623_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l_Array_take___redArg(lean_object* v_xs_625_, lean_object* v_i_626_){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_627_ = lean_unsigned_to_nat(0u);
v___x_628_ = l_Array_extract___redArg(v_xs_625_, v___x_627_, v_i_626_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_Array_take___redArg___boxed(lean_object* v_xs_629_, lean_object* v_i_630_){
_start:
{
lean_object* v_res_631_; 
v_res_631_ = l_Array_take___redArg(v_xs_629_, v_i_630_);
lean_dec_ref(v_xs_629_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l_Array_take(lean_object* v_00_u03b1_632_, lean_object* v_xs_633_, lean_object* v_i_634_){
_start:
{
lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_635_ = lean_unsigned_to_nat(0u);
v___x_636_ = l_Array_extract___redArg(v_xs_633_, v___x_635_, v_i_634_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l_Array_take___boxed(lean_object* v_00_u03b1_637_, lean_object* v_xs_638_, lean_object* v_i_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l_Array_take(v_00_u03b1_637_, v_xs_638_, v_i_639_);
lean_dec_ref(v_xs_638_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___redArg(lean_object* v_xs_641_, lean_object* v_i_642_){
_start:
{
lean_object* v___x_643_; lean_object* v___x_644_; 
v___x_643_ = lean_array_get_size(v_xs_641_);
v___x_644_ = l_Array_extract___redArg(v_xs_641_, v_i_642_, v___x_643_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___redArg___boxed(lean_object* v_xs_645_, lean_object* v_i_646_){
_start:
{
lean_object* v_res_647_; 
v_res_647_ = l_Array_drop___redArg(v_xs_645_, v_i_646_);
lean_dec_ref(v_xs_645_);
return v_res_647_;
}
}
LEAN_EXPORT lean_object* l_Array_drop(lean_object* v_00_u03b1_648_, lean_object* v_xs_649_, lean_object* v_i_650_){
_start:
{
lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_651_ = lean_array_get_size(v_xs_649_);
v___x_652_ = l_Array_extract___redArg(v_xs_649_, v_i_650_, v___x_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___boxed(lean_object* v_00_u03b1_653_, lean_object* v_xs_654_, lean_object* v_i_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_Array_drop(v_00_u03b1_653_, v_xs_654_, v_i_655_);
lean_dec_ref(v_xs_654_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0(lean_object* v_xs_x27_657_, lean_object* v_i_658_, lean_object* v_toPure_659_, lean_object* v_v_660_){
_start:
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = lean_array_fset(v_xs_x27_657_, v_i_658_, v_v_660_);
v___x_662_ = lean_apply_2(v_toPure_659_, lean_box(0), v___x_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0___boxed(lean_object* v_xs_x27_663_, lean_object* v_i_664_, lean_object* v_toPure_665_, lean_object* v_v_666_){
_start:
{
lean_object* v_res_667_; 
v_res_667_ = l_Array_modifyMUnsafe___redArg___lam__0(v_xs_x27_663_, v_i_664_, v_toPure_665_, v_v_666_);
lean_dec(v_i_664_);
return v_res_667_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg(lean_object* v_inst_668_, lean_object* v_xs_669_, lean_object* v_i_670_, lean_object* v_f_671_){
_start:
{
lean_object* v_toApplicative_672_; lean_object* v_toBind_673_; lean_object* v_toPure_674_; lean_object* v___x_675_; uint8_t v___x_676_; 
v_toApplicative_672_ = lean_ctor_get(v_inst_668_, 0);
lean_inc_ref(v_toApplicative_672_);
v_toBind_673_ = lean_ctor_get(v_inst_668_, 1);
lean_inc(v_toBind_673_);
lean_dec_ref(v_inst_668_);
v_toPure_674_ = lean_ctor_get(v_toApplicative_672_, 1);
lean_inc(v_toPure_674_);
lean_dec_ref(v_toApplicative_672_);
v___x_675_ = lean_array_get_size(v_xs_669_);
v___x_676_ = lean_nat_dec_lt(v_i_670_, v___x_675_);
if (v___x_676_ == 0)
{
lean_object* v___x_677_; 
lean_dec(v_toBind_673_);
lean_dec(v_f_671_);
lean_dec(v_i_670_);
v___x_677_ = lean_apply_2(v_toPure_674_, lean_box(0), v_xs_669_);
return v___x_677_;
}
else
{
lean_object* v_v_678_; lean_object* v___x_679_; lean_object* v_xs_x27_680_; lean_object* v___f_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v_v_678_ = lean_array_fget(v_xs_669_, v_i_670_);
v___x_679_ = lean_box(0);
v_xs_x27_680_ = lean_array_fset(v_xs_669_, v_i_670_, v___x_679_);
v___f_681_ = lean_alloc_closure((void*)(l_Array_modifyMUnsafe___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_681_, 0, v_xs_x27_680_);
lean_closure_set(v___f_681_, 1, v_i_670_);
lean_closure_set(v___f_681_, 2, v_toPure_674_);
v___x_682_ = lean_apply_1(v_f_671_, v_v_678_);
v___x_683_ = lean_apply_4(v_toBind_673_, lean_box(0), lean_box(0), v___x_682_, v___f_681_);
return v___x_683_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe(lean_object* v_00_u03b1_684_, lean_object* v_m_685_, lean_object* v_inst_686_, lean_object* v_xs_687_, lean_object* v_i_688_, lean_object* v_f_689_){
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
LEAN_EXPORT lean_object* l_Array_modify___redArg(lean_object* v_xs_702_, lean_object* v_i_703_, lean_object* v_f_704_){
_start:
{
lean_object* v___x_705_; uint8_t v___x_706_; 
v___x_705_ = lean_array_get_size(v_xs_702_);
v___x_706_ = lean_nat_dec_lt(v_i_703_, v___x_705_);
if (v___x_706_ == 0)
{
lean_dec(v_f_704_);
return v_xs_702_;
}
else
{
lean_object* v_v_707_; lean_object* v___x_708_; lean_object* v_xs_x27_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v_v_707_ = lean_array_fget(v_xs_702_, v_i_703_);
v___x_708_ = lean_box(0);
v_xs_x27_709_ = lean_array_fset(v_xs_702_, v_i_703_, v___x_708_);
v___x_710_ = lean_apply_1(v_f_704_, v_v_707_);
v___x_711_ = lean_array_fset(v_xs_x27_709_, v_i_703_, v___x_710_);
return v___x_711_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___redArg___boxed(lean_object* v_xs_712_, lean_object* v_i_713_, lean_object* v_f_714_){
_start:
{
lean_object* v_res_715_; 
v_res_715_ = l_Array_modify___redArg(v_xs_712_, v_i_713_, v_f_714_);
lean_dec(v_i_713_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l_Array_modify(lean_object* v_00_u03b1_716_, lean_object* v_xs_717_, lean_object* v_i_718_, lean_object* v_f_719_){
_start:
{
lean_object* v___x_720_; uint8_t v___x_721_; 
v___x_720_ = lean_array_get_size(v_xs_717_);
v___x_721_ = lean_nat_dec_lt(v_i_718_, v___x_720_);
if (v___x_721_ == 0)
{
lean_dec(v_f_719_);
return v_xs_717_;
}
else
{
lean_object* v_v_722_; lean_object* v___x_723_; lean_object* v_xs_x27_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v_v_722_ = lean_array_fget(v_xs_717_, v_i_718_);
v___x_723_ = lean_box(0);
v_xs_x27_724_ = lean_array_fset(v_xs_717_, v_i_718_, v___x_723_);
v___x_725_ = lean_apply_1(v_f_719_, v_v_722_);
v___x_726_ = lean_array_fset(v_xs_x27_724_, v_i_718_, v___x_725_);
return v___x_726_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___boxed(lean_object* v_00_u03b1_727_, lean_object* v_xs_728_, lean_object* v_i_729_, lean_object* v_f_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l_Array_modify(v_00_u03b1_727_, v_xs_728_, v_i_729_, v_f_730_);
lean_dec(v_i_729_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg(lean_object* v_xs_732_, lean_object* v_idx_733_, lean_object* v_f_734_){
_start:
{
lean_object* v___x_735_; uint8_t v___x_736_; 
v___x_735_ = lean_array_get_size(v_xs_732_);
v___x_736_ = lean_nat_dec_lt(v_idx_733_, v___x_735_);
if (v___x_736_ == 0)
{
lean_dec(v_f_734_);
return v_xs_732_;
}
else
{
lean_object* v_v_737_; lean_object* v___x_738_; lean_object* v_xs_x27_739_; lean_object* v___x_740_; lean_object* v___x_741_; 
v_v_737_ = lean_array_fget(v_xs_732_, v_idx_733_);
v___x_738_ = lean_box(0);
v_xs_x27_739_ = lean_array_fset(v_xs_732_, v_idx_733_, v___x_738_);
v___x_740_ = lean_apply_1(v_f_734_, v_v_737_);
v___x_741_ = lean_array_fset(v_xs_x27_739_, v_idx_733_, v___x_740_);
return v___x_741_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg___boxed(lean_object* v_xs_742_, lean_object* v_idx_743_, lean_object* v_f_744_){
_start:
{
lean_object* v_res_745_; 
v_res_745_ = l_Array_modifyOp___redArg(v_xs_742_, v_idx_743_, v_f_744_);
lean_dec(v_idx_743_);
return v_res_745_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp(lean_object* v_00_u03b1_746_, lean_object* v_xs_747_, lean_object* v_idx_748_, lean_object* v_f_749_){
_start:
{
lean_object* v___x_750_; uint8_t v___x_751_; 
v___x_750_ = lean_array_get_size(v_xs_747_);
v___x_751_ = lean_nat_dec_lt(v_idx_748_, v___x_750_);
if (v___x_751_ == 0)
{
lean_dec(v_f_749_);
return v_xs_747_;
}
else
{
lean_object* v_v_752_; lean_object* v___x_753_; lean_object* v_xs_x27_754_; lean_object* v___x_755_; lean_object* v___x_756_; 
v_v_752_ = lean_array_fget(v_xs_747_, v_idx_748_);
v___x_753_ = lean_box(0);
v_xs_x27_754_ = lean_array_fset(v_xs_747_, v_idx_748_, v___x_753_);
v___x_755_ = lean_apply_1(v_f_749_, v_v_752_);
v___x_756_ = lean_array_fset(v_xs_x27_754_, v_idx_748_, v___x_755_);
return v___x_756_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___boxed(lean_object* v_00_u03b1_757_, lean_object* v_xs_758_, lean_object* v_idx_759_, lean_object* v_f_760_){
_start:
{
lean_object* v_res_761_; 
v_res_761_ = l_Array_modifyOp(v_00_u03b1_757_, v_xs_758_, v_idx_759_, v_f_760_);
lean_dec(v_idx_759_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0___boxed(lean_object* v_toPure_762_, lean_object* v_i_763_, lean_object* v_inst_764_, lean_object* v_as_765_, lean_object* v_f_766_, lean_object* v_sz_767_, lean_object* v_____do__lift_768_){
_start:
{
size_t v_i_boxed_769_; size_t v_sz_boxed_770_; lean_object* v_res_771_; 
v_i_boxed_769_ = lean_unbox_usize(v_i_763_);
lean_dec(v_i_763_);
v_sz_boxed_770_ = lean_unbox_usize(v_sz_767_);
lean_dec(v_sz_767_);
v_res_771_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0(v_toPure_762_, v_i_boxed_769_, v_inst_764_, v_as_765_, v_f_766_, v_sz_boxed_770_, v_____do__lift_768_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(lean_object* v_inst_772_, lean_object* v_as_773_, lean_object* v_f_774_, size_t v_sz_775_, size_t v_i_776_, lean_object* v_b_777_){
_start:
{
lean_object* v_toApplicative_778_; lean_object* v_toBind_779_; lean_object* v_toPure_780_; uint8_t v___x_781_; 
v_toApplicative_778_ = lean_ctor_get(v_inst_772_, 0);
v_toBind_779_ = lean_ctor_get(v_inst_772_, 1);
lean_inc(v_toBind_779_);
v_toPure_780_ = lean_ctor_get(v_toApplicative_778_, 1);
lean_inc(v_toPure_780_);
v___x_781_ = lean_usize_dec_lt(v_i_776_, v_sz_775_);
if (v___x_781_ == 0)
{
lean_object* v___x_782_; 
lean_dec(v_toBind_779_);
lean_dec(v_f_774_);
lean_dec_ref(v_as_773_);
lean_dec_ref(v_inst_772_);
v___x_782_ = lean_apply_2(v_toPure_780_, lean_box(0), v_b_777_);
return v___x_782_;
}
else
{
lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___f_785_; lean_object* v_a_786_; lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_783_ = lean_box_usize(v_i_776_);
v___x_784_ = lean_box_usize(v_sz_775_);
lean_inc(v_f_774_);
lean_inc_ref(v_as_773_);
v___f_785_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_785_, 0, v_toPure_780_);
lean_closure_set(v___f_785_, 1, v___x_783_);
lean_closure_set(v___f_785_, 2, v_inst_772_);
lean_closure_set(v___f_785_, 3, v_as_773_);
lean_closure_set(v___f_785_, 4, v_f_774_);
lean_closure_set(v___f_785_, 5, v___x_784_);
v_a_786_ = lean_array_uget(v_as_773_, v_i_776_);
lean_dec_ref(v_as_773_);
v___x_787_ = lean_apply_3(v_f_774_, v_a_786_, lean_box(0), v_b_777_);
v___x_788_ = lean_apply_4(v_toBind_779_, lean_box(0), lean_box(0), v___x_787_, v___f_785_);
return v___x_788_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0(lean_object* v_toPure_789_, size_t v_i_790_, lean_object* v_inst_791_, lean_object* v_as_792_, lean_object* v_f_793_, size_t v_sz_794_, lean_object* v_____do__lift_795_){
_start:
{
if (lean_obj_tag(v_____do__lift_795_) == 0)
{
lean_object* v_a_796_; lean_object* v___x_797_; 
lean_dec(v_f_793_);
lean_dec_ref(v_as_792_);
lean_dec_ref(v_inst_791_);
v_a_796_ = lean_ctor_get(v_____do__lift_795_, 0);
lean_inc(v_a_796_);
lean_dec_ref_known(v_____do__lift_795_, 1);
v___x_797_ = lean_apply_2(v_toPure_789_, lean_box(0), v_a_796_);
return v___x_797_;
}
else
{
lean_object* v_a_798_; size_t v___x_799_; size_t v___x_800_; lean_object* v___x_801_; 
lean_dec(v_toPure_789_);
v_a_798_ = lean_ctor_get(v_____do__lift_795_, 0);
lean_inc(v_a_798_);
lean_dec_ref_known(v_____do__lift_795_, 1);
v___x_799_ = ((size_t)1ULL);
v___x_800_ = lean_usize_add(v_i_790_, v___x_799_);
v___x_801_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_791_, v_as_792_, v_f_793_, v_sz_794_, v___x_800_, v_a_798_);
return v___x_801_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___boxed(lean_object* v_inst_802_, lean_object* v_as_803_, lean_object* v_f_804_, lean_object* v_sz_805_, lean_object* v_i_806_, lean_object* v_b_807_){
_start:
{
size_t v_sz_boxed_808_; size_t v_i_boxed_809_; lean_object* v_res_810_; 
v_sz_boxed_808_ = lean_unbox_usize(v_sz_805_);
lean_dec(v_sz_805_);
v_i_boxed_809_ = lean_unbox_usize(v_i_806_);
lean_dec(v_i_806_);
v_res_810_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_802_, v_as_803_, v_f_804_, v_sz_boxed_808_, v_i_boxed_809_, v_b_807_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object* v_00_u03b1_811_, lean_object* v_00_u03b2_812_, lean_object* v_m_813_, lean_object* v_inst_814_, lean_object* v_as_815_, lean_object* v_f_816_, size_t v_sz_817_, size_t v_i_818_, lean_object* v_b_819_){
_start:
{
lean_object* v___x_820_; 
v___x_820_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_814_, v_as_815_, v_f_816_, v_sz_817_, v_i_818_, v_b_819_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___boxed(lean_object* v_00_u03b1_821_, lean_object* v_00_u03b2_822_, lean_object* v_m_823_, lean_object* v_inst_824_, lean_object* v_as_825_, lean_object* v_f_826_, lean_object* v_sz_827_, lean_object* v_i_828_, lean_object* v_b_829_){
_start:
{
size_t v_sz_boxed_830_; size_t v_i_boxed_831_; lean_object* v_res_832_; 
v_sz_boxed_830_ = lean_unbox_usize(v_sz_827_);
lean_dec(v_sz_827_);
v_i_boxed_831_ = lean_unbox_usize(v_i_828_);
lean_dec(v_i_828_);
v_res_832_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(v_00_u03b1_821_, v_00_u03b2_822_, v_m_823_, v_inst_824_, v_as_825_, v_f_826_, v_sz_boxed_830_, v_i_boxed_831_, v_b_829_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe___redArg(lean_object* v_inst_833_, lean_object* v_as_834_, lean_object* v_b_835_, lean_object* v_f_836_){
_start:
{
size_t v_sz_837_; size_t v___x_838_; lean_object* v___x_839_; 
v_sz_837_ = lean_array_size(v_as_834_);
v___x_838_ = ((size_t)0ULL);
v___x_839_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_833_, v_as_834_, v_f_836_, v_sz_837_, v___x_838_, v_b_835_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe(lean_object* v_00_u03b1_840_, lean_object* v_00_u03b2_841_, lean_object* v_m_842_, lean_object* v_inst_843_, lean_object* v_as_844_, lean_object* v_b_845_, lean_object* v_f_846_){
_start:
{
size_t v_sz_847_; size_t v___x_848_; lean_object* v___x_849_; 
v_sz_847_ = lean_array_size(v_as_844_);
v___x_848_ = ((size_t)0ULL);
v___x_849_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_843_, v_as_844_, v_f_846_, v_sz_847_, v___x_848_, v_b_845_);
return v___x_849_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0___boxed(lean_object* v_toPure_850_, lean_object* v_inst_851_, lean_object* v_as_852_, lean_object* v_f_853_, lean_object* v_n_854_, lean_object* v_____do__lift_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l_Array_forIn_x27_loop___redArg___lam__0(v_toPure_850_, v_inst_851_, v_as_852_, v_f_853_, v_n_854_, v_____do__lift_855_);
lean_dec(v_n_854_);
return v_res_856_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg(lean_object* v_inst_857_, lean_object* v_as_858_, lean_object* v_f_859_, lean_object* v_i_860_, lean_object* v_b_861_){
_start:
{
lean_object* v_toApplicative_862_; lean_object* v_toBind_863_; lean_object* v_toPure_864_; lean_object* v_zero_865_; uint8_t v_isZero_866_; 
v_toApplicative_862_ = lean_ctor_get(v_inst_857_, 0);
v_toBind_863_ = lean_ctor_get(v_inst_857_, 1);
lean_inc(v_toBind_863_);
v_toPure_864_ = lean_ctor_get(v_toApplicative_862_, 1);
lean_inc(v_toPure_864_);
v_zero_865_ = lean_unsigned_to_nat(0u);
v_isZero_866_ = lean_nat_dec_eq(v_i_860_, v_zero_865_);
if (v_isZero_866_ == 1)
{
lean_object* v___x_867_; 
lean_dec(v_toBind_863_);
lean_dec(v_f_859_);
lean_dec_ref(v_as_858_);
lean_dec_ref(v_inst_857_);
v___x_867_ = lean_apply_2(v_toPure_864_, lean_box(0), v_b_861_);
return v___x_867_;
}
else
{
lean_object* v_one_868_; lean_object* v_n_869_; lean_object* v___f_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; 
v_one_868_ = lean_unsigned_to_nat(1u);
v_n_869_ = lean_nat_sub(v_i_860_, v_one_868_);
lean_inc(v_n_869_);
lean_inc(v_f_859_);
lean_inc_ref(v_as_858_);
v___f_870_ = lean_alloc_closure((void*)(l_Array_forIn_x27_loop___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_870_, 0, v_toPure_864_);
lean_closure_set(v___f_870_, 1, v_inst_857_);
lean_closure_set(v___f_870_, 2, v_as_858_);
lean_closure_set(v___f_870_, 3, v_f_859_);
lean_closure_set(v___f_870_, 4, v_n_869_);
v___x_871_ = lean_array_get_size(v_as_858_);
v___x_872_ = lean_nat_sub(v___x_871_, v_one_868_);
v___x_873_ = lean_nat_sub(v___x_872_, v_n_869_);
lean_dec(v_n_869_);
lean_dec(v___x_872_);
v___x_874_ = lean_array_fget(v_as_858_, v___x_873_);
lean_dec(v___x_873_);
lean_dec_ref(v_as_858_);
v___x_875_ = lean_apply_3(v_f_859_, v___x_874_, lean_box(0), v_b_861_);
v___x_876_ = lean_apply_4(v_toBind_863_, lean_box(0), lean_box(0), v___x_875_, v___f_870_);
return v___x_876_;
}
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0(lean_object* v_toPure_877_, lean_object* v_inst_878_, lean_object* v_as_879_, lean_object* v_f_880_, lean_object* v_n_881_, lean_object* v_____do__lift_882_){
_start:
{
if (lean_obj_tag(v_____do__lift_882_) == 0)
{
lean_object* v_a_883_; lean_object* v___x_884_; 
lean_dec(v_f_880_);
lean_dec_ref(v_as_879_);
lean_dec_ref(v_inst_878_);
v_a_883_ = lean_ctor_get(v_____do__lift_882_, 0);
lean_inc(v_a_883_);
lean_dec_ref_known(v_____do__lift_882_, 1);
v___x_884_ = lean_apply_2(v_toPure_877_, lean_box(0), v_a_883_);
return v___x_884_;
}
else
{
lean_object* v_a_885_; lean_object* v___x_886_; 
lean_dec(v_toPure_877_);
v_a_885_ = lean_ctor_get(v_____do__lift_882_, 0);
lean_inc(v_a_885_);
lean_dec_ref_known(v_____do__lift_882_, 1);
v___x_886_ = l_Array_forIn_x27_loop___redArg(v_inst_878_, v_as_879_, v_f_880_, v_n_881_, v_a_885_);
return v___x_886_;
}
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___boxed(lean_object* v_inst_887_, lean_object* v_as_888_, lean_object* v_f_889_, lean_object* v_i_890_, lean_object* v_b_891_){
_start:
{
lean_object* v_res_892_; 
v_res_892_ = l_Array_forIn_x27_loop___redArg(v_inst_887_, v_as_888_, v_f_889_, v_i_890_, v_b_891_);
lean_dec(v_i_890_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop(lean_object* v_00_u03b1_893_, lean_object* v_00_u03b2_894_, lean_object* v_m_895_, lean_object* v_inst_896_, lean_object* v_as_897_, lean_object* v_f_898_, lean_object* v_i_899_, lean_object* v_h_900_, lean_object* v_b_901_){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = l_Array_forIn_x27_loop___redArg(v_inst_896_, v_as_897_, v_f_898_, v_i_899_, v_b_901_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___boxed(lean_object* v_00_u03b1_903_, lean_object* v_00_u03b2_904_, lean_object* v_m_905_, lean_object* v_inst_906_, lean_object* v_as_907_, lean_object* v_f_908_, lean_object* v_i_909_, lean_object* v_h_910_, lean_object* v_b_911_){
_start:
{
lean_object* v_res_912_; 
v_res_912_ = l_Array_forIn_x27_loop(v_00_u03b1_903_, v_00_u03b2_904_, v_m_905_, v_inst_906_, v_as_907_, v_f_908_, v_i_909_, v_h_910_, v_b_911_);
lean_dec(v_i_909_);
return v_res_912_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0(lean_object* v_inst_913_, lean_object* v_00_u03b2_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_){
_start:
{
size_t v_sz_918_; size_t v___x_919_; lean_object* v___x_920_; 
v_sz_918_ = lean_array_size(v___y_915_);
v___x_919_ = ((size_t)0ULL);
v___x_920_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_913_, v___y_915_, v___y_917_, v_sz_918_, v___x_919_, v___y_916_);
return v___x_920_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg(lean_object* v_inst_921_){
_start:
{
lean_object* v___f_922_; 
v___f_922_ = lean_alloc_closure((void*)(l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 5, 1);
lean_closure_set(v___f_922_, 0, v_inst_921_);
return v___f_922_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad(lean_object* v_00_u03b1_923_, lean_object* v_m_924_, lean_object* v_inst_925_){
_start:
{
lean_object* v___f_926_; 
v___f_926_ = lean_alloc_closure((void*)(l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 5, 1);
lean_closure_set(v___f_926_, 0, v_inst_925_);
return v___f_926_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0___boxed(lean_object* v_i_927_, lean_object* v_inst_928_, lean_object* v_f_929_, lean_object* v_as_930_, lean_object* v_stop_931_, lean_object* v_____do__lift_932_){
_start:
{
size_t v_i_boxed_933_; size_t v_stop_boxed_934_; lean_object* v_res_935_; 
v_i_boxed_933_ = lean_unbox_usize(v_i_927_);
lean_dec(v_i_927_);
v_stop_boxed_934_ = lean_unbox_usize(v_stop_931_);
lean_dec(v_stop_931_);
v_res_935_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0(v_i_boxed_933_, v_inst_928_, v_f_929_, v_as_930_, v_stop_boxed_934_, v_____do__lift_932_);
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(lean_object* v_inst_936_, lean_object* v_f_937_, lean_object* v_as_938_, size_t v_i_939_, size_t v_stop_940_, lean_object* v_b_941_){
_start:
{
lean_object* v_toApplicative_942_; lean_object* v_toBind_943_; lean_object* v_toPure_944_; uint8_t v___x_945_; 
v_toApplicative_942_ = lean_ctor_get(v_inst_936_, 0);
v_toBind_943_ = lean_ctor_get(v_inst_936_, 1);
lean_inc(v_toBind_943_);
v_toPure_944_ = lean_ctor_get(v_toApplicative_942_, 1);
v___x_945_ = lean_usize_dec_eq(v_i_939_, v_stop_940_);
if (v___x_945_ == 0)
{
lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___f_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_946_ = lean_box_usize(v_i_939_);
v___x_947_ = lean_box_usize(v_stop_940_);
lean_inc_ref(v_as_938_);
lean_inc(v_f_937_);
v___f_948_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_948_, 0, v___x_946_);
lean_closure_set(v___f_948_, 1, v_inst_936_);
lean_closure_set(v___f_948_, 2, v_f_937_);
lean_closure_set(v___f_948_, 3, v_as_938_);
lean_closure_set(v___f_948_, 4, v___x_947_);
v___x_949_ = lean_array_uget(v_as_938_, v_i_939_);
lean_dec_ref(v_as_938_);
v___x_950_ = lean_apply_2(v_f_937_, v_b_941_, v___x_949_);
v___x_951_ = lean_apply_4(v_toBind_943_, lean_box(0), lean_box(0), v___x_950_, v___f_948_);
return v___x_951_;
}
else
{
lean_object* v___x_952_; 
lean_inc(v_toPure_944_);
lean_dec(v_toBind_943_);
lean_dec_ref(v_as_938_);
lean_dec(v_f_937_);
lean_dec_ref(v_inst_936_);
v___x_952_ = lean_apply_2(v_toPure_944_, lean_box(0), v_b_941_);
return v___x_952_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0(size_t v_i_953_, lean_object* v_inst_954_, lean_object* v_f_955_, lean_object* v_as_956_, size_t v_stop_957_, lean_object* v_____do__lift_958_){
_start:
{
size_t v___x_959_; size_t v___x_960_; lean_object* v___x_961_; 
v___x_959_ = ((size_t)1ULL);
v___x_960_ = lean_usize_add(v_i_953_, v___x_959_);
v___x_961_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_954_, v_f_955_, v_as_956_, v___x_960_, v_stop_957_, v_____do__lift_958_);
return v___x_961_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___boxed(lean_object* v_inst_962_, lean_object* v_f_963_, lean_object* v_as_964_, lean_object* v_i_965_, lean_object* v_stop_966_, lean_object* v_b_967_){
_start:
{
size_t v_i_boxed_968_; size_t v_stop_boxed_969_; lean_object* v_res_970_; 
v_i_boxed_968_ = lean_unbox_usize(v_i_965_);
lean_dec(v_i_965_);
v_stop_boxed_969_ = lean_unbox_usize(v_stop_966_);
lean_dec(v_stop_966_);
v_res_970_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_962_, v_f_963_, v_as_964_, v_i_boxed_968_, v_stop_boxed_969_, v_b_967_);
return v_res_970_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object* v_00_u03b1_971_, lean_object* v_00_u03b2_972_, lean_object* v_m_973_, lean_object* v_inst_974_, lean_object* v_f_975_, lean_object* v_as_976_, size_t v_i_977_, size_t v_stop_978_, lean_object* v_b_979_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_974_, v_f_975_, v_as_976_, v_i_977_, v_stop_978_, v_b_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___boxed(lean_object* v_00_u03b1_981_, lean_object* v_00_u03b2_982_, lean_object* v_m_983_, lean_object* v_inst_984_, lean_object* v_f_985_, lean_object* v_as_986_, lean_object* v_i_987_, lean_object* v_stop_988_, lean_object* v_b_989_){
_start:
{
size_t v_i_boxed_990_; size_t v_stop_boxed_991_; lean_object* v_res_992_; 
v_i_boxed_990_ = lean_unbox_usize(v_i_987_);
lean_dec(v_i_987_);
v_stop_boxed_991_ = lean_unbox_usize(v_stop_988_);
lean_dec(v_stop_988_);
v_res_992_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(v_00_u03b1_981_, v_00_u03b2_982_, v_m_983_, v_inst_984_, v_f_985_, v_as_986_, v_i_boxed_990_, v_stop_boxed_991_, v_b_989_);
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg(lean_object* v_inst_993_, lean_object* v_f_994_, lean_object* v_init_995_, lean_object* v_as_996_, lean_object* v_start_997_, lean_object* v_stop_998_){
_start:
{
lean_object* v_toApplicative_999_; lean_object* v_toPure_1000_; uint8_t v___x_1001_; 
v_toApplicative_999_ = lean_ctor_get(v_inst_993_, 0);
v_toPure_1000_ = lean_ctor_get(v_toApplicative_999_, 1);
v___x_1001_ = lean_nat_dec_lt(v_start_997_, v_stop_998_);
if (v___x_1001_ == 0)
{
lean_object* v___x_1002_; 
lean_inc(v_toPure_1000_);
lean_dec_ref(v_as_996_);
lean_dec(v_f_994_);
lean_dec_ref(v_inst_993_);
v___x_1002_ = lean_apply_2(v_toPure_1000_, lean_box(0), v_init_995_);
return v___x_1002_;
}
else
{
lean_object* v___x_1003_; uint8_t v___x_1004_; 
v___x_1003_ = lean_array_get_size(v_as_996_);
v___x_1004_ = lean_nat_dec_le(v_stop_998_, v___x_1003_);
if (v___x_1004_ == 0)
{
uint8_t v___x_1005_; 
v___x_1005_ = lean_nat_dec_lt(v_start_997_, v___x_1003_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; 
lean_inc(v_toPure_1000_);
lean_dec_ref(v_as_996_);
lean_dec(v_f_994_);
lean_dec_ref(v_inst_993_);
v___x_1006_ = lean_apply_2(v_toPure_1000_, lean_box(0), v_init_995_);
return v___x_1006_;
}
else
{
size_t v___x_1007_; size_t v___x_1008_; lean_object* v___x_1009_; 
v___x_1007_ = lean_usize_of_nat(v_start_997_);
v___x_1008_ = lean_usize_of_nat(v___x_1003_);
v___x_1009_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_993_, v_f_994_, v_as_996_, v___x_1007_, v___x_1008_, v_init_995_);
return v___x_1009_;
}
}
else
{
size_t v___x_1010_; size_t v___x_1011_; lean_object* v___x_1012_; 
v___x_1010_ = lean_usize_of_nat(v_start_997_);
v___x_1011_ = lean_usize_of_nat(v_stop_998_);
v___x_1012_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_993_, v_f_994_, v_as_996_, v___x_1010_, v___x_1011_, v_init_995_);
return v___x_1012_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg___boxed(lean_object* v_inst_1013_, lean_object* v_f_1014_, lean_object* v_init_1015_, lean_object* v_as_1016_, lean_object* v_start_1017_, lean_object* v_stop_1018_){
_start:
{
lean_object* v_res_1019_; 
v_res_1019_ = l_Array_foldlMUnsafe___redArg(v_inst_1013_, v_f_1014_, v_init_1015_, v_as_1016_, v_start_1017_, v_stop_1018_);
lean_dec(v_stop_1018_);
lean_dec(v_start_1017_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe(lean_object* v_00_u03b1_1020_, lean_object* v_00_u03b2_1021_, lean_object* v_m_1022_, lean_object* v_inst_1023_, lean_object* v_f_1024_, lean_object* v_init_1025_, lean_object* v_as_1026_, lean_object* v_start_1027_, lean_object* v_stop_1028_){
_start:
{
lean_object* v_toApplicative_1029_; lean_object* v_toPure_1030_; uint8_t v___x_1031_; 
v_toApplicative_1029_ = lean_ctor_get(v_inst_1023_, 0);
v_toPure_1030_ = lean_ctor_get(v_toApplicative_1029_, 1);
v___x_1031_ = lean_nat_dec_lt(v_start_1027_, v_stop_1028_);
if (v___x_1031_ == 0)
{
lean_object* v___x_1032_; 
lean_inc(v_toPure_1030_);
lean_dec_ref(v_as_1026_);
lean_dec(v_f_1024_);
lean_dec_ref(v_inst_1023_);
v___x_1032_ = lean_apply_2(v_toPure_1030_, lean_box(0), v_init_1025_);
return v___x_1032_;
}
else
{
lean_object* v___x_1033_; uint8_t v___x_1034_; 
v___x_1033_ = lean_array_get_size(v_as_1026_);
v___x_1034_ = lean_nat_dec_le(v_stop_1028_, v___x_1033_);
if (v___x_1034_ == 0)
{
uint8_t v___x_1035_; 
v___x_1035_ = lean_nat_dec_lt(v_start_1027_, v___x_1033_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; 
lean_inc(v_toPure_1030_);
lean_dec_ref(v_as_1026_);
lean_dec(v_f_1024_);
lean_dec_ref(v_inst_1023_);
v___x_1036_ = lean_apply_2(v_toPure_1030_, lean_box(0), v_init_1025_);
return v___x_1036_;
}
else
{
size_t v___x_1037_; size_t v___x_1038_; lean_object* v___x_1039_; 
v___x_1037_ = lean_usize_of_nat(v_start_1027_);
v___x_1038_ = lean_usize_of_nat(v___x_1033_);
v___x_1039_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1023_, v_f_1024_, v_as_1026_, v___x_1037_, v___x_1038_, v_init_1025_);
return v___x_1039_;
}
}
else
{
size_t v___x_1040_; size_t v___x_1041_; lean_object* v___x_1042_; 
v___x_1040_ = lean_usize_of_nat(v_start_1027_);
v___x_1041_ = lean_usize_of_nat(v_stop_1028_);
v___x_1042_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1023_, v_f_1024_, v_as_1026_, v___x_1040_, v___x_1041_, v_init_1025_);
return v___x_1042_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___boxed(lean_object* v_00_u03b1_1043_, lean_object* v_00_u03b2_1044_, lean_object* v_m_1045_, lean_object* v_inst_1046_, lean_object* v_f_1047_, lean_object* v_init_1048_, lean_object* v_as_1049_, lean_object* v_start_1050_, lean_object* v_stop_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l_Array_foldlMUnsafe(v_00_u03b1_1043_, v_00_u03b2_1044_, v_m_1045_, v_inst_1046_, v_f_1047_, v_init_1048_, v_as_1049_, v_start_1050_, v_stop_1051_);
lean_dec(v_stop_1051_);
lean_dec(v_start_1050_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0___boxed(lean_object* v_j_1053_, lean_object* v_inst_1054_, lean_object* v_f_1055_, lean_object* v_as_1056_, lean_object* v_stop_1057_, lean_object* v_n_1058_, lean_object* v_____do__lift_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l_Array_foldlM_loop___redArg___lam__0(v_j_1053_, v_inst_1054_, v_f_1055_, v_as_1056_, v_stop_1057_, v_n_1058_, v_____do__lift_1059_);
lean_dec(v_n_1058_);
lean_dec(v_j_1053_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg(lean_object* v_inst_1061_, lean_object* v_f_1062_, lean_object* v_as_1063_, lean_object* v_stop_1064_, lean_object* v_i_1065_, lean_object* v_j_1066_, lean_object* v_b_1067_){
_start:
{
lean_object* v_toApplicative_1068_; lean_object* v_toBind_1069_; lean_object* v_toPure_1070_; uint8_t v___x_1071_; 
v_toApplicative_1068_ = lean_ctor_get(v_inst_1061_, 0);
v_toBind_1069_ = lean_ctor_get(v_inst_1061_, 1);
lean_inc(v_toBind_1069_);
v_toPure_1070_ = lean_ctor_get(v_toApplicative_1068_, 1);
v___x_1071_ = lean_nat_dec_lt(v_j_1066_, v_stop_1064_);
if (v___x_1071_ == 0)
{
lean_object* v___x_1072_; 
lean_inc(v_toPure_1070_);
lean_dec(v_toBind_1069_);
lean_dec(v_j_1066_);
lean_dec(v_stop_1064_);
lean_dec_ref(v_as_1063_);
lean_dec(v_f_1062_);
lean_dec_ref(v_inst_1061_);
v___x_1072_ = lean_apply_2(v_toPure_1070_, lean_box(0), v_b_1067_);
return v___x_1072_;
}
else
{
lean_object* v_zero_1073_; uint8_t v_isZero_1074_; 
v_zero_1073_ = lean_unsigned_to_nat(0u);
v_isZero_1074_ = lean_nat_dec_eq(v_i_1065_, v_zero_1073_);
if (v_isZero_1074_ == 1)
{
lean_object* v___x_1075_; 
lean_inc(v_toPure_1070_);
lean_dec(v_toBind_1069_);
lean_dec(v_j_1066_);
lean_dec(v_stop_1064_);
lean_dec_ref(v_as_1063_);
lean_dec(v_f_1062_);
lean_dec_ref(v_inst_1061_);
v___x_1075_ = lean_apply_2(v_toPure_1070_, lean_box(0), v_b_1067_);
return v___x_1075_;
}
else
{
lean_object* v_one_1076_; lean_object* v_n_1077_; lean_object* v___f_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
v_one_1076_ = lean_unsigned_to_nat(1u);
v_n_1077_ = lean_nat_sub(v_i_1065_, v_one_1076_);
lean_inc_ref(v_as_1063_);
lean_inc(v_f_1062_);
lean_inc(v_j_1066_);
v___f_1078_ = lean_alloc_closure((void*)(l_Array_foldlM_loop___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1078_, 0, v_j_1066_);
lean_closure_set(v___f_1078_, 1, v_inst_1061_);
lean_closure_set(v___f_1078_, 2, v_f_1062_);
lean_closure_set(v___f_1078_, 3, v_as_1063_);
lean_closure_set(v___f_1078_, 4, v_stop_1064_);
lean_closure_set(v___f_1078_, 5, v_n_1077_);
v___x_1079_ = lean_array_fget(v_as_1063_, v_j_1066_);
lean_dec(v_j_1066_);
lean_dec_ref(v_as_1063_);
v___x_1080_ = lean_apply_2(v_f_1062_, v_b_1067_, v___x_1079_);
v___x_1081_ = lean_apply_4(v_toBind_1069_, lean_box(0), lean_box(0), v___x_1080_, v___f_1078_);
return v___x_1081_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0(lean_object* v_j_1082_, lean_object* v_inst_1083_, lean_object* v_f_1084_, lean_object* v_as_1085_, lean_object* v_stop_1086_, lean_object* v_n_1087_, lean_object* v_____do__lift_1088_){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1089_ = lean_unsigned_to_nat(1u);
v___x_1090_ = lean_nat_add(v_j_1082_, v___x_1089_);
v___x_1091_ = l_Array_foldlM_loop___redArg(v_inst_1083_, v_f_1084_, v_as_1085_, v_stop_1086_, v_n_1087_, v___x_1090_, v_____do__lift_1088_);
return v___x_1091_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___boxed(lean_object* v_inst_1092_, lean_object* v_f_1093_, lean_object* v_as_1094_, lean_object* v_stop_1095_, lean_object* v_i_1096_, lean_object* v_j_1097_, lean_object* v_b_1098_){
_start:
{
lean_object* v_res_1099_; 
v_res_1099_ = l_Array_foldlM_loop___redArg(v_inst_1092_, v_f_1093_, v_as_1094_, v_stop_1095_, v_i_1096_, v_j_1097_, v_b_1098_);
lean_dec(v_i_1096_);
return v_res_1099_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop(lean_object* v_00_u03b1_1100_, lean_object* v_00_u03b2_1101_, lean_object* v_m_1102_, lean_object* v_inst_1103_, lean_object* v_f_1104_, lean_object* v_as_1105_, lean_object* v_stop_1106_, lean_object* v_h_1107_, lean_object* v_i_1108_, lean_object* v_j_1109_, lean_object* v_b_1110_){
_start:
{
lean_object* v___x_1111_; 
v___x_1111_ = l_Array_foldlM_loop___redArg(v_inst_1103_, v_f_1104_, v_as_1105_, v_stop_1106_, v_i_1108_, v_j_1109_, v_b_1110_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___boxed(lean_object* v_00_u03b1_1112_, lean_object* v_00_u03b2_1113_, lean_object* v_m_1114_, lean_object* v_inst_1115_, lean_object* v_f_1116_, lean_object* v_as_1117_, lean_object* v_stop_1118_, lean_object* v_h_1119_, lean_object* v_i_1120_, lean_object* v_j_1121_, lean_object* v_b_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l_Array_foldlM_loop(v_00_u03b1_1112_, v_00_u03b2_1113_, v_m_1114_, v_inst_1115_, v_f_1116_, v_as_1117_, v_stop_1118_, v_h_1119_, v_i_1120_, v_j_1121_, v_b_1122_);
lean_dec(v_i_1120_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0___boxed(lean_object* v_inst_1124_, lean_object* v_f_1125_, lean_object* v_as_1126_, lean_object* v___x_1127_, lean_object* v_stop_1128_, lean_object* v_____do__lift_1129_){
_start:
{
size_t v___x_63__boxed_1130_; size_t v_stop_boxed_1131_; lean_object* v_res_1132_; 
v___x_63__boxed_1130_ = lean_unbox_usize(v___x_1127_);
lean_dec(v___x_1127_);
v_stop_boxed_1131_ = lean_unbox_usize(v_stop_1128_);
lean_dec(v_stop_1128_);
v_res_1132_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0(v_inst_1124_, v_f_1125_, v_as_1126_, v___x_63__boxed_1130_, v_stop_boxed_1131_, v_____do__lift_1129_);
return v_res_1132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(lean_object* v_inst_1133_, lean_object* v_f_1134_, lean_object* v_as_1135_, size_t v_i_1136_, size_t v_stop_1137_, lean_object* v_b_1138_){
_start:
{
lean_object* v_toApplicative_1139_; lean_object* v_toBind_1140_; lean_object* v_toPure_1141_; uint8_t v___x_1142_; 
v_toApplicative_1139_ = lean_ctor_get(v_inst_1133_, 0);
v_toBind_1140_ = lean_ctor_get(v_inst_1133_, 1);
lean_inc(v_toBind_1140_);
v_toPure_1141_ = lean_ctor_get(v_toApplicative_1139_, 1);
v___x_1142_ = lean_usize_dec_eq(v_i_1136_, v_stop_1137_);
if (v___x_1142_ == 0)
{
size_t v___x_1143_; size_t v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___f_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; 
v___x_1143_ = ((size_t)1ULL);
v___x_1144_ = lean_usize_sub(v_i_1136_, v___x_1143_);
v___x_1145_ = lean_box_usize(v___x_1144_);
v___x_1146_ = lean_box_usize(v_stop_1137_);
lean_inc_ref(v_as_1135_);
lean_inc(v_f_1134_);
v___f_1147_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1147_, 0, v_inst_1133_);
lean_closure_set(v___f_1147_, 1, v_f_1134_);
lean_closure_set(v___f_1147_, 2, v_as_1135_);
lean_closure_set(v___f_1147_, 3, v___x_1145_);
lean_closure_set(v___f_1147_, 4, v___x_1146_);
v___x_1148_ = lean_array_uget(v_as_1135_, v___x_1144_);
lean_dec_ref(v_as_1135_);
v___x_1149_ = lean_apply_2(v_f_1134_, v___x_1148_, v_b_1138_);
v___x_1150_ = lean_apply_4(v_toBind_1140_, lean_box(0), lean_box(0), v___x_1149_, v___f_1147_);
return v___x_1150_;
}
else
{
lean_object* v___x_1151_; 
lean_inc(v_toPure_1141_);
lean_dec(v_toBind_1140_);
lean_dec_ref(v_as_1135_);
lean_dec(v_f_1134_);
lean_dec_ref(v_inst_1133_);
v___x_1151_ = lean_apply_2(v_toPure_1141_, lean_box(0), v_b_1138_);
return v___x_1151_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0(lean_object* v_inst_1152_, lean_object* v_f_1153_, lean_object* v_as_1154_, size_t v___x_1155_, size_t v_stop_1156_, lean_object* v_____do__lift_1157_){
_start:
{
lean_object* v___x_1158_; 
v___x_1158_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1152_, v_f_1153_, v_as_1154_, v___x_1155_, v_stop_1156_, v_____do__lift_1157_);
return v___x_1158_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___boxed(lean_object* v_inst_1159_, lean_object* v_f_1160_, lean_object* v_as_1161_, lean_object* v_i_1162_, lean_object* v_stop_1163_, lean_object* v_b_1164_){
_start:
{
size_t v_i_boxed_1165_; size_t v_stop_boxed_1166_; lean_object* v_res_1167_; 
v_i_boxed_1165_ = lean_unbox_usize(v_i_1162_);
lean_dec(v_i_1162_);
v_stop_boxed_1166_ = lean_unbox_usize(v_stop_1163_);
lean_dec(v_stop_1163_);
v_res_1167_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1159_, v_f_1160_, v_as_1161_, v_i_boxed_1165_, v_stop_boxed_1166_, v_b_1164_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object* v_00_u03b1_1168_, lean_object* v_00_u03b2_1169_, lean_object* v_m_1170_, lean_object* v_inst_1171_, lean_object* v_f_1172_, lean_object* v_as_1173_, size_t v_i_1174_, size_t v_stop_1175_, lean_object* v_b_1176_){
_start:
{
lean_object* v___x_1177_; 
v___x_1177_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1171_, v_f_1172_, v_as_1173_, v_i_1174_, v_stop_1175_, v_b_1176_);
return v___x_1177_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___boxed(lean_object* v_00_u03b1_1178_, lean_object* v_00_u03b2_1179_, lean_object* v_m_1180_, lean_object* v_inst_1181_, lean_object* v_f_1182_, lean_object* v_as_1183_, lean_object* v_i_1184_, lean_object* v_stop_1185_, lean_object* v_b_1186_){
_start:
{
size_t v_i_boxed_1187_; size_t v_stop_boxed_1188_; lean_object* v_res_1189_; 
v_i_boxed_1187_ = lean_unbox_usize(v_i_1184_);
lean_dec(v_i_1184_);
v_stop_boxed_1188_ = lean_unbox_usize(v_stop_1185_);
lean_dec(v_stop_1185_);
v_res_1189_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(v_00_u03b1_1178_, v_00_u03b2_1179_, v_m_1180_, v_inst_1181_, v_f_1182_, v_as_1183_, v_i_boxed_1187_, v_stop_boxed_1188_, v_b_1186_);
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg(lean_object* v_inst_1190_, lean_object* v_f_1191_, lean_object* v_init_1192_, lean_object* v_as_1193_, lean_object* v_start_1194_, lean_object* v_stop_1195_){
_start:
{
lean_object* v_toApplicative_1196_; lean_object* v_toPure_1197_; lean_object* v___x_1198_; uint8_t v___x_1199_; 
v_toApplicative_1196_ = lean_ctor_get(v_inst_1190_, 0);
v_toPure_1197_ = lean_ctor_get(v_toApplicative_1196_, 1);
v___x_1198_ = lean_array_get_size(v_as_1193_);
v___x_1199_ = lean_nat_dec_le(v_start_1194_, v___x_1198_);
if (v___x_1199_ == 0)
{
uint8_t v___x_1200_; 
v___x_1200_ = lean_nat_dec_lt(v_stop_1195_, v___x_1198_);
if (v___x_1200_ == 0)
{
lean_object* v___x_1201_; 
lean_inc(v_toPure_1197_);
lean_dec_ref(v_as_1193_);
lean_dec(v_f_1191_);
lean_dec_ref(v_inst_1190_);
v___x_1201_ = lean_apply_2(v_toPure_1197_, lean_box(0), v_init_1192_);
return v___x_1201_;
}
else
{
size_t v___x_1202_; size_t v___x_1203_; lean_object* v___x_1204_; 
v___x_1202_ = lean_usize_of_nat(v___x_1198_);
v___x_1203_ = lean_usize_of_nat(v_stop_1195_);
v___x_1204_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1190_, v_f_1191_, v_as_1193_, v___x_1202_, v___x_1203_, v_init_1192_);
return v___x_1204_;
}
}
else
{
uint8_t v___x_1205_; 
v___x_1205_ = lean_nat_dec_lt(v_stop_1195_, v_start_1194_);
if (v___x_1205_ == 0)
{
lean_object* v___x_1206_; 
lean_inc(v_toPure_1197_);
lean_dec_ref(v_as_1193_);
lean_dec(v_f_1191_);
lean_dec_ref(v_inst_1190_);
v___x_1206_ = lean_apply_2(v_toPure_1197_, lean_box(0), v_init_1192_);
return v___x_1206_;
}
else
{
size_t v___x_1207_; size_t v___x_1208_; lean_object* v___x_1209_; 
v___x_1207_ = lean_usize_of_nat(v_start_1194_);
v___x_1208_ = lean_usize_of_nat(v_stop_1195_);
v___x_1209_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1190_, v_f_1191_, v_as_1193_, v___x_1207_, v___x_1208_, v_init_1192_);
return v___x_1209_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg___boxed(lean_object* v_inst_1210_, lean_object* v_f_1211_, lean_object* v_init_1212_, lean_object* v_as_1213_, lean_object* v_start_1214_, lean_object* v_stop_1215_){
_start:
{
lean_object* v_res_1216_; 
v_res_1216_ = l_Array_foldrMUnsafe___redArg(v_inst_1210_, v_f_1211_, v_init_1212_, v_as_1213_, v_start_1214_, v_stop_1215_);
lean_dec(v_stop_1215_);
lean_dec(v_start_1214_);
return v_res_1216_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe(lean_object* v_00_u03b1_1217_, lean_object* v_00_u03b2_1218_, lean_object* v_m_1219_, lean_object* v_inst_1220_, lean_object* v_f_1221_, lean_object* v_init_1222_, lean_object* v_as_1223_, lean_object* v_start_1224_, lean_object* v_stop_1225_){
_start:
{
lean_object* v_toApplicative_1226_; lean_object* v_toPure_1227_; lean_object* v___x_1228_; uint8_t v___x_1229_; 
v_toApplicative_1226_ = lean_ctor_get(v_inst_1220_, 0);
v_toPure_1227_ = lean_ctor_get(v_toApplicative_1226_, 1);
v___x_1228_ = lean_array_get_size(v_as_1223_);
v___x_1229_ = lean_nat_dec_le(v_start_1224_, v___x_1228_);
if (v___x_1229_ == 0)
{
uint8_t v___x_1230_; 
v___x_1230_ = lean_nat_dec_lt(v_stop_1225_, v___x_1228_);
if (v___x_1230_ == 0)
{
lean_object* v___x_1231_; 
lean_inc(v_toPure_1227_);
lean_dec_ref(v_as_1223_);
lean_dec(v_f_1221_);
lean_dec_ref(v_inst_1220_);
v___x_1231_ = lean_apply_2(v_toPure_1227_, lean_box(0), v_init_1222_);
return v___x_1231_;
}
else
{
size_t v___x_1232_; size_t v___x_1233_; lean_object* v___x_1234_; 
v___x_1232_ = lean_usize_of_nat(v___x_1228_);
v___x_1233_ = lean_usize_of_nat(v_stop_1225_);
v___x_1234_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1220_, v_f_1221_, v_as_1223_, v___x_1232_, v___x_1233_, v_init_1222_);
return v___x_1234_;
}
}
else
{
uint8_t v___x_1235_; 
v___x_1235_ = lean_nat_dec_lt(v_stop_1225_, v_start_1224_);
if (v___x_1235_ == 0)
{
lean_object* v___x_1236_; 
lean_inc(v_toPure_1227_);
lean_dec_ref(v_as_1223_);
lean_dec(v_f_1221_);
lean_dec_ref(v_inst_1220_);
v___x_1236_ = lean_apply_2(v_toPure_1227_, lean_box(0), v_init_1222_);
return v___x_1236_;
}
else
{
size_t v___x_1237_; size_t v___x_1238_; lean_object* v___x_1239_; 
v___x_1237_ = lean_usize_of_nat(v_start_1224_);
v___x_1238_ = lean_usize_of_nat(v_stop_1225_);
v___x_1239_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1220_, v_f_1221_, v_as_1223_, v___x_1237_, v___x_1238_, v_init_1222_);
return v___x_1239_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___boxed(lean_object* v_00_u03b1_1240_, lean_object* v_00_u03b2_1241_, lean_object* v_m_1242_, lean_object* v_inst_1243_, lean_object* v_f_1244_, lean_object* v_init_1245_, lean_object* v_as_1246_, lean_object* v_start_1247_, lean_object* v_stop_1248_){
_start:
{
lean_object* v_res_1249_; 
v_res_1249_ = l_Array_foldrMUnsafe(v_00_u03b1_1240_, v_00_u03b2_1241_, v_m_1242_, v_inst_1243_, v_f_1244_, v_init_1245_, v_as_1246_, v_start_1247_, v_stop_1248_);
lean_dec(v_stop_1248_);
lean_dec(v_start_1247_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0___boxed(lean_object* v_inst_1250_, lean_object* v_f_1251_, lean_object* v_as_1252_, lean_object* v_stop_1253_, lean_object* v_n_1254_, lean_object* v_____do__lift_1255_){
_start:
{
lean_object* v_res_1256_; 
v_res_1256_ = l_Array_foldrM_fold___redArg___lam__0(v_inst_1250_, v_f_1251_, v_as_1252_, v_stop_1253_, v_n_1254_, v_____do__lift_1255_);
lean_dec(v_n_1254_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg(lean_object* v_inst_1257_, lean_object* v_f_1258_, lean_object* v_as_1259_, lean_object* v_stop_1260_, lean_object* v_i_1261_, lean_object* v_b_1262_){
_start:
{
lean_object* v_toApplicative_1263_; lean_object* v_toBind_1264_; lean_object* v_toPure_1265_; uint8_t v___x_1266_; 
v_toApplicative_1263_ = lean_ctor_get(v_inst_1257_, 0);
v_toBind_1264_ = lean_ctor_get(v_inst_1257_, 1);
lean_inc(v_toBind_1264_);
v_toPure_1265_ = lean_ctor_get(v_toApplicative_1263_, 1);
v___x_1266_ = lean_nat_dec_eq(v_i_1261_, v_stop_1260_);
if (v___x_1266_ == 0)
{
lean_object* v_zero_1267_; uint8_t v_isZero_1268_; 
v_zero_1267_ = lean_unsigned_to_nat(0u);
v_isZero_1268_ = lean_nat_dec_eq(v_i_1261_, v_zero_1267_);
if (v_isZero_1268_ == 1)
{
lean_object* v___x_1269_; 
lean_inc(v_toPure_1265_);
lean_dec(v_toBind_1264_);
lean_dec(v_stop_1260_);
lean_dec_ref(v_as_1259_);
lean_dec(v_f_1258_);
lean_dec_ref(v_inst_1257_);
v___x_1269_ = lean_apply_2(v_toPure_1265_, lean_box(0), v_b_1262_);
return v___x_1269_;
}
else
{
lean_object* v_one_1270_; lean_object* v_n_1271_; lean_object* v___f_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; 
v_one_1270_ = lean_unsigned_to_nat(1u);
v_n_1271_ = lean_nat_sub(v_i_1261_, v_one_1270_);
lean_inc(v_n_1271_);
lean_inc_ref(v_as_1259_);
lean_inc(v_f_1258_);
v___f_1272_ = lean_alloc_closure((void*)(l_Array_foldrM_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1272_, 0, v_inst_1257_);
lean_closure_set(v___f_1272_, 1, v_f_1258_);
lean_closure_set(v___f_1272_, 2, v_as_1259_);
lean_closure_set(v___f_1272_, 3, v_stop_1260_);
lean_closure_set(v___f_1272_, 4, v_n_1271_);
v___x_1273_ = lean_array_fget(v_as_1259_, v_n_1271_);
lean_dec(v_n_1271_);
lean_dec_ref(v_as_1259_);
v___x_1274_ = lean_apply_2(v_f_1258_, v___x_1273_, v_b_1262_);
v___x_1275_ = lean_apply_4(v_toBind_1264_, lean_box(0), lean_box(0), v___x_1274_, v___f_1272_);
return v___x_1275_;
}
}
else
{
lean_object* v___x_1276_; 
lean_inc(v_toPure_1265_);
lean_dec(v_toBind_1264_);
lean_dec(v_stop_1260_);
lean_dec_ref(v_as_1259_);
lean_dec(v_f_1258_);
lean_dec_ref(v_inst_1257_);
v___x_1276_ = lean_apply_2(v_toPure_1265_, lean_box(0), v_b_1262_);
return v___x_1276_;
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0(lean_object* v_inst_1277_, lean_object* v_f_1278_, lean_object* v_as_1279_, lean_object* v_stop_1280_, lean_object* v_n_1281_, lean_object* v_____do__lift_1282_){
_start:
{
lean_object* v___x_1283_; 
v___x_1283_ = l_Array_foldrM_fold___redArg(v_inst_1277_, v_f_1278_, v_as_1279_, v_stop_1280_, v_n_1281_, v_____do__lift_1282_);
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___boxed(lean_object* v_inst_1284_, lean_object* v_f_1285_, lean_object* v_as_1286_, lean_object* v_stop_1287_, lean_object* v_i_1288_, lean_object* v_b_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l_Array_foldrM_fold___redArg(v_inst_1284_, v_f_1285_, v_as_1286_, v_stop_1287_, v_i_1288_, v_b_1289_);
lean_dec(v_i_1288_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold(lean_object* v_00_u03b1_1291_, lean_object* v_00_u03b2_1292_, lean_object* v_m_1293_, lean_object* v_inst_1294_, lean_object* v_f_1295_, lean_object* v_as_1296_, lean_object* v_stop_1297_, lean_object* v_i_1298_, lean_object* v_h_1299_, lean_object* v_b_1300_){
_start:
{
lean_object* v___x_1301_; 
v___x_1301_ = l_Array_foldrM_fold___redArg(v_inst_1294_, v_f_1295_, v_as_1296_, v_stop_1297_, v_i_1298_, v_b_1300_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___boxed(lean_object* v_00_u03b1_1302_, lean_object* v_00_u03b2_1303_, lean_object* v_m_1304_, lean_object* v_inst_1305_, lean_object* v_f_1306_, lean_object* v_as_1307_, lean_object* v_stop_1308_, lean_object* v_i_1309_, lean_object* v_h_1310_, lean_object* v_b_1311_){
_start:
{
lean_object* v_res_1312_; 
v_res_1312_ = l_Array_foldrM_fold(v_00_u03b1_1302_, v_00_u03b2_1303_, v_m_1304_, v_inst_1305_, v_f_1306_, v_as_1307_, v_stop_1308_, v_i_1309_, v_h_1310_, v_b_1311_);
lean_dec(v_i_1309_);
return v_res_1312_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0___boxed(lean_object* v_i_1313_, lean_object* v_bs_x27_1314_, lean_object* v_inst_1315_, lean_object* v_f_1316_, lean_object* v_sz_1317_, lean_object* v_vNew_1318_){
_start:
{
size_t v_i_boxed_1319_; size_t v_sz_boxed_1320_; lean_object* v_res_1321_; 
v_i_boxed_1319_ = lean_unbox_usize(v_i_1313_);
lean_dec(v_i_1313_);
v_sz_boxed_1320_ = lean_unbox_usize(v_sz_1317_);
lean_dec(v_sz_1317_);
v_res_1321_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0(v_i_boxed_1319_, v_bs_x27_1314_, v_inst_1315_, v_f_1316_, v_sz_boxed_1320_, v_vNew_1318_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(lean_object* v_inst_1322_, lean_object* v_f_1323_, size_t v_sz_1324_, size_t v_i_1325_, lean_object* v_bs_1326_){
_start:
{
lean_object* v_toApplicative_1327_; lean_object* v_toBind_1328_; lean_object* v_toPure_1329_; uint8_t v___x_1330_; 
v_toApplicative_1327_ = lean_ctor_get(v_inst_1322_, 0);
v_toBind_1328_ = lean_ctor_get(v_inst_1322_, 1);
lean_inc(v_toBind_1328_);
v_toPure_1329_ = lean_ctor_get(v_toApplicative_1327_, 1);
v___x_1330_ = lean_usize_dec_lt(v_i_1325_, v_sz_1324_);
if (v___x_1330_ == 0)
{
lean_object* v___x_1331_; 
lean_inc(v_toPure_1329_);
lean_dec(v_toBind_1328_);
lean_dec(v_f_1323_);
lean_dec_ref(v_inst_1322_);
v___x_1331_ = lean_apply_2(v_toPure_1329_, lean_box(0), v_bs_1326_);
return v___x_1331_;
}
else
{
lean_object* v_v_1332_; lean_object* v___x_1333_; lean_object* v_bs_x27_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___f_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v_v_1332_ = lean_array_uget(v_bs_1326_, v_i_1325_);
v___x_1333_ = lean_unsigned_to_nat(0u);
v_bs_x27_1334_ = lean_array_uset(v_bs_1326_, v_i_1325_, v___x_1333_);
v___x_1335_ = lean_box_usize(v_i_1325_);
v___x_1336_ = lean_box_usize(v_sz_1324_);
lean_inc(v_f_1323_);
v___f_1337_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1337_, 0, v___x_1335_);
lean_closure_set(v___f_1337_, 1, v_bs_x27_1334_);
lean_closure_set(v___f_1337_, 2, v_inst_1322_);
lean_closure_set(v___f_1337_, 3, v_f_1323_);
lean_closure_set(v___f_1337_, 4, v___x_1336_);
v___x_1338_ = lean_apply_1(v_f_1323_, v_v_1332_);
v___x_1339_ = lean_apply_4(v_toBind_1328_, lean_box(0), lean_box(0), v___x_1338_, v___f_1337_);
return v___x_1339_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0(size_t v_i_1340_, lean_object* v_bs_x27_1341_, lean_object* v_inst_1342_, lean_object* v_f_1343_, size_t v_sz_1344_, lean_object* v_vNew_1345_){
_start:
{
size_t v___x_1346_; size_t v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; 
v___x_1346_ = ((size_t)1ULL);
v___x_1347_ = lean_usize_add(v_i_1340_, v___x_1346_);
v___x_1348_ = lean_array_uset(v_bs_x27_1341_, v_i_1340_, v_vNew_1345_);
v___x_1349_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1342_, v_f_1343_, v_sz_1344_, v___x_1347_, v___x_1348_);
return v___x_1349_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___boxed(lean_object* v_inst_1350_, lean_object* v_f_1351_, lean_object* v_sz_1352_, lean_object* v_i_1353_, lean_object* v_bs_1354_){
_start:
{
size_t v_sz_boxed_1355_; size_t v_i_boxed_1356_; lean_object* v_res_1357_; 
v_sz_boxed_1355_ = lean_unbox_usize(v_sz_1352_);
lean_dec(v_sz_1352_);
v_i_boxed_1356_ = lean_unbox_usize(v_i_1353_);
lean_dec(v_i_1353_);
v_res_1357_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1350_, v_f_1351_, v_sz_boxed_1355_, v_i_boxed_1356_, v_bs_1354_);
return v_res_1357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object* v_00_u03b1_1358_, lean_object* v_00_u03b2_1359_, lean_object* v_m_1360_, lean_object* v_inst_1361_, lean_object* v_f_1362_, size_t v_sz_1363_, size_t v_i_1364_, lean_object* v_bs_1365_){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1361_, v_f_1362_, v_sz_1363_, v_i_1364_, v_bs_1365_);
return v___x_1366_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___boxed(lean_object* v_00_u03b1_1367_, lean_object* v_00_u03b2_1368_, lean_object* v_m_1369_, lean_object* v_inst_1370_, lean_object* v_f_1371_, lean_object* v_sz_1372_, lean_object* v_i_1373_, lean_object* v_bs_1374_){
_start:
{
size_t v_sz_boxed_1375_; size_t v_i_boxed_1376_; lean_object* v_res_1377_; 
v_sz_boxed_1375_ = lean_unbox_usize(v_sz_1372_);
lean_dec(v_sz_1372_);
v_i_boxed_1376_ = lean_unbox_usize(v_i_1373_);
lean_dec(v_i_1373_);
v_res_1377_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(v_00_u03b1_1367_, v_00_u03b2_1368_, v_m_1369_, v_inst_1370_, v_f_1371_, v_sz_boxed_1375_, v_i_boxed_1376_, v_bs_1374_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_Array_mapMUnsafe___redArg(lean_object* v_inst_1378_, lean_object* v_f_1379_, lean_object* v_as_1380_){
_start:
{
size_t v_sz_1381_; size_t v___x_1382_; lean_object* v___x_1383_; 
v_sz_1381_ = lean_array_size(v_as_1380_);
v___x_1382_ = ((size_t)0ULL);
v___x_1383_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1378_, v_f_1379_, v_sz_1381_, v___x_1382_, v_as_1380_);
return v___x_1383_;
}
}
LEAN_EXPORT lean_object* l_Array_mapMUnsafe(lean_object* v_00_u03b1_1384_, lean_object* v_00_u03b2_1385_, lean_object* v_m_1386_, lean_object* v_inst_1387_, lean_object* v_f_1388_, lean_object* v_as_1389_){
_start:
{
size_t v_sz_1390_; size_t v___x_1391_; lean_object* v___x_1392_; 
v_sz_1390_ = lean_array_size(v_as_1389_);
v___x_1391_ = ((size_t)0ULL);
v___x_1392_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1387_, v_f_1388_, v_sz_1390_, v___x_1391_, v_as_1389_);
return v___x_1392_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0___boxed(lean_object* v_i_1393_, lean_object* v_bs_1394_, lean_object* v_inst_1395_, lean_object* v_f_1396_, lean_object* v_as_1397_, lean_object* v_____do__lift_1398_){
_start:
{
lean_object* v_res_1399_; 
v_res_1399_ = l_Array_mapM_map___redArg___lam__0(v_i_1393_, v_bs_1394_, v_inst_1395_, v_f_1396_, v_as_1397_, v_____do__lift_1398_);
lean_dec(v_i_1393_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg(lean_object* v_inst_1400_, lean_object* v_f_1401_, lean_object* v_as_1402_, lean_object* v_i_1403_, lean_object* v_bs_1404_){
_start:
{
lean_object* v_toApplicative_1405_; lean_object* v_toBind_1406_; lean_object* v_toPure_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; 
v_toApplicative_1405_ = lean_ctor_get(v_inst_1400_, 0);
v_toBind_1406_ = lean_ctor_get(v_inst_1400_, 1);
lean_inc(v_toBind_1406_);
v_toPure_1407_ = lean_ctor_get(v_toApplicative_1405_, 1);
v___x_1408_ = lean_array_get_size(v_as_1402_);
v___x_1409_ = lean_nat_dec_lt(v_i_1403_, v___x_1408_);
if (v___x_1409_ == 0)
{
lean_object* v___x_1410_; 
lean_inc(v_toPure_1407_);
lean_dec(v_toBind_1406_);
lean_dec(v_i_1403_);
lean_dec_ref(v_as_1402_);
lean_dec(v_f_1401_);
lean_dec_ref(v_inst_1400_);
v___x_1410_ = lean_apply_2(v_toPure_1407_, lean_box(0), v_bs_1404_);
return v___x_1410_;
}
else
{
lean_object* v___f_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; 
lean_inc_ref(v_as_1402_);
lean_inc(v_f_1401_);
lean_inc(v_i_1403_);
v___f_1411_ = lean_alloc_closure((void*)(l_Array_mapM_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1411_, 0, v_i_1403_);
lean_closure_set(v___f_1411_, 1, v_bs_1404_);
lean_closure_set(v___f_1411_, 2, v_inst_1400_);
lean_closure_set(v___f_1411_, 3, v_f_1401_);
lean_closure_set(v___f_1411_, 4, v_as_1402_);
v___x_1412_ = lean_array_fget(v_as_1402_, v_i_1403_);
lean_dec(v_i_1403_);
lean_dec_ref(v_as_1402_);
v___x_1413_ = lean_apply_1(v_f_1401_, v___x_1412_);
v___x_1414_ = lean_apply_4(v_toBind_1406_, lean_box(0), lean_box(0), v___x_1413_, v___f_1411_);
return v___x_1414_;
}
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0(lean_object* v_i_1415_, lean_object* v_bs_1416_, lean_object* v_inst_1417_, lean_object* v_f_1418_, lean_object* v_as_1419_, lean_object* v_____do__lift_1420_){
_start:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1421_ = lean_unsigned_to_nat(1u);
v___x_1422_ = lean_nat_add(v_i_1415_, v___x_1421_);
v___x_1423_ = lean_array_push(v_bs_1416_, v_____do__lift_1420_);
v___x_1424_ = l_Array_mapM_map___redArg(v_inst_1417_, v_f_1418_, v_as_1419_, v___x_1422_, v___x_1423_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map(lean_object* v_00_u03b1_1425_, lean_object* v_00_u03b2_1426_, lean_object* v_m_1427_, lean_object* v_inst_1428_, lean_object* v_f_1429_, lean_object* v_as_1430_, lean_object* v_i_1431_, lean_object* v_bs_1432_){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = l_Array_mapM_map___redArg(v_inst_1428_, v_f_1429_, v_as_1430_, v_i_1431_, v_bs_1432_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0___boxed(lean_object* v_i_1434_, lean_object* v_bs_x27_1435_, lean_object* v_inst_1436_, lean_object* v_f_1437_, lean_object* v_sz_1438_, lean_object* v_vNew_1439_){
_start:
{
size_t v_i_boxed_1440_; size_t v_sz_boxed_1441_; lean_object* v_res_1442_; 
v_i_boxed_1440_ = lean_unbox_usize(v_i_1434_);
lean_dec(v_i_1434_);
v_sz_boxed_1441_ = lean_unbox_usize(v_sz_1438_);
lean_dec(v_sz_1438_);
v_res_1442_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0(v_i_boxed_1440_, v_bs_x27_1435_, v_inst_1436_, v_f_1437_, v_sz_boxed_1441_, v_vNew_1439_);
return v_res_1442_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(lean_object* v_inst_1443_, lean_object* v_f_1444_, size_t v_sz_1445_, size_t v_i_1446_, lean_object* v_bs_1447_){
_start:
{
lean_object* v_toApplicative_1448_; lean_object* v_toBind_1449_; lean_object* v_toPure_1450_; uint8_t v___x_1451_; 
v_toApplicative_1448_ = lean_ctor_get(v_inst_1443_, 0);
v_toBind_1449_ = lean_ctor_get(v_inst_1443_, 1);
lean_inc(v_toBind_1449_);
v_toPure_1450_ = lean_ctor_get(v_toApplicative_1448_, 1);
v___x_1451_ = lean_usize_dec_lt(v_i_1446_, v_sz_1445_);
if (v___x_1451_ == 0)
{
lean_object* v___x_1452_; 
lean_inc(v_toPure_1450_);
lean_dec(v_toBind_1449_);
lean_dec(v_f_1444_);
lean_dec_ref(v_inst_1443_);
v___x_1452_ = lean_apply_2(v_toPure_1450_, lean_box(0), v_bs_1447_);
return v___x_1452_;
}
else
{
lean_object* v_v_1453_; lean_object* v___x_1454_; lean_object* v_bs_x27_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___f_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; 
v_v_1453_ = lean_array_uget(v_bs_1447_, v_i_1446_);
v___x_1454_ = lean_unsigned_to_nat(0u);
v_bs_x27_1455_ = lean_array_uset(v_bs_1447_, v_i_1446_, v___x_1454_);
v___x_1456_ = lean_box_usize(v_i_1446_);
v___x_1457_ = lean_box_usize(v_sz_1445_);
lean_inc(v_f_1444_);
v___f_1458_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1458_, 0, v___x_1456_);
lean_closure_set(v___f_1458_, 1, v_bs_x27_1455_);
lean_closure_set(v___f_1458_, 2, v_inst_1443_);
lean_closure_set(v___f_1458_, 3, v_f_1444_);
lean_closure_set(v___f_1458_, 4, v___x_1457_);
v___x_1459_ = lean_usize_to_nat(v_i_1446_);
v___x_1460_ = lean_apply_3(v_f_1444_, v___x_1459_, v_v_1453_, lean_box(0));
v___x_1461_ = lean_apply_4(v_toBind_1449_, lean_box(0), lean_box(0), v___x_1460_, v___f_1458_);
return v___x_1461_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0(size_t v_i_1462_, lean_object* v_bs_x27_1463_, lean_object* v_inst_1464_, lean_object* v_f_1465_, size_t v_sz_1466_, lean_object* v_vNew_1467_){
_start:
{
size_t v___x_1468_; size_t v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___x_1468_ = ((size_t)1ULL);
v___x_1469_ = lean_usize_add(v_i_1462_, v___x_1468_);
v___x_1470_ = lean_array_uset(v_bs_x27_1463_, v_i_1462_, v_vNew_1467_);
v___x_1471_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1464_, v_f_1465_, v_sz_1466_, v___x_1469_, v___x_1470_);
return v___x_1471_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___boxed(lean_object* v_inst_1472_, lean_object* v_f_1473_, lean_object* v_sz_1474_, lean_object* v_i_1475_, lean_object* v_bs_1476_){
_start:
{
size_t v_sz_boxed_1477_; size_t v_i_boxed_1478_; lean_object* v_res_1479_; 
v_sz_boxed_1477_ = lean_unbox_usize(v_sz_1474_);
lean_dec(v_sz_1474_);
v_i_boxed_1478_ = lean_unbox_usize(v_i_1475_);
lean_dec(v_i_1475_);
v_res_1479_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1472_, v_f_1473_, v_sz_boxed_1477_, v_i_boxed_1478_, v_bs_1476_);
return v_res_1479_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_object* v_00_u03b1_1480_, lean_object* v_00_u03b2_1481_, lean_object* v_m_1482_, lean_object* v_inst_1483_, lean_object* v_as_1484_, lean_object* v_f_1485_, size_t v_sz_1486_, size_t v_i_1487_, lean_object* v_bs_1488_){
_start:
{
lean_object* v___x_1489_; 
v___x_1489_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1483_, v_f_1485_, v_sz_1486_, v_i_1487_, v_bs_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___boxed(lean_object* v_00_u03b1_1490_, lean_object* v_00_u03b2_1491_, lean_object* v_m_1492_, lean_object* v_inst_1493_, lean_object* v_as_1494_, lean_object* v_f_1495_, lean_object* v_sz_1496_, lean_object* v_i_1497_, lean_object* v_bs_1498_){
_start:
{
size_t v_sz_boxed_1499_; size_t v_i_boxed_1500_; lean_object* v_res_1501_; 
v_sz_boxed_1499_ = lean_unbox_usize(v_sz_1496_);
lean_dec(v_sz_1496_);
v_i_boxed_1500_ = lean_unbox_usize(v_i_1497_);
lean_dec(v_i_1497_);
v_res_1501_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(v_00_u03b1_1490_, v_00_u03b2_1491_, v_m_1492_, v_inst_1493_, v_as_1494_, v_f_1495_, v_sz_boxed_1499_, v_i_boxed_1500_, v_bs_1498_);
lean_dec_ref(v_as_1494_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe___redArg(lean_object* v_inst_1502_, lean_object* v_as_1503_, lean_object* v_f_1504_){
_start:
{
size_t v_sz_1505_; size_t v___x_1506_; lean_object* v___x_1507_; 
v_sz_1505_ = lean_array_size(v_as_1503_);
v___x_1506_ = ((size_t)0ULL);
v___x_1507_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1502_, v_f_1504_, v_sz_1505_, v___x_1506_, v_as_1503_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe(lean_object* v_00_u03b1_1508_, lean_object* v_00_u03b2_1509_, lean_object* v_m_1510_, lean_object* v_inst_1511_, lean_object* v_as_1512_, lean_object* v_f_1513_){
_start:
{
size_t v_sz_1514_; size_t v___x_1515_; lean_object* v___x_1516_; 
v_sz_1514_ = lean_array_size(v_as_1512_);
v___x_1515_ = ((size_t)0ULL);
v___x_1516_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1511_, v_f_1513_, v_sz_1514_, v___x_1515_, v_as_1512_);
return v___x_1516_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0___boxed(lean_object* v_j_1517_, lean_object* v_bs_1518_, lean_object* v_inst_1519_, lean_object* v_as_1520_, lean_object* v_f_1521_, lean_object* v_n_1522_, lean_object* v_____do__lift_1523_){
_start:
{
lean_object* v_res_1524_; 
v_res_1524_ = l_Array_mapFinIdxM_map___redArg___lam__0(v_j_1517_, v_bs_1518_, v_inst_1519_, v_as_1520_, v_f_1521_, v_n_1522_, v_____do__lift_1523_);
lean_dec(v_n_1522_);
lean_dec(v_j_1517_);
return v_res_1524_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg(lean_object* v_inst_1525_, lean_object* v_as_1526_, lean_object* v_f_1527_, lean_object* v_i_1528_, lean_object* v_j_1529_, lean_object* v_bs_1530_){
_start:
{
lean_object* v_toApplicative_1531_; lean_object* v_toBind_1532_; lean_object* v_toPure_1533_; lean_object* v_zero_1534_; uint8_t v_isZero_1535_; 
v_toApplicative_1531_ = lean_ctor_get(v_inst_1525_, 0);
v_toBind_1532_ = lean_ctor_get(v_inst_1525_, 1);
lean_inc(v_toBind_1532_);
v_toPure_1533_ = lean_ctor_get(v_toApplicative_1531_, 1);
v_zero_1534_ = lean_unsigned_to_nat(0u);
v_isZero_1535_ = lean_nat_dec_eq(v_i_1528_, v_zero_1534_);
if (v_isZero_1535_ == 1)
{
lean_object* v___x_1536_; 
lean_inc(v_toPure_1533_);
lean_dec(v_toBind_1532_);
lean_dec(v_j_1529_);
lean_dec(v_f_1527_);
lean_dec_ref(v_as_1526_);
lean_dec_ref(v_inst_1525_);
v___x_1536_ = lean_apply_2(v_toPure_1533_, lean_box(0), v_bs_1530_);
return v___x_1536_;
}
else
{
lean_object* v_one_1537_; lean_object* v_n_1538_; lean_object* v___f_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; 
v_one_1537_ = lean_unsigned_to_nat(1u);
v_n_1538_ = lean_nat_sub(v_i_1528_, v_one_1537_);
lean_inc(v_f_1527_);
lean_inc_ref(v_as_1526_);
lean_inc(v_j_1529_);
v___f_1539_ = lean_alloc_closure((void*)(l_Array_mapFinIdxM_map___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1539_, 0, v_j_1529_);
lean_closure_set(v___f_1539_, 1, v_bs_1530_);
lean_closure_set(v___f_1539_, 2, v_inst_1525_);
lean_closure_set(v___f_1539_, 3, v_as_1526_);
lean_closure_set(v___f_1539_, 4, v_f_1527_);
lean_closure_set(v___f_1539_, 5, v_n_1538_);
v___x_1540_ = lean_array_fget(v_as_1526_, v_j_1529_);
lean_dec_ref(v_as_1526_);
v___x_1541_ = lean_apply_3(v_f_1527_, v_j_1529_, v___x_1540_, lean_box(0));
v___x_1542_ = lean_apply_4(v_toBind_1532_, lean_box(0), lean_box(0), v___x_1541_, v___f_1539_);
return v___x_1542_;
}
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0(lean_object* v_j_1543_, lean_object* v_bs_1544_, lean_object* v_inst_1545_, lean_object* v_as_1546_, lean_object* v_f_1547_, lean_object* v_n_1548_, lean_object* v_____do__lift_1549_){
_start:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1550_ = lean_unsigned_to_nat(1u);
v___x_1551_ = lean_nat_add(v_j_1543_, v___x_1550_);
v___x_1552_ = lean_array_push(v_bs_1544_, v_____do__lift_1549_);
v___x_1553_ = l_Array_mapFinIdxM_map___redArg(v_inst_1545_, v_as_1546_, v_f_1547_, v_n_1548_, v___x_1551_, v___x_1552_);
return v___x_1553_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___boxed(lean_object* v_inst_1554_, lean_object* v_as_1555_, lean_object* v_f_1556_, lean_object* v_i_1557_, lean_object* v_j_1558_, lean_object* v_bs_1559_){
_start:
{
lean_object* v_res_1560_; 
v_res_1560_ = l_Array_mapFinIdxM_map___redArg(v_inst_1554_, v_as_1555_, v_f_1556_, v_i_1557_, v_j_1558_, v_bs_1559_);
lean_dec(v_i_1557_);
return v_res_1560_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map(lean_object* v_00_u03b1_1561_, lean_object* v_00_u03b2_1562_, lean_object* v_m_1563_, lean_object* v_inst_1564_, lean_object* v_as_1565_, lean_object* v_f_1566_, lean_object* v_i_1567_, lean_object* v_j_1568_, lean_object* v_inv_1569_, lean_object* v_bs_1570_){
_start:
{
lean_object* v___x_1571_; 
v___x_1571_ = l_Array_mapFinIdxM_map___redArg(v_inst_1564_, v_as_1565_, v_f_1566_, v_i_1567_, v_j_1568_, v_bs_1570_);
return v___x_1571_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___boxed(lean_object* v_00_u03b1_1572_, lean_object* v_00_u03b2_1573_, lean_object* v_m_1574_, lean_object* v_inst_1575_, lean_object* v_as_1576_, lean_object* v_f_1577_, lean_object* v_i_1578_, lean_object* v_j_1579_, lean_object* v_inv_1580_, lean_object* v_bs_1581_){
_start:
{
lean_object* v_res_1582_; 
v_res_1582_ = l_Array_mapFinIdxM_map(v_00_u03b1_1572_, v_00_u03b2_1573_, v_m_1574_, v_inst_1575_, v_as_1576_, v_f_1577_, v_i_1578_, v_j_1579_, v_inv_1580_, v_bs_1581_);
lean_dec(v_i_1578_);
return v_res_1582_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg___lam__0(lean_object* v_f_1583_, lean_object* v_i_1584_, lean_object* v_a_1585_, lean_object* v_x_1586_){
_start:
{
lean_object* v___x_1587_; 
v___x_1587_ = lean_apply_2(v_f_1583_, v_i_1584_, v_a_1585_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg(lean_object* v_inst_1588_, lean_object* v_f_1589_, lean_object* v_as_1590_){
_start:
{
lean_object* v___f_1591_; size_t v_sz_1592_; size_t v___x_1593_; lean_object* v___x_1594_; 
v___f_1591_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1591_, 0, v_f_1589_);
v_sz_1592_ = lean_array_size(v_as_1590_);
v___x_1593_ = ((size_t)0ULL);
v___x_1594_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1588_, v___f_1591_, v_sz_1592_, v___x_1593_, v_as_1590_);
return v___x_1594_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM(lean_object* v_00_u03b1_1595_, lean_object* v_00_u03b2_1596_, lean_object* v_m_1597_, lean_object* v_inst_1598_, lean_object* v_f_1599_, lean_object* v_as_1600_){
_start:
{
lean_object* v___f_1601_; size_t v_sz_1602_; size_t v___x_1603_; lean_object* v___x_1604_; 
v___f_1601_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1601_, 0, v_f_1599_);
v_sz_1602_ = lean_array_size(v_as_1600_);
v___x_1603_ = ((size_t)0ULL);
v___x_1604_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1598_, v___f_1601_, v_sz_1602_, v___x_1603_, v_as_1600_);
return v___x_1604_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0___boxed(lean_object* v_i_1605_, lean_object* v_inst_1606_, lean_object* v_f_1607_, lean_object* v_as_1608_, lean_object* v_x_1609_){
_start:
{
lean_object* v_res_1610_; 
v_res_1610_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0(v_i_1605_, v_inst_1606_, v_f_1607_, v_as_1608_, v_x_1609_);
lean_dec(v_i_1605_);
return v_res_1610_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(lean_object* v_inst_1611_, lean_object* v_f_1612_, lean_object* v_as_1613_, lean_object* v_i_1614_){
_start:
{
lean_object* v___x_1615_; uint8_t v___x_1616_; 
v___x_1615_ = lean_array_get_size(v_as_1613_);
v___x_1616_ = lean_nat_dec_lt(v_i_1614_, v___x_1615_);
if (v___x_1616_ == 0)
{
lean_object* v_failure_1617_; lean_object* v___x_1618_; 
lean_dec(v_i_1614_);
lean_dec_ref(v_as_1613_);
lean_dec(v_f_1612_);
v_failure_1617_ = lean_ctor_get(v_inst_1611_, 1);
lean_inc(v_failure_1617_);
lean_dec_ref(v_inst_1611_);
v___x_1618_ = lean_apply_1(v_failure_1617_, lean_box(0));
return v___x_1618_;
}
else
{
lean_object* v_orElse_1619_; lean_object* v___f_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v_orElse_1619_ = lean_ctor_get(v_inst_1611_, 2);
lean_inc(v_orElse_1619_);
lean_inc_ref(v_as_1613_);
lean_inc(v_f_1612_);
lean_inc(v_i_1614_);
v___f_1620_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1620_, 0, v_i_1614_);
lean_closure_set(v___f_1620_, 1, v_inst_1611_);
lean_closure_set(v___f_1620_, 2, v_f_1612_);
lean_closure_set(v___f_1620_, 3, v_as_1613_);
v___x_1621_ = lean_array_fget(v_as_1613_, v_i_1614_);
lean_dec(v_i_1614_);
lean_dec_ref(v_as_1613_);
v___x_1622_ = lean_apply_1(v_f_1612_, v___x_1621_);
v___x_1623_ = lean_apply_3(v_orElse_1619_, lean_box(0), v___x_1622_, v___f_1620_);
return v___x_1623_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0(lean_object* v_i_1624_, lean_object* v_inst_1625_, lean_object* v_f_1626_, lean_object* v_as_1627_, lean_object* v_x_1628_){
_start:
{
lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1629_ = lean_unsigned_to_nat(1u);
v___x_1630_ = lean_nat_add(v_i_1624_, v___x_1629_);
v___x_1631_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1625_, v_f_1626_, v_as_1627_, v___x_1630_);
return v___x_1631_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_object* v_00_u03b2_1632_, lean_object* v_00_u03b1_1633_, lean_object* v_m_1634_, lean_object* v_inst_1635_, lean_object* v_f_1636_, lean_object* v_as_1637_, lean_object* v_i_1638_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1635_, v_f_1636_, v_as_1637_, v_i_1638_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_Array_firstM___redArg(lean_object* v_inst_1640_, lean_object* v_f_1641_, lean_object* v_as_1642_){
_start:
{
lean_object* v___x_1643_; lean_object* v___x_1644_; 
v___x_1643_ = lean_unsigned_to_nat(0u);
v___x_1644_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1640_, v_f_1641_, v_as_1642_, v___x_1643_);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_Array_firstM(lean_object* v_00_u03b2_1645_, lean_object* v_00_u03b1_1646_, lean_object* v_m_1647_, lean_object* v_inst_1648_, lean_object* v_f_1649_, lean_object* v_as_1650_){
_start:
{
lean_object* v___x_1651_; lean_object* v___x_1652_; 
v___x_1651_ = lean_unsigned_to_nat(0u);
v___x_1652_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1648_, v_f_1649_, v_as_1650_, v___x_1651_);
return v___x_1652_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__0(lean_object* v___x_1653_, lean_object* v_toPure_1654_, lean_object* v___x_1655_, lean_object* v_____do__lift_1656_){
_start:
{
if (lean_obj_tag(v_____do__lift_1656_) == 0)
{
lean_object* v___x_1657_; lean_object* v___x_1658_; 
v___x_1657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1653_);
v___x_1658_ = lean_apply_2(v_toPure_1654_, lean_box(0), v___x_1657_);
return v___x_1658_;
}
else
{
lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
lean_dec_ref(v___x_1653_);
v___x_1659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1659_, 0, v_____do__lift_1656_);
v___x_1660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1660_, 0, v___x_1659_);
lean_ctor_set(v___x_1660_, 1, v___x_1655_);
v___x_1661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1661_, 0, v___x_1660_);
v___x_1662_ = lean_apply_2(v_toPure_1654_, lean_box(0), v___x_1661_);
return v___x_1662_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1(lean_object* v_f_1663_, lean_object* v_toBind_1664_, lean_object* v___f_1665_, lean_object* v_a_1666_, lean_object* v_x_1667_, lean_object* v___y_1668_){
_start:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1669_ = lean_apply_1(v_f_1663_, v_a_1666_);
v___x_1670_ = lean_apply_4(v_toBind_1664_, lean_box(0), lean_box(0), v___x_1669_, v___f_1665_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1___boxed(lean_object* v_f_1671_, lean_object* v_toBind_1672_, lean_object* v___f_1673_, lean_object* v_a_1674_, lean_object* v_x_1675_, lean_object* v___y_1676_){
_start:
{
lean_object* v_res_1677_; 
v_res_1677_ = l_Array_findSomeM_x3f___redArg___lam__1(v_f_1671_, v_toBind_1672_, v___f_1673_, v_a_1674_, v_x_1675_, v___y_1676_);
lean_dec_ref(v___y_1676_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__2(lean_object* v_toPure_1678_, lean_object* v_____s_1679_){
_start:
{
lean_object* v_fst_1680_; 
v_fst_1680_ = lean_ctor_get(v_____s_1679_, 0);
lean_inc(v_fst_1680_);
lean_dec_ref(v_____s_1679_);
if (lean_obj_tag(v_fst_1680_) == 0)
{
lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1681_ = lean_box(0);
v___x_1682_ = lean_apply_2(v_toPure_1678_, lean_box(0), v___x_1681_);
return v___x_1682_;
}
else
{
lean_object* v_val_1683_; lean_object* v___x_1684_; 
v_val_1683_ = lean_ctor_get(v_fst_1680_, 0);
lean_inc(v_val_1683_);
lean_dec_ref_known(v_fst_1680_, 1);
v___x_1684_ = lean_apply_2(v_toPure_1678_, lean_box(0), v_val_1683_);
return v___x_1684_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg(lean_object* v_inst_1688_, lean_object* v_f_1689_, lean_object* v_as_1690_){
_start:
{
lean_object* v_toApplicative_1691_; lean_object* v_toBind_1692_; lean_object* v_toPure_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___f_1696_; lean_object* v___f_1697_; lean_object* v___f_1698_; size_t v_sz_1699_; size_t v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; 
v_toApplicative_1691_ = lean_ctor_get(v_inst_1688_, 0);
v_toBind_1692_ = lean_ctor_get(v_inst_1688_, 1);
lean_inc_n(v_toBind_1692_, 2);
v_toPure_1693_ = lean_ctor_get(v_toApplicative_1691_, 1);
v___x_1694_ = lean_box(0);
v___x_1695_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1693_, 2);
v___f_1696_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1696_, 0, v___x_1695_);
lean_closure_set(v___f_1696_, 1, v_toPure_1693_);
lean_closure_set(v___f_1696_, 2, v___x_1694_);
v___f_1697_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1697_, 0, v_f_1689_);
lean_closure_set(v___f_1697_, 1, v_toBind_1692_);
lean_closure_set(v___f_1697_, 2, v___f_1696_);
v___f_1698_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1698_, 0, v_toPure_1693_);
v_sz_1699_ = lean_array_size(v_as_1690_);
v___x_1700_ = ((size_t)0ULL);
v___x_1701_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1688_, v_as_1690_, v___f_1697_, v_sz_1699_, v___x_1700_, v___x_1695_);
v___x_1702_ = lean_apply_4(v_toBind_1692_, lean_box(0), lean_box(0), v___x_1701_, v___f_1698_);
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f(lean_object* v_00_u03b1_1703_, lean_object* v_00_u03b2_1704_, lean_object* v_m_1705_, lean_object* v_inst_1706_, lean_object* v_f_1707_, lean_object* v_as_1708_){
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
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0(lean_object* v___x_1721_, lean_object* v_toPure_1722_, lean_object* v_a_1723_, lean_object* v___x_1724_, uint8_t v_____do__lift_1725_){
_start:
{
if (v_____do__lift_1725_ == 0)
{
lean_object* v___x_1726_; lean_object* v___x_1727_; 
lean_dec(v_a_1723_);
v___x_1726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1721_);
v___x_1727_ = lean_apply_2(v_toPure_1722_, lean_box(0), v___x_1726_);
return v___x_1727_;
}
else
{
lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; 
lean_dec_ref(v___x_1721_);
v___x_1728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1728_, 0, v_a_1723_);
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
v___x_1730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1729_);
lean_ctor_set(v___x_1730_, 1, v___x_1724_);
v___x_1731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1730_);
v___x_1732_ = lean_apply_2(v_toPure_1722_, lean_box(0), v___x_1731_);
return v___x_1732_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0___boxed(lean_object* v___x_1733_, lean_object* v_toPure_1734_, lean_object* v_a_1735_, lean_object* v___x_1736_, lean_object* v_____do__lift_1737_){
_start:
{
uint8_t v_____do__lift_184__boxed_1738_; lean_object* v_res_1739_; 
v_____do__lift_184__boxed_1738_ = lean_unbox(v_____do__lift_1737_);
v_res_1739_ = l_Array_findM_x3f___redArg___lam__0(v___x_1733_, v_toPure_1734_, v_a_1735_, v___x_1736_, v_____do__lift_184__boxed_1738_);
return v_res_1739_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1(lean_object* v___x_1740_, lean_object* v_toPure_1741_, lean_object* v___x_1742_, lean_object* v_p_1743_, lean_object* v_toBind_1744_, lean_object* v_a_1745_, lean_object* v_x_1746_, lean_object* v___y_1747_){
_start:
{
lean_object* v___f_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
lean_inc(v_a_1745_);
v___f_1748_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1748_, 0, v___x_1740_);
lean_closure_set(v___f_1748_, 1, v_toPure_1741_);
lean_closure_set(v___f_1748_, 2, v_a_1745_);
lean_closure_set(v___f_1748_, 3, v___x_1742_);
v___x_1749_ = lean_apply_1(v_p_1743_, v_a_1745_);
v___x_1750_ = lean_apply_4(v_toBind_1744_, lean_box(0), lean_box(0), v___x_1749_, v___f_1748_);
return v___x_1750_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1___boxed(lean_object* v___x_1751_, lean_object* v_toPure_1752_, lean_object* v___x_1753_, lean_object* v_p_1754_, lean_object* v_toBind_1755_, lean_object* v_a_1756_, lean_object* v_x_1757_, lean_object* v___y_1758_){
_start:
{
lean_object* v_res_1759_; 
v_res_1759_ = l_Array_findM_x3f___redArg___lam__1(v___x_1751_, v_toPure_1752_, v___x_1753_, v_p_1754_, v_toBind_1755_, v_a_1756_, v_x_1757_, v___y_1758_);
lean_dec_ref(v___y_1758_);
return v_res_1759_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg(lean_object* v_inst_1760_, lean_object* v_p_1761_, lean_object* v_as_1762_){
_start:
{
lean_object* v_toApplicative_1763_; lean_object* v_toBind_1764_; lean_object* v_toPure_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___f_1768_; lean_object* v___f_1769_; size_t v_sz_1770_; size_t v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
v_toApplicative_1763_ = lean_ctor_get(v_inst_1760_, 0);
v_toBind_1764_ = lean_ctor_get(v_inst_1760_, 1);
lean_inc_n(v_toBind_1764_, 2);
v_toPure_1765_ = lean_ctor_get(v_toApplicative_1763_, 1);
v___x_1766_ = lean_box(0);
v___x_1767_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1765_, 2);
v___f_1768_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1768_, 0, v___x_1767_);
lean_closure_set(v___f_1768_, 1, v_toPure_1765_);
lean_closure_set(v___f_1768_, 2, v___x_1766_);
lean_closure_set(v___f_1768_, 3, v_p_1761_);
lean_closure_set(v___f_1768_, 4, v_toBind_1764_);
v___f_1769_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1769_, 0, v_toPure_1765_);
v_sz_1770_ = lean_array_size(v_as_1762_);
v___x_1771_ = ((size_t)0ULL);
v___x_1772_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1760_, v_as_1762_, v___f_1768_, v_sz_1770_, v___x_1771_, v___x_1767_);
v___x_1773_ = lean_apply_4(v_toBind_1764_, lean_box(0), lean_box(0), v___x_1772_, v___f_1769_);
return v___x_1773_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f(lean_object* v_m_1774_, lean_object* v_00_u03b1_1775_, lean_object* v_inst_1776_, lean_object* v_p_1777_, lean_object* v_as_1778_){
_start:
{
lean_object* v_toApplicative_1779_; lean_object* v_toBind_1780_; lean_object* v_toPure_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___f_1784_; lean_object* v___f_1785_; size_t v_sz_1786_; size_t v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; 
v_toApplicative_1779_ = lean_ctor_get(v_inst_1776_, 0);
v_toBind_1780_ = lean_ctor_get(v_inst_1776_, 1);
lean_inc_n(v_toBind_1780_, 2);
v_toPure_1781_ = lean_ctor_get(v_toApplicative_1779_, 1);
v___x_1782_ = lean_box(0);
v___x_1783_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1781_, 2);
v___f_1784_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1784_, 0, v___x_1783_);
lean_closure_set(v___f_1784_, 1, v_toPure_1781_);
lean_closure_set(v___f_1784_, 2, v___x_1782_);
lean_closure_set(v___f_1784_, 3, v_p_1777_);
lean_closure_set(v___f_1784_, 4, v_toBind_1780_);
v___f_1785_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1785_, 0, v_toPure_1781_);
v_sz_1786_ = lean_array_size(v_as_1778_);
v___x_1787_ = ((size_t)0ULL);
v___x_1788_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1776_, v_as_1778_, v___f_1784_, v_sz_1786_, v___x_1787_, v___x_1783_);
v___x_1789_ = lean_apply_4(v_toBind_1780_, lean_box(0), lean_box(0), v___x_1788_, v___f_1785_);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0(lean_object* v_snd_1790_, lean_object* v___x_1791_, lean_object* v_toPure_1792_, uint8_t v_____do__lift_1793_){
_start:
{
if (v_____do__lift_1793_ == 0)
{
lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1794_ = lean_unsigned_to_nat(1u);
v___x_1795_ = lean_nat_add(v_snd_1790_, v___x_1794_);
lean_dec(v_snd_1790_);
v___x_1796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1796_, 0, v___x_1791_);
lean_ctor_set(v___x_1796_, 1, v___x_1795_);
v___x_1797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1797_, 0, v___x_1796_);
v___x_1798_ = lean_apply_2(v_toPure_1792_, lean_box(0), v___x_1797_);
return v___x_1798_;
}
else
{
lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; 
lean_dec(v___x_1791_);
lean_inc(v_snd_1790_);
v___x_1799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1799_, 0, v_snd_1790_);
v___x_1800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1800_, 0, v___x_1799_);
v___x_1801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1800_);
lean_ctor_set(v___x_1801_, 1, v_snd_1790_);
v___x_1802_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1802_, 0, v___x_1801_);
v___x_1803_ = lean_apply_2(v_toPure_1792_, lean_box(0), v___x_1802_);
return v___x_1803_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0___boxed(lean_object* v_snd_1804_, lean_object* v___x_1805_, lean_object* v_toPure_1806_, lean_object* v_____do__lift_1807_){
_start:
{
uint8_t v_____do__lift_215__boxed_1808_; lean_object* v_res_1809_; 
v_____do__lift_215__boxed_1808_ = lean_unbox(v_____do__lift_1807_);
v_res_1809_ = l_Array_findIdxM_x3f___redArg___lam__0(v_snd_1804_, v___x_1805_, v_toPure_1806_, v_____do__lift_215__boxed_1808_);
return v_res_1809_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__1(lean_object* v___x_1810_, lean_object* v_toPure_1811_, lean_object* v_p_1812_, lean_object* v_toBind_1813_, lean_object* v_a_1814_, lean_object* v_x_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v_snd_1817_; lean_object* v___f_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; 
v_snd_1817_ = lean_ctor_get(v___y_1816_, 1);
lean_inc(v_snd_1817_);
lean_dec_ref(v___y_1816_);
v___f_1818_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1818_, 0, v_snd_1817_);
lean_closure_set(v___f_1818_, 1, v___x_1810_);
lean_closure_set(v___f_1818_, 2, v_toPure_1811_);
v___x_1819_ = lean_apply_1(v_p_1812_, v_a_1814_);
v___x_1820_ = lean_apply_4(v_toBind_1813_, lean_box(0), lean_box(0), v___x_1819_, v___f_1818_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__2(lean_object* v_toPure_1821_, lean_object* v_____s_1822_){
_start:
{
lean_object* v_fst_1823_; 
v_fst_1823_ = lean_ctor_get(v_____s_1822_, 0);
lean_inc(v_fst_1823_);
lean_dec_ref(v_____s_1822_);
if (lean_obj_tag(v_fst_1823_) == 0)
{
lean_object* v___x_1824_; lean_object* v___x_1825_; 
v___x_1824_ = lean_box(0);
v___x_1825_ = lean_apply_2(v_toPure_1821_, lean_box(0), v___x_1824_);
return v___x_1825_;
}
else
{
lean_object* v_val_1826_; lean_object* v___x_1827_; 
v_val_1826_ = lean_ctor_get(v_fst_1823_, 0);
lean_inc(v_val_1826_);
lean_dec_ref_known(v_fst_1823_, 1);
v___x_1827_ = lean_apply_2(v_toPure_1821_, lean_box(0), v_val_1826_);
return v___x_1827_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg(lean_object* v_inst_1831_, lean_object* v_p_1832_, lean_object* v_as_1833_){
_start:
{
lean_object* v_toApplicative_1834_; lean_object* v_toBind_1835_; lean_object* v_toPure_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___f_1839_; lean_object* v___f_1840_; size_t v_sz_1841_; size_t v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; 
v_toApplicative_1834_ = lean_ctor_get(v_inst_1831_, 0);
v_toBind_1835_ = lean_ctor_get(v_inst_1831_, 1);
lean_inc_n(v_toBind_1835_, 2);
v_toPure_1836_ = lean_ctor_get(v_toApplicative_1834_, 1);
v___x_1837_ = lean_box(0);
v___x_1838_ = ((lean_object*)(l_Array_findIdxM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1836_, 2);
v___f_1839_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__1), 7, 4);
lean_closure_set(v___f_1839_, 0, v___x_1837_);
lean_closure_set(v___f_1839_, 1, v_toPure_1836_);
lean_closure_set(v___f_1839_, 2, v_p_1832_);
lean_closure_set(v___f_1839_, 3, v_toBind_1835_);
v___f_1840_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1840_, 0, v_toPure_1836_);
v_sz_1841_ = lean_array_size(v_as_1833_);
v___x_1842_ = ((size_t)0ULL);
v___x_1843_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1831_, v_as_1833_, v___f_1839_, v_sz_1841_, v___x_1842_, v___x_1838_);
v___x_1844_ = lean_apply_4(v_toBind_1835_, lean_box(0), lean_box(0), v___x_1843_, v___f_1840_);
return v___x_1844_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f(lean_object* v_00_u03b1_1845_, lean_object* v_m_1846_, lean_object* v_inst_1847_, lean_object* v_p_1848_, lean_object* v_as_1849_){
_start:
{
lean_object* v_toApplicative_1850_; lean_object* v_toBind_1851_; lean_object* v_toPure_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___f_1855_; lean_object* v___f_1856_; size_t v_sz_1857_; size_t v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; 
v_toApplicative_1850_ = lean_ctor_get(v_inst_1847_, 0);
v_toBind_1851_ = lean_ctor_get(v_inst_1847_, 1);
lean_inc_n(v_toBind_1851_, 2);
v_toPure_1852_ = lean_ctor_get(v_toApplicative_1850_, 1);
v___x_1853_ = lean_box(0);
v___x_1854_ = ((lean_object*)(l_Array_findIdxM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1852_, 2);
v___f_1855_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__1), 7, 4);
lean_closure_set(v___f_1855_, 0, v___x_1853_);
lean_closure_set(v___f_1855_, 1, v_toPure_1852_);
lean_closure_set(v___f_1855_, 2, v_p_1848_);
lean_closure_set(v___f_1855_, 3, v_toBind_1851_);
v___f_1856_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1856_, 0, v_toPure_1852_);
v_sz_1857_ = lean_array_size(v_as_1849_);
v___x_1858_ = ((size_t)0ULL);
v___x_1859_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1847_, v_as_1849_, v___f_1855_, v_sz_1857_, v___x_1858_, v___x_1854_);
v___x_1860_ = lean_apply_4(v_toBind_1851_, lean_box(0), lean_box(0), v___x_1859_, v___f_1856_);
return v___x_1860_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0___boxed(lean_object* v_i_1861_, lean_object* v_inst_1862_, lean_object* v_p_1863_, lean_object* v_as_1864_, lean_object* v_stop_1865_, lean_object* v_toPure_1866_, lean_object* v___x_1867_, lean_object* v_____do__lift_1868_){
_start:
{
size_t v_i_boxed_1869_; size_t v_stop_boxed_1870_; uint8_t v___x_78__boxed_1871_; uint8_t v_____do__lift_79__boxed_1872_; lean_object* v_res_1873_; 
v_i_boxed_1869_ = lean_unbox_usize(v_i_1861_);
lean_dec(v_i_1861_);
v_stop_boxed_1870_ = lean_unbox_usize(v_stop_1865_);
lean_dec(v_stop_1865_);
v___x_78__boxed_1871_ = lean_unbox(v___x_1867_);
v_____do__lift_79__boxed_1872_ = lean_unbox(v_____do__lift_1868_);
v_res_1873_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0(v_i_boxed_1869_, v_inst_1862_, v_p_1863_, v_as_1864_, v_stop_boxed_1870_, v_toPure_1866_, v___x_78__boxed_1871_, v_____do__lift_79__boxed_1872_);
return v_res_1873_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(lean_object* v_inst_1874_, lean_object* v_p_1875_, lean_object* v_as_1876_, size_t v_i_1877_, size_t v_stop_1878_){
_start:
{
lean_object* v_toApplicative_1879_; lean_object* v_toBind_1880_; lean_object* v_toPure_1881_; uint8_t v___x_1882_; 
v_toApplicative_1879_ = lean_ctor_get(v_inst_1874_, 0);
v_toBind_1880_ = lean_ctor_get(v_inst_1874_, 1);
lean_inc(v_toBind_1880_);
v_toPure_1881_ = lean_ctor_get(v_toApplicative_1879_, 1);
lean_inc(v_toPure_1881_);
v___x_1882_ = lean_usize_dec_eq(v_i_1877_, v_stop_1878_);
if (v___x_1882_ == 0)
{
uint8_t v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___f_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1883_ = 1;
v___x_1884_ = lean_box_usize(v_i_1877_);
v___x_1885_ = lean_box_usize(v_stop_1878_);
v___x_1886_ = lean_box(v___x_1883_);
lean_inc_ref(v_as_1876_);
lean_inc(v_p_1875_);
v___f_1887_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_1887_, 0, v___x_1884_);
lean_closure_set(v___f_1887_, 1, v_inst_1874_);
lean_closure_set(v___f_1887_, 2, v_p_1875_);
lean_closure_set(v___f_1887_, 3, v_as_1876_);
lean_closure_set(v___f_1887_, 4, v___x_1885_);
lean_closure_set(v___f_1887_, 5, v_toPure_1881_);
lean_closure_set(v___f_1887_, 6, v___x_1886_);
v___x_1888_ = lean_array_uget(v_as_1876_, v_i_1877_);
lean_dec_ref(v_as_1876_);
v___x_1889_ = lean_apply_1(v_p_1875_, v___x_1888_);
v___x_1890_ = lean_apply_4(v_toBind_1880_, lean_box(0), lean_box(0), v___x_1889_, v___f_1887_);
return v___x_1890_;
}
else
{
uint8_t v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; 
lean_dec(v_toBind_1880_);
lean_dec_ref(v_as_1876_);
lean_dec(v_p_1875_);
lean_dec_ref(v_inst_1874_);
v___x_1891_ = 0;
v___x_1892_ = lean_box(v___x_1891_);
v___x_1893_ = lean_apply_2(v_toPure_1881_, lean_box(0), v___x_1892_);
return v___x_1893_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0(size_t v_i_1894_, lean_object* v_inst_1895_, lean_object* v_p_1896_, lean_object* v_as_1897_, size_t v_stop_1898_, lean_object* v_toPure_1899_, uint8_t v___x_1900_, uint8_t v_____do__lift_1901_){
_start:
{
if (v_____do__lift_1901_ == 0)
{
size_t v___x_1902_; size_t v___x_1903_; lean_object* v___x_1904_; 
lean_dec(v_toPure_1899_);
v___x_1902_ = ((size_t)1ULL);
v___x_1903_ = lean_usize_add(v_i_1894_, v___x_1902_);
v___x_1904_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1895_, v_p_1896_, v_as_1897_, v___x_1903_, v_stop_1898_);
return v___x_1904_;
}
else
{
lean_object* v___x_1905_; lean_object* v___x_1906_; 
lean_dec_ref(v_as_1897_);
lean_dec(v_p_1896_);
lean_dec_ref(v_inst_1895_);
v___x_1905_ = lean_box(v___x_1900_);
v___x_1906_ = lean_apply_2(v_toPure_1899_, lean_box(0), v___x_1905_);
return v___x_1906_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___boxed(lean_object* v_inst_1907_, lean_object* v_p_1908_, lean_object* v_as_1909_, lean_object* v_i_1910_, lean_object* v_stop_1911_){
_start:
{
size_t v_i_boxed_1912_; size_t v_stop_boxed_1913_; lean_object* v_res_1914_; 
v_i_boxed_1912_ = lean_unbox_usize(v_i_1910_);
lean_dec(v_i_1910_);
v_stop_boxed_1913_ = lean_unbox_usize(v_stop_1911_);
lean_dec(v_stop_1911_);
v_res_1914_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1907_, v_p_1908_, v_as_1909_, v_i_boxed_1912_, v_stop_boxed_1913_);
return v_res_1914_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object* v_00_u03b1_1915_, lean_object* v_m_1916_, lean_object* v_inst_1917_, lean_object* v_p_1918_, lean_object* v_as_1919_, size_t v_i_1920_, size_t v_stop_1921_){
_start:
{
lean_object* v___x_1922_; 
v___x_1922_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1917_, v_p_1918_, v_as_1919_, v_i_1920_, v_stop_1921_);
return v___x_1922_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___boxed(lean_object* v_00_u03b1_1923_, lean_object* v_m_1924_, lean_object* v_inst_1925_, lean_object* v_p_1926_, lean_object* v_as_1927_, lean_object* v_i_1928_, lean_object* v_stop_1929_){
_start:
{
size_t v_i_boxed_1930_; size_t v_stop_boxed_1931_; lean_object* v_res_1932_; 
v_i_boxed_1930_ = lean_unbox_usize(v_i_1928_);
lean_dec(v_i_1928_);
v_stop_boxed_1931_ = lean_unbox_usize(v_stop_1929_);
lean_dec(v_stop_1929_);
v_res_1932_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(v_00_u03b1_1923_, v_m_1924_, v_inst_1925_, v_p_1926_, v_as_1927_, v_i_boxed_1930_, v_stop_boxed_1931_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg(lean_object* v_inst_1933_, lean_object* v_p_1934_, lean_object* v_as_1935_, lean_object* v_start_1936_, lean_object* v_stop_1937_){
_start:
{
lean_object* v_toApplicative_1938_; lean_object* v_toPure_1939_; lean_object* v___y_1941_; uint8_t v___x_1948_; 
v_toApplicative_1938_ = lean_ctor_get(v_inst_1933_, 0);
v_toPure_1939_ = lean_ctor_get(v_toApplicative_1938_, 1);
v___x_1948_ = lean_nat_dec_lt(v_start_1936_, v_stop_1937_);
if (v___x_1948_ == 0)
{
lean_object* v___x_1949_; lean_object* v___x_1950_; 
lean_inc(v_toPure_1939_);
lean_dec(v_stop_1937_);
lean_dec_ref(v_as_1935_);
lean_dec(v_p_1934_);
lean_dec_ref(v_inst_1933_);
v___x_1949_ = lean_box(v___x_1948_);
v___x_1950_ = lean_apply_2(v_toPure_1939_, lean_box(0), v___x_1949_);
return v___x_1950_;
}
else
{
lean_object* v___x_1951_; uint8_t v___x_1952_; 
v___x_1951_ = lean_array_get_size(v_as_1935_);
v___x_1952_ = lean_nat_dec_le(v_stop_1937_, v___x_1951_);
if (v___x_1952_ == 0)
{
lean_dec(v_stop_1937_);
v___y_1941_ = v___x_1951_;
goto v___jp_1940_;
}
else
{
v___y_1941_ = v_stop_1937_;
goto v___jp_1940_;
}
}
v___jp_1940_:
{
uint8_t v___x_1942_; 
v___x_1942_ = lean_nat_dec_lt(v_start_1936_, v___y_1941_);
if (v___x_1942_ == 0)
{
lean_object* v___x_1943_; lean_object* v___x_1944_; 
lean_inc(v_toPure_1939_);
lean_dec(v___y_1941_);
lean_dec_ref(v_as_1935_);
lean_dec(v_p_1934_);
lean_dec_ref(v_inst_1933_);
v___x_1943_ = lean_box(v___x_1942_);
v___x_1944_ = lean_apply_2(v_toPure_1939_, lean_box(0), v___x_1943_);
return v___x_1944_;
}
else
{
size_t v___x_1945_; size_t v___x_1946_; lean_object* v___x_1947_; 
v___x_1945_ = lean_usize_of_nat(v_start_1936_);
v___x_1946_ = lean_usize_of_nat(v___y_1941_);
lean_dec(v___y_1941_);
v___x_1947_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1933_, v_p_1934_, v_as_1935_, v___x_1945_, v___x_1946_);
return v___x_1947_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg___boxed(lean_object* v_inst_1953_, lean_object* v_p_1954_, lean_object* v_as_1955_, lean_object* v_start_1956_, lean_object* v_stop_1957_){
_start:
{
lean_object* v_res_1958_; 
v_res_1958_ = l_Array_anyMUnsafe___redArg(v_inst_1953_, v_p_1954_, v_as_1955_, v_start_1956_, v_stop_1957_);
lean_dec(v_start_1956_);
return v_res_1958_;
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe(lean_object* v_00_u03b1_1959_, lean_object* v_m_1960_, lean_object* v_inst_1961_, lean_object* v_p_1962_, lean_object* v_as_1963_, lean_object* v_start_1964_, lean_object* v_stop_1965_){
_start:
{
lean_object* v_toApplicative_1966_; lean_object* v_toPure_1967_; lean_object* v___y_1969_; uint8_t v___x_1976_; 
v_toApplicative_1966_ = lean_ctor_get(v_inst_1961_, 0);
v_toPure_1967_ = lean_ctor_get(v_toApplicative_1966_, 1);
v___x_1976_ = lean_nat_dec_lt(v_start_1964_, v_stop_1965_);
if (v___x_1976_ == 0)
{
lean_object* v___x_1977_; lean_object* v___x_1978_; 
lean_inc(v_toPure_1967_);
lean_dec(v_stop_1965_);
lean_dec_ref(v_as_1963_);
lean_dec(v_p_1962_);
lean_dec_ref(v_inst_1961_);
v___x_1977_ = lean_box(v___x_1976_);
v___x_1978_ = lean_apply_2(v_toPure_1967_, lean_box(0), v___x_1977_);
return v___x_1978_;
}
else
{
lean_object* v___x_1979_; uint8_t v___x_1980_; 
v___x_1979_ = lean_array_get_size(v_as_1963_);
v___x_1980_ = lean_nat_dec_le(v_stop_1965_, v___x_1979_);
if (v___x_1980_ == 0)
{
lean_dec(v_stop_1965_);
v___y_1969_ = v___x_1979_;
goto v___jp_1968_;
}
else
{
v___y_1969_ = v_stop_1965_;
goto v___jp_1968_;
}
}
v___jp_1968_:
{
uint8_t v___x_1970_; 
v___x_1970_ = lean_nat_dec_lt(v_start_1964_, v___y_1969_);
if (v___x_1970_ == 0)
{
lean_object* v___x_1971_; lean_object* v___x_1972_; 
lean_inc(v_toPure_1967_);
lean_dec(v___y_1969_);
lean_dec_ref(v_as_1963_);
lean_dec(v_p_1962_);
lean_dec_ref(v_inst_1961_);
v___x_1971_ = lean_box(v___x_1970_);
v___x_1972_ = lean_apply_2(v_toPure_1967_, lean_box(0), v___x_1971_);
return v___x_1972_;
}
else
{
size_t v___x_1973_; size_t v___x_1974_; lean_object* v___x_1975_; 
v___x_1973_ = lean_usize_of_nat(v_start_1964_);
v___x_1974_ = lean_usize_of_nat(v___y_1969_);
lean_dec(v___y_1969_);
v___x_1975_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1961_, v_p_1962_, v_as_1963_, v___x_1973_, v___x_1974_);
return v___x_1975_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___boxed(lean_object* v_00_u03b1_1981_, lean_object* v_m_1982_, lean_object* v_inst_1983_, lean_object* v_p_1984_, lean_object* v_as_1985_, lean_object* v_start_1986_, lean_object* v_stop_1987_){
_start:
{
lean_object* v_res_1988_; 
v_res_1988_ = l_Array_anyMUnsafe(v_00_u03b1_1981_, v_m_1982_, v_inst_1983_, v_p_1984_, v_as_1985_, v_start_1986_, v_stop_1987_);
lean_dec(v_start_1986_);
return v_res_1988_;
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0___boxed(lean_object* v_j_1989_, lean_object* v_inst_1990_, lean_object* v_p_1991_, lean_object* v_as_1992_, lean_object* v_stop_1993_, lean_object* v_toPure_1994_, lean_object* v___x_1995_, lean_object* v_____do__lift_1996_){
_start:
{
uint8_t v___x_63__boxed_1997_; uint8_t v_____do__lift_64__boxed_1998_; lean_object* v_res_1999_; 
v___x_63__boxed_1997_ = lean_unbox(v___x_1995_);
v_____do__lift_64__boxed_1998_ = lean_unbox(v_____do__lift_1996_);
v_res_1999_ = l_Array_anyM_loop___redArg___lam__0(v_j_1989_, v_inst_1990_, v_p_1991_, v_as_1992_, v_stop_1993_, v_toPure_1994_, v___x_63__boxed_1997_, v_____do__lift_64__boxed_1998_);
lean_dec(v_j_1989_);
return v_res_1999_;
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg(lean_object* v_inst_2000_, lean_object* v_p_2001_, lean_object* v_as_2002_, lean_object* v_stop_2003_, lean_object* v_j_2004_){
_start:
{
lean_object* v_toApplicative_2005_; lean_object* v_toBind_2006_; lean_object* v_toPure_2007_; uint8_t v___x_2008_; 
v_toApplicative_2005_ = lean_ctor_get(v_inst_2000_, 0);
v_toBind_2006_ = lean_ctor_get(v_inst_2000_, 1);
lean_inc(v_toBind_2006_);
v_toPure_2007_ = lean_ctor_get(v_toApplicative_2005_, 1);
lean_inc(v_toPure_2007_);
v___x_2008_ = lean_nat_dec_lt(v_j_2004_, v_stop_2003_);
if (v___x_2008_ == 0)
{
lean_object* v___x_2009_; lean_object* v___x_2010_; 
lean_dec(v_toBind_2006_);
lean_dec(v_j_2004_);
lean_dec(v_stop_2003_);
lean_dec_ref(v_as_2002_);
lean_dec(v_p_2001_);
lean_dec_ref(v_inst_2000_);
v___x_2009_ = lean_box(v___x_2008_);
v___x_2010_ = lean_apply_2(v_toPure_2007_, lean_box(0), v___x_2009_);
return v___x_2010_;
}
else
{
lean_object* v___x_2011_; lean_object* v___f_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; 
v___x_2011_ = lean_box(v___x_2008_);
lean_inc_ref(v_as_2002_);
lean_inc(v_p_2001_);
lean_inc(v_j_2004_);
v___f_2012_ = lean_alloc_closure((void*)(l_Array_anyM_loop___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_2012_, 0, v_j_2004_);
lean_closure_set(v___f_2012_, 1, v_inst_2000_);
lean_closure_set(v___f_2012_, 2, v_p_2001_);
lean_closure_set(v___f_2012_, 3, v_as_2002_);
lean_closure_set(v___f_2012_, 4, v_stop_2003_);
lean_closure_set(v___f_2012_, 5, v_toPure_2007_);
lean_closure_set(v___f_2012_, 6, v___x_2011_);
v___x_2013_ = lean_array_fget(v_as_2002_, v_j_2004_);
lean_dec(v_j_2004_);
lean_dec_ref(v_as_2002_);
v___x_2014_ = lean_apply_1(v_p_2001_, v___x_2013_);
v___x_2015_ = lean_apply_4(v_toBind_2006_, lean_box(0), lean_box(0), v___x_2014_, v___f_2012_);
return v___x_2015_;
}
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0(lean_object* v_j_2016_, lean_object* v_inst_2017_, lean_object* v_p_2018_, lean_object* v_as_2019_, lean_object* v_stop_2020_, lean_object* v_toPure_2021_, uint8_t v___x_2022_, uint8_t v_____do__lift_2023_){
_start:
{
if (v_____do__lift_2023_ == 0)
{
lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
lean_dec(v_toPure_2021_);
v___x_2024_ = lean_unsigned_to_nat(1u);
v___x_2025_ = lean_nat_add(v_j_2016_, v___x_2024_);
v___x_2026_ = l_Array_anyM_loop___redArg(v_inst_2017_, v_p_2018_, v_as_2019_, v_stop_2020_, v___x_2025_);
return v___x_2026_;
}
else
{
lean_object* v___x_2027_; lean_object* v___x_2028_; 
lean_dec(v_stop_2020_);
lean_dec_ref(v_as_2019_);
lean_dec(v_p_2018_);
lean_dec_ref(v_inst_2017_);
v___x_2027_ = lean_box(v___x_2022_);
v___x_2028_ = lean_apply_2(v_toPure_2021_, lean_box(0), v___x_2027_);
return v___x_2028_;
}
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop(lean_object* v_00_u03b1_2029_, lean_object* v_m_2030_, lean_object* v_inst_2031_, lean_object* v_p_2032_, lean_object* v_as_2033_, lean_object* v_stop_2034_, lean_object* v_h_2035_, lean_object* v_j_2036_){
_start:
{
lean_object* v___x_2037_; 
v___x_2037_ = l_Array_anyM_loop___redArg(v_inst_2031_, v_p_2032_, v_as_2033_, v_stop_2034_, v_j_2036_);
return v___x_2037_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0(lean_object* v_toPure_2038_, uint8_t v_____do__lift_2039_){
_start:
{
if (v_____do__lift_2039_ == 0)
{
uint8_t v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; 
v___x_2040_ = 1;
v___x_2041_ = lean_box(v___x_2040_);
v___x_2042_ = lean_apply_2(v_toPure_2038_, lean_box(0), v___x_2041_);
return v___x_2042_;
}
else
{
uint8_t v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; 
v___x_2043_ = 0;
v___x_2044_ = lean_box(v___x_2043_);
v___x_2045_ = lean_apply_2(v_toPure_2038_, lean_box(0), v___x_2044_);
return v___x_2045_;
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0___boxed(lean_object* v_toPure_2046_, lean_object* v_____do__lift_2047_){
_start:
{
uint8_t v_____do__lift_117__boxed_2048_; lean_object* v_res_2049_; 
v_____do__lift_117__boxed_2048_ = lean_unbox(v_____do__lift_2047_);
v_res_2049_ = l_Array_allM___redArg___lam__0(v_toPure_2046_, v_____do__lift_117__boxed_2048_);
return v_res_2049_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1(lean_object* v_toPure_2050_, uint8_t v___x_2051_, uint8_t v_____do__lift_2052_){
_start:
{
if (v_____do__lift_2052_ == 0)
{
lean_object* v___x_2053_; lean_object* v___x_2054_; 
v___x_2053_ = lean_box(v___x_2051_);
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
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1___boxed(lean_object* v_toPure_2058_, lean_object* v___x_2059_, lean_object* v_____do__lift_2060_){
_start:
{
uint8_t v___x_132__boxed_2061_; uint8_t v_____do__lift_133__boxed_2062_; lean_object* v_res_2063_; 
v___x_132__boxed_2061_ = lean_unbox(v___x_2059_);
v_____do__lift_133__boxed_2062_ = lean_unbox(v_____do__lift_2060_);
v_res_2063_ = l_Array_allM___redArg___lam__1(v_toPure_2058_, v___x_132__boxed_2061_, v_____do__lift_133__boxed_2062_);
return v_res_2063_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__2(lean_object* v_p_2064_, lean_object* v_toBind_2065_, lean_object* v___f_2066_, lean_object* v_v_2067_){
_start:
{
lean_object* v___x_2068_; lean_object* v___x_2069_; 
v___x_2068_ = lean_apply_1(v_p_2064_, v_v_2067_);
v___x_2069_ = lean_apply_4(v_toBind_2065_, lean_box(0), lean_box(0), v___x_2068_, v___f_2066_);
return v___x_2069_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg(lean_object* v_inst_2070_, lean_object* v_p_2071_, lean_object* v_as_2072_, lean_object* v_start_2073_, lean_object* v_stop_2074_){
_start:
{
lean_object* v_toApplicative_2075_; lean_object* v_toBind_2076_; lean_object* v_toPure_2077_; lean_object* v___f_2078_; uint8_t v___x_2079_; 
v_toApplicative_2075_ = lean_ctor_get(v_inst_2070_, 0);
v_toBind_2076_ = lean_ctor_get(v_inst_2070_, 1);
lean_inc(v_toBind_2076_);
v_toPure_2077_ = lean_ctor_get(v_toApplicative_2075_, 1);
lean_inc(v_toPure_2077_);
v___f_2078_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2078_, 0, v_toPure_2077_);
v___x_2079_ = lean_nat_dec_lt(v_start_2073_, v_stop_2074_);
if (v___x_2079_ == 0)
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; 
lean_inc(v_toPure_2077_);
lean_dec(v_stop_2074_);
lean_dec_ref(v_as_2072_);
lean_dec(v_p_2071_);
lean_dec_ref(v_inst_2070_);
v___x_2080_ = lean_box(v___x_2079_);
v___x_2081_ = lean_apply_2(v_toPure_2077_, lean_box(0), v___x_2080_);
v___x_2082_ = lean_apply_4(v_toBind_2076_, lean_box(0), lean_box(0), v___x_2081_, v___f_2078_);
return v___x_2082_;
}
else
{
lean_object* v___x_2083_; lean_object* v___f_2084_; lean_object* v___f_2085_; lean_object* v___y_2087_; lean_object* v___x_2096_; uint8_t v___x_2097_; 
v___x_2083_ = lean_box(v___x_2079_);
lean_inc(v_toPure_2077_);
v___f_2084_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2084_, 0, v_toPure_2077_);
lean_closure_set(v___f_2084_, 1, v___x_2083_);
lean_inc(v_toBind_2076_);
v___f_2085_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2085_, 0, v_p_2071_);
lean_closure_set(v___f_2085_, 1, v_toBind_2076_);
lean_closure_set(v___f_2085_, 2, v___f_2084_);
v___x_2096_ = lean_array_get_size(v_as_2072_);
v___x_2097_ = lean_nat_dec_le(v_stop_2074_, v___x_2096_);
if (v___x_2097_ == 0)
{
lean_dec(v_stop_2074_);
v___y_2087_ = v___x_2096_;
goto v___jp_2086_;
}
else
{
v___y_2087_ = v_stop_2074_;
goto v___jp_2086_;
}
v___jp_2086_:
{
uint8_t v___x_2088_; 
v___x_2088_ = lean_nat_dec_lt(v_start_2073_, v___y_2087_);
if (v___x_2088_ == 0)
{
lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; 
lean_inc(v_toPure_2077_);
lean_dec(v___y_2087_);
lean_dec_ref(v___f_2085_);
lean_dec_ref(v_as_2072_);
lean_dec_ref(v_inst_2070_);
v___x_2089_ = lean_box(v___x_2088_);
v___x_2090_ = lean_apply_2(v_toPure_2077_, lean_box(0), v___x_2089_);
v___x_2091_ = lean_apply_4(v_toBind_2076_, lean_box(0), lean_box(0), v___x_2090_, v___f_2078_);
return v___x_2091_;
}
else
{
size_t v___x_2092_; size_t v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; 
v___x_2092_ = lean_usize_of_nat(v_start_2073_);
v___x_2093_ = lean_usize_of_nat(v___y_2087_);
lean_dec(v___y_2087_);
v___x_2094_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_2070_, v___f_2085_, v_as_2072_, v___x_2092_, v___x_2093_);
v___x_2095_ = lean_apply_4(v_toBind_2076_, lean_box(0), lean_box(0), v___x_2094_, v___f_2078_);
return v___x_2095_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___boxed(lean_object* v_inst_2098_, lean_object* v_p_2099_, lean_object* v_as_2100_, lean_object* v_start_2101_, lean_object* v_stop_2102_){
_start:
{
lean_object* v_res_2103_; 
v_res_2103_ = l_Array_allM___redArg(v_inst_2098_, v_p_2099_, v_as_2100_, v_start_2101_, v_stop_2102_);
lean_dec(v_start_2101_);
return v_res_2103_;
}
}
LEAN_EXPORT lean_object* l_Array_allM(lean_object* v_00_u03b1_2104_, lean_object* v_m_2105_, lean_object* v_inst_2106_, lean_object* v_p_2107_, lean_object* v_as_2108_, lean_object* v_start_2109_, lean_object* v_stop_2110_){
_start:
{
lean_object* v_toApplicative_2111_; lean_object* v_toBind_2112_; lean_object* v_toPure_2113_; lean_object* v___f_2114_; uint8_t v___x_2115_; 
v_toApplicative_2111_ = lean_ctor_get(v_inst_2106_, 0);
v_toBind_2112_ = lean_ctor_get(v_inst_2106_, 1);
lean_inc(v_toBind_2112_);
v_toPure_2113_ = lean_ctor_get(v_toApplicative_2111_, 1);
lean_inc(v_toPure_2113_);
v___f_2114_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2114_, 0, v_toPure_2113_);
v___x_2115_ = lean_nat_dec_lt(v_start_2109_, v_stop_2110_);
if (v___x_2115_ == 0)
{
lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; 
lean_inc(v_toPure_2113_);
lean_dec(v_stop_2110_);
lean_dec_ref(v_as_2108_);
lean_dec(v_p_2107_);
lean_dec_ref(v_inst_2106_);
v___x_2116_ = lean_box(v___x_2115_);
v___x_2117_ = lean_apply_2(v_toPure_2113_, lean_box(0), v___x_2116_);
v___x_2118_ = lean_apply_4(v_toBind_2112_, lean_box(0), lean_box(0), v___x_2117_, v___f_2114_);
return v___x_2118_;
}
else
{
lean_object* v___x_2119_; lean_object* v___f_2120_; lean_object* v___f_2121_; lean_object* v___y_2123_; lean_object* v___x_2132_; uint8_t v___x_2133_; 
v___x_2119_ = lean_box(v___x_2115_);
lean_inc(v_toPure_2113_);
v___f_2120_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2120_, 0, v_toPure_2113_);
lean_closure_set(v___f_2120_, 1, v___x_2119_);
lean_inc(v_toBind_2112_);
v___f_2121_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2121_, 0, v_p_2107_);
lean_closure_set(v___f_2121_, 1, v_toBind_2112_);
lean_closure_set(v___f_2121_, 2, v___f_2120_);
v___x_2132_ = lean_array_get_size(v_as_2108_);
v___x_2133_ = lean_nat_dec_le(v_stop_2110_, v___x_2132_);
if (v___x_2133_ == 0)
{
lean_dec(v_stop_2110_);
v___y_2123_ = v___x_2132_;
goto v___jp_2122_;
}
else
{
v___y_2123_ = v_stop_2110_;
goto v___jp_2122_;
}
v___jp_2122_:
{
uint8_t v___x_2124_; 
v___x_2124_ = lean_nat_dec_lt(v_start_2109_, v___y_2123_);
if (v___x_2124_ == 0)
{
lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; 
lean_inc(v_toPure_2113_);
lean_dec(v___y_2123_);
lean_dec_ref(v___f_2121_);
lean_dec_ref(v_as_2108_);
lean_dec_ref(v_inst_2106_);
v___x_2125_ = lean_box(v___x_2124_);
v___x_2126_ = lean_apply_2(v_toPure_2113_, lean_box(0), v___x_2125_);
v___x_2127_ = lean_apply_4(v_toBind_2112_, lean_box(0), lean_box(0), v___x_2126_, v___f_2114_);
return v___x_2127_;
}
else
{
size_t v___x_2128_; size_t v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; 
v___x_2128_ = lean_usize_of_nat(v_start_2109_);
v___x_2129_ = lean_usize_of_nat(v___y_2123_);
lean_dec(v___y_2123_);
v___x_2130_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_2106_, v___f_2121_, v_as_2108_, v___x_2128_, v___x_2129_);
v___x_2131_ = lean_apply_4(v_toBind_2112_, lean_box(0), lean_box(0), v___x_2130_, v___f_2114_);
return v___x_2131_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___boxed(lean_object* v_00_u03b1_2134_, lean_object* v_m_2135_, lean_object* v_inst_2136_, lean_object* v_p_2137_, lean_object* v_as_2138_, lean_object* v_start_2139_, lean_object* v_stop_2140_){
_start:
{
lean_object* v_res_2141_; 
v_res_2141_ = l_Array_allM(v_00_u03b1_2134_, v_m_2135_, v_inst_2136_, v_p_2137_, v_as_2138_, v_start_2139_, v_stop_2140_);
lean_dec(v_start_2139_);
return v_res_2141_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0___boxed(lean_object* v_inst_2142_, lean_object* v_f_2143_, lean_object* v_as_2144_, lean_object* v_n_2145_, lean_object* v_toPure_2146_, lean_object* v_r_2147_){
_start:
{
lean_object* v_res_2148_; 
v_res_2148_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0(v_inst_2142_, v_f_2143_, v_as_2144_, v_n_2145_, v_toPure_2146_, v_r_2147_);
lean_dec(v_n_2145_);
return v_res_2148_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(lean_object* v_inst_2149_, lean_object* v_f_2150_, lean_object* v_as_2151_, lean_object* v_i_2152_){
_start:
{
lean_object* v_toApplicative_2153_; lean_object* v_toBind_2154_; lean_object* v_toPure_2155_; lean_object* v_zero_2156_; uint8_t v_isZero_2157_; 
v_toApplicative_2153_ = lean_ctor_get(v_inst_2149_, 0);
v_toBind_2154_ = lean_ctor_get(v_inst_2149_, 1);
lean_inc(v_toBind_2154_);
v_toPure_2155_ = lean_ctor_get(v_toApplicative_2153_, 1);
lean_inc(v_toPure_2155_);
v_zero_2156_ = lean_unsigned_to_nat(0u);
v_isZero_2157_ = lean_nat_dec_eq(v_i_2152_, v_zero_2156_);
if (v_isZero_2157_ == 1)
{
lean_object* v___x_2158_; lean_object* v___x_2159_; 
lean_dec(v_toBind_2154_);
lean_dec_ref(v_as_2151_);
lean_dec(v_f_2150_);
lean_dec_ref(v_inst_2149_);
v___x_2158_ = lean_box(0);
v___x_2159_ = lean_apply_2(v_toPure_2155_, lean_box(0), v___x_2158_);
return v___x_2159_;
}
else
{
lean_object* v_one_2160_; lean_object* v_n_2161_; lean_object* v___f_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; 
v_one_2160_ = lean_unsigned_to_nat(1u);
v_n_2161_ = lean_nat_sub(v_i_2152_, v_one_2160_);
lean_inc(v_n_2161_);
lean_inc_ref(v_as_2151_);
lean_inc(v_f_2150_);
v___f_2162_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2162_, 0, v_inst_2149_);
lean_closure_set(v___f_2162_, 1, v_f_2150_);
lean_closure_set(v___f_2162_, 2, v_as_2151_);
lean_closure_set(v___f_2162_, 3, v_n_2161_);
lean_closure_set(v___f_2162_, 4, v_toPure_2155_);
v___x_2163_ = lean_array_fget(v_as_2151_, v_n_2161_);
lean_dec(v_n_2161_);
lean_dec_ref(v_as_2151_);
v___x_2164_ = lean_apply_1(v_f_2150_, v___x_2163_);
v___x_2165_ = lean_apply_4(v_toBind_2154_, lean_box(0), lean_box(0), v___x_2164_, v___f_2162_);
return v___x_2165_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0(lean_object* v_inst_2166_, lean_object* v_f_2167_, lean_object* v_as_2168_, lean_object* v_n_2169_, lean_object* v_toPure_2170_, lean_object* v_r_2171_){
_start:
{
if (lean_obj_tag(v_r_2171_) == 0)
{
lean_object* v___x_2172_; 
lean_dec(v_toPure_2170_);
v___x_2172_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2166_, v_f_2167_, v_as_2168_, v_n_2169_);
return v___x_2172_;
}
else
{
lean_object* v___x_2173_; 
lean_dec_ref(v_as_2168_);
lean_dec(v_f_2167_);
lean_dec_ref(v_inst_2166_);
v___x_2173_ = lean_apply_2(v_toPure_2170_, lean_box(0), v_r_2171_);
return v___x_2173_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___boxed(lean_object* v_inst_2174_, lean_object* v_f_2175_, lean_object* v_as_2176_, lean_object* v_i_2177_){
_start:
{
lean_object* v_res_2178_; 
v_res_2178_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2174_, v_f_2175_, v_as_2176_, v_i_2177_);
lean_dec(v_i_2177_);
return v_res_2178_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_object* v_00_u03b1_2179_, lean_object* v_00_u03b2_2180_, lean_object* v_m_2181_, lean_object* v_inst_2182_, lean_object* v_f_2183_, lean_object* v_as_2184_, lean_object* v_i_2185_, lean_object* v_a_2186_){
_start:
{
lean_object* v___x_2187_; 
v___x_2187_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2182_, v_f_2183_, v_as_2184_, v_i_2185_);
return v___x_2187_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___boxed(lean_object* v_00_u03b1_2188_, lean_object* v_00_u03b2_2189_, lean_object* v_m_2190_, lean_object* v_inst_2191_, lean_object* v_f_2192_, lean_object* v_as_2193_, lean_object* v_i_2194_, lean_object* v_a_2195_){
_start:
{
lean_object* v_res_2196_; 
v_res_2196_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(v_00_u03b1_2188_, v_00_u03b2_2189_, v_m_2190_, v_inst_2191_, v_f_2192_, v_as_2193_, v_i_2194_, v_a_2195_);
lean_dec(v_i_2194_);
return v_res_2196_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f___redArg(lean_object* v_inst_2197_, lean_object* v_f_2198_, lean_object* v_as_2199_){
_start:
{
lean_object* v___x_2200_; lean_object* v___x_2201_; 
v___x_2200_ = lean_array_get_size(v_as_2199_);
v___x_2201_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2197_, v_f_2198_, v_as_2199_, v___x_2200_);
return v___x_2201_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f(lean_object* v_00_u03b1_2202_, lean_object* v_00_u03b2_2203_, lean_object* v_m_2204_, lean_object* v_inst_2205_, lean_object* v_f_2206_, lean_object* v_as_2207_){
_start:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; 
v___x_2208_ = lean_array_get_size(v_as_2207_);
v___x_2209_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2205_, v_f_2206_, v_as_2207_, v___x_2208_);
return v___x_2209_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0(lean_object* v_toPure_2210_, lean_object* v_a_2211_, uint8_t v_____do__lift_2212_){
_start:
{
if (v_____do__lift_2212_ == 0)
{
lean_object* v___x_2213_; lean_object* v___x_2214_; 
lean_dec(v_a_2211_);
v___x_2213_ = lean_box(0);
v___x_2214_ = lean_apply_2(v_toPure_2210_, lean_box(0), v___x_2213_);
return v___x_2214_;
}
else
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2215_, 0, v_a_2211_);
v___x_2216_ = lean_apply_2(v_toPure_2210_, lean_box(0), v___x_2215_);
return v___x_2216_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0___boxed(lean_object* v_toPure_2217_, lean_object* v_a_2218_, lean_object* v_____do__lift_2219_){
_start:
{
uint8_t v_____do__lift_60__boxed_2220_; lean_object* v_res_2221_; 
v_____do__lift_60__boxed_2220_ = lean_unbox(v_____do__lift_2219_);
v_res_2221_ = l_Array_findRevM_x3f___redArg___lam__0(v_toPure_2217_, v_a_2218_, v_____do__lift_60__boxed_2220_);
return v_res_2221_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__1(lean_object* v_toPure_2222_, lean_object* v_p_2223_, lean_object* v_toBind_2224_, lean_object* v_a_2225_){
_start:
{
lean_object* v___f_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; 
lean_inc(v_a_2225_);
v___f_2226_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2226_, 0, v_toPure_2222_);
lean_closure_set(v___f_2226_, 1, v_a_2225_);
v___x_2227_ = lean_apply_1(v_p_2223_, v_a_2225_);
v___x_2228_ = lean_apply_4(v_toBind_2224_, lean_box(0), lean_box(0), v___x_2227_, v___f_2226_);
return v___x_2228_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg(lean_object* v_inst_2229_, lean_object* v_p_2230_, lean_object* v_as_2231_){
_start:
{
lean_object* v_toApplicative_2232_; lean_object* v_toBind_2233_; lean_object* v_toPure_2234_; lean_object* v___f_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; 
v_toApplicative_2232_ = lean_ctor_get(v_inst_2229_, 0);
v_toBind_2233_ = lean_ctor_get(v_inst_2229_, 1);
v_toPure_2234_ = lean_ctor_get(v_toApplicative_2232_, 1);
lean_inc(v_toBind_2233_);
lean_inc(v_toPure_2234_);
v___f_2235_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2235_, 0, v_toPure_2234_);
lean_closure_set(v___f_2235_, 1, v_p_2230_);
lean_closure_set(v___f_2235_, 2, v_toBind_2233_);
v___x_2236_ = lean_array_get_size(v_as_2231_);
v___x_2237_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2229_, v___f_2235_, v_as_2231_, v___x_2236_);
return v___x_2237_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f(lean_object* v_00_u03b1_2238_, lean_object* v_m_2239_, lean_object* v_inst_2240_, lean_object* v_p_2241_, lean_object* v_as_2242_){
_start:
{
lean_object* v_toApplicative_2243_; lean_object* v_toBind_2244_; lean_object* v_toPure_2245_; lean_object* v___f_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; 
v_toApplicative_2243_ = lean_ctor_get(v_inst_2240_, 0);
v_toBind_2244_ = lean_ctor_get(v_inst_2240_, 1);
v_toPure_2245_ = lean_ctor_get(v_toApplicative_2243_, 1);
lean_inc(v_toBind_2244_);
lean_inc(v_toPure_2245_);
v___f_2246_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2246_, 0, v_toPure_2245_);
lean_closure_set(v___f_2246_, 1, v_p_2241_);
lean_closure_set(v___f_2246_, 2, v_toBind_2244_);
v___x_2247_ = lean_array_get_size(v_as_2242_);
v___x_2248_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2240_, v___f_2246_, v_as_2242_, v___x_2247_);
return v___x_2248_;
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg___lam__0(lean_object* v_f_2249_, lean_object* v_x_2250_, lean_object* v___y_2251_){
_start:
{
lean_object* v___x_2252_; 
v___x_2252_ = lean_apply_1(v_f_2249_, v___y_2251_);
return v___x_2252_;
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg(lean_object* v_inst_2253_, lean_object* v_f_2254_, lean_object* v_as_2255_, lean_object* v_start_2256_, lean_object* v_stop_2257_){
_start:
{
lean_object* v_toApplicative_2258_; lean_object* v_toPure_2259_; lean_object* v___x_2260_; uint8_t v___x_2261_; 
v_toApplicative_2258_ = lean_ctor_get(v_inst_2253_, 0);
v_toPure_2259_ = lean_ctor_get(v_toApplicative_2258_, 1);
v___x_2260_ = lean_box(0);
v___x_2261_ = lean_nat_dec_lt(v_start_2256_, v_stop_2257_);
if (v___x_2261_ == 0)
{
lean_object* v___x_2262_; 
lean_inc(v_toPure_2259_);
lean_dec_ref(v_as_2255_);
lean_dec(v_f_2254_);
lean_dec_ref(v_inst_2253_);
v___x_2262_ = lean_apply_2(v_toPure_2259_, lean_box(0), v___x_2260_);
return v___x_2262_;
}
else
{
lean_object* v___f_2263_; lean_object* v___x_2264_; uint8_t v___x_2265_; 
v___f_2263_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2263_, 0, v_f_2254_);
v___x_2264_ = lean_array_get_size(v_as_2255_);
v___x_2265_ = lean_nat_dec_le(v_stop_2257_, v___x_2264_);
if (v___x_2265_ == 0)
{
uint8_t v___x_2266_; 
v___x_2266_ = lean_nat_dec_lt(v_start_2256_, v___x_2264_);
if (v___x_2266_ == 0)
{
lean_object* v___x_2267_; 
lean_inc(v_toPure_2259_);
lean_dec_ref(v___f_2263_);
lean_dec_ref(v_as_2255_);
lean_dec_ref(v_inst_2253_);
v___x_2267_ = lean_apply_2(v_toPure_2259_, lean_box(0), v___x_2260_);
return v___x_2267_;
}
else
{
size_t v___x_2268_; size_t v___x_2269_; lean_object* v___x_2270_; 
v___x_2268_ = lean_usize_of_nat(v_start_2256_);
v___x_2269_ = lean_usize_of_nat(v___x_2264_);
v___x_2270_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2253_, v___f_2263_, v_as_2255_, v___x_2268_, v___x_2269_, v___x_2260_);
return v___x_2270_;
}
}
else
{
size_t v___x_2271_; size_t v___x_2272_; lean_object* v___x_2273_; 
v___x_2271_ = lean_usize_of_nat(v_start_2256_);
v___x_2272_ = lean_usize_of_nat(v_stop_2257_);
v___x_2273_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2253_, v___f_2263_, v_as_2255_, v___x_2271_, v___x_2272_, v___x_2260_);
return v___x_2273_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg___boxed(lean_object* v_inst_2274_, lean_object* v_f_2275_, lean_object* v_as_2276_, lean_object* v_start_2277_, lean_object* v_stop_2278_){
_start:
{
lean_object* v_res_2279_; 
v_res_2279_ = l_Array_forM___redArg(v_inst_2274_, v_f_2275_, v_as_2276_, v_start_2277_, v_stop_2278_);
lean_dec(v_stop_2278_);
lean_dec(v_start_2277_);
return v_res_2279_;
}
}
LEAN_EXPORT lean_object* l_Array_forM(lean_object* v_00_u03b1_2280_, lean_object* v_m_2281_, lean_object* v_inst_2282_, lean_object* v_f_2283_, lean_object* v_as_2284_, lean_object* v_start_2285_, lean_object* v_stop_2286_){
_start:
{
lean_object* v_toApplicative_2287_; lean_object* v_toPure_2288_; lean_object* v___x_2289_; uint8_t v___x_2290_; 
v_toApplicative_2287_ = lean_ctor_get(v_inst_2282_, 0);
v_toPure_2288_ = lean_ctor_get(v_toApplicative_2287_, 1);
v___x_2289_ = lean_box(0);
v___x_2290_ = lean_nat_dec_lt(v_start_2285_, v_stop_2286_);
if (v___x_2290_ == 0)
{
lean_object* v___x_2291_; 
lean_inc(v_toPure_2288_);
lean_dec_ref(v_as_2284_);
lean_dec(v_f_2283_);
lean_dec_ref(v_inst_2282_);
v___x_2291_ = lean_apply_2(v_toPure_2288_, lean_box(0), v___x_2289_);
return v___x_2291_;
}
else
{
lean_object* v___f_2292_; lean_object* v___x_2293_; uint8_t v___x_2294_; 
v___f_2292_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2292_, 0, v_f_2283_);
v___x_2293_ = lean_array_get_size(v_as_2284_);
v___x_2294_ = lean_nat_dec_le(v_stop_2286_, v___x_2293_);
if (v___x_2294_ == 0)
{
uint8_t v___x_2295_; 
v___x_2295_ = lean_nat_dec_lt(v_start_2285_, v___x_2293_);
if (v___x_2295_ == 0)
{
lean_object* v___x_2296_; 
lean_inc(v_toPure_2288_);
lean_dec_ref(v___f_2292_);
lean_dec_ref(v_as_2284_);
lean_dec_ref(v_inst_2282_);
v___x_2296_ = lean_apply_2(v_toPure_2288_, lean_box(0), v___x_2289_);
return v___x_2296_;
}
else
{
size_t v___x_2297_; size_t v___x_2298_; lean_object* v___x_2299_; 
v___x_2297_ = lean_usize_of_nat(v_start_2285_);
v___x_2298_ = lean_usize_of_nat(v___x_2293_);
v___x_2299_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2282_, v___f_2292_, v_as_2284_, v___x_2297_, v___x_2298_, v___x_2289_);
return v___x_2299_;
}
}
else
{
size_t v___x_2300_; size_t v___x_2301_; lean_object* v___x_2302_; 
v___x_2300_ = lean_usize_of_nat(v_start_2285_);
v___x_2301_ = lean_usize_of_nat(v_stop_2286_);
v___x_2302_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2282_, v___f_2292_, v_as_2284_, v___x_2300_, v___x_2301_, v___x_2289_);
return v___x_2302_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forM___boxed(lean_object* v_00_u03b1_2303_, lean_object* v_m_2304_, lean_object* v_inst_2305_, lean_object* v_f_2306_, lean_object* v_as_2307_, lean_object* v_start_2308_, lean_object* v_stop_2309_){
_start:
{
lean_object* v_res_2310_; 
v_res_2310_ = l_Array_forM(v_00_u03b1_2303_, v_m_2304_, v_inst_2305_, v_f_2306_, v_as_2307_, v_start_2308_, v_stop_2309_);
lean_dec(v_stop_2309_);
lean_dec(v_start_2308_);
return v_res_2310_;
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg___lam__1(lean_object* v_inst_2311_, lean_object* v_xs_2312_, lean_object* v_f_2313_){
_start:
{
lean_object* v_toApplicative_2314_; lean_object* v_toPure_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; uint8_t v___x_2319_; 
v_toApplicative_2314_ = lean_ctor_get(v_inst_2311_, 0);
v_toPure_2315_ = lean_ctor_get(v_toApplicative_2314_, 1);
v___x_2316_ = lean_unsigned_to_nat(0u);
v___x_2317_ = lean_array_get_size(v_xs_2312_);
v___x_2318_ = lean_box(0);
v___x_2319_ = lean_nat_dec_lt(v___x_2316_, v___x_2317_);
if (v___x_2319_ == 0)
{
lean_object* v___x_2320_; 
lean_inc(v_toPure_2315_);
lean_dec(v_f_2313_);
lean_dec_ref(v_xs_2312_);
lean_dec_ref(v_inst_2311_);
v___x_2320_ = lean_apply_2(v_toPure_2315_, lean_box(0), v___x_2318_);
return v___x_2320_;
}
else
{
lean_object* v___f_2321_; size_t v___x_2322_; size_t v___x_2323_; lean_object* v___x_2324_; 
v___f_2321_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2321_, 0, v_f_2313_);
v___x_2322_ = ((size_t)0ULL);
v___x_2323_ = lean_usize_of_nat(v___x_2317_);
v___x_2324_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2311_, v___f_2321_, v_xs_2312_, v___x_2322_, v___x_2323_, v___x_2318_);
return v___x_2324_;
}
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg(lean_object* v_inst_2325_){
_start:
{
lean_object* v___f_2326_; 
v___f_2326_ = lean_alloc_closure((void*)(l_Array_instForMOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2326_, 0, v_inst_2325_);
return v___f_2326_;
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad(lean_object* v_00_u03b1_2327_, lean_object* v_m_2328_, lean_object* v_inst_2329_){
_start:
{
lean_object* v___f_2330_; 
v___f_2330_ = lean_alloc_closure((void*)(l_Array_instForMOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2330_, 0, v_inst_2329_);
return v___f_2330_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___lam__0(lean_object* v_f_2331_, lean_object* v_a_2332_, lean_object* v_x_2333_){
_start:
{
lean_object* v___x_2334_; 
v___x_2334_ = lean_apply_1(v_f_2331_, v_a_2332_);
return v___x_2334_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg(lean_object* v_inst_2335_, lean_object* v_f_2336_, lean_object* v_as_2337_, lean_object* v_start_2338_, lean_object* v_stop_2339_){
_start:
{
lean_object* v_toApplicative_2340_; lean_object* v_toPure_2341_; lean_object* v___f_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; uint8_t v___x_2345_; 
v_toApplicative_2340_ = lean_ctor_get(v_inst_2335_, 0);
v_toPure_2341_ = lean_ctor_get(v_toApplicative_2340_, 1);
v___f_2342_ = lean_alloc_closure((void*)(l_Array_forRevM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2342_, 0, v_f_2336_);
v___x_2343_ = lean_box(0);
v___x_2344_ = lean_array_get_size(v_as_2337_);
v___x_2345_ = lean_nat_dec_le(v_start_2338_, v___x_2344_);
if (v___x_2345_ == 0)
{
uint8_t v___x_2346_; 
v___x_2346_ = lean_nat_dec_lt(v_stop_2339_, v___x_2344_);
if (v___x_2346_ == 0)
{
lean_object* v___x_2347_; 
lean_inc(v_toPure_2341_);
lean_dec_ref(v___f_2342_);
lean_dec_ref(v_as_2337_);
lean_dec_ref(v_inst_2335_);
v___x_2347_ = lean_apply_2(v_toPure_2341_, lean_box(0), v___x_2343_);
return v___x_2347_;
}
else
{
size_t v___x_2348_; size_t v___x_2349_; lean_object* v___x_2350_; 
v___x_2348_ = lean_usize_of_nat(v___x_2344_);
v___x_2349_ = lean_usize_of_nat(v_stop_2339_);
v___x_2350_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2335_, v___f_2342_, v_as_2337_, v___x_2348_, v___x_2349_, v___x_2343_);
return v___x_2350_;
}
}
else
{
uint8_t v___x_2351_; 
v___x_2351_ = lean_nat_dec_lt(v_stop_2339_, v_start_2338_);
if (v___x_2351_ == 0)
{
lean_object* v___x_2352_; 
lean_inc(v_toPure_2341_);
lean_dec_ref(v___f_2342_);
lean_dec_ref(v_as_2337_);
lean_dec_ref(v_inst_2335_);
v___x_2352_ = lean_apply_2(v_toPure_2341_, lean_box(0), v___x_2343_);
return v___x_2352_;
}
else
{
size_t v___x_2353_; size_t v___x_2354_; lean_object* v___x_2355_; 
v___x_2353_ = lean_usize_of_nat(v_start_2338_);
v___x_2354_ = lean_usize_of_nat(v_stop_2339_);
v___x_2355_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2335_, v___f_2342_, v_as_2337_, v___x_2353_, v___x_2354_, v___x_2343_);
return v___x_2355_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___boxed(lean_object* v_inst_2356_, lean_object* v_f_2357_, lean_object* v_as_2358_, lean_object* v_start_2359_, lean_object* v_stop_2360_){
_start:
{
lean_object* v_res_2361_; 
v_res_2361_ = l_Array_forRevM___redArg(v_inst_2356_, v_f_2357_, v_as_2358_, v_start_2359_, v_stop_2360_);
lean_dec(v_stop_2360_);
lean_dec(v_start_2359_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM(lean_object* v_00_u03b1_2362_, lean_object* v_m_2363_, lean_object* v_inst_2364_, lean_object* v_f_2365_, lean_object* v_as_2366_, lean_object* v_start_2367_, lean_object* v_stop_2368_){
_start:
{
lean_object* v_toApplicative_2369_; lean_object* v_toPure_2370_; lean_object* v___f_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; uint8_t v___x_2374_; 
v_toApplicative_2369_ = lean_ctor_get(v_inst_2364_, 0);
v_toPure_2370_ = lean_ctor_get(v_toApplicative_2369_, 1);
v___f_2371_ = lean_alloc_closure((void*)(l_Array_forRevM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2371_, 0, v_f_2365_);
v___x_2372_ = lean_box(0);
v___x_2373_ = lean_array_get_size(v_as_2366_);
v___x_2374_ = lean_nat_dec_le(v_start_2367_, v___x_2373_);
if (v___x_2374_ == 0)
{
uint8_t v___x_2375_; 
v___x_2375_ = lean_nat_dec_lt(v_stop_2368_, v___x_2373_);
if (v___x_2375_ == 0)
{
lean_object* v___x_2376_; 
lean_inc(v_toPure_2370_);
lean_dec_ref(v___f_2371_);
lean_dec_ref(v_as_2366_);
lean_dec_ref(v_inst_2364_);
v___x_2376_ = lean_apply_2(v_toPure_2370_, lean_box(0), v___x_2372_);
return v___x_2376_;
}
else
{
size_t v___x_2377_; size_t v___x_2378_; lean_object* v___x_2379_; 
v___x_2377_ = lean_usize_of_nat(v___x_2373_);
v___x_2378_ = lean_usize_of_nat(v_stop_2368_);
v___x_2379_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2364_, v___f_2371_, v_as_2366_, v___x_2377_, v___x_2378_, v___x_2372_);
return v___x_2379_;
}
}
else
{
uint8_t v___x_2380_; 
v___x_2380_ = lean_nat_dec_lt(v_stop_2368_, v_start_2367_);
if (v___x_2380_ == 0)
{
lean_object* v___x_2381_; 
lean_inc(v_toPure_2370_);
lean_dec_ref(v___f_2371_);
lean_dec_ref(v_as_2366_);
lean_dec_ref(v_inst_2364_);
v___x_2381_ = lean_apply_2(v_toPure_2370_, lean_box(0), v___x_2372_);
return v___x_2381_;
}
else
{
size_t v___x_2382_; size_t v___x_2383_; lean_object* v___x_2384_; 
v___x_2382_ = lean_usize_of_nat(v_start_2367_);
v___x_2383_ = lean_usize_of_nat(v_stop_2368_);
v___x_2384_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2364_, v___f_2371_, v_as_2366_, v___x_2382_, v___x_2383_, v___x_2372_);
return v___x_2384_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___boxed(lean_object* v_00_u03b1_2385_, lean_object* v_m_2386_, lean_object* v_inst_2387_, lean_object* v_f_2388_, lean_object* v_as_2389_, lean_object* v_start_2390_, lean_object* v_stop_2391_){
_start:
{
lean_object* v_res_2392_; 
v_res_2392_ = l_Array_forRevM(v_00_u03b1_2385_, v_m_2386_, v_inst_2387_, v_f_2388_, v_as_2389_, v_start_2390_, v_stop_2391_);
lean_dec(v_stop_2391_);
lean_dec(v_start_2390_);
return v_res_2392_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg___lam__0(lean_object* v_f_2393_, lean_object* v_x1_2394_, lean_object* v_x2_2395_){
_start:
{
lean_object* v___x_2396_; 
v___x_2396_ = lean_apply_2(v_f_2393_, v_x1_2394_, v_x2_2395_);
return v___x_2396_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg(lean_object* v_f_2416_, lean_object* v_init_2417_, lean_object* v_as_2418_, lean_object* v_start_2419_, lean_object* v_stop_2420_){
_start:
{
lean_object* v___x_2421_; uint8_t v___x_2422_; 
v___x_2421_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2422_ = lean_nat_dec_lt(v_start_2419_, v_stop_2420_);
if (v___x_2422_ == 0)
{
lean_dec_ref(v_as_2418_);
lean_dec(v_f_2416_);
return v_init_2417_;
}
else
{
lean_object* v___f_2423_; lean_object* v___x_2424_; uint8_t v___x_2425_; 
v___f_2423_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2423_, 0, v_f_2416_);
v___x_2424_ = lean_array_get_size(v_as_2418_);
v___x_2425_ = lean_nat_dec_le(v_stop_2420_, v___x_2424_);
if (v___x_2425_ == 0)
{
uint8_t v___x_2426_; 
v___x_2426_ = lean_nat_dec_lt(v_start_2419_, v___x_2424_);
if (v___x_2426_ == 0)
{
lean_dec_ref(v___f_2423_);
lean_dec_ref(v_as_2418_);
return v_init_2417_;
}
else
{
size_t v___x_2427_; size_t v___x_2428_; lean_object* v___x_2429_; 
v___x_2427_ = lean_usize_of_nat(v_start_2419_);
v___x_2428_ = lean_usize_of_nat(v___x_2424_);
v___x_2429_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2421_, v___f_2423_, v_as_2418_, v___x_2427_, v___x_2428_, v_init_2417_);
return v___x_2429_;
}
}
else
{
size_t v___x_2430_; size_t v___x_2431_; lean_object* v___x_2432_; 
v___x_2430_ = lean_usize_of_nat(v_start_2419_);
v___x_2431_ = lean_usize_of_nat(v_stop_2420_);
v___x_2432_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2421_, v___f_2423_, v_as_2418_, v___x_2430_, v___x_2431_, v_init_2417_);
return v___x_2432_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg___boxed(lean_object* v_f_2433_, lean_object* v_init_2434_, lean_object* v_as_2435_, lean_object* v_start_2436_, lean_object* v_stop_2437_){
_start:
{
lean_object* v_res_2438_; 
v_res_2438_ = l_Array_foldl___redArg(v_f_2433_, v_init_2434_, v_as_2435_, v_start_2436_, v_stop_2437_);
lean_dec(v_stop_2437_);
lean_dec(v_start_2436_);
return v_res_2438_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl(lean_object* v_00_u03b1_2439_, lean_object* v_00_u03b2_2440_, lean_object* v_f_2441_, lean_object* v_init_2442_, lean_object* v_as_2443_, lean_object* v_start_2444_, lean_object* v_stop_2445_){
_start:
{
lean_object* v___x_2446_; uint8_t v___x_2447_; 
v___x_2446_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2447_ = lean_nat_dec_lt(v_start_2444_, v_stop_2445_);
if (v___x_2447_ == 0)
{
lean_dec_ref(v_as_2443_);
lean_dec(v_f_2441_);
return v_init_2442_;
}
else
{
lean_object* v___f_2448_; lean_object* v___x_2449_; uint8_t v___x_2450_; 
v___f_2448_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2448_, 0, v_f_2441_);
v___x_2449_ = lean_array_get_size(v_as_2443_);
v___x_2450_ = lean_nat_dec_le(v_stop_2445_, v___x_2449_);
if (v___x_2450_ == 0)
{
uint8_t v___x_2451_; 
v___x_2451_ = lean_nat_dec_lt(v_start_2444_, v___x_2449_);
if (v___x_2451_ == 0)
{
lean_dec_ref(v___f_2448_);
lean_dec_ref(v_as_2443_);
return v_init_2442_;
}
else
{
size_t v___x_2452_; size_t v___x_2453_; lean_object* v___x_2454_; 
v___x_2452_ = lean_usize_of_nat(v_start_2444_);
v___x_2453_ = lean_usize_of_nat(v___x_2449_);
v___x_2454_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2446_, v___f_2448_, v_as_2443_, v___x_2452_, v___x_2453_, v_init_2442_);
return v___x_2454_;
}
}
else
{
size_t v___x_2455_; size_t v___x_2456_; lean_object* v___x_2457_; 
v___x_2455_ = lean_usize_of_nat(v_start_2444_);
v___x_2456_ = lean_usize_of_nat(v_stop_2445_);
v___x_2457_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2446_, v___f_2448_, v_as_2443_, v___x_2455_, v___x_2456_, v_init_2442_);
return v___x_2457_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldl___boxed(lean_object* v_00_u03b1_2458_, lean_object* v_00_u03b2_2459_, lean_object* v_f_2460_, lean_object* v_init_2461_, lean_object* v_as_2462_, lean_object* v_start_2463_, lean_object* v_stop_2464_){
_start:
{
lean_object* v_res_2465_; 
v_res_2465_ = l_Array_foldl(v_00_u03b1_2458_, v_00_u03b2_2459_, v_f_2460_, v_init_2461_, v_as_2462_, v_start_2463_, v_stop_2464_);
lean_dec(v_stop_2464_);
lean_dec(v_start_2463_);
return v_res_2465_;
}
}
LEAN_EXPORT lean_object* l_Array_foldr___redArg(lean_object* v_f_2466_, lean_object* v_init_2467_, lean_object* v_as_2468_, lean_object* v_start_2469_, lean_object* v_stop_2470_){
_start:
{
lean_object* v___f_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; uint8_t v___x_2474_; 
v___f_2471_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2471_, 0, v_f_2466_);
v___x_2472_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2473_ = lean_array_get_size(v_as_2468_);
v___x_2474_ = lean_nat_dec_le(v_start_2469_, v___x_2473_);
if (v___x_2474_ == 0)
{
uint8_t v___x_2475_; 
v___x_2475_ = lean_nat_dec_lt(v_stop_2470_, v___x_2473_);
if (v___x_2475_ == 0)
{
lean_dec_ref(v___f_2471_);
lean_dec_ref(v_as_2468_);
return v_init_2467_;
}
else
{
size_t v___x_2476_; size_t v___x_2477_; lean_object* v___x_2478_; 
v___x_2476_ = lean_usize_of_nat(v___x_2473_);
v___x_2477_ = lean_usize_of_nat(v_stop_2470_);
v___x_2478_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2472_, v___f_2471_, v_as_2468_, v___x_2476_, v___x_2477_, v_init_2467_);
return v___x_2478_;
}
}
else
{
uint8_t v___x_2479_; 
v___x_2479_ = lean_nat_dec_lt(v_stop_2470_, v_start_2469_);
if (v___x_2479_ == 0)
{
lean_dec_ref(v___f_2471_);
lean_dec_ref(v_as_2468_);
return v_init_2467_;
}
else
{
size_t v___x_2480_; size_t v___x_2481_; lean_object* v___x_2482_; 
v___x_2480_ = lean_usize_of_nat(v_start_2469_);
v___x_2481_ = lean_usize_of_nat(v_stop_2470_);
v___x_2482_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2472_, v___f_2471_, v_as_2468_, v___x_2480_, v___x_2481_, v_init_2467_);
return v___x_2482_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldr___redArg___boxed(lean_object* v_f_2483_, lean_object* v_init_2484_, lean_object* v_as_2485_, lean_object* v_start_2486_, lean_object* v_stop_2487_){
_start:
{
lean_object* v_res_2488_; 
v_res_2488_ = l_Array_foldr___redArg(v_f_2483_, v_init_2484_, v_as_2485_, v_start_2486_, v_stop_2487_);
lean_dec(v_stop_2487_);
lean_dec(v_start_2486_);
return v_res_2488_;
}
}
LEAN_EXPORT lean_object* l_Array_foldr(lean_object* v_00_u03b1_2489_, lean_object* v_00_u03b2_2490_, lean_object* v_f_2491_, lean_object* v_init_2492_, lean_object* v_as_2493_, lean_object* v_start_2494_, lean_object* v_stop_2495_){
_start:
{
lean_object* v___f_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; uint8_t v___x_2499_; 
v___f_2496_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2496_, 0, v_f_2491_);
v___x_2497_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2498_ = lean_array_get_size(v_as_2493_);
v___x_2499_ = lean_nat_dec_le(v_start_2494_, v___x_2498_);
if (v___x_2499_ == 0)
{
uint8_t v___x_2500_; 
v___x_2500_ = lean_nat_dec_lt(v_stop_2495_, v___x_2498_);
if (v___x_2500_ == 0)
{
lean_dec_ref(v___f_2496_);
lean_dec_ref(v_as_2493_);
return v_init_2492_;
}
else
{
size_t v___x_2501_; size_t v___x_2502_; lean_object* v___x_2503_; 
v___x_2501_ = lean_usize_of_nat(v___x_2498_);
v___x_2502_ = lean_usize_of_nat(v_stop_2495_);
v___x_2503_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2497_, v___f_2496_, v_as_2493_, v___x_2501_, v___x_2502_, v_init_2492_);
return v___x_2503_;
}
}
else
{
uint8_t v___x_2504_; 
v___x_2504_ = lean_nat_dec_lt(v_stop_2495_, v_start_2494_);
if (v___x_2504_ == 0)
{
lean_dec_ref(v___f_2496_);
lean_dec_ref(v_as_2493_);
return v_init_2492_;
}
else
{
size_t v___x_2505_; size_t v___x_2506_; lean_object* v___x_2507_; 
v___x_2505_ = lean_usize_of_nat(v_start_2494_);
v___x_2506_ = lean_usize_of_nat(v_stop_2495_);
v___x_2507_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2497_, v___f_2496_, v_as_2493_, v___x_2505_, v___x_2506_, v_init_2492_);
return v___x_2507_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldr___boxed(lean_object* v_00_u03b1_2508_, lean_object* v_00_u03b2_2509_, lean_object* v_f_2510_, lean_object* v_init_2511_, lean_object* v_as_2512_, lean_object* v_start_2513_, lean_object* v_stop_2514_){
_start:
{
lean_object* v_res_2515_; 
v_res_2515_ = l_Array_foldr(v_00_u03b1_2508_, v_00_u03b2_2509_, v_f_2510_, v_init_2511_, v_as_2512_, v_start_2513_, v_stop_2514_);
lean_dec(v_stop_2514_);
lean_dec(v_start_2513_);
return v_res_2515_;
}
}
LEAN_EXPORT lean_object* l_Array_sum___redArg___lam__0(lean_object* v_inst_2516_, lean_object* v_x1_2517_, lean_object* v_x2_2518_){
_start:
{
lean_object* v___x_2519_; 
v___x_2519_ = lean_apply_2(v_inst_2516_, v_x1_2517_, v_x2_2518_);
return v___x_2519_;
}
}
LEAN_EXPORT lean_object* l_Array_sum___redArg(lean_object* v_inst_2520_, lean_object* v_inst_2521_, lean_object* v_as_2522_){
_start:
{
lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; uint8_t v___x_2526_; 
v___x_2523_ = lean_array_get_size(v_as_2522_);
v___x_2524_ = lean_unsigned_to_nat(0u);
v___x_2525_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2526_ = lean_nat_dec_lt(v___x_2524_, v___x_2523_);
if (v___x_2526_ == 0)
{
lean_dec_ref(v_as_2522_);
lean_dec(v_inst_2520_);
return v_inst_2521_;
}
else
{
lean_object* v___f_2527_; size_t v___x_2528_; size_t v___x_2529_; lean_object* v___x_2530_; 
v___f_2527_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2527_, 0, v_inst_2520_);
v___x_2528_ = lean_usize_of_nat(v___x_2523_);
v___x_2529_ = ((size_t)0ULL);
v___x_2530_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2525_, v___f_2527_, v_as_2522_, v___x_2528_, v___x_2529_, v_inst_2521_);
return v___x_2530_;
}
}
}
LEAN_EXPORT lean_object* l_Array_sum(lean_object* v_00_u03b1_2531_, lean_object* v_inst_2532_, lean_object* v_inst_2533_, lean_object* v_as_2534_){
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
LEAN_EXPORT lean_object* l_Array_prod___redArg(lean_object* v_inst_2543_, lean_object* v_inst_2544_, lean_object* v_as_2545_){
_start:
{
lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; uint8_t v___x_2549_; 
v___x_2546_ = lean_array_get_size(v_as_2545_);
v___x_2547_ = lean_unsigned_to_nat(0u);
v___x_2548_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2549_ = lean_nat_dec_lt(v___x_2547_, v___x_2546_);
if (v___x_2549_ == 0)
{
lean_dec_ref(v_as_2545_);
lean_dec(v_inst_2543_);
return v_inst_2544_;
}
else
{
lean_object* v___f_2550_; size_t v___x_2551_; size_t v___x_2552_; lean_object* v___x_2553_; 
v___f_2550_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2550_, 0, v_inst_2543_);
v___x_2551_ = lean_usize_of_nat(v___x_2546_);
v___x_2552_ = ((size_t)0ULL);
v___x_2553_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2548_, v___f_2550_, v_as_2545_, v___x_2551_, v___x_2552_, v_inst_2544_);
return v___x_2553_;
}
}
}
LEAN_EXPORT lean_object* l_Array_prod(lean_object* v_00_u03b1_2554_, lean_object* v_inst_2555_, lean_object* v_inst_2556_, lean_object* v_as_2557_){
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
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0(lean_object* v_p_2566_, lean_object* v_x1_2567_, lean_object* v_x2_2568_){
_start:
{
lean_object* v___x_2569_; uint8_t v___x_2570_; 
v___x_2569_ = lean_apply_1(v_p_2566_, v_x1_2567_);
v___x_2570_ = lean_unbox(v___x_2569_);
if (v___x_2570_ == 0)
{
lean_inc(v_x2_2568_);
return v_x2_2568_;
}
else
{
lean_object* v___x_2571_; lean_object* v___x_2572_; 
v___x_2571_ = lean_unsigned_to_nat(1u);
v___x_2572_ = lean_nat_add(v_x2_2568_, v___x_2571_);
return v___x_2572_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0___boxed(lean_object* v_p_2573_, lean_object* v_x1_2574_, lean_object* v_x2_2575_){
_start:
{
lean_object* v_res_2576_; 
v_res_2576_ = l_Array_countP___redArg___lam__0(v_p_2573_, v_x1_2574_, v_x2_2575_);
lean_dec(v_x2_2575_);
return v_res_2576_;
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg(lean_object* v_p_2577_, lean_object* v_as_2578_){
_start:
{
lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; uint8_t v___x_2582_; 
v___x_2579_ = lean_unsigned_to_nat(0u);
v___x_2580_ = lean_array_get_size(v_as_2578_);
v___x_2581_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2582_ = lean_nat_dec_lt(v___x_2579_, v___x_2580_);
if (v___x_2582_ == 0)
{
lean_dec_ref(v_as_2578_);
lean_dec_ref(v_p_2577_);
return v___x_2579_;
}
else
{
lean_object* v___f_2583_; size_t v___x_2584_; size_t v___x_2585_; lean_object* v___x_2586_; 
v___f_2583_ = lean_alloc_closure((void*)(l_Array_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2583_, 0, v_p_2577_);
v___x_2584_ = lean_usize_of_nat(v___x_2580_);
v___x_2585_ = ((size_t)0ULL);
v___x_2586_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2581_, v___f_2583_, v_as_2578_, v___x_2584_, v___x_2585_, v___x_2579_);
return v___x_2586_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP(lean_object* v_00_u03b1_2587_, lean_object* v_p_2588_, lean_object* v_as_2589_){
_start:
{
lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; uint8_t v___x_2593_; 
v___x_2590_ = lean_unsigned_to_nat(0u);
v___x_2591_ = lean_array_get_size(v_as_2589_);
v___x_2592_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2593_ = lean_nat_dec_lt(v___x_2590_, v___x_2591_);
if (v___x_2593_ == 0)
{
lean_dec_ref(v_as_2589_);
lean_dec_ref(v_p_2588_);
return v___x_2590_;
}
else
{
lean_object* v___f_2594_; size_t v___x_2595_; size_t v___x_2596_; lean_object* v___x_2597_; 
v___f_2594_ = lean_alloc_closure((void*)(l_Array_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2594_, 0, v_p_2588_);
v___x_2595_ = lean_usize_of_nat(v___x_2591_);
v___x_2596_ = ((size_t)0ULL);
v___x_2597_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2592_, v___f_2594_, v_as_2589_, v___x_2595_, v___x_2596_, v___x_2590_);
return v___x_2597_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0(lean_object* v_inst_2598_, lean_object* v_a_2599_, lean_object* v_x1_2600_, lean_object* v_x2_2601_){
_start:
{
lean_object* v___x_2602_; uint8_t v___x_2603_; 
v___x_2602_ = lean_apply_2(v_inst_2598_, v_x1_2600_, v_a_2599_);
v___x_2603_ = lean_unbox(v___x_2602_);
if (v___x_2603_ == 0)
{
lean_inc(v_x2_2601_);
return v_x2_2601_;
}
else
{
lean_object* v___x_2604_; lean_object* v___x_2605_; 
v___x_2604_ = lean_unsigned_to_nat(1u);
v___x_2605_ = lean_nat_add(v_x2_2601_, v___x_2604_);
return v___x_2605_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0___boxed(lean_object* v_inst_2606_, lean_object* v_a_2607_, lean_object* v_x1_2608_, lean_object* v_x2_2609_){
_start:
{
lean_object* v_res_2610_; 
v_res_2610_ = l_Array_count___redArg___lam__0(v_inst_2606_, v_a_2607_, v_x1_2608_, v_x2_2609_);
lean_dec(v_x2_2609_);
return v_res_2610_;
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg(lean_object* v_inst_2611_, lean_object* v_a_2612_, lean_object* v_as_2613_){
_start:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; uint8_t v___x_2617_; 
v___x_2614_ = lean_unsigned_to_nat(0u);
v___x_2615_ = lean_array_get_size(v_as_2613_);
v___x_2616_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2617_ = lean_nat_dec_lt(v___x_2614_, v___x_2615_);
if (v___x_2617_ == 0)
{
lean_dec_ref(v_as_2613_);
lean_dec(v_a_2612_);
lean_dec_ref(v_inst_2611_);
return v___x_2614_;
}
else
{
lean_object* v___f_2618_; size_t v___x_2619_; size_t v___x_2620_; lean_object* v___x_2621_; 
v___f_2618_ = lean_alloc_closure((void*)(l_Array_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2618_, 0, v_inst_2611_);
lean_closure_set(v___f_2618_, 1, v_a_2612_);
v___x_2619_ = lean_usize_of_nat(v___x_2615_);
v___x_2620_ = ((size_t)0ULL);
v___x_2621_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2616_, v___f_2618_, v_as_2613_, v___x_2619_, v___x_2620_, v___x_2614_);
return v___x_2621_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count(lean_object* v_00_u03b1_2622_, lean_object* v_inst_2623_, lean_object* v_a_2624_, lean_object* v_as_2625_){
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
LEAN_EXPORT lean_object* l_Array_map___redArg___lam__0(lean_object* v_f_2634_, lean_object* v_x_2635_){
_start:
{
lean_object* v___x_2636_; 
v___x_2636_ = lean_apply_1(v_f_2634_, v_x_2635_);
return v___x_2636_;
}
}
LEAN_EXPORT lean_object* l_Array_map___redArg(lean_object* v_f_2637_, lean_object* v_as_2638_){
_start:
{
lean_object* v___f_2639_; lean_object* v___x_2640_; size_t v_sz_2641_; size_t v___x_2642_; lean_object* v___x_2643_; 
v___f_2639_ = lean_alloc_closure((void*)(l_Array_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2639_, 0, v_f_2637_);
v___x_2640_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2641_ = lean_array_size(v_as_2638_);
v___x_2642_ = ((size_t)0ULL);
v___x_2643_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2640_, v___f_2639_, v_sz_2641_, v___x_2642_, v_as_2638_);
return v___x_2643_;
}
}
LEAN_EXPORT lean_object* l_Array_map(lean_object* v_00_u03b1_2644_, lean_object* v_00_u03b2_2645_, lean_object* v_f_2646_, lean_object* v_as_2647_){
_start:
{
lean_object* v___f_2648_; lean_object* v___x_2649_; size_t v_sz_2650_; size_t v___x_2651_; lean_object* v___x_2652_; 
v___f_2648_ = lean_alloc_closure((void*)(l_Array_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2648_, 0, v_f_2646_);
v___x_2649_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2650_ = lean_array_size(v_as_2647_);
v___x_2651_ = ((size_t)0ULL);
v___x_2652_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2649_, v___f_2648_, v_sz_2650_, v___x_2651_, v_as_2647_);
return v___x_2652_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0(lean_object* v___y_2653_, lean_object* v_x_2654_){
_start:
{
lean_inc(v___y_2653_);
return v___y_2653_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0___boxed(lean_object* v___y_2655_, lean_object* v_x_2656_){
_start:
{
lean_object* v_res_2657_; 
v_res_2657_ = l_Array_instFunctor___lam__0(v___y_2655_, v_x_2656_);
lean_dec(v_x_2656_);
lean_dec(v___y_2655_);
return v_res_2657_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__1(lean_object* v_00_u03b1_2658_, lean_object* v_00_u03b2_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_){
_start:
{
lean_object* v___f_2662_; lean_object* v___x_2663_; size_t v_sz_2664_; size_t v___x_2665_; lean_object* v___x_2666_; 
v___f_2662_ = lean_alloc_closure((void*)(l_Array_instFunctor___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2662_, 0, v___y_2660_);
v___x_2663_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2664_ = lean_array_size(v___y_2661_);
v___x_2665_ = ((size_t)0ULL);
v___x_2666_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2663_, v___f_2662_, v_sz_2664_, v___x_2665_, v___y_2661_);
return v___x_2666_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg___lam__0(lean_object* v_f_2673_, lean_object* v_x1_2674_, lean_object* v_x2_2675_, lean_object* v_x3_2676_){
_start:
{
lean_object* v___x_2677_; 
v___x_2677_ = lean_apply_3(v_f_2673_, v_x1_2674_, v_x2_2675_, lean_box(0));
return v___x_2677_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg(lean_object* v_as_2678_, lean_object* v_f_2679_){
_start:
{
lean_object* v___f_2680_; lean_object* v___x_2681_; size_t v_sz_2682_; size_t v___x_2683_; lean_object* v___x_2684_; 
v___f_2680_ = lean_alloc_closure((void*)(l_Array_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2680_, 0, v_f_2679_);
v___x_2681_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2682_ = lean_array_size(v_as_2678_);
v___x_2683_ = ((size_t)0ULL);
v___x_2684_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2681_, v___f_2680_, v_sz_2682_, v___x_2683_, v_as_2678_);
return v___x_2684_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx(lean_object* v_00_u03b1_2685_, lean_object* v_00_u03b2_2686_, lean_object* v_as_2687_, lean_object* v_f_2688_){
_start:
{
lean_object* v___f_2689_; lean_object* v___x_2690_; size_t v_sz_2691_; size_t v___x_2692_; lean_object* v___x_2693_; 
v___f_2689_ = lean_alloc_closure((void*)(l_Array_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2689_, 0, v_f_2688_);
v___x_2690_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2691_ = lean_array_size(v_as_2687_);
v___x_2692_ = ((size_t)0ULL);
v___x_2693_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2690_, v___f_2689_, v_sz_2691_, v___x_2692_, v_as_2687_);
return v___x_2693_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdx___redArg(lean_object* v_f_2694_, lean_object* v_as_2695_){
_start:
{
lean_object* v___f_2696_; lean_object* v___x_2697_; size_t v_sz_2698_; size_t v___x_2699_; lean_object* v___x_2700_; 
v___f_2696_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2696_, 0, v_f_2694_);
v___x_2697_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2698_ = lean_array_size(v_as_2695_);
v___x_2699_ = ((size_t)0ULL);
v___x_2700_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2697_, v___f_2696_, v_sz_2698_, v___x_2699_, v_as_2695_);
return v___x_2700_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdx(lean_object* v_00_u03b1_2701_, lean_object* v_00_u03b2_2702_, lean_object* v_f_2703_, lean_object* v_as_2704_){
_start:
{
lean_object* v___f_2705_; lean_object* v___x_2706_; size_t v_sz_2707_; size_t v___x_2708_; lean_object* v___x_2709_; 
v___f_2705_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2705_, 0, v_f_2703_);
v___x_2706_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2707_ = lean_array_size(v_as_2704_);
v___x_2708_ = ((size_t)0ULL);
v___x_2709_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2706_, v___f_2705_, v_sz_2707_, v___x_2708_, v_as_2704_);
return v___x_2709_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(lean_object* v_start_2710_, size_t v_sz_2711_, size_t v_i_2712_, lean_object* v_bs_2713_){
_start:
{
uint8_t v___x_2714_; 
v___x_2714_ = lean_usize_dec_lt(v_i_2712_, v_sz_2711_);
if (v___x_2714_ == 0)
{
return v_bs_2713_;
}
else
{
lean_object* v_v_2715_; lean_object* v___x_2716_; lean_object* v_bs_x27_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; size_t v___x_2721_; size_t v___x_2722_; lean_object* v___x_2723_; 
v_v_2715_ = lean_array_uget(v_bs_2713_, v_i_2712_);
v___x_2716_ = lean_unsigned_to_nat(0u);
v_bs_x27_2717_ = lean_array_uset(v_bs_2713_, v_i_2712_, v___x_2716_);
v___x_2718_ = lean_usize_to_nat(v_i_2712_);
v___x_2719_ = lean_nat_add(v_start_2710_, v___x_2718_);
lean_dec(v___x_2718_);
v___x_2720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2720_, 0, v_v_2715_);
lean_ctor_set(v___x_2720_, 1, v___x_2719_);
v___x_2721_ = ((size_t)1ULL);
v___x_2722_ = lean_usize_add(v_i_2712_, v___x_2721_);
v___x_2723_ = lean_array_uset(v_bs_x27_2717_, v_i_2712_, v___x_2720_);
v_i_2712_ = v___x_2722_;
v_bs_2713_ = v___x_2723_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg___boxed(lean_object* v_start_2725_, lean_object* v_sz_2726_, lean_object* v_i_2727_, lean_object* v_bs_2728_){
_start:
{
size_t v_sz_boxed_2729_; size_t v_i_boxed_2730_; lean_object* v_res_2731_; 
v_sz_boxed_2729_ = lean_unbox_usize(v_sz_2726_);
lean_dec(v_sz_2726_);
v_i_boxed_2730_ = lean_unbox_usize(v_i_2727_);
lean_dec(v_i_2727_);
v_res_2731_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2725_, v_sz_boxed_2729_, v_i_boxed_2730_, v_bs_2728_);
lean_dec(v_start_2725_);
return v_res_2731_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg(lean_object* v_xs_2732_, lean_object* v_start_2733_){
_start:
{
size_t v_sz_2734_; size_t v___x_2735_; lean_object* v___x_2736_; 
v_sz_2734_ = lean_array_size(v_xs_2732_);
v___x_2735_ = ((size_t)0ULL);
v___x_2736_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2733_, v_sz_2734_, v___x_2735_, v_xs_2732_);
return v___x_2736_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg___boxed(lean_object* v_xs_2737_, lean_object* v_start_2738_){
_start:
{
lean_object* v_res_2739_; 
v_res_2739_ = l_Array_zipIdx___redArg(v_xs_2737_, v_start_2738_);
lean_dec(v_start_2738_);
return v_res_2739_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx(lean_object* v_00_u03b1_2740_, lean_object* v_xs_2741_, lean_object* v_start_2742_){
_start:
{
lean_object* v___x_2743_; 
v___x_2743_ = l_Array_zipIdx___redArg(v_xs_2741_, v_start_2742_);
return v___x_2743_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___boxed(lean_object* v_00_u03b1_2744_, lean_object* v_xs_2745_, lean_object* v_start_2746_){
_start:
{
lean_object* v_res_2747_; 
v_res_2747_ = l_Array_zipIdx(v_00_u03b1_2744_, v_xs_2745_, v_start_2746_);
lean_dec(v_start_2746_);
return v_res_2747_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0(lean_object* v_00_u03b1_2748_, lean_object* v_start_2749_, lean_object* v_as_2750_, size_t v_sz_2751_, size_t v_i_2752_, lean_object* v_bs_2753_){
_start:
{
lean_object* v___x_2754_; 
v___x_2754_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2749_, v_sz_2751_, v_i_2752_, v_bs_2753_);
return v___x_2754_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___boxed(lean_object* v_00_u03b1_2755_, lean_object* v_start_2756_, lean_object* v_as_2757_, lean_object* v_sz_2758_, lean_object* v_i_2759_, lean_object* v_bs_2760_){
_start:
{
size_t v_sz_boxed_2761_; size_t v_i_boxed_2762_; lean_object* v_res_2763_; 
v_sz_boxed_2761_ = lean_unbox_usize(v_sz_2758_);
lean_dec(v_sz_2758_);
v_i_boxed_2762_ = lean_unbox_usize(v_i_2759_);
lean_dec(v_i_2759_);
v_res_2763_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0(v_00_u03b1_2755_, v_start_2756_, v_as_2757_, v_sz_boxed_2761_, v_i_boxed_2762_, v_bs_2760_);
lean_dec_ref(v_as_2757_);
lean_dec(v_start_2756_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0(lean_object* v_p_2764_, lean_object* v___x_2765_, lean_object* v___x_2766_, lean_object* v_a_2767_, lean_object* v_x_2768_, lean_object* v___y_2769_){
_start:
{
lean_object* v___x_2770_; uint8_t v___x_2771_; 
lean_inc(v_a_2767_);
v___x_2770_ = lean_apply_1(v_p_2764_, v_a_2767_);
v___x_2771_ = lean_unbox(v___x_2770_);
if (v___x_2771_ == 0)
{
lean_object* v___x_2772_; 
lean_dec(v_a_2767_);
v___x_2772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2772_, 0, v___x_2765_);
return v___x_2772_;
}
else
{
lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; 
lean_dec_ref(v___x_2765_);
v___x_2773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2773_, 0, v_a_2767_);
v___x_2774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2774_, 0, v___x_2773_);
v___x_2775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2775_, 0, v___x_2774_);
lean_ctor_set(v___x_2775_, 1, v___x_2766_);
v___x_2776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2776_, 0, v___x_2775_);
return v___x_2776_;
}
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0___boxed(lean_object* v_p_2777_, lean_object* v___x_2778_, lean_object* v___x_2779_, lean_object* v_a_2780_, lean_object* v_x_2781_, lean_object* v___y_2782_){
_start:
{
lean_object* v_res_2783_; 
v_res_2783_ = l_Array_find_x3f___redArg___lam__0(v_p_2777_, v___x_2778_, v___x_2779_, v_a_2780_, v_x_2781_, v___y_2782_);
lean_dec_ref(v___y_2782_);
return v_res_2783_;
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg(lean_object* v_p_2784_, lean_object* v_as_2785_){
_start:
{
lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___f_2790_; size_t v_sz_2791_; size_t v___x_2792_; lean_object* v___x_2793_; lean_object* v_fst_2794_; 
v___x_2786_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2787_ = lean_box(0);
v___x_2788_ = lean_box(0);
v___x_2789_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2790_ = lean_alloc_closure((void*)(l_Array_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2790_, 0, v_p_2784_);
lean_closure_set(v___f_2790_, 1, v___x_2789_);
lean_closure_set(v___f_2790_, 2, v___x_2788_);
v_sz_2791_ = lean_array_size(v_as_2785_);
v___x_2792_ = ((size_t)0ULL);
v___x_2793_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2786_, v_as_2785_, v___f_2790_, v_sz_2791_, v___x_2792_, v___x_2789_);
v_fst_2794_ = lean_ctor_get(v___x_2793_, 0);
lean_inc(v_fst_2794_);
lean_dec(v___x_2793_);
if (lean_obj_tag(v_fst_2794_) == 0)
{
return v___x_2787_;
}
else
{
lean_object* v_val_2795_; 
v_val_2795_ = lean_ctor_get(v_fst_2794_, 0);
lean_inc(v_val_2795_);
lean_dec_ref_known(v_fst_2794_, 1);
return v_val_2795_;
}
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f(lean_object* v_00_u03b1_2796_, lean_object* v_p_2797_, lean_object* v_as_2798_){
_start:
{
lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___f_2803_; size_t v_sz_2804_; size_t v___x_2805_; lean_object* v___x_2806_; lean_object* v_fst_2807_; 
v___x_2799_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2800_ = lean_box(0);
v___x_2801_ = lean_box(0);
v___x_2802_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2803_ = lean_alloc_closure((void*)(l_Array_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2803_, 0, v_p_2797_);
lean_closure_set(v___f_2803_, 1, v___x_2802_);
lean_closure_set(v___f_2803_, 2, v___x_2801_);
v_sz_2804_ = lean_array_size(v_as_2798_);
v___x_2805_ = ((size_t)0ULL);
v___x_2806_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2799_, v_as_2798_, v___f_2803_, v_sz_2804_, v___x_2805_, v___x_2802_);
v_fst_2807_ = lean_ctor_get(v___x_2806_, 0);
lean_inc(v_fst_2807_);
lean_dec(v___x_2806_);
if (lean_obj_tag(v_fst_2807_) == 0)
{
return v___x_2800_;
}
else
{
lean_object* v_val_2808_; 
v_val_2808_ = lean_ctor_get(v_fst_2807_, 0);
lean_inc(v_val_2808_);
lean_dec_ref_known(v_fst_2807_, 1);
return v_val_2808_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0(lean_object* v_f_2809_, lean_object* v___x_2810_, lean_object* v___x_2811_, lean_object* v_a_2812_, lean_object* v_x_2813_, lean_object* v___y_2814_){
_start:
{
lean_object* v___x_2815_; 
v___x_2815_ = lean_apply_1(v_f_2809_, v_a_2812_);
if (lean_obj_tag(v___x_2815_) == 0)
{
lean_object* v___x_2816_; 
v___x_2816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2816_, 0, v___x_2810_);
return v___x_2816_;
}
else
{
lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; 
lean_dec_ref(v___x_2810_);
v___x_2817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2817_, 0, v___x_2815_);
v___x_2818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2818_, 0, v___x_2817_);
lean_ctor_set(v___x_2818_, 1, v___x_2811_);
v___x_2819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2819_, 0, v___x_2818_);
return v___x_2819_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0___boxed(lean_object* v_f_2820_, lean_object* v___x_2821_, lean_object* v___x_2822_, lean_object* v_a_2823_, lean_object* v_x_2824_, lean_object* v___y_2825_){
_start:
{
lean_object* v_res_2826_; 
v_res_2826_ = l_Array_findSome_x3f___redArg___lam__0(v_f_2820_, v___x_2821_, v___x_2822_, v_a_2823_, v_x_2824_, v___y_2825_);
lean_dec_ref(v___y_2825_);
return v_res_2826_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg(lean_object* v_f_2827_, lean_object* v_as_2828_){
_start:
{
lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___f_2833_; size_t v_sz_2834_; size_t v___x_2835_; lean_object* v___x_2836_; lean_object* v_fst_2837_; 
v___x_2829_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2830_ = lean_box(0);
v___x_2831_ = lean_box(0);
v___x_2832_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2833_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2833_, 0, v_f_2827_);
lean_closure_set(v___f_2833_, 1, v___x_2832_);
lean_closure_set(v___f_2833_, 2, v___x_2831_);
v_sz_2834_ = lean_array_size(v_as_2828_);
v___x_2835_ = ((size_t)0ULL);
v___x_2836_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2829_, v_as_2828_, v___f_2833_, v_sz_2834_, v___x_2835_, v___x_2832_);
v_fst_2837_ = lean_ctor_get(v___x_2836_, 0);
lean_inc(v_fst_2837_);
lean_dec(v___x_2836_);
if (lean_obj_tag(v_fst_2837_) == 0)
{
return v___x_2830_;
}
else
{
lean_object* v_val_2838_; 
v_val_2838_ = lean_ctor_get(v_fst_2837_, 0);
lean_inc(v_val_2838_);
lean_dec_ref_known(v_fst_2837_, 1);
return v_val_2838_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f(lean_object* v_00_u03b1_2839_, lean_object* v_00_u03b2_2840_, lean_object* v_f_2841_, lean_object* v_as_2842_){
_start:
{
lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___f_2847_; size_t v_sz_2848_; size_t v___x_2849_; lean_object* v___x_2850_; lean_object* v_fst_2851_; 
v___x_2843_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2844_ = lean_box(0);
v___x_2845_ = lean_box(0);
v___x_2846_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2847_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2847_, 0, v_f_2841_);
lean_closure_set(v___f_2847_, 1, v___x_2846_);
lean_closure_set(v___f_2847_, 2, v___x_2845_);
v_sz_2848_ = lean_array_size(v_as_2842_);
v___x_2849_ = ((size_t)0ULL);
v___x_2850_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2843_, v_as_2842_, v___f_2847_, v_sz_2848_, v___x_2849_, v___x_2846_);
v_fst_2851_ = lean_ctor_get(v___x_2850_, 0);
lean_inc(v_fst_2851_);
lean_dec(v___x_2850_);
if (lean_obj_tag(v_fst_2851_) == 0)
{
return v___x_2844_;
}
else
{
lean_object* v_val_2852_; 
v_val_2852_ = lean_ctor_get(v_fst_2851_, 0);
lean_inc(v_val_2852_);
lean_dec_ref_known(v_fst_2851_, 1);
return v_val_2852_;
}
}
}
static lean_object* _init_l_Array_findSome_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; 
v___x_2855_ = ((lean_object*)(l_Array_findSome_x21___redArg___closed__1));
v___x_2856_ = lean_unsigned_to_nat(14u);
v___x_2857_ = lean_unsigned_to_nat(1286u);
v___x_2858_ = ((lean_object*)(l_Array_findSome_x21___redArg___closed__0));
v___x_2859_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_2860_ = l_mkPanicMessageWithDecl(v___x_2859_, v___x_2858_, v___x_2857_, v___x_2856_, v___x_2855_);
return v___x_2860_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg(lean_object* v_inst_2861_, lean_object* v_f_2862_, lean_object* v_xs_2863_){
_start:
{
lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___f_2870_; size_t v_sz_2871_; size_t v___x_2872_; lean_object* v___x_2873_; lean_object* v_fst_2874_; 
v___x_2867_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2868_ = lean_box(0);
v___x_2869_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2870_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2870_, 0, v_f_2862_);
lean_closure_set(v___f_2870_, 1, v___x_2869_);
lean_closure_set(v___f_2870_, 2, v___x_2868_);
v_sz_2871_ = lean_array_size(v_xs_2863_);
v___x_2872_ = ((size_t)0ULL);
v___x_2873_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2867_, v_xs_2863_, v___f_2870_, v_sz_2871_, v___x_2872_, v___x_2869_);
v_fst_2874_ = lean_ctor_get(v___x_2873_, 0);
lean_inc(v_fst_2874_);
lean_dec(v___x_2873_);
if (lean_obj_tag(v_fst_2874_) == 0)
{
goto v___jp_2864_;
}
else
{
lean_object* v_val_2875_; 
v_val_2875_ = lean_ctor_get(v_fst_2874_, 0);
lean_inc(v_val_2875_);
lean_dec_ref_known(v_fst_2874_, 1);
if (lean_obj_tag(v_val_2875_) == 0)
{
goto v___jp_2864_;
}
else
{
lean_object* v_val_2876_; 
v_val_2876_ = lean_ctor_get(v_val_2875_, 0);
lean_inc(v_val_2876_);
lean_dec_ref_known(v_val_2875_, 1);
return v_val_2876_;
}
}
v___jp_2864_:
{
lean_object* v___x_2865_; lean_object* v___x_2866_; 
v___x_2865_ = lean_obj_once(&l_Array_findSome_x21___redArg___closed__2, &l_Array_findSome_x21___redArg___closed__2_once, _init_l_Array_findSome_x21___redArg___closed__2);
v___x_2866_ = l_panic___redArg(v_inst_2861_, v___x_2865_);
return v___x_2866_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg___boxed(lean_object* v_inst_2877_, lean_object* v_f_2878_, lean_object* v_xs_2879_){
_start:
{
lean_object* v_res_2880_; 
v_res_2880_ = l_Array_findSome_x21___redArg(v_inst_2877_, v_f_2878_, v_xs_2879_);
lean_dec(v_inst_2877_);
return v_res_2880_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21(lean_object* v_00_u03b1_2881_, lean_object* v_00_u03b2_2882_, lean_object* v_inst_2883_, lean_object* v_f_2884_, lean_object* v_xs_2885_){
_start:
{
lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___f_2892_; size_t v_sz_2893_; size_t v___x_2894_; lean_object* v___x_2895_; lean_object* v_fst_2896_; 
v___x_2889_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2890_ = lean_box(0);
v___x_2891_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2892_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2892_, 0, v_f_2884_);
lean_closure_set(v___f_2892_, 1, v___x_2891_);
lean_closure_set(v___f_2892_, 2, v___x_2890_);
v_sz_2893_ = lean_array_size(v_xs_2885_);
v___x_2894_ = ((size_t)0ULL);
v___x_2895_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2889_, v_xs_2885_, v___f_2892_, v_sz_2893_, v___x_2894_, v___x_2891_);
v_fst_2896_ = lean_ctor_get(v___x_2895_, 0);
lean_inc(v_fst_2896_);
lean_dec(v___x_2895_);
if (lean_obj_tag(v_fst_2896_) == 0)
{
goto v___jp_2886_;
}
else
{
lean_object* v_val_2897_; 
v_val_2897_ = lean_ctor_get(v_fst_2896_, 0);
lean_inc(v_val_2897_);
lean_dec_ref_known(v_fst_2896_, 1);
if (lean_obj_tag(v_val_2897_) == 0)
{
goto v___jp_2886_;
}
else
{
lean_object* v_val_2898_; 
v_val_2898_ = lean_ctor_get(v_val_2897_, 0);
lean_inc(v_val_2898_);
lean_dec_ref_known(v_val_2897_, 1);
return v_val_2898_;
}
}
v___jp_2886_:
{
lean_object* v___x_2887_; lean_object* v___x_2888_; 
v___x_2887_ = lean_obj_once(&l_Array_findSome_x21___redArg___closed__2, &l_Array_findSome_x21___redArg___closed__2_once, _init_l_Array_findSome_x21___redArg___closed__2);
v___x_2888_ = l_panic___redArg(v_inst_2883_, v___x_2887_);
return v___x_2888_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___boxed(lean_object* v_00_u03b1_2899_, lean_object* v_00_u03b2_2900_, lean_object* v_inst_2901_, lean_object* v_f_2902_, lean_object* v_xs_2903_){
_start:
{
lean_object* v_res_2904_; 
v_res_2904_ = l_Array_findSome_x21(v_00_u03b1_2899_, v_00_u03b2_2900_, v_inst_2901_, v_f_2902_, v_xs_2903_);
lean_dec(v_inst_2901_);
return v_res_2904_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg___lam__0(lean_object* v_f_2905_, lean_object* v_x_2906_){
_start:
{
lean_object* v___x_2907_; 
v___x_2907_ = lean_apply_1(v_f_2905_, v_x_2906_);
return v___x_2907_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg(lean_object* v_f_2908_, lean_object* v_as_2909_){
_start:
{
lean_object* v___f_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; 
v___f_2910_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2910_, 0, v_f_2908_);
v___x_2911_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2912_ = lean_array_get_size(v_as_2909_);
v___x_2913_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2911_, v___f_2910_, v_as_2909_, v___x_2912_);
return v___x_2913_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f(lean_object* v_00_u03b1_2914_, lean_object* v_00_u03b2_2915_, lean_object* v_f_2916_, lean_object* v_as_2917_){
_start:
{
lean_object* v___f_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; 
v___f_2918_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2918_, 0, v_f_2916_);
v___x_2919_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2920_ = lean_array_get_size(v_as_2917_);
v___x_2921_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2919_, v___f_2918_, v_as_2917_, v___x_2920_);
return v___x_2921_;
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg___lam__0(lean_object* v_p_2922_, lean_object* v_a_2923_){
_start:
{
lean_object* v___x_2924_; uint8_t v___x_2925_; 
lean_inc(v_a_2923_);
v___x_2924_ = lean_apply_1(v_p_2922_, v_a_2923_);
v___x_2925_ = lean_unbox(v___x_2924_);
if (v___x_2925_ == 0)
{
lean_object* v___x_2926_; 
lean_dec(v_a_2923_);
v___x_2926_ = lean_box(0);
return v___x_2926_;
}
else
{
lean_object* v___x_2927_; 
v___x_2927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2927_, 0, v_a_2923_);
return v___x_2927_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg(lean_object* v_p_2928_, lean_object* v_as_2929_){
_start:
{
lean_object* v___f_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___f_2930_ = lean_alloc_closure((void*)(l_Array_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2930_, 0, v_p_2928_);
v___x_2931_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2932_ = lean_array_get_size(v_as_2929_);
v___x_2933_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2931_, v___f_2930_, v_as_2929_, v___x_2932_);
return v___x_2933_;
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f(lean_object* v_00_u03b1_2934_, lean_object* v_p_2935_, lean_object* v_as_2936_){
_start:
{
lean_object* v___f_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; 
v___f_2937_ = lean_alloc_closure((void*)(l_Array_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2937_, 0, v_p_2935_);
v___x_2938_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2939_ = lean_array_get_size(v_as_2936_);
v___x_2940_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2938_, v___f_2937_, v_as_2936_, v___x_2939_);
return v___x_2940_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg(lean_object* v_p_2941_, lean_object* v_as_2942_, lean_object* v_j_2943_){
_start:
{
lean_object* v___x_2944_; uint8_t v___x_2945_; 
v___x_2944_ = lean_array_get_size(v_as_2942_);
v___x_2945_ = lean_nat_dec_lt(v_j_2943_, v___x_2944_);
if (v___x_2945_ == 0)
{
lean_object* v___x_2946_; 
lean_dec(v_j_2943_);
lean_dec_ref(v_p_2941_);
v___x_2946_ = lean_box(0);
return v___x_2946_;
}
else
{
lean_object* v___x_2947_; lean_object* v___x_2948_; uint8_t v___x_2949_; 
v___x_2947_ = lean_array_fget_borrowed(v_as_2942_, v_j_2943_);
lean_inc_ref(v_p_2941_);
lean_inc(v___x_2947_);
v___x_2948_ = lean_apply_1(v_p_2941_, v___x_2947_);
v___x_2949_ = lean_unbox(v___x_2948_);
if (v___x_2949_ == 0)
{
lean_object* v___x_2950_; lean_object* v___x_2951_; 
v___x_2950_ = lean_unsigned_to_nat(1u);
v___x_2951_ = lean_nat_add(v_j_2943_, v___x_2950_);
lean_dec(v_j_2943_);
v_j_2943_ = v___x_2951_;
goto _start;
}
else
{
lean_object* v___x_2953_; 
lean_dec_ref(v_p_2941_);
v___x_2953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2953_, 0, v_j_2943_);
return v___x_2953_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg___boxed(lean_object* v_p_2954_, lean_object* v_as_2955_, lean_object* v_j_2956_){
_start:
{
lean_object* v_res_2957_; 
v_res_2957_ = l_Array_findIdx_x3f_loop___redArg(v_p_2954_, v_as_2955_, v_j_2956_);
lean_dec_ref(v_as_2955_);
return v_res_2957_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop(lean_object* v_00_u03b1_2958_, lean_object* v_p_2959_, lean_object* v_as_2960_, lean_object* v_j_2961_){
_start:
{
lean_object* v___x_2962_; 
v___x_2962_ = l_Array_findIdx_x3f_loop___redArg(v_p_2959_, v_as_2960_, v_j_2961_);
return v___x_2962_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___boxed(lean_object* v_00_u03b1_2963_, lean_object* v_p_2964_, lean_object* v_as_2965_, lean_object* v_j_2966_){
_start:
{
lean_object* v_res_2967_; 
v_res_2967_ = l_Array_findIdx_x3f_loop(v_00_u03b1_2963_, v_p_2964_, v_as_2965_, v_j_2966_);
lean_dec_ref(v_as_2965_);
return v_res_2967_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg(lean_object* v_p_2968_, lean_object* v_as_2969_){
_start:
{
lean_object* v___x_2970_; lean_object* v___x_2971_; 
v___x_2970_ = lean_unsigned_to_nat(0u);
v___x_2971_ = l_Array_findIdx_x3f_loop___redArg(v_p_2968_, v_as_2969_, v___x_2970_);
return v___x_2971_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg___boxed(lean_object* v_p_2972_, lean_object* v_as_2973_){
_start:
{
lean_object* v_res_2974_; 
v_res_2974_ = l_Array_findIdx_x3f___redArg(v_p_2972_, v_as_2973_);
lean_dec_ref(v_as_2973_);
return v_res_2974_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f(lean_object* v_00_u03b1_2975_, lean_object* v_p_2976_, lean_object* v_as_2977_){
_start:
{
lean_object* v___x_2978_; lean_object* v___x_2979_; 
v___x_2978_ = lean_unsigned_to_nat(0u);
v___x_2979_ = l_Array_findIdx_x3f_loop___redArg(v_p_2976_, v_as_2977_, v___x_2978_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___boxed(lean_object* v_00_u03b1_2980_, lean_object* v_p_2981_, lean_object* v_as_2982_){
_start:
{
lean_object* v_res_2983_; 
v_res_2983_ = l_Array_findIdx_x3f(v_00_u03b1_2980_, v_p_2981_, v_as_2982_);
lean_dec_ref(v_as_2982_);
return v_res_2983_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(lean_object* v_p_2984_, lean_object* v_as_2985_, lean_object* v_j_2986_){
_start:
{
lean_object* v___x_2987_; uint8_t v___x_2988_; 
v___x_2987_ = lean_array_get_size(v_as_2985_);
v___x_2988_ = lean_nat_dec_lt(v_j_2986_, v___x_2987_);
if (v___x_2988_ == 0)
{
lean_object* v___x_2989_; 
lean_dec(v_j_2986_);
lean_dec_ref(v_p_2984_);
v___x_2989_ = lean_box(0);
return v___x_2989_;
}
else
{
lean_object* v___x_2990_; lean_object* v___x_2991_; uint8_t v___x_2992_; 
v___x_2990_ = lean_array_fget_borrowed(v_as_2985_, v_j_2986_);
lean_inc_ref(v_p_2984_);
lean_inc(v___x_2990_);
v___x_2991_ = lean_apply_1(v_p_2984_, v___x_2990_);
v___x_2992_ = lean_unbox(v___x_2991_);
if (v___x_2992_ == 0)
{
lean_object* v___x_2993_; lean_object* v___x_2994_; 
v___x_2993_ = lean_unsigned_to_nat(1u);
v___x_2994_ = lean_nat_add(v_j_2986_, v___x_2993_);
lean_dec(v_j_2986_);
v_j_2986_ = v___x_2994_;
goto _start;
}
else
{
lean_object* v___x_2996_; 
lean_dec_ref(v_p_2984_);
v___x_2996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2996_, 0, v_j_2986_);
return v___x_2996_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg___boxed(lean_object* v_p_2997_, lean_object* v_as_2998_, lean_object* v_j_2999_){
_start:
{
lean_object* v_res_3000_; 
v_res_3000_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_2997_, v_as_2998_, v_j_2999_);
lean_dec_ref(v_as_2998_);
return v_res_3000_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_object* v_00_u03b1_3001_, lean_object* v_p_3002_, lean_object* v_as_3003_, lean_object* v_j_3004_){
_start:
{
lean_object* v___x_3005_; 
v___x_3005_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3002_, v_as_3003_, v_j_3004_);
return v___x_3005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___boxed(lean_object* v_00_u03b1_3006_, lean_object* v_p_3007_, lean_object* v_as_3008_, lean_object* v_j_3009_){
_start:
{
lean_object* v_res_3010_; 
v_res_3010_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(v_00_u03b1_3006_, v_p_3007_, v_as_3008_, v_j_3009_);
lean_dec_ref(v_as_3008_);
return v_res_3010_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg(lean_object* v_p_3011_, lean_object* v_as_3012_){
_start:
{
lean_object* v___x_3013_; lean_object* v___x_3014_; 
v___x_3013_ = lean_unsigned_to_nat(0u);
v___x_3014_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3011_, v_as_3012_, v___x_3013_);
return v___x_3014_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg___boxed(lean_object* v_p_3015_, lean_object* v_as_3016_){
_start:
{
lean_object* v_res_3017_; 
v_res_3017_ = l_Array_findFinIdx_x3f___redArg(v_p_3015_, v_as_3016_);
lean_dec_ref(v_as_3016_);
return v_res_3017_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f(lean_object* v_00_u03b1_3018_, lean_object* v_p_3019_, lean_object* v_as_3020_){
_start:
{
lean_object* v___x_3021_; lean_object* v___x_3022_; 
v___x_3021_ = lean_unsigned_to_nat(0u);
v___x_3022_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3019_, v_as_3020_, v___x_3021_);
return v___x_3022_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___boxed(lean_object* v_00_u03b1_3023_, lean_object* v_p_3024_, lean_object* v_as_3025_){
_start:
{
lean_object* v_res_3026_; 
v_res_3026_ = l_Array_findFinIdx_x3f(v_00_u03b1_3023_, v_p_3024_, v_as_3025_);
lean_dec_ref(v_as_3025_);
return v_res_3026_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___redArg(lean_object* v_p_3027_, lean_object* v_as_3028_){
_start:
{
lean_object* v___x_3029_; lean_object* v___x_3030_; 
v___x_3029_ = lean_unsigned_to_nat(0u);
v___x_3030_ = l_Array_findIdx_x3f_loop___redArg(v_p_3027_, v_as_3028_, v___x_3029_);
if (lean_obj_tag(v___x_3030_) == 0)
{
lean_object* v___x_3031_; 
v___x_3031_ = lean_array_get_size(v_as_3028_);
return v___x_3031_;
}
else
{
lean_object* v_val_3032_; 
v_val_3032_ = lean_ctor_get(v___x_3030_, 0);
lean_inc(v_val_3032_);
lean_dec_ref_known(v___x_3030_, 1);
return v_val_3032_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___redArg___boxed(lean_object* v_p_3033_, lean_object* v_as_3034_){
_start:
{
lean_object* v_res_3035_; 
v_res_3035_ = l_Array_findIdx___redArg(v_p_3033_, v_as_3034_);
lean_dec_ref(v_as_3034_);
return v_res_3035_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx(lean_object* v_00_u03b1_3036_, lean_object* v_p_3037_, lean_object* v_as_3038_){
_start:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; 
v___x_3039_ = lean_unsigned_to_nat(0u);
v___x_3040_ = l_Array_findIdx_x3f_loop___redArg(v_p_3037_, v_as_3038_, v___x_3039_);
if (lean_obj_tag(v___x_3040_) == 0)
{
lean_object* v___x_3041_; 
v___x_3041_ = lean_array_get_size(v_as_3038_);
return v___x_3041_;
}
else
{
lean_object* v_val_3042_; 
v_val_3042_ = lean_ctor_get(v___x_3040_, 0);
lean_inc(v_val_3042_);
lean_dec_ref_known(v___x_3040_, 1);
return v_val_3042_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___boxed(lean_object* v_00_u03b1_3043_, lean_object* v_p_3044_, lean_object* v_as_3045_){
_start:
{
lean_object* v_res_3046_; 
v_res_3046_ = l_Array_findIdx(v_00_u03b1_3043_, v_p_3044_, v_as_3045_);
lean_dec_ref(v_as_3045_);
return v_res_3046_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg(lean_object* v_inst_3047_, lean_object* v_xs_3048_, lean_object* v_v_3049_, lean_object* v_i_3050_){
_start:
{
lean_object* v___x_3051_; uint8_t v___x_3052_; 
v___x_3051_ = lean_array_get_size(v_xs_3048_);
v___x_3052_ = lean_nat_dec_lt(v_i_3050_, v___x_3051_);
if (v___x_3052_ == 0)
{
lean_object* v___x_3053_; 
lean_dec(v_i_3050_);
lean_dec(v_v_3049_);
lean_dec_ref(v_inst_3047_);
v___x_3053_ = lean_box(0);
return v___x_3053_;
}
else
{
lean_object* v___x_3054_; lean_object* v___x_3055_; uint8_t v___x_3056_; 
v___x_3054_ = lean_array_fget_borrowed(v_xs_3048_, v_i_3050_);
lean_inc_ref(v_inst_3047_);
lean_inc(v_v_3049_);
lean_inc(v___x_3054_);
v___x_3055_ = lean_apply_2(v_inst_3047_, v___x_3054_, v_v_3049_);
v___x_3056_ = lean_unbox(v___x_3055_);
if (v___x_3056_ == 0)
{
lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3057_ = lean_unsigned_to_nat(1u);
v___x_3058_ = lean_nat_add(v_i_3050_, v___x_3057_);
lean_dec(v_i_3050_);
v_i_3050_ = v___x_3058_;
goto _start;
}
else
{
lean_object* v___x_3060_; 
lean_dec(v_v_3049_);
lean_dec_ref(v_inst_3047_);
v___x_3060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3060_, 0, v_i_3050_);
return v___x_3060_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg___boxed(lean_object* v_inst_3061_, lean_object* v_xs_3062_, lean_object* v_v_3063_, lean_object* v_i_3064_){
_start:
{
lean_object* v_res_3065_; 
v_res_3065_ = l_Array_idxOfAux___redArg(v_inst_3061_, v_xs_3062_, v_v_3063_, v_i_3064_);
lean_dec_ref(v_xs_3062_);
return v_res_3065_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux(lean_object* v_00_u03b1_3066_, lean_object* v_inst_3067_, lean_object* v_xs_3068_, lean_object* v_v_3069_, lean_object* v_i_3070_){
_start:
{
lean_object* v___x_3071_; 
v___x_3071_ = l_Array_idxOfAux___redArg(v_inst_3067_, v_xs_3068_, v_v_3069_, v_i_3070_);
return v___x_3071_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___boxed(lean_object* v_00_u03b1_3072_, lean_object* v_inst_3073_, lean_object* v_xs_3074_, lean_object* v_v_3075_, lean_object* v_i_3076_){
_start:
{
lean_object* v_res_3077_; 
v_res_3077_ = l_Array_idxOfAux(v_00_u03b1_3072_, v_inst_3073_, v_xs_3074_, v_v_3075_, v_i_3076_);
lean_dec_ref(v_xs_3074_);
return v_res_3077_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg(lean_object* v_inst_3078_, lean_object* v_xs_3079_, lean_object* v_v_3080_){
_start:
{
lean_object* v___x_3081_; lean_object* v___x_3082_; 
v___x_3081_ = lean_unsigned_to_nat(0u);
v___x_3082_ = l_Array_idxOfAux___redArg(v_inst_3078_, v_xs_3079_, v_v_3080_, v___x_3081_);
return v___x_3082_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg___boxed(lean_object* v_inst_3083_, lean_object* v_xs_3084_, lean_object* v_v_3085_){
_start:
{
lean_object* v_res_3086_; 
v_res_3086_ = l_Array_finIdxOf_x3f___redArg(v_inst_3083_, v_xs_3084_, v_v_3085_);
lean_dec_ref(v_xs_3084_);
return v_res_3086_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f(lean_object* v_00_u03b1_3087_, lean_object* v_inst_3088_, lean_object* v_xs_3089_, lean_object* v_v_3090_){
_start:
{
lean_object* v___x_3091_; 
v___x_3091_ = l_Array_finIdxOf_x3f___redArg(v_inst_3088_, v_xs_3089_, v_v_3090_);
return v___x_3091_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___boxed(lean_object* v_00_u03b1_3092_, lean_object* v_inst_3093_, lean_object* v_xs_3094_, lean_object* v_v_3095_){
_start:
{
lean_object* v_res_3096_; 
v_res_3096_ = l_Array_finIdxOf_x3f(v_00_u03b1_3092_, v_inst_3093_, v_xs_3094_, v_v_3095_);
lean_dec_ref(v_xs_3094_);
return v_res_3096_;
}
}
LEAN_EXPORT uint8_t l_Array_idxOf___redArg___lam__0(lean_object* v_inst_3097_, lean_object* v_a_3098_, lean_object* v_x_3099_){
_start:
{
lean_object* v___x_3100_; uint8_t v___x_3101_; 
v___x_3100_ = lean_apply_2(v_inst_3097_, v_x_3099_, v_a_3098_);
v___x_3101_ = lean_unbox(v___x_3100_);
return v___x_3101_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___lam__0___boxed(lean_object* v_inst_3102_, lean_object* v_a_3103_, lean_object* v_x_3104_){
_start:
{
uint8_t v_res_3105_; lean_object* v_r_3106_; 
v_res_3105_ = l_Array_idxOf___redArg___lam__0(v_inst_3102_, v_a_3103_, v_x_3104_);
v_r_3106_ = lean_box(v_res_3105_);
return v_r_3106_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg(lean_object* v_inst_3107_, lean_object* v_a_3108_, lean_object* v_as_3109_){
_start:
{
lean_object* v___f_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; 
v___f_3110_ = lean_alloc_closure((void*)(l_Array_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3110_, 0, v_inst_3107_);
lean_closure_set(v___f_3110_, 1, v_a_3108_);
v___x_3111_ = lean_unsigned_to_nat(0u);
v___x_3112_ = l_Array_findIdx_x3f_loop___redArg(v___f_3110_, v_as_3109_, v___x_3111_);
if (lean_obj_tag(v___x_3112_) == 0)
{
lean_object* v___x_3113_; 
v___x_3113_ = lean_array_get_size(v_as_3109_);
return v___x_3113_;
}
else
{
lean_object* v_val_3114_; 
v_val_3114_ = lean_ctor_get(v___x_3112_, 0);
lean_inc(v_val_3114_);
lean_dec_ref_known(v___x_3112_, 1);
return v_val_3114_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___boxed(lean_object* v_inst_3115_, lean_object* v_a_3116_, lean_object* v_as_3117_){
_start:
{
lean_object* v_res_3118_; 
v_res_3118_ = l_Array_idxOf___redArg(v_inst_3115_, v_a_3116_, v_as_3117_);
lean_dec_ref(v_as_3117_);
return v_res_3118_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf(lean_object* v_00_u03b1_3119_, lean_object* v_inst_3120_, lean_object* v_a_3121_, lean_object* v_as_3122_){
_start:
{
lean_object* v___x_3123_; 
v___x_3123_ = l_Array_idxOf___redArg(v_inst_3120_, v_a_3121_, v_as_3122_);
return v___x_3123_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___boxed(lean_object* v_00_u03b1_3124_, lean_object* v_inst_3125_, lean_object* v_a_3126_, lean_object* v_as_3127_){
_start:
{
lean_object* v_res_3128_; 
v_res_3128_ = l_Array_idxOf(v_00_u03b1_3124_, v_inst_3125_, v_a_3126_, v_as_3127_);
lean_dec_ref(v_as_3127_);
return v_res_3128_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg(lean_object* v_inst_3129_, lean_object* v_xs_3130_, lean_object* v_v_3131_){
_start:
{
lean_object* v___x_3132_; 
v___x_3132_ = l_Array_finIdxOf_x3f___redArg(v_inst_3129_, v_xs_3130_, v_v_3131_);
if (lean_obj_tag(v___x_3132_) == 0)
{
lean_object* v___x_3133_; 
v___x_3133_ = lean_box(0);
return v___x_3133_;
}
else
{
lean_object* v_val_3134_; lean_object* v___x_3136_; uint8_t v_isShared_3137_; uint8_t v_isSharedCheck_3141_; 
v_val_3134_ = lean_ctor_get(v___x_3132_, 0);
v_isSharedCheck_3141_ = !lean_is_exclusive(v___x_3132_);
if (v_isSharedCheck_3141_ == 0)
{
v___x_3136_ = v___x_3132_;
v_isShared_3137_ = v_isSharedCheck_3141_;
goto v_resetjp_3135_;
}
else
{
lean_inc(v_val_3134_);
lean_dec(v___x_3132_);
v___x_3136_ = lean_box(0);
v_isShared_3137_ = v_isSharedCheck_3141_;
goto v_resetjp_3135_;
}
v_resetjp_3135_:
{
lean_object* v___x_3139_; 
if (v_isShared_3137_ == 0)
{
v___x_3139_ = v___x_3136_;
goto v_reusejp_3138_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v_val_3134_);
v___x_3139_ = v_reuseFailAlloc_3140_;
goto v_reusejp_3138_;
}
v_reusejp_3138_:
{
return v___x_3139_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg___boxed(lean_object* v_inst_3142_, lean_object* v_xs_3143_, lean_object* v_v_3144_){
_start:
{
lean_object* v_res_3145_; 
v_res_3145_ = l_Array_idxOf_x3f___redArg(v_inst_3142_, v_xs_3143_, v_v_3144_);
lean_dec_ref(v_xs_3143_);
return v_res_3145_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f(lean_object* v_00_u03b1_3146_, lean_object* v_inst_3147_, lean_object* v_xs_3148_, lean_object* v_v_3149_){
_start:
{
lean_object* v___x_3150_; 
v___x_3150_ = l_Array_idxOf_x3f___redArg(v_inst_3147_, v_xs_3148_, v_v_3149_);
return v___x_3150_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___boxed(lean_object* v_00_u03b1_3151_, lean_object* v_inst_3152_, lean_object* v_xs_3153_, lean_object* v_v_3154_){
_start:
{
lean_object* v_res_3155_; 
v_res_3155_ = l_Array_idxOf_x3f(v_00_u03b1_3151_, v_inst_3152_, v_xs_3153_, v_v_3154_);
lean_dec_ref(v_xs_3153_);
return v_res_3155_;
}
}
LEAN_EXPORT uint8_t l_Array_any___redArg___lam__0(lean_object* v_p_3156_, lean_object* v_x_3157_){
_start:
{
lean_object* v___x_3158_; uint8_t v___x_3159_; 
v___x_3158_ = lean_apply_1(v_p_3156_, v_x_3157_);
v___x_3159_ = lean_unbox(v___x_3158_);
return v___x_3159_;
}
}
LEAN_EXPORT lean_object* l_Array_any___redArg___lam__0___boxed(lean_object* v_p_3160_, lean_object* v_x_3161_){
_start:
{
uint8_t v_res_3162_; lean_object* v_r_3163_; 
v_res_3162_ = l_Array_any___redArg___lam__0(v_p_3160_, v_x_3161_);
v_r_3163_ = lean_box(v_res_3162_);
return v_r_3163_;
}
}
LEAN_EXPORT uint8_t l_Array_any___redArg(lean_object* v_as_3164_, lean_object* v_p_3165_, lean_object* v_start_3166_, lean_object* v_stop_3167_){
_start:
{
lean_object* v___x_3168_; uint8_t v___x_3169_; 
v___x_3168_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3169_ = lean_nat_dec_lt(v_start_3166_, v_stop_3167_);
if (v___x_3169_ == 0)
{
lean_dec(v_stop_3167_);
lean_dec_ref(v_p_3165_);
lean_dec_ref(v_as_3164_);
return v___x_3169_;
}
else
{
lean_object* v___f_3170_; lean_object* v___y_3172_; lean_object* v___x_3178_; uint8_t v___x_3179_; 
v___f_3170_ = lean_alloc_closure((void*)(l_Array_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3170_, 0, v_p_3165_);
v___x_3178_ = lean_array_get_size(v_as_3164_);
v___x_3179_ = lean_nat_dec_le(v_stop_3167_, v___x_3178_);
if (v___x_3179_ == 0)
{
lean_dec(v_stop_3167_);
v___y_3172_ = v___x_3178_;
goto v___jp_3171_;
}
else
{
v___y_3172_ = v_stop_3167_;
goto v___jp_3171_;
}
v___jp_3171_:
{
uint8_t v___x_3173_; 
v___x_3173_ = lean_nat_dec_lt(v_start_3166_, v___y_3172_);
if (v___x_3173_ == 0)
{
lean_dec(v___y_3172_);
lean_dec_ref(v___f_3170_);
lean_dec_ref(v_as_3164_);
return v___x_3173_;
}
else
{
size_t v___x_3174_; size_t v___x_3175_; lean_object* v___x_3176_; uint8_t v___x_3177_; 
v___x_3174_ = lean_usize_of_nat(v_start_3166_);
v___x_3175_ = lean_usize_of_nat(v___y_3172_);
lean_dec(v___y_3172_);
v___x_3176_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3168_, v___f_3170_, v_as_3164_, v___x_3174_, v___x_3175_);
v___x_3177_ = lean_unbox(v___x_3176_);
lean_dec(v___x_3176_);
return v___x_3177_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_any___redArg___boxed(lean_object* v_as_3180_, lean_object* v_p_3181_, lean_object* v_start_3182_, lean_object* v_stop_3183_){
_start:
{
uint8_t v_res_3184_; lean_object* v_r_3185_; 
v_res_3184_ = l_Array_any___redArg(v_as_3180_, v_p_3181_, v_start_3182_, v_stop_3183_);
lean_dec(v_start_3182_);
v_r_3185_ = lean_box(v_res_3184_);
return v_r_3185_;
}
}
LEAN_EXPORT uint8_t l_Array_any(lean_object* v_00_u03b1_3186_, lean_object* v_as_3187_, lean_object* v_p_3188_, lean_object* v_start_3189_, lean_object* v_stop_3190_){
_start:
{
lean_object* v___x_3191_; uint8_t v___x_3192_; 
v___x_3191_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3192_ = lean_nat_dec_lt(v_start_3189_, v_stop_3190_);
if (v___x_3192_ == 0)
{
lean_dec(v_stop_3190_);
lean_dec_ref(v_p_3188_);
lean_dec_ref(v_as_3187_);
return v___x_3192_;
}
else
{
lean_object* v___f_3193_; lean_object* v___y_3195_; lean_object* v___x_3201_; uint8_t v___x_3202_; 
v___f_3193_ = lean_alloc_closure((void*)(l_Array_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3193_, 0, v_p_3188_);
v___x_3201_ = lean_array_get_size(v_as_3187_);
v___x_3202_ = lean_nat_dec_le(v_stop_3190_, v___x_3201_);
if (v___x_3202_ == 0)
{
lean_dec(v_stop_3190_);
v___y_3195_ = v___x_3201_;
goto v___jp_3194_;
}
else
{
v___y_3195_ = v_stop_3190_;
goto v___jp_3194_;
}
v___jp_3194_:
{
uint8_t v___x_3196_; 
v___x_3196_ = lean_nat_dec_lt(v_start_3189_, v___y_3195_);
if (v___x_3196_ == 0)
{
lean_dec(v___y_3195_);
lean_dec_ref(v___f_3193_);
lean_dec_ref(v_as_3187_);
return v___x_3196_;
}
else
{
size_t v___x_3197_; size_t v___x_3198_; lean_object* v___x_3199_; uint8_t v___x_3200_; 
v___x_3197_ = lean_usize_of_nat(v_start_3189_);
v___x_3198_ = lean_usize_of_nat(v___y_3195_);
lean_dec(v___y_3195_);
v___x_3199_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3191_, v___f_3193_, v_as_3187_, v___x_3197_, v___x_3198_);
v___x_3200_ = lean_unbox(v___x_3199_);
lean_dec(v___x_3199_);
return v___x_3200_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_any___boxed(lean_object* v_00_u03b1_3203_, lean_object* v_as_3204_, lean_object* v_p_3205_, lean_object* v_start_3206_, lean_object* v_stop_3207_){
_start:
{
uint8_t v_res_3208_; lean_object* v_r_3209_; 
v_res_3208_ = l_Array_any(v_00_u03b1_3203_, v_as_3204_, v_p_3205_, v_start_3206_, v_stop_3207_);
lean_dec(v_start_3206_);
v_r_3209_ = lean_box(v_res_3208_);
return v_r_3209_;
}
}
LEAN_EXPORT uint8_t l_Array_all___redArg___lam__0(lean_object* v_p_3210_, uint8_t v___x_3211_, lean_object* v_v_3212_){
_start:
{
lean_object* v___x_3213_; uint8_t v___x_3214_; 
v___x_3213_ = lean_apply_1(v_p_3210_, v_v_3212_);
v___x_3214_ = lean_unbox(v___x_3213_);
if (v___x_3214_ == 0)
{
return v___x_3211_;
}
else
{
uint8_t v___x_3215_; 
v___x_3215_ = 0;
return v___x_3215_;
}
}
}
LEAN_EXPORT lean_object* l_Array_all___redArg___lam__0___boxed(lean_object* v_p_3216_, lean_object* v___x_3217_, lean_object* v_v_3218_){
_start:
{
uint8_t v___x_335__boxed_3219_; uint8_t v_res_3220_; lean_object* v_r_3221_; 
v___x_335__boxed_3219_ = lean_unbox(v___x_3217_);
v_res_3220_ = l_Array_all___redArg___lam__0(v_p_3216_, v___x_335__boxed_3219_, v_v_3218_);
v_r_3221_ = lean_box(v_res_3220_);
return v_r_3221_;
}
}
LEAN_EXPORT uint8_t l_Array_all___redArg(lean_object* v_as_3222_, lean_object* v_p_3223_, lean_object* v_start_3224_, lean_object* v_stop_3225_){
_start:
{
lean_object* v___x_3226_; uint8_t v___x_3227_; 
v___x_3226_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3227_ = lean_nat_dec_lt(v_start_3224_, v_stop_3225_);
if (v___x_3227_ == 0)
{
uint8_t v___x_3228_; 
lean_dec(v_stop_3225_);
lean_dec_ref(v_p_3223_);
lean_dec_ref(v_as_3222_);
v___x_3228_ = 1;
return v___x_3228_;
}
else
{
lean_object* v___x_3229_; lean_object* v___f_3230_; lean_object* v___y_3232_; lean_object* v___x_3239_; uint8_t v___x_3240_; 
v___x_3229_ = lean_box(v___x_3227_);
v___f_3230_ = lean_alloc_closure((void*)(l_Array_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3230_, 0, v_p_3223_);
lean_closure_set(v___f_3230_, 1, v___x_3229_);
v___x_3239_ = lean_array_get_size(v_as_3222_);
v___x_3240_ = lean_nat_dec_le(v_stop_3225_, v___x_3239_);
if (v___x_3240_ == 0)
{
lean_dec(v_stop_3225_);
v___y_3232_ = v___x_3239_;
goto v___jp_3231_;
}
else
{
v___y_3232_ = v_stop_3225_;
goto v___jp_3231_;
}
v___jp_3231_:
{
uint8_t v___x_3233_; 
v___x_3233_ = lean_nat_dec_lt(v_start_3224_, v___y_3232_);
if (v___x_3233_ == 0)
{
lean_dec(v___y_3232_);
lean_dec_ref(v___f_3230_);
lean_dec_ref(v_as_3222_);
return v___x_3227_;
}
else
{
size_t v___x_3234_; size_t v___x_3235_; lean_object* v___x_3236_; uint8_t v___x_3237_; 
v___x_3234_ = lean_usize_of_nat(v_start_3224_);
v___x_3235_ = lean_usize_of_nat(v___y_3232_);
lean_dec(v___y_3232_);
v___x_3236_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3226_, v___f_3230_, v_as_3222_, v___x_3234_, v___x_3235_);
v___x_3237_ = lean_unbox(v___x_3236_);
lean_dec(v___x_3236_);
if (v___x_3237_ == 0)
{
return v___x_3233_;
}
else
{
uint8_t v___x_3238_; 
v___x_3238_ = 0;
return v___x_3238_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_all___redArg___boxed(lean_object* v_as_3241_, lean_object* v_p_3242_, lean_object* v_start_3243_, lean_object* v_stop_3244_){
_start:
{
uint8_t v_res_3245_; lean_object* v_r_3246_; 
v_res_3245_ = l_Array_all___redArg(v_as_3241_, v_p_3242_, v_start_3243_, v_stop_3244_);
lean_dec(v_start_3243_);
v_r_3246_ = lean_box(v_res_3245_);
return v_r_3246_;
}
}
LEAN_EXPORT uint8_t l_Array_all(lean_object* v_00_u03b1_3247_, lean_object* v_as_3248_, lean_object* v_p_3249_, lean_object* v_start_3250_, lean_object* v_stop_3251_){
_start:
{
lean_object* v___x_3252_; uint8_t v___x_3253_; 
v___x_3252_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3253_ = lean_nat_dec_lt(v_start_3250_, v_stop_3251_);
if (v___x_3253_ == 0)
{
uint8_t v___x_3254_; 
lean_dec(v_stop_3251_);
lean_dec_ref(v_p_3249_);
lean_dec_ref(v_as_3248_);
v___x_3254_ = 1;
return v___x_3254_;
}
else
{
lean_object* v___x_3255_; lean_object* v___f_3256_; lean_object* v___y_3258_; lean_object* v___x_3265_; uint8_t v___x_3266_; 
v___x_3255_ = lean_box(v___x_3253_);
v___f_3256_ = lean_alloc_closure((void*)(l_Array_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3256_, 0, v_p_3249_);
lean_closure_set(v___f_3256_, 1, v___x_3255_);
v___x_3265_ = lean_array_get_size(v_as_3248_);
v___x_3266_ = lean_nat_dec_le(v_stop_3251_, v___x_3265_);
if (v___x_3266_ == 0)
{
lean_dec(v_stop_3251_);
v___y_3258_ = v___x_3265_;
goto v___jp_3257_;
}
else
{
v___y_3258_ = v_stop_3251_;
goto v___jp_3257_;
}
v___jp_3257_:
{
uint8_t v___x_3259_; 
v___x_3259_ = lean_nat_dec_lt(v_start_3250_, v___y_3258_);
if (v___x_3259_ == 0)
{
lean_dec(v___y_3258_);
lean_dec_ref(v___f_3256_);
lean_dec_ref(v_as_3248_);
return v___x_3253_;
}
else
{
size_t v___x_3260_; size_t v___x_3261_; lean_object* v___x_3262_; uint8_t v___x_3263_; 
v___x_3260_ = lean_usize_of_nat(v_start_3250_);
v___x_3261_ = lean_usize_of_nat(v___y_3258_);
lean_dec(v___y_3258_);
v___x_3262_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3252_, v___f_3256_, v_as_3248_, v___x_3260_, v___x_3261_);
v___x_3263_ = lean_unbox(v___x_3262_);
lean_dec(v___x_3262_);
if (v___x_3263_ == 0)
{
return v___x_3259_;
}
else
{
uint8_t v___x_3264_; 
v___x_3264_ = 0;
return v___x_3264_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_all___boxed(lean_object* v_00_u03b1_3267_, lean_object* v_as_3268_, lean_object* v_p_3269_, lean_object* v_start_3270_, lean_object* v_stop_3271_){
_start:
{
uint8_t v_res_3272_; lean_object* v_r_3273_; 
v_res_3272_ = l_Array_all(v_00_u03b1_3267_, v_as_3268_, v_p_3269_, v_start_3270_, v_stop_3271_);
lean_dec(v_start_3270_);
v_r_3273_ = lean_box(v_res_3272_);
return v_r_3273_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___redArg___lam__0(lean_object* v_inst_3274_, lean_object* v_a_3275_, lean_object* v_x_3276_){
_start:
{
lean_object* v___x_3277_; uint8_t v___x_3278_; 
v___x_3277_ = lean_apply_2(v_inst_3274_, v_a_3275_, v_x_3276_);
v___x_3278_ = lean_unbox(v___x_3277_);
return v___x_3278_;
}
}
LEAN_EXPORT lean_object* l_Array_contains___redArg___lam__0___boxed(lean_object* v_inst_3279_, lean_object* v_a_3280_, lean_object* v_x_3281_){
_start:
{
uint8_t v_res_3282_; lean_object* v_r_3283_; 
v_res_3282_ = l_Array_contains___redArg___lam__0(v_inst_3279_, v_a_3280_, v_x_3281_);
v_r_3283_ = lean_box(v_res_3282_);
return v_r_3283_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___redArg(lean_object* v_inst_3284_, lean_object* v_as_3285_, lean_object* v_a_3286_){
_start:
{
lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; uint8_t v___x_3290_; 
v___x_3287_ = lean_unsigned_to_nat(0u);
v___x_3288_ = lean_array_get_size(v_as_3285_);
v___x_3289_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3290_ = lean_nat_dec_lt(v___x_3287_, v___x_3288_);
if (v___x_3290_ == 0)
{
lean_dec(v_a_3286_);
lean_dec_ref(v_as_3285_);
lean_dec_ref(v_inst_3284_);
return v___x_3290_;
}
else
{
if (v___x_3290_ == 0)
{
lean_dec(v_a_3286_);
lean_dec_ref(v_as_3285_);
lean_dec_ref(v_inst_3284_);
return v___x_3290_;
}
else
{
lean_object* v___f_3291_; size_t v___x_3292_; size_t v___x_3293_; lean_object* v___x_3294_; uint8_t v___x_3295_; 
v___f_3291_ = lean_alloc_closure((void*)(l_Array_contains___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3291_, 0, v_inst_3284_);
lean_closure_set(v___f_3291_, 1, v_a_3286_);
v___x_3292_ = ((size_t)0ULL);
v___x_3293_ = lean_usize_of_nat(v___x_3288_);
v___x_3294_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3289_, v___f_3291_, v_as_3285_, v___x_3292_, v___x_3293_);
v___x_3295_ = lean_unbox(v___x_3294_);
lean_dec(v___x_3294_);
return v___x_3295_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___redArg___boxed(lean_object* v_inst_3296_, lean_object* v_as_3297_, lean_object* v_a_3298_){
_start:
{
uint8_t v_res_3299_; lean_object* v_r_3300_; 
v_res_3299_ = l_Array_contains___redArg(v_inst_3296_, v_as_3297_, v_a_3298_);
v_r_3300_ = lean_box(v_res_3299_);
return v_r_3300_;
}
}
LEAN_EXPORT uint8_t l_Array_contains(lean_object* v_00_u03b1_3301_, lean_object* v_inst_3302_, lean_object* v_as_3303_, lean_object* v_a_3304_){
_start:
{
uint8_t v___x_3305_; 
v___x_3305_ = l_Array_contains___redArg(v_inst_3302_, v_as_3303_, v_a_3304_);
return v___x_3305_;
}
}
LEAN_EXPORT lean_object* l_Array_contains___boxed(lean_object* v_00_u03b1_3306_, lean_object* v_inst_3307_, lean_object* v_as_3308_, lean_object* v_a_3309_){
_start:
{
uint8_t v_res_3310_; lean_object* v_r_3311_; 
v_res_3310_ = l_Array_contains(v_00_u03b1_3306_, v_inst_3307_, v_as_3308_, v_a_3309_);
v_r_3311_ = lean_box(v_res_3310_);
return v_r_3311_;
}
}
LEAN_EXPORT uint8_t l_Array_elem___redArg(lean_object* v_inst_3312_, lean_object* v_a_3313_, lean_object* v_as_3314_){
_start:
{
uint8_t v___x_3315_; 
v___x_3315_ = l_Array_contains___redArg(v_inst_3312_, v_as_3314_, v_a_3313_);
return v___x_3315_;
}
}
LEAN_EXPORT lean_object* l_Array_elem___redArg___boxed(lean_object* v_inst_3316_, lean_object* v_a_3317_, lean_object* v_as_3318_){
_start:
{
uint8_t v_res_3319_; lean_object* v_r_3320_; 
v_res_3319_ = l_Array_elem___redArg(v_inst_3316_, v_a_3317_, v_as_3318_);
v_r_3320_ = lean_box(v_res_3319_);
return v_r_3320_;
}
}
LEAN_EXPORT uint8_t l_Array_elem(lean_object* v_00_u03b1_3321_, lean_object* v_inst_3322_, lean_object* v_a_3323_, lean_object* v_as_3324_){
_start:
{
uint8_t v___x_3325_; 
v___x_3325_ = l_Array_contains___redArg(v_inst_3322_, v_as_3324_, v_a_3323_);
return v___x_3325_;
}
}
LEAN_EXPORT lean_object* l_Array_elem___boxed(lean_object* v_00_u03b1_3326_, lean_object* v_inst_3327_, lean_object* v_a_3328_, lean_object* v_as_3329_){
_start:
{
uint8_t v_res_3330_; lean_object* v_r_3331_; 
v_res_3330_ = l_Array_elem(v_00_u03b1_3326_, v_inst_3327_, v_a_3328_, v_as_3329_);
v_r_3331_ = lean_box(v_res_3330_);
return v_r_3331_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(lean_object* v_as_3332_, size_t v_i_3333_, size_t v_stop_3334_, lean_object* v_b_3335_){
_start:
{
uint8_t v___x_3336_; 
v___x_3336_ = lean_usize_dec_eq(v_i_3333_, v_stop_3334_);
if (v___x_3336_ == 0)
{
size_t v___x_3337_; size_t v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; 
v___x_3337_ = ((size_t)1ULL);
v___x_3338_ = lean_usize_sub(v_i_3333_, v___x_3337_);
v___x_3339_ = lean_array_uget_borrowed(v_as_3332_, v___x_3338_);
lean_inc(v___x_3339_);
v___x_3340_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3340_, 0, v___x_3339_);
lean_ctor_set(v___x_3340_, 1, v_b_3335_);
v_i_3333_ = v___x_3338_;
v_b_3335_ = v___x_3340_;
goto _start;
}
else
{
return v_b_3335_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg___boxed(lean_object* v_as_3342_, lean_object* v_i_3343_, lean_object* v_stop_3344_, lean_object* v_b_3345_){
_start:
{
size_t v_i_boxed_3346_; size_t v_stop_boxed_3347_; lean_object* v_res_3348_; 
v_i_boxed_3346_ = lean_unbox_usize(v_i_3343_);
lean_dec(v_i_3343_);
v_stop_boxed_3347_ = lean_unbox_usize(v_stop_3344_);
lean_dec(v_stop_3344_);
v_res_3348_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3342_, v_i_boxed_3346_, v_stop_boxed_3347_, v_b_3345_);
lean_dec_ref(v_as_3342_);
return v_res_3348_;
}
}
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg(lean_object* v_as_3349_){
_start:
{
lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; uint8_t v___x_3353_; 
v___x_3350_ = lean_box(0);
v___x_3351_ = lean_array_get_size(v_as_3349_);
v___x_3352_ = lean_unsigned_to_nat(0u);
v___x_3353_ = lean_nat_dec_lt(v___x_3352_, v___x_3351_);
if (v___x_3353_ == 0)
{
return v___x_3350_;
}
else
{
size_t v___x_3354_; size_t v___x_3355_; lean_object* v___x_3356_; 
v___x_3354_ = lean_usize_of_nat(v___x_3351_);
v___x_3355_ = ((size_t)0ULL);
v___x_3356_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3349_, v___x_3354_, v___x_3355_, v___x_3350_);
return v___x_3356_;
}
}
}
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg___boxed(lean_object* v_as_3357_){
_start:
{
lean_object* v_res_3358_; 
v_res_3358_ = l_Array_toListImpl___redArg(v_as_3357_);
lean_dec_ref(v_as_3357_);
return v_res_3358_;
}
}
LEAN_EXPORT lean_object* lean_array_to_list_impl(lean_object* v_00_u03b1_3359_, lean_object* v_as_3360_){
_start:
{
lean_object* v___x_3361_; 
v___x_3361_ = l_Array_toListImpl___redArg(v_as_3360_);
lean_dec_ref(v_as_3360_);
return v___x_3361_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0(lean_object* v_00_u03b1_3362_, lean_object* v_as_3363_, size_t v_i_3364_, size_t v_stop_3365_, lean_object* v_b_3366_){
_start:
{
lean_object* v___x_3367_; 
v___x_3367_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3363_, v_i_3364_, v_stop_3365_, v_b_3366_);
return v___x_3367_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___boxed(lean_object* v_00_u03b1_3368_, lean_object* v_as_3369_, lean_object* v_i_3370_, lean_object* v_stop_3371_, lean_object* v_b_3372_){
_start:
{
size_t v_i_boxed_3373_; size_t v_stop_boxed_3374_; lean_object* v_res_3375_; 
v_i_boxed_3373_ = lean_unbox_usize(v_i_3370_);
lean_dec(v_i_3370_);
v_stop_boxed_3374_ = lean_unbox_usize(v_stop_3371_);
lean_dec(v_stop_3371_);
v_res_3375_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0(v_00_u03b1_3368_, v_as_3369_, v_i_boxed_3373_, v_stop_boxed_3374_, v_b_3372_);
lean_dec_ref(v_as_3369_);
return v_res_3375_;
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg___lam__0(lean_object* v_x1_3376_, lean_object* v_x2_3377_){
_start:
{
lean_object* v___x_3378_; 
v___x_3378_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3378_, 0, v_x1_3376_);
lean_ctor_set(v___x_3378_, 1, v_x2_3377_);
return v___x_3378_;
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg(lean_object* v_as_3380_, lean_object* v_l_3381_){
_start:
{
lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; uint8_t v___x_3385_; 
v___x_3382_ = lean_array_get_size(v_as_3380_);
v___x_3383_ = lean_unsigned_to_nat(0u);
v___x_3384_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3385_ = lean_nat_dec_lt(v___x_3383_, v___x_3382_);
if (v___x_3385_ == 0)
{
lean_dec_ref(v_as_3380_);
return v_l_3381_;
}
else
{
lean_object* v___f_3386_; size_t v___x_3387_; size_t v___x_3388_; lean_object* v___x_3389_; 
v___f_3386_ = ((lean_object*)(l_Array_toListAppend___redArg___closed__0));
v___x_3387_ = lean_usize_of_nat(v___x_3382_);
v___x_3388_ = ((size_t)0ULL);
v___x_3389_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_3384_, v___f_3386_, v_as_3380_, v___x_3387_, v___x_3388_, v_l_3381_);
return v___x_3389_;
}
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend(lean_object* v_00_u03b1_3390_, lean_object* v_as_3391_, lean_object* v_l_3392_){
_start:
{
lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; uint8_t v___x_3396_; 
v___x_3393_ = lean_array_get_size(v_as_3391_);
v___x_3394_ = lean_unsigned_to_nat(0u);
v___x_3395_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3396_ = lean_nat_dec_lt(v___x_3394_, v___x_3393_);
if (v___x_3396_ == 0)
{
lean_dec_ref(v_as_3391_);
return v_l_3392_;
}
else
{
lean_object* v___f_3397_; size_t v___x_3398_; size_t v___x_3399_; lean_object* v___x_3400_; 
v___f_3397_ = ((lean_object*)(l_Array_toListAppend___redArg___closed__0));
v___x_3398_ = lean_usize_of_nat(v___x_3393_);
v___x_3399_ = ((size_t)0ULL);
v___x_3400_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_3395_, v___f_3397_, v_as_3391_, v___x_3398_, v___x_3399_, v_l_3392_);
return v___x_3400_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(lean_object* v_as_3401_, size_t v_i_3402_, size_t v_stop_3403_, lean_object* v_b_3404_){
_start:
{
uint8_t v___x_3405_; 
v___x_3405_ = lean_usize_dec_eq(v_i_3402_, v_stop_3403_);
if (v___x_3405_ == 0)
{
lean_object* v___x_3406_; lean_object* v___x_3407_; size_t v___x_3408_; size_t v___x_3409_; 
v___x_3406_ = lean_array_uget_borrowed(v_as_3401_, v_i_3402_);
lean_inc(v___x_3406_);
v___x_3407_ = lean_array_push(v_b_3404_, v___x_3406_);
v___x_3408_ = ((size_t)1ULL);
v___x_3409_ = lean_usize_add(v_i_3402_, v___x_3408_);
v_i_3402_ = v___x_3409_;
v_b_3404_ = v___x_3407_;
goto _start;
}
else
{
return v_b_3404_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg___boxed(lean_object* v_as_3411_, lean_object* v_i_3412_, lean_object* v_stop_3413_, lean_object* v_b_3414_){
_start:
{
size_t v_i_boxed_3415_; size_t v_stop_boxed_3416_; lean_object* v_res_3417_; 
v_i_boxed_3415_ = lean_unbox_usize(v_i_3412_);
lean_dec(v_i_3412_);
v_stop_boxed_3416_ = lean_unbox_usize(v_stop_3413_);
lean_dec(v_stop_3413_);
v_res_3417_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_as_3411_, v_i_boxed_3415_, v_stop_boxed_3416_, v_b_3414_);
lean_dec_ref(v_as_3411_);
return v_res_3417_;
}
}
LEAN_EXPORT lean_object* l_Array_append___redArg(lean_object* v_as_3418_, lean_object* v_bs_3419_){
_start:
{
lean_object* v___x_3420_; lean_object* v___x_3421_; uint8_t v___x_3422_; 
v___x_3420_ = lean_unsigned_to_nat(0u);
v___x_3421_ = lean_array_get_size(v_bs_3419_);
v___x_3422_ = lean_nat_dec_lt(v___x_3420_, v___x_3421_);
if (v___x_3422_ == 0)
{
return v_as_3418_;
}
else
{
size_t v___x_3423_; size_t v___x_3424_; lean_object* v___x_3425_; 
v___x_3423_ = ((size_t)0ULL);
v___x_3424_ = lean_usize_of_nat(v___x_3421_);
v___x_3425_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_bs_3419_, v___x_3423_, v___x_3424_, v_as_3418_);
return v___x_3425_;
}
}
}
LEAN_EXPORT lean_object* l_Array_append___redArg___boxed(lean_object* v_as_3426_, lean_object* v_bs_3427_){
_start:
{
lean_object* v_res_3428_; 
v_res_3428_ = l_Array_append___redArg(v_as_3426_, v_bs_3427_);
lean_dec_ref(v_bs_3427_);
return v_res_3428_;
}
}
LEAN_EXPORT lean_object* l_Array_append(lean_object* v_00_u03b1_3429_, lean_object* v_as_3430_, lean_object* v_bs_3431_){
_start:
{
lean_object* v___x_3432_; 
v___x_3432_ = l_Array_append___redArg(v_as_3430_, v_bs_3431_);
return v___x_3432_;
}
}
LEAN_EXPORT lean_object* l_Array_append___boxed(lean_object* v_00_u03b1_3433_, lean_object* v_as_3434_, lean_object* v_bs_3435_){
_start:
{
lean_object* v_res_3436_; 
v_res_3436_ = l_Array_append(v_00_u03b1_3433_, v_as_3434_, v_bs_3435_);
lean_dec_ref(v_bs_3435_);
return v_res_3436_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0(lean_object* v_00_u03b1_3437_, lean_object* v_as_3438_, size_t v_i_3439_, size_t v_stop_3440_, lean_object* v_b_3441_){
_start:
{
lean_object* v___x_3442_; 
v___x_3442_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_as_3438_, v_i_3439_, v_stop_3440_, v_b_3441_);
return v___x_3442_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___boxed(lean_object* v_00_u03b1_3443_, lean_object* v_as_3444_, lean_object* v_i_3445_, lean_object* v_stop_3446_, lean_object* v_b_3447_){
_start:
{
size_t v_i_boxed_3448_; size_t v_stop_boxed_3449_; lean_object* v_res_3450_; 
v_i_boxed_3448_ = lean_unbox_usize(v_i_3445_);
lean_dec(v_i_3445_);
v_stop_boxed_3449_ = lean_unbox_usize(v_stop_3446_);
lean_dec(v_stop_3446_);
v_res_3450_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0(v_00_u03b1_3443_, v_as_3444_, v_i_boxed_3448_, v_stop_boxed_3449_, v_b_3447_);
lean_dec_ref(v_as_3444_);
return v_res_3450_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend___redArg(){
_start:
{
lean_object* v___x_3453_; 
v___x_3453_ = ((lean_object*)(l_Array_instAppend___redArg___closed__0));
return v___x_3453_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend___redArg___boxed(lean_object* v___dummy_3454_){
_start:
{
lean_object* v_res_3455_; 
v_res_3455_ = l_Array_instAppend___redArg();
return v_res_3455_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend(lean_object* v_00_u03b1_3456_){
_start:
{
lean_object* v___x_3457_; 
v___x_3457_ = ((lean_object*)(l_Array_instAppend___redArg___closed__0));
return v___x_3457_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object* v_x_3458_, lean_object* v_x_3459_){
_start:
{
if (lean_obj_tag(v_x_3459_) == 0)
{
return v_x_3458_;
}
else
{
lean_object* v_head_3460_; lean_object* v_tail_3461_; lean_object* v___x_3462_; 
v_head_3460_ = lean_ctor_get(v_x_3459_, 0);
lean_inc(v_head_3460_);
v_tail_3461_ = lean_ctor_get(v_x_3459_, 1);
lean_inc(v_tail_3461_);
lean_dec_ref_known(v_x_3459_, 2);
v___x_3462_ = lean_array_push(v_x_3458_, v_head_3460_);
v_x_3458_ = v___x_3462_;
v_x_3459_ = v_tail_3461_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_appendList___redArg(lean_object* v_as_3464_, lean_object* v_bs_3465_){
_start:
{
lean_object* v___x_3466_; 
v___x_3466_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_as_3464_, v_bs_3465_);
return v___x_3466_;
}
}
LEAN_EXPORT lean_object* l_Array_appendList(lean_object* v_00_u03b1_3467_, lean_object* v_as_3468_, lean_object* v_bs_3469_){
_start:
{
lean_object* v___x_3470_; 
v___x_3470_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_as_3468_, v_bs_3469_);
return v___x_3470_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0(lean_object* v_00_u03b1_3471_, lean_object* v_x_3472_, lean_object* v_x_3473_){
_start:
{
lean_object* v___x_3474_; 
v___x_3474_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_x_3472_, v_x_3473_);
return v___x_3474_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg(){
_start:
{
lean_object* v___x_3477_; 
v___x_3477_ = ((lean_object*)(l_Array_instHAppendList___redArg___closed__0));
return v___x_3477_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg___boxed(lean_object* v___dummy_3478_){
_start:
{
lean_object* v_res_3479_; 
v_res_3479_ = l_Array_instHAppendList___redArg();
return v_res_3479_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList(lean_object* v_00_u03b1_3480_){
_start:
{
lean_object* v___x_3481_; 
v___x_3481_ = ((lean_object*)(l_Array_instHAppendList___redArg___closed__0));
return v___x_3481_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0(lean_object* v_bs_3482_, lean_object* v_toPure_3483_, lean_object* v_____do__lift_3484_){
_start:
{
lean_object* v___x_3485_; lean_object* v___x_3486_; 
v___x_3485_ = l_Array_append___redArg(v_bs_3482_, v_____do__lift_3484_);
v___x_3486_ = lean_apply_2(v_toPure_3483_, lean_box(0), v___x_3485_);
return v___x_3486_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0___boxed(lean_object* v_bs_3487_, lean_object* v_toPure_3488_, lean_object* v_____do__lift_3489_){
_start:
{
lean_object* v_res_3490_; 
v_res_3490_ = l_Array_flatMapM___redArg___lam__0(v_bs_3487_, v_toPure_3488_, v_____do__lift_3489_);
lean_dec_ref(v_____do__lift_3489_);
return v_res_3490_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__1(lean_object* v_toPure_3491_, lean_object* v_f_3492_, lean_object* v_toBind_3493_, lean_object* v_bs_3494_, lean_object* v_a_3495_){
_start:
{
lean_object* v___f_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; 
v___f_3496_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3496_, 0, v_bs_3494_);
lean_closure_set(v___f_3496_, 1, v_toPure_3491_);
v___x_3497_ = lean_apply_1(v_f_3492_, v_a_3495_);
v___x_3498_ = lean_apply_4(v_toBind_3493_, lean_box(0), lean_box(0), v___x_3497_, v___f_3496_);
return v___x_3498_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg(lean_object* v_inst_3499_, lean_object* v_f_3500_, lean_object* v_as_3501_){
_start:
{
lean_object* v_toApplicative_3502_; lean_object* v_toBind_3503_; lean_object* v_toPure_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; uint8_t v___x_3508_; 
v_toApplicative_3502_ = lean_ctor_get(v_inst_3499_, 0);
v_toBind_3503_ = lean_ctor_get(v_inst_3499_, 1);
v_toPure_3504_ = lean_ctor_get(v_toApplicative_3502_, 1);
v___x_3505_ = lean_unsigned_to_nat(0u);
v___x_3506_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3507_ = lean_array_get_size(v_as_3501_);
v___x_3508_ = lean_nat_dec_lt(v___x_3505_, v___x_3507_);
if (v___x_3508_ == 0)
{
lean_object* v___x_3509_; 
lean_inc(v_toPure_3504_);
lean_dec_ref(v_as_3501_);
lean_dec(v_f_3500_);
lean_dec_ref(v_inst_3499_);
v___x_3509_ = lean_apply_2(v_toPure_3504_, lean_box(0), v___x_3506_);
return v___x_3509_;
}
else
{
lean_object* v___f_3510_; size_t v___x_3511_; size_t v___x_3512_; lean_object* v___x_3513_; 
lean_inc(v_toBind_3503_);
lean_inc(v_toPure_3504_);
v___f_3510_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3510_, 0, v_toPure_3504_);
lean_closure_set(v___f_3510_, 1, v_f_3500_);
lean_closure_set(v___f_3510_, 2, v_toBind_3503_);
v___x_3511_ = ((size_t)0ULL);
v___x_3512_ = lean_usize_of_nat(v___x_3507_);
v___x_3513_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3499_, v___f_3510_, v_as_3501_, v___x_3511_, v___x_3512_, v___x_3506_);
return v___x_3513_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM(lean_object* v_00_u03b1_3514_, lean_object* v_m_3515_, lean_object* v_00_u03b2_3516_, lean_object* v_inst_3517_, lean_object* v_f_3518_, lean_object* v_as_3519_){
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
LEAN_EXPORT lean_object* l_Array_flatMap___redArg___lam__0(lean_object* v_f_3532_, lean_object* v_x1_3533_, lean_object* v_x2_3534_){
_start:
{
lean_object* v___x_3535_; lean_object* v___x_3536_; 
v___x_3535_ = lean_apply_1(v_f_3532_, v_x2_3534_);
v___x_3536_ = l_Array_append___redArg(v_x1_3533_, v___x_3535_);
lean_dec_ref(v___x_3535_);
return v___x_3536_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMap___redArg(lean_object* v_f_3537_, lean_object* v_as_3538_){
_start:
{
lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; uint8_t v___x_3543_; 
v___x_3539_ = lean_unsigned_to_nat(0u);
v___x_3540_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3541_ = lean_array_get_size(v_as_3538_);
v___x_3542_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3543_ = lean_nat_dec_lt(v___x_3539_, v___x_3541_);
if (v___x_3543_ == 0)
{
lean_dec_ref(v_as_3538_);
lean_dec_ref(v_f_3537_);
return v___x_3540_;
}
else
{
lean_object* v___f_3544_; size_t v___x_3545_; size_t v___x_3546_; lean_object* v___x_3547_; 
v___f_3544_ = lean_alloc_closure((void*)(l_Array_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3544_, 0, v_f_3537_);
v___x_3545_ = ((size_t)0ULL);
v___x_3546_ = lean_usize_of_nat(v___x_3541_);
v___x_3547_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3542_, v___f_3544_, v_as_3538_, v___x_3545_, v___x_3546_, v___x_3540_);
return v___x_3547_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMap(lean_object* v_00_u03b1_3548_, lean_object* v_00_u03b2_3549_, lean_object* v_f_3550_, lean_object* v_as_3551_){
_start:
{
lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; uint8_t v___x_3556_; 
v___x_3552_ = lean_unsigned_to_nat(0u);
v___x_3553_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3554_ = lean_array_get_size(v_as_3551_);
v___x_3555_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3556_ = lean_nat_dec_lt(v___x_3552_, v___x_3554_);
if (v___x_3556_ == 0)
{
lean_dec_ref(v_as_3551_);
lean_dec_ref(v_f_3550_);
return v___x_3553_;
}
else
{
lean_object* v___f_3557_; size_t v___x_3558_; size_t v___x_3559_; lean_object* v___x_3560_; 
v___f_3557_ = lean_alloc_closure((void*)(l_Array_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3557_, 0, v_f_3550_);
v___x_3558_ = ((size_t)0ULL);
v___x_3559_ = lean_usize_of_nat(v___x_3554_);
v___x_3560_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3555_, v___f_3557_, v_as_3551_, v___x_3558_, v___x_3559_, v___x_3553_);
return v___x_3560_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatten___redArg(lean_object* v_xss_3562_){
_start:
{
lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; uint8_t v___x_3567_; 
v___x_3563_ = lean_unsigned_to_nat(0u);
v___x_3564_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3565_ = lean_array_get_size(v_xss_3562_);
v___x_3566_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3567_ = lean_nat_dec_lt(v___x_3563_, v___x_3565_);
if (v___x_3567_ == 0)
{
lean_dec_ref(v_xss_3562_);
return v___x_3564_;
}
else
{
lean_object* v___f_3568_; size_t v___x_3569_; size_t v___x_3570_; lean_object* v___x_3571_; 
v___f_3568_ = ((lean_object*)(l_Array_flatten___redArg___closed__0));
v___x_3569_ = ((size_t)0ULL);
v___x_3570_ = lean_usize_of_nat(v___x_3565_);
v___x_3571_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3566_, v___f_3568_, v_xss_3562_, v___x_3569_, v___x_3570_, v___x_3564_);
return v___x_3571_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatten(lean_object* v_00_u03b1_3572_, lean_object* v_xss_3573_){
_start:
{
lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; uint8_t v___x_3578_; 
v___x_3574_ = lean_unsigned_to_nat(0u);
v___x_3575_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3576_ = lean_array_get_size(v_xss_3573_);
v___x_3577_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3578_ = lean_nat_dec_lt(v___x_3574_, v___x_3576_);
if (v___x_3578_ == 0)
{
lean_dec_ref(v_xss_3573_);
return v___x_3575_;
}
else
{
lean_object* v___f_3579_; size_t v___x_3580_; size_t v___x_3581_; lean_object* v___x_3582_; 
v___f_3579_ = ((lean_object*)(l_Array_flatten___redArg___closed__0));
v___x_3580_ = ((size_t)0ULL);
v___x_3581_ = lean_usize_of_nat(v___x_3576_);
v___x_3582_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3577_, v___f_3579_, v_xss_3573_, v___x_3580_, v___x_3581_, v___x_3575_);
return v___x_3582_;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse_loop___redArg(lean_object* v_as_3583_, lean_object* v_i_3584_, lean_object* v_j_3585_){
_start:
{
uint8_t v___x_3586_; 
v___x_3586_ = lean_nat_dec_lt(v_i_3584_, v_j_3585_);
if (v___x_3586_ == 0)
{
lean_dec(v_j_3585_);
lean_dec(v_i_3584_);
return v_as_3583_;
}
else
{
lean_object* v_as_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; 
v_as_3587_ = lean_array_fswap(v_as_3583_, v_i_3584_, v_j_3585_);
v___x_3588_ = lean_unsigned_to_nat(1u);
v___x_3589_ = lean_nat_add(v_i_3584_, v___x_3588_);
lean_dec(v_i_3584_);
v___x_3590_ = lean_nat_sub(v_j_3585_, v___x_3588_);
lean_dec(v_j_3585_);
v_as_3583_ = v_as_3587_;
v_i_3584_ = v___x_3589_;
v_j_3585_ = v___x_3590_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse_loop(lean_object* v_00_u03b1_3592_, lean_object* v_as_3593_, lean_object* v_i_3594_, lean_object* v_j_3595_){
_start:
{
lean_object* v___x_3596_; 
v___x_3596_ = l_Array_reverse_loop___redArg(v_as_3593_, v_i_3594_, v_j_3595_);
return v___x_3596_;
}
}
LEAN_EXPORT lean_object* l_Array_reverse___redArg(lean_object* v_as_3597_){
_start:
{
lean_object* v___x_3598_; lean_object* v___x_3599_; uint8_t v___x_3600_; 
v___x_3598_ = lean_array_get_size(v_as_3597_);
v___x_3599_ = lean_unsigned_to_nat(1u);
v___x_3600_ = lean_nat_dec_le(v___x_3598_, v___x_3599_);
if (v___x_3600_ == 0)
{
lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; 
v___x_3601_ = lean_unsigned_to_nat(0u);
v___x_3602_ = lean_nat_sub(v___x_3598_, v___x_3599_);
v___x_3603_ = l_Array_reverse_loop___redArg(v_as_3597_, v___x_3601_, v___x_3602_);
return v___x_3603_;
}
else
{
return v_as_3597_;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse(lean_object* v_00_u03b1_3604_, lean_object* v_as_3605_){
_start:
{
lean_object* v___x_3606_; 
v___x_3606_ = l_Array_reverse___redArg(v_as_3605_);
return v___x_3606_;
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg___lam__0(lean_object* v_p_3607_, lean_object* v_x1_3608_, lean_object* v_x2_3609_){
_start:
{
lean_object* v___x_3610_; uint8_t v___x_3611_; 
lean_inc(v_x2_3609_);
v___x_3610_ = lean_apply_1(v_p_3607_, v_x2_3609_);
v___x_3611_ = lean_unbox(v___x_3610_);
if (v___x_3611_ == 0)
{
lean_dec(v_x2_3609_);
return v_x1_3608_;
}
else
{
lean_object* v___x_3612_; 
v___x_3612_ = lean_array_push(v_x1_3608_, v_x2_3609_);
return v___x_3612_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg(lean_object* v_p_3615_, lean_object* v_as_3616_, lean_object* v_start_3617_, lean_object* v_stop_3618_){
_start:
{
lean_object* v___x_3619_; lean_object* v___x_3620_; uint8_t v___x_3621_; 
v___x_3619_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3620_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3621_ = lean_nat_dec_lt(v_start_3617_, v_stop_3618_);
if (v___x_3621_ == 0)
{
lean_dec_ref(v_as_3616_);
lean_dec_ref(v_p_3615_);
return v___x_3619_;
}
else
{
lean_object* v___f_3622_; lean_object* v___x_3623_; uint8_t v___x_3624_; 
v___f_3622_ = lean_alloc_closure((void*)(l_Array_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3622_, 0, v_p_3615_);
v___x_3623_ = lean_array_get_size(v_as_3616_);
v___x_3624_ = lean_nat_dec_le(v_stop_3618_, v___x_3623_);
if (v___x_3624_ == 0)
{
uint8_t v___x_3625_; 
v___x_3625_ = lean_nat_dec_lt(v_start_3617_, v___x_3623_);
if (v___x_3625_ == 0)
{
lean_dec_ref(v___f_3622_);
lean_dec_ref(v_as_3616_);
return v___x_3619_;
}
else
{
size_t v___x_3626_; size_t v___x_3627_; lean_object* v___x_3628_; 
v___x_3626_ = lean_usize_of_nat(v_start_3617_);
v___x_3627_ = lean_usize_of_nat(v___x_3623_);
v___x_3628_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3620_, v___f_3622_, v_as_3616_, v___x_3626_, v___x_3627_, v___x_3619_);
return v___x_3628_;
}
}
else
{
size_t v___x_3629_; size_t v___x_3630_; lean_object* v___x_3631_; 
v___x_3629_ = lean_usize_of_nat(v_start_3617_);
v___x_3630_ = lean_usize_of_nat(v_stop_3618_);
v___x_3631_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3620_, v___f_3622_, v_as_3616_, v___x_3629_, v___x_3630_, v___x_3619_);
return v___x_3631_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg___boxed(lean_object* v_p_3632_, lean_object* v_as_3633_, lean_object* v_start_3634_, lean_object* v_stop_3635_){
_start:
{
lean_object* v_res_3636_; 
v_res_3636_ = l_Array_filter___redArg(v_p_3632_, v_as_3633_, v_start_3634_, v_stop_3635_);
lean_dec(v_stop_3635_);
lean_dec(v_start_3634_);
return v_res_3636_;
}
}
LEAN_EXPORT lean_object* l_Array_filter(lean_object* v_00_u03b1_3637_, lean_object* v_p_3638_, lean_object* v_as_3639_, lean_object* v_start_3640_, lean_object* v_stop_3641_){
_start:
{
lean_object* v___x_3642_; lean_object* v___x_3643_; uint8_t v___x_3644_; 
v___x_3642_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3643_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3644_ = lean_nat_dec_lt(v_start_3640_, v_stop_3641_);
if (v___x_3644_ == 0)
{
lean_dec_ref(v_as_3639_);
lean_dec_ref(v_p_3638_);
return v___x_3642_;
}
else
{
lean_object* v___f_3645_; lean_object* v___x_3646_; uint8_t v___x_3647_; 
v___f_3645_ = lean_alloc_closure((void*)(l_Array_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3645_, 0, v_p_3638_);
v___x_3646_ = lean_array_get_size(v_as_3639_);
v___x_3647_ = lean_nat_dec_le(v_stop_3641_, v___x_3646_);
if (v___x_3647_ == 0)
{
uint8_t v___x_3648_; 
v___x_3648_ = lean_nat_dec_lt(v_start_3640_, v___x_3646_);
if (v___x_3648_ == 0)
{
lean_dec_ref(v___f_3645_);
lean_dec_ref(v_as_3639_);
return v___x_3642_;
}
else
{
size_t v___x_3649_; size_t v___x_3650_; lean_object* v___x_3651_; 
v___x_3649_ = lean_usize_of_nat(v_start_3640_);
v___x_3650_ = lean_usize_of_nat(v___x_3646_);
v___x_3651_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3643_, v___f_3645_, v_as_3639_, v___x_3649_, v___x_3650_, v___x_3642_);
return v___x_3651_;
}
}
else
{
size_t v___x_3652_; size_t v___x_3653_; lean_object* v___x_3654_; 
v___x_3652_ = lean_usize_of_nat(v_start_3640_);
v___x_3653_ = lean_usize_of_nat(v_stop_3641_);
v___x_3654_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3643_, v___f_3645_, v_as_3639_, v___x_3652_, v___x_3653_, v___x_3642_);
return v___x_3654_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___boxed(lean_object* v_00_u03b1_3655_, lean_object* v_p_3656_, lean_object* v_as_3657_, lean_object* v_start_3658_, lean_object* v_stop_3659_){
_start:
{
lean_object* v_res_3660_; 
v_res_3660_ = l_Array_filter(v_00_u03b1_3655_, v_p_3656_, v_as_3657_, v_start_3658_, v_stop_3659_);
lean_dec(v_stop_3659_);
lean_dec(v_start_3658_);
return v_res_3660_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0(lean_object* v_toPure_3661_, lean_object* v_acc_3662_, lean_object* v_a_3663_, uint8_t v_____do__lift_3664_){
_start:
{
if (v_____do__lift_3664_ == 0)
{
lean_object* v___x_3665_; 
lean_dec(v_a_3663_);
v___x_3665_ = lean_apply_2(v_toPure_3661_, lean_box(0), v_acc_3662_);
return v___x_3665_;
}
else
{
lean_object* v___x_3666_; lean_object* v___x_3667_; 
v___x_3666_ = lean_array_push(v_acc_3662_, v_a_3663_);
v___x_3667_ = lean_apply_2(v_toPure_3661_, lean_box(0), v___x_3666_);
return v___x_3667_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0___boxed(lean_object* v_toPure_3668_, lean_object* v_acc_3669_, lean_object* v_a_3670_, lean_object* v_____do__lift_3671_){
_start:
{
uint8_t v_____do__lift_91__boxed_3672_; lean_object* v_res_3673_; 
v_____do__lift_91__boxed_3672_ = lean_unbox(v_____do__lift_3671_);
v_res_3673_ = l_Array_filterM___redArg___lam__0(v_toPure_3668_, v_acc_3669_, v_a_3670_, v_____do__lift_91__boxed_3672_);
return v_res_3673_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__1(lean_object* v_toPure_3674_, lean_object* v_p_3675_, lean_object* v_toBind_3676_, lean_object* v_acc_3677_, lean_object* v_a_3678_){
_start:
{
lean_object* v___f_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; 
lean_inc(v_a_3678_);
v___f_3679_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3679_, 0, v_toPure_3674_);
lean_closure_set(v___f_3679_, 1, v_acc_3677_);
lean_closure_set(v___f_3679_, 2, v_a_3678_);
v___x_3680_ = lean_apply_1(v_p_3675_, v_a_3678_);
v___x_3681_ = lean_apply_4(v_toBind_3676_, lean_box(0), lean_box(0), v___x_3680_, v___f_3679_);
return v___x_3681_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg(lean_object* v_inst_3682_, lean_object* v_p_3683_, lean_object* v_as_3684_, lean_object* v_start_3685_, lean_object* v_stop_3686_){
_start:
{
lean_object* v_toApplicative_3687_; lean_object* v_toBind_3688_; lean_object* v_toPure_3689_; lean_object* v___x_3690_; uint8_t v___x_3691_; 
v_toApplicative_3687_ = lean_ctor_get(v_inst_3682_, 0);
v_toBind_3688_ = lean_ctor_get(v_inst_3682_, 1);
v_toPure_3689_ = lean_ctor_get(v_toApplicative_3687_, 1);
v___x_3690_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3691_ = lean_nat_dec_lt(v_start_3685_, v_stop_3686_);
if (v___x_3691_ == 0)
{
lean_object* v___x_3692_; 
lean_inc(v_toPure_3689_);
lean_dec_ref(v_as_3684_);
lean_dec(v_p_3683_);
lean_dec_ref(v_inst_3682_);
v___x_3692_ = lean_apply_2(v_toPure_3689_, lean_box(0), v___x_3690_);
return v___x_3692_;
}
else
{
lean_object* v___f_3693_; lean_object* v___x_3694_; uint8_t v___x_3695_; 
lean_inc(v_toBind_3688_);
lean_inc(v_toPure_3689_);
v___f_3693_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3693_, 0, v_toPure_3689_);
lean_closure_set(v___f_3693_, 1, v_p_3683_);
lean_closure_set(v___f_3693_, 2, v_toBind_3688_);
v___x_3694_ = lean_array_get_size(v_as_3684_);
v___x_3695_ = lean_nat_dec_le(v_stop_3686_, v___x_3694_);
if (v___x_3695_ == 0)
{
uint8_t v___x_3696_; 
v___x_3696_ = lean_nat_dec_lt(v_start_3685_, v___x_3694_);
if (v___x_3696_ == 0)
{
lean_object* v___x_3697_; 
lean_inc(v_toPure_3689_);
lean_dec_ref(v___f_3693_);
lean_dec_ref(v_as_3684_);
lean_dec_ref(v_inst_3682_);
v___x_3697_ = lean_apply_2(v_toPure_3689_, lean_box(0), v___x_3690_);
return v___x_3697_;
}
else
{
size_t v___x_3698_; size_t v___x_3699_; lean_object* v___x_3700_; 
v___x_3698_ = lean_usize_of_nat(v_start_3685_);
v___x_3699_ = lean_usize_of_nat(v___x_3694_);
v___x_3700_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3682_, v___f_3693_, v_as_3684_, v___x_3698_, v___x_3699_, v___x_3690_);
return v___x_3700_;
}
}
else
{
size_t v___x_3701_; size_t v___x_3702_; lean_object* v___x_3703_; 
v___x_3701_ = lean_usize_of_nat(v_start_3685_);
v___x_3702_ = lean_usize_of_nat(v_stop_3686_);
v___x_3703_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3682_, v___f_3693_, v_as_3684_, v___x_3701_, v___x_3702_, v___x_3690_);
return v___x_3703_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___boxed(lean_object* v_inst_3704_, lean_object* v_p_3705_, lean_object* v_as_3706_, lean_object* v_start_3707_, lean_object* v_stop_3708_){
_start:
{
lean_object* v_res_3709_; 
v_res_3709_ = l_Array_filterM___redArg(v_inst_3704_, v_p_3705_, v_as_3706_, v_start_3707_, v_stop_3708_);
lean_dec(v_stop_3708_);
lean_dec(v_start_3707_);
return v_res_3709_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM(lean_object* v_m_3710_, lean_object* v_00_u03b1_3711_, lean_object* v_inst_3712_, lean_object* v_p_3713_, lean_object* v_as_3714_, lean_object* v_start_3715_, lean_object* v_stop_3716_){
_start:
{
lean_object* v_toApplicative_3717_; lean_object* v_toBind_3718_; lean_object* v_toPure_3719_; lean_object* v___x_3720_; uint8_t v___x_3721_; 
v_toApplicative_3717_ = lean_ctor_get(v_inst_3712_, 0);
v_toBind_3718_ = lean_ctor_get(v_inst_3712_, 1);
v_toPure_3719_ = lean_ctor_get(v_toApplicative_3717_, 1);
v___x_3720_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3721_ = lean_nat_dec_lt(v_start_3715_, v_stop_3716_);
if (v___x_3721_ == 0)
{
lean_object* v___x_3722_; 
lean_inc(v_toPure_3719_);
lean_dec_ref(v_as_3714_);
lean_dec(v_p_3713_);
lean_dec_ref(v_inst_3712_);
v___x_3722_ = lean_apply_2(v_toPure_3719_, lean_box(0), v___x_3720_);
return v___x_3722_;
}
else
{
lean_object* v___f_3723_; lean_object* v___x_3724_; uint8_t v___x_3725_; 
lean_inc(v_toBind_3718_);
lean_inc(v_toPure_3719_);
v___f_3723_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3723_, 0, v_toPure_3719_);
lean_closure_set(v___f_3723_, 1, v_p_3713_);
lean_closure_set(v___f_3723_, 2, v_toBind_3718_);
v___x_3724_ = lean_array_get_size(v_as_3714_);
v___x_3725_ = lean_nat_dec_le(v_stop_3716_, v___x_3724_);
if (v___x_3725_ == 0)
{
uint8_t v___x_3726_; 
v___x_3726_ = lean_nat_dec_lt(v_start_3715_, v___x_3724_);
if (v___x_3726_ == 0)
{
lean_object* v___x_3727_; 
lean_inc(v_toPure_3719_);
lean_dec_ref(v___f_3723_);
lean_dec_ref(v_as_3714_);
lean_dec_ref(v_inst_3712_);
v___x_3727_ = lean_apply_2(v_toPure_3719_, lean_box(0), v___x_3720_);
return v___x_3727_;
}
else
{
size_t v___x_3728_; size_t v___x_3729_; lean_object* v___x_3730_; 
v___x_3728_ = lean_usize_of_nat(v_start_3715_);
v___x_3729_ = lean_usize_of_nat(v___x_3724_);
v___x_3730_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3712_, v___f_3723_, v_as_3714_, v___x_3728_, v___x_3729_, v___x_3720_);
return v___x_3730_;
}
}
else
{
size_t v___x_3731_; size_t v___x_3732_; lean_object* v___x_3733_; 
v___x_3731_ = lean_usize_of_nat(v_start_3715_);
v___x_3732_ = lean_usize_of_nat(v_stop_3716_);
v___x_3733_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3712_, v___f_3723_, v_as_3714_, v___x_3731_, v___x_3732_, v___x_3720_);
return v___x_3733_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___boxed(lean_object* v_m_3734_, lean_object* v_00_u03b1_3735_, lean_object* v_inst_3736_, lean_object* v_p_3737_, lean_object* v_as_3738_, lean_object* v_start_3739_, lean_object* v_stop_3740_){
_start:
{
lean_object* v_res_3741_; 
v_res_3741_ = l_Array_filterM(v_m_3734_, v_00_u03b1_3735_, v_inst_3736_, v_p_3737_, v_as_3738_, v_start_3739_, v_stop_3740_);
lean_dec(v_stop_3740_);
lean_dec(v_start_3739_);
return v_res_3741_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___lam__1(lean_object* v_toPure_3742_, lean_object* v_p_3743_, lean_object* v_toBind_3744_, lean_object* v_a_3745_, lean_object* v_acc_3746_){
_start:
{
lean_object* v___f_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; 
lean_inc(v_a_3745_);
v___f_3747_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3747_, 0, v_toPure_3742_);
lean_closure_set(v___f_3747_, 1, v_acc_3746_);
lean_closure_set(v___f_3747_, 2, v_a_3745_);
v___x_3748_ = lean_apply_1(v_p_3743_, v_a_3745_);
v___x_3749_ = lean_apply_4(v_toBind_3744_, lean_box(0), lean_box(0), v___x_3748_, v___f_3747_);
return v___x_3749_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg(lean_object* v_inst_3751_, lean_object* v_p_3752_, lean_object* v_as_3753_, lean_object* v_start_3754_, lean_object* v_stop_3755_){
_start:
{
lean_object* v_toApplicative_3756_; lean_object* v_toFunctor_3757_; lean_object* v_toBind_3758_; lean_object* v_toPure_3759_; lean_object* v_map_3760_; lean_object* v___f_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; uint8_t v___x_3765_; 
v_toApplicative_3756_ = lean_ctor_get(v_inst_3751_, 0);
v_toFunctor_3757_ = lean_ctor_get(v_toApplicative_3756_, 0);
v_toBind_3758_ = lean_ctor_get(v_inst_3751_, 1);
v_toPure_3759_ = lean_ctor_get(v_toApplicative_3756_, 1);
v_map_3760_ = lean_ctor_get(v_toFunctor_3757_, 0);
lean_inc(v_map_3760_);
lean_inc(v_toBind_3758_);
lean_inc(v_toPure_3759_);
v___f_3761_ = lean_alloc_closure((void*)(l_Array_filterRevM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3761_, 0, v_toPure_3759_);
lean_closure_set(v___f_3761_, 1, v_p_3752_);
lean_closure_set(v___f_3761_, 2, v_toBind_3758_);
v___x_3762_ = ((lean_object*)(l_Array_filterRevM___redArg___closed__0));
v___x_3763_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3764_ = lean_array_get_size(v_as_3753_);
v___x_3765_ = lean_nat_dec_le(v_start_3754_, v___x_3764_);
if (v___x_3765_ == 0)
{
uint8_t v___x_3766_; 
v___x_3766_ = lean_nat_dec_lt(v_stop_3755_, v___x_3764_);
if (v___x_3766_ == 0)
{
lean_object* v___x_3767_; lean_object* v___x_3768_; 
lean_inc(v_toPure_3759_);
lean_dec_ref(v___f_3761_);
lean_dec_ref(v_as_3753_);
lean_dec_ref(v_inst_3751_);
v___x_3767_ = lean_apply_2(v_toPure_3759_, lean_box(0), v___x_3763_);
v___x_3768_ = lean_apply_4(v_map_3760_, lean_box(0), lean_box(0), v___x_3762_, v___x_3767_);
return v___x_3768_;
}
else
{
size_t v___x_3769_; size_t v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; 
v___x_3769_ = lean_usize_of_nat(v___x_3764_);
v___x_3770_ = lean_usize_of_nat(v_stop_3755_);
v___x_3771_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3751_, v___f_3761_, v_as_3753_, v___x_3769_, v___x_3770_, v___x_3763_);
v___x_3772_ = lean_apply_4(v_map_3760_, lean_box(0), lean_box(0), v___x_3762_, v___x_3771_);
return v___x_3772_;
}
}
else
{
uint8_t v___x_3773_; 
v___x_3773_ = lean_nat_dec_lt(v_stop_3755_, v_start_3754_);
if (v___x_3773_ == 0)
{
lean_object* v___x_3774_; lean_object* v___x_3775_; 
lean_inc(v_toPure_3759_);
lean_dec_ref(v___f_3761_);
lean_dec_ref(v_as_3753_);
lean_dec_ref(v_inst_3751_);
v___x_3774_ = lean_apply_2(v_toPure_3759_, lean_box(0), v___x_3763_);
v___x_3775_ = lean_apply_4(v_map_3760_, lean_box(0), lean_box(0), v___x_3762_, v___x_3774_);
return v___x_3775_;
}
else
{
size_t v___x_3776_; size_t v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; 
v___x_3776_ = lean_usize_of_nat(v_start_3754_);
v___x_3777_ = lean_usize_of_nat(v_stop_3755_);
v___x_3778_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3751_, v___f_3761_, v_as_3753_, v___x_3776_, v___x_3777_, v___x_3763_);
v___x_3779_ = lean_apply_4(v_map_3760_, lean_box(0), lean_box(0), v___x_3762_, v___x_3778_);
return v___x_3779_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___boxed(lean_object* v_inst_3780_, lean_object* v_p_3781_, lean_object* v_as_3782_, lean_object* v_start_3783_, lean_object* v_stop_3784_){
_start:
{
lean_object* v_res_3785_; 
v_res_3785_ = l_Array_filterRevM___redArg(v_inst_3780_, v_p_3781_, v_as_3782_, v_start_3783_, v_stop_3784_);
lean_dec(v_stop_3784_);
lean_dec(v_start_3783_);
return v_res_3785_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM(lean_object* v_m_3786_, lean_object* v_00_u03b1_3787_, lean_object* v_inst_3788_, lean_object* v_p_3789_, lean_object* v_as_3790_, lean_object* v_start_3791_, lean_object* v_stop_3792_){
_start:
{
lean_object* v_toApplicative_3793_; lean_object* v_toFunctor_3794_; lean_object* v_toBind_3795_; lean_object* v_toPure_3796_; lean_object* v_map_3797_; lean_object* v___f_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; uint8_t v___x_3802_; 
v_toApplicative_3793_ = lean_ctor_get(v_inst_3788_, 0);
v_toFunctor_3794_ = lean_ctor_get(v_toApplicative_3793_, 0);
v_toBind_3795_ = lean_ctor_get(v_inst_3788_, 1);
v_toPure_3796_ = lean_ctor_get(v_toApplicative_3793_, 1);
v_map_3797_ = lean_ctor_get(v_toFunctor_3794_, 0);
lean_inc(v_map_3797_);
lean_inc(v_toBind_3795_);
lean_inc(v_toPure_3796_);
v___f_3798_ = lean_alloc_closure((void*)(l_Array_filterRevM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3798_, 0, v_toPure_3796_);
lean_closure_set(v___f_3798_, 1, v_p_3789_);
lean_closure_set(v___f_3798_, 2, v_toBind_3795_);
v___x_3799_ = ((lean_object*)(l_Array_filterRevM___redArg___closed__0));
v___x_3800_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3801_ = lean_array_get_size(v_as_3790_);
v___x_3802_ = lean_nat_dec_le(v_start_3791_, v___x_3801_);
if (v___x_3802_ == 0)
{
uint8_t v___x_3803_; 
v___x_3803_ = lean_nat_dec_lt(v_stop_3792_, v___x_3801_);
if (v___x_3803_ == 0)
{
lean_object* v___x_3804_; lean_object* v___x_3805_; 
lean_inc(v_toPure_3796_);
lean_dec_ref(v___f_3798_);
lean_dec_ref(v_as_3790_);
lean_dec_ref(v_inst_3788_);
v___x_3804_ = lean_apply_2(v_toPure_3796_, lean_box(0), v___x_3800_);
v___x_3805_ = lean_apply_4(v_map_3797_, lean_box(0), lean_box(0), v___x_3799_, v___x_3804_);
return v___x_3805_;
}
else
{
size_t v___x_3806_; size_t v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; 
v___x_3806_ = lean_usize_of_nat(v___x_3801_);
v___x_3807_ = lean_usize_of_nat(v_stop_3792_);
v___x_3808_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3788_, v___f_3798_, v_as_3790_, v___x_3806_, v___x_3807_, v___x_3800_);
v___x_3809_ = lean_apply_4(v_map_3797_, lean_box(0), lean_box(0), v___x_3799_, v___x_3808_);
return v___x_3809_;
}
}
else
{
uint8_t v___x_3810_; 
v___x_3810_ = lean_nat_dec_lt(v_stop_3792_, v_start_3791_);
if (v___x_3810_ == 0)
{
lean_object* v___x_3811_; lean_object* v___x_3812_; 
lean_inc(v_toPure_3796_);
lean_dec_ref(v___f_3798_);
lean_dec_ref(v_as_3790_);
lean_dec_ref(v_inst_3788_);
v___x_3811_ = lean_apply_2(v_toPure_3796_, lean_box(0), v___x_3800_);
v___x_3812_ = lean_apply_4(v_map_3797_, lean_box(0), lean_box(0), v___x_3799_, v___x_3811_);
return v___x_3812_;
}
else
{
size_t v___x_3813_; size_t v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; 
v___x_3813_ = lean_usize_of_nat(v_start_3791_);
v___x_3814_ = lean_usize_of_nat(v_stop_3792_);
v___x_3815_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3788_, v___f_3798_, v_as_3790_, v___x_3813_, v___x_3814_, v___x_3800_);
v___x_3816_ = lean_apply_4(v_map_3797_, lean_box(0), lean_box(0), v___x_3799_, v___x_3815_);
return v___x_3816_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___boxed(lean_object* v_m_3817_, lean_object* v_00_u03b1_3818_, lean_object* v_inst_3819_, lean_object* v_p_3820_, lean_object* v_as_3821_, lean_object* v_start_3822_, lean_object* v_stop_3823_){
_start:
{
lean_object* v_res_3824_; 
v_res_3824_ = l_Array_filterRevM(v_m_3817_, v_00_u03b1_3818_, v_inst_3819_, v_p_3820_, v_as_3821_, v_start_3822_, v_stop_3823_);
lean_dec(v_stop_3823_);
lean_dec(v_start_3822_);
return v_res_3824_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__0(lean_object* v_toPure_3825_, lean_object* v_bs_3826_, lean_object* v_____do__lift_3827_){
_start:
{
if (lean_obj_tag(v_____do__lift_3827_) == 0)
{
lean_object* v___x_3828_; 
v___x_3828_ = lean_apply_2(v_toPure_3825_, lean_box(0), v_bs_3826_);
return v___x_3828_;
}
else
{
lean_object* v_val_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; 
v_val_3829_ = lean_ctor_get(v_____do__lift_3827_, 0);
lean_inc(v_val_3829_);
lean_dec_ref_known(v_____do__lift_3827_, 1);
v___x_3830_ = lean_array_push(v_bs_3826_, v_val_3829_);
v___x_3831_ = lean_apply_2(v_toPure_3825_, lean_box(0), v___x_3830_);
return v___x_3831_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__1(lean_object* v_toPure_3832_, lean_object* v_f_3833_, lean_object* v_toBind_3834_, lean_object* v_bs_3835_, lean_object* v_a_3836_){
_start:
{
lean_object* v___f_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; 
v___f_3837_ = lean_alloc_closure((void*)(l_Array_filterMapM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3837_, 0, v_toPure_3832_);
lean_closure_set(v___f_3837_, 1, v_bs_3835_);
v___x_3838_ = lean_apply_1(v_f_3833_, v_a_3836_);
v___x_3839_ = lean_apply_4(v_toBind_3834_, lean_box(0), lean_box(0), v___x_3838_, v___f_3837_);
return v___x_3839_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg(lean_object* v_inst_3840_, lean_object* v_f_3841_, lean_object* v_as_3842_, lean_object* v_start_3843_, lean_object* v_stop_3844_){
_start:
{
lean_object* v_toApplicative_3845_; lean_object* v_toBind_3846_; lean_object* v_toPure_3847_; lean_object* v___x_3848_; uint8_t v___x_3849_; 
v_toApplicative_3845_ = lean_ctor_get(v_inst_3840_, 0);
v_toBind_3846_ = lean_ctor_get(v_inst_3840_, 1);
v_toPure_3847_ = lean_ctor_get(v_toApplicative_3845_, 1);
v___x_3848_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3849_ = lean_nat_dec_lt(v_start_3843_, v_stop_3844_);
if (v___x_3849_ == 0)
{
lean_object* v___x_3850_; 
lean_inc(v_toPure_3847_);
lean_dec_ref(v_as_3842_);
lean_dec(v_f_3841_);
lean_dec_ref(v_inst_3840_);
v___x_3850_ = lean_apply_2(v_toPure_3847_, lean_box(0), v___x_3848_);
return v___x_3850_;
}
else
{
lean_object* v___f_3851_; lean_object* v___x_3852_; uint8_t v___x_3853_; 
lean_inc(v_toBind_3846_);
lean_inc(v_toPure_3847_);
v___f_3851_ = lean_alloc_closure((void*)(l_Array_filterMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3851_, 0, v_toPure_3847_);
lean_closure_set(v___f_3851_, 1, v_f_3841_);
lean_closure_set(v___f_3851_, 2, v_toBind_3846_);
v___x_3852_ = lean_array_get_size(v_as_3842_);
v___x_3853_ = lean_nat_dec_le(v_stop_3844_, v___x_3852_);
if (v___x_3853_ == 0)
{
uint8_t v___x_3854_; 
v___x_3854_ = lean_nat_dec_lt(v_start_3843_, v___x_3852_);
if (v___x_3854_ == 0)
{
lean_object* v___x_3855_; 
lean_inc(v_toPure_3847_);
lean_dec_ref(v___f_3851_);
lean_dec_ref(v_as_3842_);
lean_dec_ref(v_inst_3840_);
v___x_3855_ = lean_apply_2(v_toPure_3847_, lean_box(0), v___x_3848_);
return v___x_3855_;
}
else
{
size_t v___x_3856_; size_t v___x_3857_; lean_object* v___x_3858_; 
v___x_3856_ = lean_usize_of_nat(v_start_3843_);
v___x_3857_ = lean_usize_of_nat(v___x_3852_);
v___x_3858_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3840_, v___f_3851_, v_as_3842_, v___x_3856_, v___x_3857_, v___x_3848_);
return v___x_3858_;
}
}
else
{
size_t v___x_3859_; size_t v___x_3860_; lean_object* v___x_3861_; 
v___x_3859_ = lean_usize_of_nat(v_start_3843_);
v___x_3860_ = lean_usize_of_nat(v_stop_3844_);
v___x_3861_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3840_, v___f_3851_, v_as_3842_, v___x_3859_, v___x_3860_, v___x_3848_);
return v___x_3861_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___boxed(lean_object* v_inst_3862_, lean_object* v_f_3863_, lean_object* v_as_3864_, lean_object* v_start_3865_, lean_object* v_stop_3866_){
_start:
{
lean_object* v_res_3867_; 
v_res_3867_ = l_Array_filterMapM___redArg(v_inst_3862_, v_f_3863_, v_as_3864_, v_start_3865_, v_stop_3866_);
lean_dec(v_stop_3866_);
lean_dec(v_start_3865_);
return v_res_3867_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM(lean_object* v_00_u03b1_3868_, lean_object* v_m_3869_, lean_object* v_00_u03b2_3870_, lean_object* v_inst_3871_, lean_object* v_f_3872_, lean_object* v_as_3873_, lean_object* v_start_3874_, lean_object* v_stop_3875_){
_start:
{
lean_object* v___x_3876_; 
v___x_3876_ = l_Array_filterMapM___redArg(v_inst_3871_, v_f_3872_, v_as_3873_, v_start_3874_, v_stop_3875_);
return v___x_3876_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___boxed(lean_object* v_00_u03b1_3877_, lean_object* v_m_3878_, lean_object* v_00_u03b2_3879_, lean_object* v_inst_3880_, lean_object* v_f_3881_, lean_object* v_as_3882_, lean_object* v_start_3883_, lean_object* v_stop_3884_){
_start:
{
lean_object* v_res_3885_; 
v_res_3885_ = l_Array_filterMapM(v_00_u03b1_3877_, v_m_3878_, v_00_u03b2_3879_, v_inst_3880_, v_f_3881_, v_as_3882_, v_start_3883_, v_stop_3884_);
lean_dec(v_stop_3884_);
lean_dec(v_start_3883_);
return v_res_3885_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___redArg(lean_object* v_f_3886_, lean_object* v_as_3887_, lean_object* v_start_3888_, lean_object* v_stop_3889_){
_start:
{
lean_object* v___f_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; 
v___f_3890_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3890_, 0, v_f_3886_);
v___x_3891_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3892_ = l_Array_filterMapM___redArg(v___x_3891_, v___f_3890_, v_as_3887_, v_start_3888_, v_stop_3889_);
return v___x_3892_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___redArg___boxed(lean_object* v_f_3893_, lean_object* v_as_3894_, lean_object* v_start_3895_, lean_object* v_stop_3896_){
_start:
{
lean_object* v_res_3897_; 
v_res_3897_ = l_Array_filterMap___redArg(v_f_3893_, v_as_3894_, v_start_3895_, v_stop_3896_);
lean_dec(v_stop_3896_);
lean_dec(v_start_3895_);
return v_res_3897_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap(lean_object* v_00_u03b1_3898_, lean_object* v_00_u03b2_3899_, lean_object* v_f_3900_, lean_object* v_as_3901_, lean_object* v_start_3902_, lean_object* v_stop_3903_){
_start:
{
lean_object* v___f_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; 
v___f_3904_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3904_, 0, v_f_3900_);
v___x_3905_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3906_ = l_Array_filterMapM___redArg(v___x_3905_, v___f_3904_, v_as_3901_, v_start_3902_, v_stop_3903_);
return v___x_3906_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___boxed(lean_object* v_00_u03b1_3907_, lean_object* v_00_u03b2_3908_, lean_object* v_f_3909_, lean_object* v_as_3910_, lean_object* v_start_3911_, lean_object* v_stop_3912_){
_start:
{
lean_object* v_res_3913_; 
v_res_3913_ = l_Array_filterMap(v_00_u03b1_3907_, v_00_u03b2_3908_, v_f_3909_, v_as_3910_, v_start_3911_, v_stop_3912_);
lean_dec(v_stop_3912_);
lean_dec(v_start_3911_);
return v_res_3913_;
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg___lam__0(lean_object* v_lt_3914_, lean_object* v_x1_3915_, lean_object* v_x2_3916_){
_start:
{
lean_object* v___x_3917_; uint8_t v___x_3918_; 
lean_inc(v_x2_3916_);
lean_inc(v_x1_3915_);
v___x_3917_ = lean_apply_2(v_lt_3914_, v_x1_3915_, v_x2_3916_);
v___x_3918_ = lean_unbox(v___x_3917_);
if (v___x_3918_ == 0)
{
lean_dec(v_x2_3916_);
return v_x1_3915_;
}
else
{
lean_dec(v_x1_3915_);
return v_x2_3916_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg(lean_object* v_as_3919_, lean_object* v_lt_3920_){
_start:
{
lean_object* v___x_3921_; lean_object* v___x_3922_; uint8_t v___x_3923_; 
v___x_3921_ = lean_unsigned_to_nat(0u);
v___x_3922_ = lean_array_get_size(v_as_3919_);
v___x_3923_ = lean_nat_dec_lt(v___x_3921_, v___x_3922_);
if (v___x_3923_ == 0)
{
lean_object* v___x_3924_; 
lean_dec_ref(v_lt_3920_);
lean_dec_ref(v_as_3919_);
v___x_3924_ = lean_box(0);
return v___x_3924_;
}
else
{
lean_object* v_a0_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; uint8_t v___x_3928_; 
v_a0_3925_ = lean_array_fget(v_as_3919_, v___x_3921_);
v___x_3926_ = lean_unsigned_to_nat(1u);
v___x_3927_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3928_ = lean_nat_dec_lt(v___x_3926_, v___x_3922_);
if (v___x_3928_ == 0)
{
lean_object* v___x_3929_; 
lean_dec_ref(v_lt_3920_);
lean_dec_ref(v_as_3919_);
v___x_3929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3929_, 0, v_a0_3925_);
return v___x_3929_;
}
else
{
lean_object* v___f_3930_; size_t v___x_3931_; size_t v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; 
v___f_3930_ = lean_alloc_closure((void*)(l_Array_getMax_x3f___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3930_, 0, v_lt_3920_);
v___x_3931_ = ((size_t)1ULL);
v___x_3932_ = lean_usize_of_nat(v___x_3922_);
v___x_3933_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3927_, v___f_3930_, v_as_3919_, v___x_3931_, v___x_3932_, v_a0_3925_);
v___x_3934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3934_, 0, v___x_3933_);
return v___x_3934_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f(lean_object* v_00_u03b1_3935_, lean_object* v_as_3936_, lean_object* v_lt_3937_){
_start:
{
lean_object* v___x_3938_; 
v___x_3938_ = l_Array_getMax_x3f___redArg(v_as_3936_, v_lt_3937_);
return v___x_3938_;
}
}
LEAN_EXPORT lean_object* l_Array_partition___redArg___lam__0(lean_object* v_p_3939_, lean_object* v_a_3940_, lean_object* v_x_3941_, lean_object* v___y_3942_){
_start:
{
lean_object* v_fst_3943_; lean_object* v_snd_3944_; lean_object* v___x_3946_; uint8_t v_isShared_3947_; uint8_t v_isSharedCheck_3960_; 
v_fst_3943_ = lean_ctor_get(v___y_3942_, 0);
v_snd_3944_ = lean_ctor_get(v___y_3942_, 1);
v_isSharedCheck_3960_ = !lean_is_exclusive(v___y_3942_);
if (v_isSharedCheck_3960_ == 0)
{
v___x_3946_ = v___y_3942_;
v_isShared_3947_ = v_isSharedCheck_3960_;
goto v_resetjp_3945_;
}
else
{
lean_inc(v_snd_3944_);
lean_inc(v_fst_3943_);
lean_dec(v___y_3942_);
v___x_3946_ = lean_box(0);
v_isShared_3947_ = v_isSharedCheck_3960_;
goto v_resetjp_3945_;
}
v_resetjp_3945_:
{
lean_object* v___x_3948_; uint8_t v___x_3949_; 
lean_inc(v_a_3940_);
v___x_3948_ = lean_apply_1(v_p_3939_, v_a_3940_);
v___x_3949_ = lean_unbox(v___x_3948_);
if (v___x_3949_ == 0)
{
lean_object* v___x_3950_; lean_object* v___x_3952_; 
v___x_3950_ = lean_array_push(v_snd_3944_, v_a_3940_);
if (v_isShared_3947_ == 0)
{
lean_ctor_set(v___x_3946_, 1, v___x_3950_);
v___x_3952_ = v___x_3946_;
goto v_reusejp_3951_;
}
else
{
lean_object* v_reuseFailAlloc_3954_; 
v_reuseFailAlloc_3954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3954_, 0, v_fst_3943_);
lean_ctor_set(v_reuseFailAlloc_3954_, 1, v___x_3950_);
v___x_3952_ = v_reuseFailAlloc_3954_;
goto v_reusejp_3951_;
}
v_reusejp_3951_:
{
lean_object* v___x_3953_; 
v___x_3953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3953_, 0, v___x_3952_);
return v___x_3953_;
}
}
else
{
lean_object* v___x_3955_; lean_object* v___x_3957_; 
v___x_3955_ = lean_array_push(v_fst_3943_, v_a_3940_);
if (v_isShared_3947_ == 0)
{
lean_ctor_set(v___x_3946_, 0, v___x_3955_);
v___x_3957_ = v___x_3946_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3959_; 
v_reuseFailAlloc_3959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3959_, 0, v___x_3955_);
lean_ctor_set(v_reuseFailAlloc_3959_, 1, v_snd_3944_);
v___x_3957_ = v_reuseFailAlloc_3959_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
lean_object* v___x_3958_; 
v___x_3958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3958_, 0, v___x_3957_);
return v___x_3958_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_partition___redArg(lean_object* v_p_3963_, lean_object* v_as_3964_){
_start:
{
lean_object* v___f_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; size_t v_sz_3968_; size_t v___x_3969_; lean_object* v___x_3970_; lean_object* v_fst_3971_; lean_object* v_snd_3972_; lean_object* v___x_3974_; uint8_t v_isShared_3975_; uint8_t v_isSharedCheck_3979_; 
v___f_3965_ = lean_alloc_closure((void*)(l_Array_partition___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3965_, 0, v_p_3963_);
v___x_3966_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3967_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v_sz_3968_ = lean_array_size(v_as_3964_);
v___x_3969_ = ((size_t)0ULL);
v___x_3970_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_3966_, v_as_3964_, v___f_3965_, v_sz_3968_, v___x_3969_, v___x_3967_);
v_fst_3971_ = lean_ctor_get(v___x_3970_, 0);
v_snd_3972_ = lean_ctor_get(v___x_3970_, 1);
v_isSharedCheck_3979_ = !lean_is_exclusive(v___x_3970_);
if (v_isSharedCheck_3979_ == 0)
{
v___x_3974_ = v___x_3970_;
v_isShared_3975_ = v_isSharedCheck_3979_;
goto v_resetjp_3973_;
}
else
{
lean_inc(v_snd_3972_);
lean_inc(v_fst_3971_);
lean_dec(v___x_3970_);
v___x_3974_ = lean_box(0);
v_isShared_3975_ = v_isSharedCheck_3979_;
goto v_resetjp_3973_;
}
v_resetjp_3973_:
{
lean_object* v___x_3977_; 
if (v_isShared_3975_ == 0)
{
v___x_3977_ = v___x_3974_;
goto v_reusejp_3976_;
}
else
{
lean_object* v_reuseFailAlloc_3978_; 
v_reuseFailAlloc_3978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3978_, 0, v_fst_3971_);
lean_ctor_set(v_reuseFailAlloc_3978_, 1, v_snd_3972_);
v___x_3977_ = v_reuseFailAlloc_3978_;
goto v_reusejp_3976_;
}
v_reusejp_3976_:
{
return v___x_3977_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_partition(lean_object* v_00_u03b1_3980_, lean_object* v_p_3981_, lean_object* v_as_3982_){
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
LEAN_EXPORT lean_object* l_Array_popWhile___redArg(lean_object* v_p_3998_, lean_object* v_as_3999_){
_start:
{
lean_object* v___x_4000_; lean_object* v___x_4001_; uint8_t v___x_4002_; 
v___x_4000_ = lean_unsigned_to_nat(0u);
v___x_4001_ = lean_array_get_size(v_as_3999_);
v___x_4002_ = lean_nat_dec_lt(v___x_4000_, v___x_4001_);
if (v___x_4002_ == 0)
{
lean_dec_ref(v_p_3998_);
return v_as_3999_;
}
else
{
lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; uint8_t v___x_4007_; 
v___x_4003_ = lean_unsigned_to_nat(1u);
v___x_4004_ = lean_nat_sub(v___x_4001_, v___x_4003_);
v___x_4005_ = lean_array_fget_borrowed(v_as_3999_, v___x_4004_);
lean_dec(v___x_4004_);
lean_inc_ref(v_p_3998_);
lean_inc(v___x_4005_);
v___x_4006_ = lean_apply_1(v_p_3998_, v___x_4005_);
v___x_4007_ = lean_unbox(v___x_4006_);
if (v___x_4007_ == 0)
{
lean_dec_ref(v_p_3998_);
return v_as_3999_;
}
else
{
lean_object* v___x_4008_; 
v___x_4008_ = lean_array_pop(v_as_3999_);
v_as_3999_ = v___x_4008_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_popWhile(lean_object* v_00_u03b1_4010_, lean_object* v_p_4011_, lean_object* v_as_4012_){
_start:
{
lean_object* v___x_4013_; 
v___x_4013_ = l_Array_popWhile___redArg(v_p_4011_, v_as_4012_);
return v___x_4013_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(lean_object* v_p_4014_, lean_object* v_as_4015_, lean_object* v_i_4016_, lean_object* v_acc_4017_){
_start:
{
lean_object* v___x_4018_; uint8_t v___x_4019_; 
v___x_4018_ = lean_array_get_size(v_as_4015_);
v___x_4019_ = lean_nat_dec_lt(v_i_4016_, v___x_4018_);
if (v___x_4019_ == 0)
{
lean_dec(v_i_4016_);
lean_dec_ref(v_p_4014_);
return v_acc_4017_;
}
else
{
lean_object* v_a_4020_; lean_object* v___x_4021_; uint8_t v___x_4022_; 
v_a_4020_ = lean_array_fget_borrowed(v_as_4015_, v_i_4016_);
lean_inc_ref(v_p_4014_);
lean_inc(v_a_4020_);
v___x_4021_ = lean_apply_1(v_p_4014_, v_a_4020_);
v___x_4022_ = lean_unbox(v___x_4021_);
if (v___x_4022_ == 0)
{
lean_dec(v_i_4016_);
lean_dec_ref(v_p_4014_);
return v_acc_4017_;
}
else
{
lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; 
v___x_4023_ = lean_unsigned_to_nat(1u);
v___x_4024_ = lean_nat_add(v_i_4016_, v___x_4023_);
lean_dec(v_i_4016_);
lean_inc(v_a_4020_);
v___x_4025_ = lean_array_push(v_acc_4017_, v_a_4020_);
v_i_4016_ = v___x_4024_;
v_acc_4017_ = v___x_4025_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg___boxed(lean_object* v_p_4027_, lean_object* v_as_4028_, lean_object* v_i_4029_, lean_object* v_acc_4030_){
_start:
{
lean_object* v_res_4031_; 
v_res_4031_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4027_, v_as_4028_, v_i_4029_, v_acc_4030_);
lean_dec_ref(v_as_4028_);
return v_res_4031_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go(lean_object* v_00_u03b1_4032_, lean_object* v_p_4033_, lean_object* v_as_4034_, lean_object* v_i_4035_, lean_object* v_acc_4036_){
_start:
{
lean_object* v___x_4037_; 
v___x_4037_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4033_, v_as_4034_, v_i_4035_, v_acc_4036_);
return v___x_4037_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___boxed(lean_object* v_00_u03b1_4038_, lean_object* v_p_4039_, lean_object* v_as_4040_, lean_object* v_i_4041_, lean_object* v_acc_4042_){
_start:
{
lean_object* v_res_4043_; 
v_res_4043_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go(v_00_u03b1_4038_, v_p_4039_, v_as_4040_, v_i_4041_, v_acc_4042_);
lean_dec_ref(v_as_4040_);
return v_res_4043_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg(lean_object* v_p_4044_, lean_object* v_as_4045_){
_start:
{
lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; 
v___x_4046_ = lean_unsigned_to_nat(0u);
v___x_4047_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4048_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4044_, v_as_4045_, v___x_4046_, v___x_4047_);
return v___x_4048_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg___boxed(lean_object* v_p_4049_, lean_object* v_as_4050_){
_start:
{
lean_object* v_res_4051_; 
v_res_4051_ = l_Array_takeWhile___redArg(v_p_4049_, v_as_4050_);
lean_dec_ref(v_as_4050_);
return v_res_4051_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile(lean_object* v_00_u03b1_4052_, lean_object* v_p_4053_, lean_object* v_as_4054_){
_start:
{
lean_object* v___x_4055_; 
v___x_4055_ = l_Array_takeWhile___redArg(v_p_4053_, v_as_4054_);
return v___x_4055_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___boxed(lean_object* v_00_u03b1_4056_, lean_object* v_p_4057_, lean_object* v_as_4058_){
_start:
{
lean_object* v_res_4059_; 
v_res_4059_ = l_Array_takeWhile(v_00_u03b1_4056_, v_p_4057_, v_as_4058_);
lean_dec_ref(v_as_4058_);
return v_res_4059_;
}
}
static lean_object* _init_l_Array_eraseIdx___auto__1(void){
_start:
{
lean_object* v___x_4060_; 
v___x_4060_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_4060_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx___redArg(lean_object* v_xs_4061_, lean_object* v_i_4062_){
_start:
{
lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; uint8_t v___x_4066_; 
v___x_4063_ = lean_unsigned_to_nat(1u);
v___x_4064_ = lean_nat_add(v_i_4062_, v___x_4063_);
v___x_4065_ = lean_array_get_size(v_xs_4061_);
v___x_4066_ = lean_nat_dec_lt(v___x_4064_, v___x_4065_);
if (v___x_4066_ == 0)
{
lean_object* v___x_4067_; 
lean_dec(v___x_4064_);
lean_dec(v_i_4062_);
v___x_4067_ = lean_array_pop(v_xs_4061_);
return v___x_4067_;
}
else
{
lean_object* v_xs_x27_4068_; 
v_xs_x27_4068_ = lean_array_fswap(v_xs_4061_, v___x_4064_, v_i_4062_);
lean_dec(v_i_4062_);
v_xs_4061_ = v_xs_x27_4068_;
v_i_4062_ = v___x_4064_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx(lean_object* v_00_u03b1_4070_, lean_object* v_xs_4071_, lean_object* v_i_4072_, lean_object* v_h_4073_){
_start:
{
lean_object* v___x_4074_; 
v___x_4074_ = l_Array_eraseIdx___redArg(v_xs_4071_, v_i_4072_);
return v___x_4074_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds___redArg(lean_object* v_xs_4075_, lean_object* v_i_4076_){
_start:
{
lean_object* v___x_4077_; uint8_t v___x_4078_; 
v___x_4077_ = lean_array_get_size(v_xs_4075_);
v___x_4078_ = lean_nat_dec_lt(v_i_4076_, v___x_4077_);
if (v___x_4078_ == 0)
{
lean_dec(v_i_4076_);
return v_xs_4075_;
}
else
{
lean_object* v___x_4079_; 
v___x_4079_ = l_Array_eraseIdx___redArg(v_xs_4075_, v_i_4076_);
return v___x_4079_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds(lean_object* v_00_u03b1_4080_, lean_object* v_xs_4081_, lean_object* v_i_4082_){
_start:
{
lean_object* v___x_4083_; 
v___x_4083_ = l_Array_eraseIdxIfInBounds___redArg(v_xs_4081_, v_i_4082_);
return v___x_4083_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(lean_object* v_msg_4084_){
_start:
{
lean_object* v___x_4085_; lean_object* v___x_4086_; 
v___x_4085_ = lean_obj_once(&l_Array_instInhabited___closed__0, &l_Array_instInhabited___closed__0_once, _init_l_Array_instInhabited___closed__0);
v___x_4086_ = lean_panic_fn_borrowed(v___x_4085_, v_msg_4084_);
return v___x_4086_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0(lean_object* v_00_u03b1_4087_, lean_object* v_msg_4088_){
_start:
{
lean_object* v___x_4089_; 
v___x_4089_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v_msg_4088_);
return v___x_4089_;
}
}
static lean_object* _init_l_Array_eraseIdx_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_4092_; lean_object* v___x_4093_; lean_object* v___x_4094_; lean_object* v___x_4095_; lean_object* v___x_4096_; lean_object* v___x_4097_; 
v___x_4092_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__1));
v___x_4093_ = lean_unsigned_to_nat(47u);
v___x_4094_ = lean_unsigned_to_nat(1874u);
v___x_4095_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__0));
v___x_4096_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_4097_ = l_mkPanicMessageWithDecl(v___x_4096_, v___x_4095_, v___x_4094_, v___x_4093_, v___x_4092_);
return v___x_4097_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21___redArg(lean_object* v_xs_4098_, lean_object* v_i_4099_){
_start:
{
lean_object* v___x_4100_; uint8_t v___x_4101_; 
v___x_4100_ = lean_array_get_size(v_xs_4098_);
v___x_4101_ = lean_nat_dec_lt(v_i_4099_, v___x_4100_);
if (v___x_4101_ == 0)
{
lean_object* v___x_4102_; lean_object* v___x_4103_; 
lean_dec(v_i_4099_);
lean_dec_ref(v_xs_4098_);
v___x_4102_ = lean_obj_once(&l_Array_eraseIdx_x21___redArg___closed__2, &l_Array_eraseIdx_x21___redArg___closed__2_once, _init_l_Array_eraseIdx_x21___redArg___closed__2);
v___x_4103_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v___x_4102_);
return v___x_4103_;
}
else
{
lean_object* v___x_4104_; 
v___x_4104_ = l_Array_eraseIdx___redArg(v_xs_4098_, v_i_4099_);
return v___x_4104_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21(lean_object* v_00_u03b1_4105_, lean_object* v_xs_4106_, lean_object* v_i_4107_){
_start:
{
lean_object* v___x_4108_; 
v___x_4108_ = l_Array_eraseIdx_x21___redArg(v_xs_4106_, v_i_4107_);
return v___x_4108_;
}
}
LEAN_EXPORT lean_object* l_Array_erase___redArg(lean_object* v_inst_4109_, lean_object* v_as_4110_, lean_object* v_a_4111_){
_start:
{
lean_object* v___x_4112_; 
v___x_4112_ = l_Array_finIdxOf_x3f___redArg(v_inst_4109_, v_as_4110_, v_a_4111_);
if (lean_obj_tag(v___x_4112_) == 0)
{
return v_as_4110_;
}
else
{
lean_object* v_val_4113_; lean_object* v___x_4114_; 
v_val_4113_ = lean_ctor_get(v___x_4112_, 0);
lean_inc(v_val_4113_);
lean_dec_ref_known(v___x_4112_, 1);
v___x_4114_ = l_Array_eraseIdx___redArg(v_as_4110_, v_val_4113_);
return v___x_4114_;
}
}
}
LEAN_EXPORT lean_object* l_Array_erase(lean_object* v_00_u03b1_4115_, lean_object* v_inst_4116_, lean_object* v_as_4117_, lean_object* v_a_4118_){
_start:
{
lean_object* v___x_4119_; 
v___x_4119_ = l_Array_erase___redArg(v_inst_4116_, v_as_4117_, v_a_4118_);
return v___x_4119_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseP___redArg(lean_object* v_as_4120_, lean_object* v_p_4121_){
_start:
{
lean_object* v___x_4122_; lean_object* v___x_4123_; 
v___x_4122_ = lean_unsigned_to_nat(0u);
v___x_4123_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_4121_, v_as_4120_, v___x_4122_);
if (lean_obj_tag(v___x_4123_) == 0)
{
return v_as_4120_;
}
else
{
lean_object* v_val_4124_; lean_object* v___x_4125_; 
v_val_4124_ = lean_ctor_get(v___x_4123_, 0);
lean_inc(v_val_4124_);
lean_dec_ref_known(v___x_4123_, 1);
v___x_4125_ = l_Array_eraseIdx___redArg(v_as_4120_, v_val_4124_);
return v___x_4125_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseP(lean_object* v_00_u03b1_4126_, lean_object* v_as_4127_, lean_object* v_p_4128_){
_start:
{
lean_object* v___x_4129_; 
v___x_4129_ = l_Array_eraseP___redArg(v_as_4127_, v_p_4128_);
return v___x_4129_;
}
}
static lean_object* _init_l_Array_insertIdx___auto__1(void){
_start:
{
lean_object* v___x_4130_; 
v___x_4130_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_4130_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(lean_object* v_i_4131_, lean_object* v_as_4132_, lean_object* v_j_4133_){
_start:
{
uint8_t v___x_4134_; 
v___x_4134_ = lean_nat_dec_lt(v_i_4131_, v_j_4133_);
if (v___x_4134_ == 0)
{
lean_dec(v_j_4133_);
return v_as_4132_;
}
else
{
lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v_as_4137_; 
v___x_4135_ = lean_unsigned_to_nat(1u);
v___x_4136_ = lean_nat_sub(v_j_4133_, v___x_4135_);
v_as_4137_ = lean_array_fswap(v_as_4132_, v___x_4136_, v_j_4133_);
lean_dec(v_j_4133_);
v_as_4132_ = v_as_4137_;
v_j_4133_ = v___x_4136_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg___boxed(lean_object* v_i_4139_, lean_object* v_as_4140_, lean_object* v_j_4141_){
_start:
{
lean_object* v_res_4142_; 
v_res_4142_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4139_, v_as_4140_, v_j_4141_);
lean_dec(v_i_4139_);
return v_res_4142_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_object* v_00_u03b1_4143_, lean_object* v_i_4144_, lean_object* v_as_4145_, lean_object* v_j_4146_){
_start:
{
lean_object* v___x_4147_; 
v___x_4147_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4144_, v_as_4145_, v_j_4146_);
return v___x_4147_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___boxed(lean_object* v_00_u03b1_4148_, lean_object* v_i_4149_, lean_object* v_as_4150_, lean_object* v_j_4151_){
_start:
{
lean_object* v_res_4152_; 
v_res_4152_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(v_00_u03b1_4148_, v_i_4149_, v_as_4150_, v_j_4151_);
lean_dec(v_i_4149_);
return v_res_4152_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg(lean_object* v_as_4153_, lean_object* v_i_4154_, lean_object* v_a_4155_){
_start:
{
lean_object* v_j_4156_; lean_object* v_as_4157_; lean_object* v___x_4158_; 
v_j_4156_ = lean_array_get_size(v_as_4153_);
v_as_4157_ = lean_array_push(v_as_4153_, v_a_4155_);
v___x_4158_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4154_, v_as_4157_, v_j_4156_);
return v___x_4158_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg___boxed(lean_object* v_as_4159_, lean_object* v_i_4160_, lean_object* v_a_4161_){
_start:
{
lean_object* v_res_4162_; 
v_res_4162_ = l_Array_insertIdx___redArg(v_as_4159_, v_i_4160_, v_a_4161_);
lean_dec(v_i_4160_);
return v_res_4162_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx(lean_object* v_00_u03b1_4163_, lean_object* v_as_4164_, lean_object* v_i_4165_, lean_object* v_a_4166_, lean_object* v_x_4167_){
_start:
{
lean_object* v_j_4168_; lean_object* v_as_4169_; lean_object* v___x_4170_; 
v_j_4168_ = lean_array_get_size(v_as_4164_);
v_as_4169_ = lean_array_push(v_as_4164_, v_a_4166_);
v___x_4170_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4165_, v_as_4169_, v_j_4168_);
return v___x_4170_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___boxed(lean_object* v_00_u03b1_4171_, lean_object* v_as_4172_, lean_object* v_i_4173_, lean_object* v_a_4174_, lean_object* v_x_4175_){
_start:
{
lean_object* v_res_4176_; 
v_res_4176_ = l_Array_insertIdx(v_00_u03b1_4171_, v_as_4172_, v_i_4173_, v_a_4174_, v_x_4175_);
lean_dec(v_i_4173_);
return v_res_4176_;
}
}
static lean_object* _init_l_Array_insertIdx_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_4178_; lean_object* v___x_4179_; lean_object* v___x_4180_; lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; 
v___x_4178_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__1));
v___x_4179_ = lean_unsigned_to_nat(7u);
v___x_4180_ = lean_unsigned_to_nat(1956u);
v___x_4181_ = ((lean_object*)(l_Array_insertIdx_x21___redArg___closed__0));
v___x_4182_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_4183_ = l_mkPanicMessageWithDecl(v___x_4182_, v___x_4181_, v___x_4180_, v___x_4179_, v___x_4178_);
return v___x_4183_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg(lean_object* v_as_4184_, lean_object* v_i_4185_, lean_object* v_a_4186_){
_start:
{
lean_object* v___x_4187_; uint8_t v___x_4188_; 
v___x_4187_ = lean_array_get_size(v_as_4184_);
v___x_4188_ = lean_nat_dec_le(v_i_4185_, v___x_4187_);
if (v___x_4188_ == 0)
{
lean_object* v___x_4189_; lean_object* v___x_4190_; 
lean_dec(v_a_4186_);
lean_dec_ref(v_as_4184_);
v___x_4189_ = lean_obj_once(&l_Array_insertIdx_x21___redArg___closed__1, &l_Array_insertIdx_x21___redArg___closed__1_once, _init_l_Array_insertIdx_x21___redArg___closed__1);
v___x_4190_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v___x_4189_);
return v___x_4190_;
}
else
{
lean_object* v_as_4191_; lean_object* v___x_4192_; 
v_as_4191_ = lean_array_push(v_as_4184_, v_a_4186_);
v___x_4192_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4185_, v_as_4191_, v___x_4187_);
return v___x_4192_;
}
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg___boxed(lean_object* v_as_4193_, lean_object* v_i_4194_, lean_object* v_a_4195_){
_start:
{
lean_object* v_res_4196_; 
v_res_4196_ = l_Array_insertIdx_x21___redArg(v_as_4193_, v_i_4194_, v_a_4195_);
lean_dec(v_i_4194_);
return v_res_4196_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21(lean_object* v_00_u03b1_4197_, lean_object* v_as_4198_, lean_object* v_i_4199_, lean_object* v_a_4200_){
_start:
{
lean_object* v___x_4201_; 
v___x_4201_ = l_Array_insertIdx_x21___redArg(v_as_4198_, v_i_4199_, v_a_4200_);
return v___x_4201_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___boxed(lean_object* v_00_u03b1_4202_, lean_object* v_as_4203_, lean_object* v_i_4204_, lean_object* v_a_4205_){
_start:
{
lean_object* v_res_4206_; 
v_res_4206_ = l_Array_insertIdx_x21(v_00_u03b1_4202_, v_as_4203_, v_i_4204_, v_a_4205_);
lean_dec(v_i_4204_);
return v_res_4206_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg(lean_object* v_as_4207_, lean_object* v_i_4208_, lean_object* v_a_4209_){
_start:
{
lean_object* v___x_4210_; uint8_t v___x_4211_; 
v___x_4210_ = lean_array_get_size(v_as_4207_);
v___x_4211_ = lean_nat_dec_le(v_i_4208_, v___x_4210_);
if (v___x_4211_ == 0)
{
lean_dec(v_a_4209_);
return v_as_4207_;
}
else
{
lean_object* v_as_4212_; lean_object* v___x_4213_; 
v_as_4212_ = lean_array_push(v_as_4207_, v_a_4209_);
v___x_4213_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4208_, v_as_4212_, v___x_4210_);
return v___x_4213_;
}
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg___boxed(lean_object* v_as_4214_, lean_object* v_i_4215_, lean_object* v_a_4216_){
_start:
{
lean_object* v_res_4217_; 
v_res_4217_ = l_Array_insertIdxIfInBounds___redArg(v_as_4214_, v_i_4215_, v_a_4216_);
lean_dec(v_i_4215_);
return v_res_4217_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds(lean_object* v_00_u03b1_4218_, lean_object* v_as_4219_, lean_object* v_i_4220_, lean_object* v_a_4221_){
_start:
{
lean_object* v___x_4222_; 
v___x_4222_ = l_Array_insertIdxIfInBounds___redArg(v_as_4219_, v_i_4220_, v_a_4221_);
return v___x_4222_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___boxed(lean_object* v_00_u03b1_4223_, lean_object* v_as_4224_, lean_object* v_i_4225_, lean_object* v_a_4226_){
_start:
{
lean_object* v_res_4227_; 
v_res_4227_ = l_Array_insertIdxIfInBounds(v_00_u03b1_4223_, v_as_4224_, v_i_4225_, v_a_4226_);
lean_dec(v_i_4225_);
return v_res_4227_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux___redArg(lean_object* v_inst_4228_, lean_object* v_as_4229_, lean_object* v_bs_4230_, lean_object* v_i_4231_){
_start:
{
lean_object* v___x_4232_; uint8_t v___x_4233_; 
v___x_4232_ = lean_array_get_size(v_as_4229_);
v___x_4233_ = lean_nat_dec_lt(v_i_4231_, v___x_4232_);
if (v___x_4233_ == 0)
{
uint8_t v___x_4234_; 
lean_dec(v_i_4231_);
lean_dec_ref(v_inst_4228_);
v___x_4234_ = 1;
return v___x_4234_;
}
else
{
lean_object* v_a_4235_; lean_object* v_b_4236_; lean_object* v___x_4237_; uint8_t v___x_4238_; 
v_a_4235_ = lean_array_fget_borrowed(v_as_4229_, v_i_4231_);
v_b_4236_ = lean_array_fget_borrowed(v_bs_4230_, v_i_4231_);
lean_inc_ref(v_inst_4228_);
lean_inc(v_b_4236_);
lean_inc(v_a_4235_);
v___x_4237_ = lean_apply_2(v_inst_4228_, v_a_4235_, v_b_4236_);
v___x_4238_ = lean_unbox(v___x_4237_);
if (v___x_4238_ == 0)
{
uint8_t v___x_4239_; 
lean_dec(v_i_4231_);
lean_dec_ref(v_inst_4228_);
v___x_4239_ = lean_unbox(v___x_4237_);
return v___x_4239_;
}
else
{
lean_object* v___x_4240_; lean_object* v___x_4241_; 
v___x_4240_ = lean_unsigned_to_nat(1u);
v___x_4241_ = lean_nat_add(v_i_4231_, v___x_4240_);
lean_dec(v_i_4231_);
v_i_4231_ = v___x_4241_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___redArg___boxed(lean_object* v_inst_4243_, lean_object* v_as_4244_, lean_object* v_bs_4245_, lean_object* v_i_4246_){
_start:
{
uint8_t v_res_4247_; lean_object* v_r_4248_; 
v_res_4247_ = l_Array_isPrefixOfAux___redArg(v_inst_4243_, v_as_4244_, v_bs_4245_, v_i_4246_);
lean_dec_ref(v_bs_4245_);
lean_dec_ref(v_as_4244_);
v_r_4248_ = lean_box(v_res_4247_);
return v_r_4248_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux(lean_object* v_00_u03b1_4249_, lean_object* v_inst_4250_, lean_object* v_as_4251_, lean_object* v_bs_4252_, lean_object* v_hle_4253_, lean_object* v_i_4254_){
_start:
{
uint8_t v___x_4255_; 
v___x_4255_ = l_Array_isPrefixOfAux___redArg(v_inst_4250_, v_as_4251_, v_bs_4252_, v_i_4254_);
return v___x_4255_;
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___boxed(lean_object* v_00_u03b1_4256_, lean_object* v_inst_4257_, lean_object* v_as_4258_, lean_object* v_bs_4259_, lean_object* v_hle_4260_, lean_object* v_i_4261_){
_start:
{
uint8_t v_res_4262_; lean_object* v_r_4263_; 
v_res_4262_ = l_Array_isPrefixOfAux(v_00_u03b1_4256_, v_inst_4257_, v_as_4258_, v_bs_4259_, v_hle_4260_, v_i_4261_);
lean_dec_ref(v_bs_4259_);
lean_dec_ref(v_as_4258_);
v_r_4263_ = lean_box(v_res_4262_);
return v_r_4263_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOf___redArg(lean_object* v_inst_4264_, lean_object* v_as_4265_, lean_object* v_bs_4266_){
_start:
{
lean_object* v___x_4267_; lean_object* v___x_4268_; uint8_t v___x_4269_; 
v___x_4267_ = lean_array_get_size(v_as_4265_);
v___x_4268_ = lean_array_get_size(v_bs_4266_);
v___x_4269_ = lean_nat_dec_le(v___x_4267_, v___x_4268_);
if (v___x_4269_ == 0)
{
lean_dec_ref(v_inst_4264_);
return v___x_4269_;
}
else
{
lean_object* v___x_4270_; uint8_t v___x_4271_; 
v___x_4270_ = lean_unsigned_to_nat(0u);
v___x_4271_ = l_Array_isPrefixOfAux___redArg(v_inst_4264_, v_as_4265_, v_bs_4266_, v___x_4270_);
return v___x_4271_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOf___redArg___boxed(lean_object* v_inst_4272_, lean_object* v_as_4273_, lean_object* v_bs_4274_){
_start:
{
uint8_t v_res_4275_; lean_object* v_r_4276_; 
v_res_4275_ = l_Array_isPrefixOf___redArg(v_inst_4272_, v_as_4273_, v_bs_4274_);
lean_dec_ref(v_bs_4274_);
lean_dec_ref(v_as_4273_);
v_r_4276_ = lean_box(v_res_4275_);
return v_r_4276_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOf(lean_object* v_00_u03b1_4277_, lean_object* v_inst_4278_, lean_object* v_as_4279_, lean_object* v_bs_4280_){
_start:
{
uint8_t v___x_4281_; 
v___x_4281_ = l_Array_isPrefixOf___redArg(v_inst_4278_, v_as_4279_, v_bs_4280_);
return v___x_4281_;
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOf___boxed(lean_object* v_00_u03b1_4282_, lean_object* v_inst_4283_, lean_object* v_as_4284_, lean_object* v_bs_4285_){
_start:
{
uint8_t v_res_4286_; lean_object* v_r_4287_; 
v_res_4286_ = l_Array_isPrefixOf(v_00_u03b1_4282_, v_inst_4283_, v_as_4284_, v_bs_4285_);
lean_dec_ref(v_bs_4285_);
lean_dec_ref(v_as_4284_);
v_r_4287_ = lean_box(v_res_4286_);
return v_r_4287_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0___boxed(lean_object* v_i_4288_, lean_object* v_cs_4289_, lean_object* v_inst_4290_, lean_object* v_as_4291_, lean_object* v_bs_4292_, lean_object* v_f_4293_, lean_object* v_____do__lift_4294_){
_start:
{
lean_object* v_res_4295_; 
v_res_4295_ = l_Array_zipWithMAux___redArg___lam__0(v_i_4288_, v_cs_4289_, v_inst_4290_, v_as_4291_, v_bs_4292_, v_f_4293_, v_____do__lift_4294_);
lean_dec(v_i_4288_);
return v_res_4295_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg(lean_object* v_inst_4296_, lean_object* v_as_4297_, lean_object* v_bs_4298_, lean_object* v_f_4299_, lean_object* v_i_4300_, lean_object* v_cs_4301_){
_start:
{
lean_object* v_toApplicative_4302_; lean_object* v_toBind_4303_; lean_object* v_toPure_4304_; lean_object* v___x_4305_; uint8_t v___x_4306_; 
v_toApplicative_4302_ = lean_ctor_get(v_inst_4296_, 0);
v_toBind_4303_ = lean_ctor_get(v_inst_4296_, 1);
lean_inc(v_toBind_4303_);
v_toPure_4304_ = lean_ctor_get(v_toApplicative_4302_, 1);
v___x_4305_ = lean_array_get_size(v_as_4297_);
v___x_4306_ = lean_nat_dec_lt(v_i_4300_, v___x_4305_);
if (v___x_4306_ == 0)
{
lean_object* v___x_4307_; 
lean_inc(v_toPure_4304_);
lean_dec(v_toBind_4303_);
lean_dec(v_i_4300_);
lean_dec(v_f_4299_);
lean_dec_ref(v_bs_4298_);
lean_dec_ref(v_as_4297_);
lean_dec_ref(v_inst_4296_);
v___x_4307_ = lean_apply_2(v_toPure_4304_, lean_box(0), v_cs_4301_);
return v___x_4307_;
}
else
{
lean_object* v___x_4308_; uint8_t v___x_4309_; 
v___x_4308_ = lean_array_get_size(v_bs_4298_);
v___x_4309_ = lean_nat_dec_lt(v_i_4300_, v___x_4308_);
if (v___x_4309_ == 0)
{
lean_object* v___x_4310_; 
lean_inc(v_toPure_4304_);
lean_dec(v_toBind_4303_);
lean_dec(v_i_4300_);
lean_dec(v_f_4299_);
lean_dec_ref(v_bs_4298_);
lean_dec_ref(v_as_4297_);
lean_dec_ref(v_inst_4296_);
v___x_4310_ = lean_apply_2(v_toPure_4304_, lean_box(0), v_cs_4301_);
return v___x_4310_;
}
else
{
lean_object* v___f_4311_; lean_object* v_a_4312_; lean_object* v_b_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; 
lean_inc(v_f_4299_);
lean_inc_ref(v_bs_4298_);
lean_inc_ref(v_as_4297_);
lean_inc(v_i_4300_);
v___f_4311_ = lean_alloc_closure((void*)(l_Array_zipWithMAux___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_4311_, 0, v_i_4300_);
lean_closure_set(v___f_4311_, 1, v_cs_4301_);
lean_closure_set(v___f_4311_, 2, v_inst_4296_);
lean_closure_set(v___f_4311_, 3, v_as_4297_);
lean_closure_set(v___f_4311_, 4, v_bs_4298_);
lean_closure_set(v___f_4311_, 5, v_f_4299_);
v_a_4312_ = lean_array_fget(v_as_4297_, v_i_4300_);
lean_dec_ref(v_as_4297_);
v_b_4313_ = lean_array_fget(v_bs_4298_, v_i_4300_);
lean_dec(v_i_4300_);
lean_dec_ref(v_bs_4298_);
v___x_4314_ = lean_apply_2(v_f_4299_, v_a_4312_, v_b_4313_);
v___x_4315_ = lean_apply_4(v_toBind_4303_, lean_box(0), lean_box(0), v___x_4314_, v___f_4311_);
return v___x_4315_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0(lean_object* v_i_4316_, lean_object* v_cs_4317_, lean_object* v_inst_4318_, lean_object* v_as_4319_, lean_object* v_bs_4320_, lean_object* v_f_4321_, lean_object* v_____do__lift_4322_){
_start:
{
lean_object* v___x_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___x_4326_; 
v___x_4323_ = lean_unsigned_to_nat(1u);
v___x_4324_ = lean_nat_add(v_i_4316_, v___x_4323_);
v___x_4325_ = lean_array_push(v_cs_4317_, v_____do__lift_4322_);
v___x_4326_ = l_Array_zipWithMAux___redArg(v_inst_4318_, v_as_4319_, v_bs_4320_, v_f_4321_, v___x_4324_, v___x_4325_);
return v___x_4326_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux(lean_object* v_00_u03b1_4327_, lean_object* v_00_u03b2_4328_, lean_object* v_00_u03b3_4329_, lean_object* v_m_4330_, lean_object* v_inst_4331_, lean_object* v_as_4332_, lean_object* v_bs_4333_, lean_object* v_f_4334_, lean_object* v_i_4335_, lean_object* v_cs_4336_){
_start:
{
lean_object* v___x_4337_; 
v___x_4337_ = l_Array_zipWithMAux___redArg(v_inst_4331_, v_as_4332_, v_bs_4333_, v_f_4334_, v_i_4335_, v_cs_4336_);
return v___x_4337_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWith___redArg(lean_object* v_f_4338_, lean_object* v_as_4339_, lean_object* v_bs_4340_){
_start:
{
lean_object* v___f_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; 
v___f_4341_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4341_, 0, v_f_4338_);
v___x_4342_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4343_ = lean_unsigned_to_nat(0u);
v___x_4344_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4345_ = l_Array_zipWithMAux___redArg(v___x_4342_, v_as_4339_, v_bs_4340_, v___f_4341_, v___x_4343_, v___x_4344_);
return v___x_4345_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWith(lean_object* v_00_u03b1_4346_, lean_object* v_00_u03b2_4347_, lean_object* v_00_u03b3_4348_, lean_object* v_f_4349_, lean_object* v_as_4350_, lean_object* v_bs_4351_){
_start:
{
lean_object* v___f_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; 
v___f_4352_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4352_, 0, v_f_4349_);
v___x_4353_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4354_ = lean_unsigned_to_nat(0u);
v___x_4355_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4356_ = l_Array_zipWithMAux___redArg(v___x_4353_, v_as_4350_, v_bs_4351_, v___f_4352_, v___x_4354_, v___x_4355_);
return v___x_4356_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(lean_object* v_as_4357_, lean_object* v_bs_4358_, lean_object* v_i_4359_, lean_object* v_cs_4360_){
_start:
{
lean_object* v___x_4361_; uint8_t v___x_4362_; 
v___x_4361_ = lean_array_get_size(v_as_4357_);
v___x_4362_ = lean_nat_dec_lt(v_i_4359_, v___x_4361_);
if (v___x_4362_ == 0)
{
lean_dec(v_i_4359_);
return v_cs_4360_;
}
else
{
lean_object* v___x_4363_; uint8_t v___x_4364_; 
v___x_4363_ = lean_array_get_size(v_bs_4358_);
v___x_4364_ = lean_nat_dec_lt(v_i_4359_, v___x_4363_);
if (v___x_4364_ == 0)
{
lean_dec(v_i_4359_);
return v_cs_4360_;
}
else
{
lean_object* v_a_4365_; lean_object* v_b_4366_; lean_object* v___x_4367_; lean_object* v___x_4368_; lean_object* v___x_4369_; lean_object* v___x_4370_; 
v_a_4365_ = lean_array_fget_borrowed(v_as_4357_, v_i_4359_);
v_b_4366_ = lean_array_fget_borrowed(v_bs_4358_, v_i_4359_);
lean_inc(v_b_4366_);
lean_inc(v_a_4365_);
v___x_4367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4367_, 0, v_a_4365_);
lean_ctor_set(v___x_4367_, 1, v_b_4366_);
v___x_4368_ = lean_unsigned_to_nat(1u);
v___x_4369_ = lean_nat_add(v_i_4359_, v___x_4368_);
lean_dec(v_i_4359_);
v___x_4370_ = lean_array_push(v_cs_4360_, v___x_4367_);
v_i_4359_ = v___x_4369_;
v_cs_4360_ = v___x_4370_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg___boxed(lean_object* v_as_4372_, lean_object* v_bs_4373_, lean_object* v_i_4374_, lean_object* v_cs_4375_){
_start:
{
lean_object* v_res_4376_; 
v_res_4376_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4372_, v_bs_4373_, v_i_4374_, v_cs_4375_);
lean_dec_ref(v_bs_4373_);
lean_dec_ref(v_as_4372_);
return v_res_4376_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___redArg(lean_object* v_as_4379_, lean_object* v_bs_4380_){
_start:
{
lean_object* v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; 
v___x_4381_ = lean_unsigned_to_nat(0u);
v___x_4382_ = ((lean_object*)(l_Array_zip___redArg___closed__0));
v___x_4383_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4379_, v_bs_4380_, v___x_4381_, v___x_4382_);
return v___x_4383_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___redArg___boxed(lean_object* v_as_4384_, lean_object* v_bs_4385_){
_start:
{
lean_object* v_res_4386_; 
v_res_4386_ = l_Array_zip___redArg(v_as_4384_, v_bs_4385_);
lean_dec_ref(v_bs_4385_);
lean_dec_ref(v_as_4384_);
return v_res_4386_;
}
}
LEAN_EXPORT lean_object* l_Array_zip(lean_object* v_00_u03b1_4387_, lean_object* v_00_u03b2_4388_, lean_object* v_as_4389_, lean_object* v_bs_4390_){
_start:
{
lean_object* v___x_4391_; 
v___x_4391_ = l_Array_zip___redArg(v_as_4389_, v_bs_4390_);
return v___x_4391_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___boxed(lean_object* v_00_u03b1_4392_, lean_object* v_00_u03b2_4393_, lean_object* v_as_4394_, lean_object* v_bs_4395_){
_start:
{
lean_object* v_res_4396_; 
v_res_4396_ = l_Array_zip(v_00_u03b1_4392_, v_00_u03b2_4393_, v_as_4394_, v_bs_4395_);
lean_dec_ref(v_bs_4395_);
lean_dec_ref(v_as_4394_);
return v_res_4396_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0(lean_object* v_00_u03b1_4397_, lean_object* v_00_u03b2_4398_, lean_object* v_as_4399_, lean_object* v_bs_4400_, lean_object* v_i_4401_, lean_object* v_cs_4402_){
_start:
{
lean_object* v___x_4403_; 
v___x_4403_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4399_, v_bs_4400_, v_i_4401_, v_cs_4402_);
return v___x_4403_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___boxed(lean_object* v_00_u03b1_4404_, lean_object* v_00_u03b2_4405_, lean_object* v_as_4406_, lean_object* v_bs_4407_, lean_object* v_i_4408_, lean_object* v_cs_4409_){
_start:
{
lean_object* v_res_4410_; 
v_res_4410_ = l_Array_zipWithMAux___at___00Array_zip_spec__0(v_00_u03b1_4404_, v_00_u03b2_4405_, v_as_4406_, v_bs_4407_, v_i_4408_, v_cs_4409_);
lean_dec_ref(v_bs_4407_);
lean_dec_ref(v_as_4406_);
return v_res_4410_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(lean_object* v_f_4411_, lean_object* v_as_4412_, lean_object* v_bs_4413_, lean_object* v_i_4414_, lean_object* v_cs_4415_){
_start:
{
lean_object* v___y_4417_; lean_object* v___y_4418_; lean_object* v___y_4425_; lean_object* v___y_4432_; lean_object* v___x_4439_; lean_object* v___x_4440_; uint8_t v___x_4441_; 
v___x_4439_ = lean_array_get_size(v_as_4412_);
v___x_4440_ = lean_array_get_size(v_bs_4413_);
v___x_4441_ = lean_nat_dec_le(v___x_4439_, v___x_4440_);
if (v___x_4441_ == 0)
{
v___y_4432_ = v___x_4439_;
goto v___jp_4431_;
}
else
{
v___y_4432_ = v___x_4440_;
goto v___jp_4431_;
}
v___jp_4416_:
{
lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; 
v___x_4419_ = lean_unsigned_to_nat(1u);
v___x_4420_ = lean_nat_add(v_i_4414_, v___x_4419_);
lean_dec(v_i_4414_);
lean_inc(v_f_4411_);
v___x_4421_ = lean_apply_2(v_f_4411_, v___y_4417_, v___y_4418_);
v___x_4422_ = lean_array_push(v_cs_4415_, v___x_4421_);
v_i_4414_ = v___x_4420_;
v_cs_4415_ = v___x_4422_;
goto _start;
}
v___jp_4424_:
{
lean_object* v___x_4426_; uint8_t v___x_4427_; 
v___x_4426_ = lean_array_get_size(v_bs_4413_);
v___x_4427_ = lean_nat_dec_lt(v_i_4414_, v___x_4426_);
if (v___x_4427_ == 0)
{
lean_object* v___x_4428_; 
v___x_4428_ = lean_box(0);
v___y_4417_ = v___y_4425_;
v___y_4418_ = v___x_4428_;
goto v___jp_4416_;
}
else
{
lean_object* v___x_4429_; lean_object* v___x_4430_; 
v___x_4429_ = lean_array_fget_borrowed(v_bs_4413_, v_i_4414_);
lean_inc(v___x_4429_);
v___x_4430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4430_, 0, v___x_4429_);
v___y_4417_ = v___y_4425_;
v___y_4418_ = v___x_4430_;
goto v___jp_4416_;
}
}
v___jp_4431_:
{
uint8_t v___x_4433_; 
v___x_4433_ = lean_nat_dec_lt(v_i_4414_, v___y_4432_);
lean_dec(v___y_4432_);
if (v___x_4433_ == 0)
{
lean_dec(v_i_4414_);
lean_dec(v_f_4411_);
return v_cs_4415_;
}
else
{
lean_object* v___x_4434_; uint8_t v___x_4435_; 
v___x_4434_ = lean_array_get_size(v_as_4412_);
v___x_4435_ = lean_nat_dec_lt(v_i_4414_, v___x_4434_);
if (v___x_4435_ == 0)
{
lean_object* v___x_4436_; 
v___x_4436_ = lean_box(0);
v___y_4425_ = v___x_4436_;
goto v___jp_4424_;
}
else
{
lean_object* v___x_4437_; lean_object* v___x_4438_; 
v___x_4437_ = lean_array_fget_borrowed(v_as_4412_, v_i_4414_);
lean_inc(v___x_4437_);
v___x_4438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4438_, 0, v___x_4437_);
v___y_4425_ = v___x_4438_;
goto v___jp_4424_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg___boxed(lean_object* v_f_4442_, lean_object* v_as_4443_, lean_object* v_bs_4444_, lean_object* v_i_4445_, lean_object* v_cs_4446_){
_start:
{
lean_object* v_res_4447_; 
v_res_4447_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4442_, v_as_4443_, v_bs_4444_, v_i_4445_, v_cs_4446_);
lean_dec_ref(v_bs_4444_);
lean_dec_ref(v_as_4443_);
return v_res_4447_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go(lean_object* v_00_u03b1_4448_, lean_object* v_00_u03b2_4449_, lean_object* v_00_u03b3_4450_, lean_object* v_f_4451_, lean_object* v_as_4452_, lean_object* v_bs_4453_, lean_object* v_i_4454_, lean_object* v_cs_4455_){
_start:
{
lean_object* v___x_4456_; 
v___x_4456_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4451_, v_as_4452_, v_bs_4453_, v_i_4454_, v_cs_4455_);
return v___x_4456_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___boxed(lean_object* v_00_u03b1_4457_, lean_object* v_00_u03b2_4458_, lean_object* v_00_u03b3_4459_, lean_object* v_f_4460_, lean_object* v_as_4461_, lean_object* v_bs_4462_, lean_object* v_i_4463_, lean_object* v_cs_4464_){
_start:
{
lean_object* v_res_4465_; 
v_res_4465_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go(v_00_u03b1_4457_, v_00_u03b2_4458_, v_00_u03b3_4459_, v_f_4460_, v_as_4461_, v_bs_4462_, v_i_4463_, v_cs_4464_);
lean_dec_ref(v_bs_4462_);
lean_dec_ref(v_as_4461_);
return v_res_4465_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg(lean_object* v_f_4466_, lean_object* v_as_4467_, lean_object* v_bs_4468_){
_start:
{
lean_object* v___x_4469_; lean_object* v___x_4470_; lean_object* v___x_4471_; 
v___x_4469_ = lean_unsigned_to_nat(0u);
v___x_4470_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4471_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4466_, v_as_4467_, v_bs_4468_, v___x_4469_, v___x_4470_);
return v___x_4471_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg___boxed(lean_object* v_f_4472_, lean_object* v_as_4473_, lean_object* v_bs_4474_){
_start:
{
lean_object* v_res_4475_; 
v_res_4475_ = l_Array_zipWithAll___redArg(v_f_4472_, v_as_4473_, v_bs_4474_);
lean_dec_ref(v_bs_4474_);
lean_dec_ref(v_as_4473_);
return v_res_4475_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll(lean_object* v_00_u03b1_4476_, lean_object* v_00_u03b2_4477_, lean_object* v_00_u03b3_4478_, lean_object* v_f_4479_, lean_object* v_as_4480_, lean_object* v_bs_4481_){
_start:
{
lean_object* v___x_4482_; 
v___x_4482_ = l_Array_zipWithAll___redArg(v_f_4479_, v_as_4480_, v_bs_4481_);
return v___x_4482_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___boxed(lean_object* v_00_u03b1_4483_, lean_object* v_00_u03b2_4484_, lean_object* v_00_u03b3_4485_, lean_object* v_f_4486_, lean_object* v_as_4487_, lean_object* v_bs_4488_){
_start:
{
lean_object* v_res_4489_; 
v_res_4489_ = l_Array_zipWithAll(v_00_u03b1_4483_, v_00_u03b2_4484_, v_00_u03b3_4485_, v_f_4486_, v_as_4487_, v_bs_4488_);
lean_dec_ref(v_bs_4488_);
lean_dec_ref(v_as_4487_);
return v_res_4489_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithM___redArg(lean_object* v_inst_4490_, lean_object* v_f_4491_, lean_object* v_as_4492_, lean_object* v_bs_4493_){
_start:
{
lean_object* v___x_4494_; lean_object* v___x_4495_; lean_object* v___x_4496_; 
v___x_4494_ = lean_unsigned_to_nat(0u);
v___x_4495_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4496_ = l_Array_zipWithMAux___redArg(v_inst_4490_, v_as_4492_, v_bs_4493_, v_f_4491_, v___x_4494_, v___x_4495_);
return v___x_4496_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithM(lean_object* v_00_u03b1_4497_, lean_object* v_00_u03b2_4498_, lean_object* v_00_u03b3_4499_, lean_object* v_m_4500_, lean_object* v_inst_4501_, lean_object* v_f_4502_, lean_object* v_as_4503_, lean_object* v_bs_4504_){
_start:
{
lean_object* v___x_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; 
v___x_4505_ = lean_unsigned_to_nat(0u);
v___x_4506_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4507_ = l_Array_zipWithMAux___redArg(v_inst_4501_, v_as_4503_, v_bs_4504_, v_f_4502_, v___x_4505_, v___x_4506_);
return v___x_4507_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(lean_object* v_as_4508_, size_t v_i_4509_, size_t v_stop_4510_, lean_object* v_b_4511_){
_start:
{
uint8_t v___x_4512_; 
v___x_4512_ = lean_usize_dec_eq(v_i_4509_, v_stop_4510_);
if (v___x_4512_ == 0)
{
lean_object* v_fst_4513_; lean_object* v_snd_4514_; lean_object* v___x_4515_; lean_object* v_fst_4516_; lean_object* v_snd_4517_; lean_object* v___x_4519_; uint8_t v_isShared_4520_; uint8_t v_isSharedCheck_4529_; 
v_fst_4513_ = lean_ctor_get(v_b_4511_, 0);
lean_inc(v_fst_4513_);
v_snd_4514_ = lean_ctor_get(v_b_4511_, 1);
lean_inc(v_snd_4514_);
lean_dec_ref(v_b_4511_);
v___x_4515_ = lean_array_uget(v_as_4508_, v_i_4509_);
v_fst_4516_ = lean_ctor_get(v___x_4515_, 0);
v_snd_4517_ = lean_ctor_get(v___x_4515_, 1);
v_isSharedCheck_4529_ = !lean_is_exclusive(v___x_4515_);
if (v_isSharedCheck_4529_ == 0)
{
v___x_4519_ = v___x_4515_;
v_isShared_4520_ = v_isSharedCheck_4529_;
goto v_resetjp_4518_;
}
else
{
lean_inc(v_snd_4517_);
lean_inc(v_fst_4516_);
lean_dec(v___x_4515_);
v___x_4519_ = lean_box(0);
v_isShared_4520_ = v_isSharedCheck_4529_;
goto v_resetjp_4518_;
}
v_resetjp_4518_:
{
lean_object* v___x_4521_; lean_object* v___x_4522_; lean_object* v___x_4524_; 
v___x_4521_ = lean_array_push(v_fst_4513_, v_fst_4516_);
v___x_4522_ = lean_array_push(v_snd_4514_, v_snd_4517_);
if (v_isShared_4520_ == 0)
{
lean_ctor_set(v___x_4519_, 1, v___x_4522_);
lean_ctor_set(v___x_4519_, 0, v___x_4521_);
v___x_4524_ = v___x_4519_;
goto v_reusejp_4523_;
}
else
{
lean_object* v_reuseFailAlloc_4528_; 
v_reuseFailAlloc_4528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4528_, 0, v___x_4521_);
lean_ctor_set(v_reuseFailAlloc_4528_, 1, v___x_4522_);
v___x_4524_ = v_reuseFailAlloc_4528_;
goto v_reusejp_4523_;
}
v_reusejp_4523_:
{
size_t v___x_4525_; size_t v___x_4526_; 
v___x_4525_ = ((size_t)1ULL);
v___x_4526_ = lean_usize_add(v_i_4509_, v___x_4525_);
v_i_4509_ = v___x_4526_;
v_b_4511_ = v___x_4524_;
goto _start;
}
}
}
else
{
return v_b_4511_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg___boxed(lean_object* v_as_4530_, lean_object* v_i_4531_, lean_object* v_stop_4532_, lean_object* v_b_4533_){
_start:
{
size_t v_i_boxed_4534_; size_t v_stop_boxed_4535_; lean_object* v_res_4536_; 
v_i_boxed_4534_ = lean_unbox_usize(v_i_4531_);
lean_dec(v_i_4531_);
v_stop_boxed_4535_ = lean_unbox_usize(v_stop_4532_);
lean_dec(v_stop_4532_);
v_res_4536_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4530_, v_i_boxed_4534_, v_stop_boxed_4535_, v_b_4533_);
lean_dec_ref(v_as_4530_);
return v_res_4536_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip___redArg(lean_object* v_as_4537_){
_start:
{
lean_object* v___x_4538_; lean_object* v___x_4539_; lean_object* v___x_4540_; uint8_t v___x_4541_; 
v___x_4538_ = lean_unsigned_to_nat(0u);
v___x_4539_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v___x_4540_ = lean_array_get_size(v_as_4537_);
v___x_4541_ = lean_nat_dec_lt(v___x_4538_, v___x_4540_);
if (v___x_4541_ == 0)
{
return v___x_4539_;
}
else
{
size_t v___x_4542_; size_t v___x_4543_; lean_object* v___x_4544_; 
v___x_4542_ = ((size_t)0ULL);
v___x_4543_ = lean_usize_of_nat(v___x_4540_);
v___x_4544_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4537_, v___x_4542_, v___x_4543_, v___x_4539_);
return v___x_4544_;
}
}
}
LEAN_EXPORT lean_object* l_Array_unzip___redArg___boxed(lean_object* v_as_4545_){
_start:
{
lean_object* v_res_4546_; 
v_res_4546_ = l_Array_unzip___redArg(v_as_4545_);
lean_dec_ref(v_as_4545_);
return v_res_4546_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip(lean_object* v_00_u03b1_4547_, lean_object* v_00_u03b2_4548_, lean_object* v_as_4549_){
_start:
{
lean_object* v___x_4550_; 
v___x_4550_ = l_Array_unzip___redArg(v_as_4549_);
return v___x_4550_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip___boxed(lean_object* v_00_u03b1_4551_, lean_object* v_00_u03b2_4552_, lean_object* v_as_4553_){
_start:
{
lean_object* v_res_4554_; 
v_res_4554_ = l_Array_unzip(v_00_u03b1_4551_, v_00_u03b2_4552_, v_as_4553_);
lean_dec_ref(v_as_4553_);
return v_res_4554_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0(lean_object* v_00_u03b1_4555_, lean_object* v_00_u03b2_4556_, lean_object* v_as_4557_, size_t v_i_4558_, size_t v_stop_4559_, lean_object* v_b_4560_){
_start:
{
lean_object* v___x_4561_; 
v___x_4561_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4557_, v_i_4558_, v_stop_4559_, v_b_4560_);
return v___x_4561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___boxed(lean_object* v_00_u03b1_4562_, lean_object* v_00_u03b2_4563_, lean_object* v_as_4564_, lean_object* v_i_4565_, lean_object* v_stop_4566_, lean_object* v_b_4567_){
_start:
{
size_t v_i_boxed_4568_; size_t v_stop_boxed_4569_; lean_object* v_res_4570_; 
v_i_boxed_4568_ = lean_unbox_usize(v_i_4565_);
lean_dec(v_i_4565_);
v_stop_boxed_4569_ = lean_unbox_usize(v_stop_4566_);
lean_dec(v_stop_4566_);
v_res_4570_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0(v_00_u03b1_4562_, v_00_u03b2_4563_, v_as_4564_, v_i_boxed_4568_, v_stop_boxed_4569_, v_b_4567_);
lean_dec_ref(v_as_4564_);
return v_res_4570_;
}
}
LEAN_EXPORT lean_object* l_Array_replace___redArg(lean_object* v_inst_4571_, lean_object* v_xs_4572_, lean_object* v_a_4573_, lean_object* v_b_4574_){
_start:
{
lean_object* v___x_4575_; 
v___x_4575_ = l_Array_finIdxOf_x3f___redArg(v_inst_4571_, v_xs_4572_, v_a_4573_);
if (lean_obj_tag(v___x_4575_) == 0)
{
lean_dec(v_b_4574_);
return v_xs_4572_;
}
else
{
lean_object* v_val_4576_; lean_object* v___x_4577_; 
v_val_4576_ = lean_ctor_get(v___x_4575_, 0);
lean_inc(v_val_4576_);
lean_dec_ref_known(v___x_4575_, 1);
v___x_4577_ = lean_array_fset(v_xs_4572_, v_val_4576_, v_b_4574_);
lean_dec(v_val_4576_);
return v___x_4577_;
}
}
}
LEAN_EXPORT lean_object* l_Array_replace(lean_object* v_00_u03b1_4578_, lean_object* v_inst_4579_, lean_object* v_xs_4580_, lean_object* v_a_4581_, lean_object* v_b_4582_){
_start:
{
lean_object* v___x_4583_; 
v___x_4583_ = l_Array_replace___redArg(v_inst_4579_, v_xs_4580_, v_a_4581_, v_b_4582_);
return v___x_4583_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT___redArg(){
_start:
{
lean_object* v___x_4585_; 
v___x_4585_ = lean_box(0);
return v___x_4585_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT___redArg___boxed(lean_object* v___dummy_4586_){
_start:
{
lean_object* v_res_4587_; 
v_res_4587_ = l_Array_instLT___redArg();
return v_res_4587_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT(lean_object* v_00_u03b1_4588_, lean_object* v_inst_4589_){
_start:
{
lean_object* v___x_4590_; 
v___x_4590_ = lean_box(0);
return v___x_4590_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE___redArg(){
_start:
{
lean_object* v___x_4592_; 
v___x_4592_ = lean_box(0);
return v___x_4592_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE___redArg___boxed(lean_object* v___dummy_4593_){
_start:
{
lean_object* v_res_4594_; 
v_res_4594_ = l_Array_instLE___redArg();
return v_res_4594_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE(lean_object* v_00_u03b1_4595_, lean_object* v_inst_4596_){
_start:
{
lean_object* v___x_4597_; 
v___x_4597_ = lean_box(0);
return v___x_4597_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___redArg(lean_object* v_n_4598_, lean_object* v_a_4599_, lean_object* v_xs_4600_){
_start:
{
lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; lean_object* v___x_4604_; 
v___x_4601_ = lean_array_get_size(v_xs_4600_);
v___x_4602_ = lean_nat_sub(v_n_4598_, v___x_4601_);
v___x_4603_ = lean_mk_array(v___x_4602_, v_a_4599_);
v___x_4604_ = l_Array_append___redArg(v___x_4603_, v_xs_4600_);
return v___x_4604_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___redArg___boxed(lean_object* v_n_4605_, lean_object* v_a_4606_, lean_object* v_xs_4607_){
_start:
{
lean_object* v_res_4608_; 
v_res_4608_ = l_Array_leftpad___redArg(v_n_4605_, v_a_4606_, v_xs_4607_);
lean_dec_ref(v_xs_4607_);
lean_dec(v_n_4605_);
return v_res_4608_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad(lean_object* v_00_u03b1_4609_, lean_object* v_n_4610_, lean_object* v_a_4611_, lean_object* v_xs_4612_){
_start:
{
lean_object* v___x_4613_; 
v___x_4613_ = l_Array_leftpad___redArg(v_n_4610_, v_a_4611_, v_xs_4612_);
return v___x_4613_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___boxed(lean_object* v_00_u03b1_4614_, lean_object* v_n_4615_, lean_object* v_a_4616_, lean_object* v_xs_4617_){
_start:
{
lean_object* v_res_4618_; 
v_res_4618_ = l_Array_leftpad(v_00_u03b1_4614_, v_n_4615_, v_a_4616_, v_xs_4617_);
lean_dec_ref(v_xs_4617_);
lean_dec(v_n_4615_);
return v_res_4618_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___redArg(lean_object* v_n_4619_, lean_object* v_a_4620_, lean_object* v_xs_4621_){
_start:
{
lean_object* v___x_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; lean_object* v___x_4625_; 
v___x_4622_ = lean_array_get_size(v_xs_4621_);
v___x_4623_ = lean_nat_sub(v_n_4619_, v___x_4622_);
v___x_4624_ = lean_mk_array(v___x_4623_, v_a_4620_);
v___x_4625_ = l_Array_append___redArg(v_xs_4621_, v___x_4624_);
lean_dec_ref(v___x_4624_);
return v___x_4625_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___redArg___boxed(lean_object* v_n_4626_, lean_object* v_a_4627_, lean_object* v_xs_4628_){
_start:
{
lean_object* v_res_4629_; 
v_res_4629_ = l_Array_rightpad___redArg(v_n_4626_, v_a_4627_, v_xs_4628_);
lean_dec(v_n_4626_);
return v_res_4629_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad(lean_object* v_00_u03b1_4630_, lean_object* v_n_4631_, lean_object* v_a_4632_, lean_object* v_xs_4633_){
_start:
{
lean_object* v___x_4634_; 
v___x_4634_ = l_Array_rightpad___redArg(v_n_4631_, v_a_4632_, v_xs_4633_);
return v___x_4634_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___boxed(lean_object* v_00_u03b1_4635_, lean_object* v_n_4636_, lean_object* v_a_4637_, lean_object* v_xs_4638_){
_start:
{
lean_object* v_res_4639_; 
v_res_4639_ = l_Array_rightpad(v_00_u03b1_4635_, v_n_4636_, v_a_4637_, v_xs_4638_);
lean_dec(v_n_4636_);
return v_res_4639_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0(lean_object* v_x_4640_){
_start:
{
lean_inc(v_x_4640_);
return v_x_4640_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0___boxed(lean_object* v_x_4641_){
_start:
{
lean_object* v_res_4642_; 
v_res_4642_ = l_Array_reduceOption___redArg___lam__0(v_x_4641_);
lean_dec(v_x_4641_);
return v_res_4642_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg(lean_object* v_as_4644_){
_start:
{
lean_object* v___f_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; 
v___f_4645_ = ((lean_object*)(l_Array_reduceOption___redArg___closed__0));
v___x_4646_ = lean_unsigned_to_nat(0u);
v___x_4647_ = lean_array_get_size(v_as_4644_);
v___x_4648_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4649_ = l_Array_filterMapM___redArg(v___x_4648_, v___f_4645_, v_as_4644_, v___x_4646_, v___x_4647_);
return v___x_4649_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption(lean_object* v_00_u03b1_4650_, lean_object* v_as_4651_){
_start:
{
lean_object* v___f_4652_; lean_object* v___x_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; 
v___f_4652_ = ((lean_object*)(l_Array_reduceOption___redArg___closed__0));
v___x_4653_ = lean_unsigned_to_nat(0u);
v___x_4654_ = lean_array_get_size(v_as_4651_);
v___x_4655_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4656_ = l_Array_filterMapM___redArg(v___x_4655_, v___f_4652_, v_as_4651_, v___x_4653_, v___x_4654_);
return v___x_4656_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg___lam__0(lean_object* v_inst_4657_, lean_object* v_x1_4658_, lean_object* v_x2_4659_){
_start:
{
lean_object* v_fst_4660_; lean_object* v_snd_4661_; lean_object* v___x_4662_; uint8_t v___x_4663_; 
v_fst_4660_ = lean_ctor_get(v_x1_4658_, 0);
v_snd_4661_ = lean_ctor_get(v_x1_4658_, 1);
lean_inc(v_fst_4660_);
lean_inc(v_x2_4659_);
v___x_4662_ = lean_apply_2(v_inst_4657_, v_x2_4659_, v_fst_4660_);
v___x_4663_ = lean_unbox(v___x_4662_);
if (v___x_4663_ == 0)
{
lean_object* v___x_4665_; uint8_t v_isShared_4666_; uint8_t v_isSharedCheck_4671_; 
lean_inc(v_snd_4661_);
lean_inc(v_fst_4660_);
v_isSharedCheck_4671_ = !lean_is_exclusive(v_x1_4658_);
if (v_isSharedCheck_4671_ == 0)
{
lean_object* v_unused_4672_; lean_object* v_unused_4673_; 
v_unused_4672_ = lean_ctor_get(v_x1_4658_, 1);
lean_dec(v_unused_4672_);
v_unused_4673_ = lean_ctor_get(v_x1_4658_, 0);
lean_dec(v_unused_4673_);
v___x_4665_ = v_x1_4658_;
v_isShared_4666_ = v_isSharedCheck_4671_;
goto v_resetjp_4664_;
}
else
{
lean_dec(v_x1_4658_);
v___x_4665_ = lean_box(0);
v_isShared_4666_ = v_isSharedCheck_4671_;
goto v_resetjp_4664_;
}
v_resetjp_4664_:
{
lean_object* v___x_4667_; lean_object* v___x_4669_; 
v___x_4667_ = lean_array_push(v_snd_4661_, v_fst_4660_);
if (v_isShared_4666_ == 0)
{
lean_ctor_set(v___x_4665_, 1, v___x_4667_);
lean_ctor_set(v___x_4665_, 0, v_x2_4659_);
v___x_4669_ = v___x_4665_;
goto v_reusejp_4668_;
}
else
{
lean_object* v_reuseFailAlloc_4670_; 
v_reuseFailAlloc_4670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4670_, 0, v_x2_4659_);
lean_ctor_set(v_reuseFailAlloc_4670_, 1, v___x_4667_);
v___x_4669_ = v_reuseFailAlloc_4670_;
goto v_reusejp_4668_;
}
v_reusejp_4668_:
{
return v___x_4669_;
}
}
}
else
{
lean_dec(v_x2_4659_);
return v_x1_4658_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg(lean_object* v_inst_4674_, lean_object* v_as_4675_){
_start:
{
lean_object* v___x_4676_; lean_object* v___x_4677_; uint8_t v___x_4678_; 
v___x_4676_ = lean_unsigned_to_nat(0u);
v___x_4677_ = lean_array_get_size(v_as_4675_);
v___x_4678_ = lean_nat_dec_lt(v___x_4676_, v___x_4677_);
if (v___x_4678_ == 0)
{
lean_object* v___x_4679_; 
lean_dec_ref(v_as_4675_);
lean_dec_ref(v_inst_4674_);
v___x_4679_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
return v___x_4679_;
}
else
{
lean_object* v___f_4680_; lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___x_4683_; lean_object* v___x_4684_; size_t v___x_4685_; size_t v___x_4686_; lean_object* v___x_4687_; lean_object* v_fst_4688_; lean_object* v_snd_4689_; lean_object* v___x_4690_; 
v___f_4680_ = lean_alloc_closure((void*)(l_Array_eraseReps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4680_, 0, v_inst_4674_);
v___x_4681_ = lean_array_fget_borrowed(v_as_4675_, v___x_4676_);
v___x_4682_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4683_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
lean_inc(v___x_4681_);
v___x_4684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4684_, 0, v___x_4681_);
lean_ctor_set(v___x_4684_, 1, v___x_4682_);
v___x_4685_ = ((size_t)0ULL);
v___x_4686_ = lean_usize_of_nat(v___x_4677_);
v___x_4687_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4683_, v___f_4680_, v_as_4675_, v___x_4685_, v___x_4686_, v___x_4684_);
v_fst_4688_ = lean_ctor_get(v___x_4687_, 0);
lean_inc(v_fst_4688_);
v_snd_4689_ = lean_ctor_get(v___x_4687_, 1);
lean_inc(v_snd_4689_);
lean_dec(v___x_4687_);
v___x_4690_ = lean_array_push(v_snd_4689_, v_fst_4688_);
return v___x_4690_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps(lean_object* v_00_u03b1_4691_, lean_object* v_inst_4692_, lean_object* v_as_4693_){
_start:
{
lean_object* v___x_4694_; 
v___x_4694_ = l_Array_eraseReps___redArg(v_inst_4692_, v_as_4693_);
return v___x_4694_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(lean_object* v_inst_4695_, lean_object* v_as_4696_, lean_object* v_a_4697_, lean_object* v_x_4698_){
_start:
{
lean_object* v_zero_4699_; uint8_t v_isZero_4700_; 
v_zero_4699_ = lean_unsigned_to_nat(0u);
v_isZero_4700_ = lean_nat_dec_eq(v_x_4698_, v_zero_4699_);
if (v_isZero_4700_ == 1)
{
lean_dec(v_x_4698_);
lean_dec(v_a_4697_);
lean_dec_ref(v_inst_4695_);
return v_isZero_4700_;
}
else
{
lean_object* v_one_4701_; lean_object* v_n_4702_; lean_object* v___x_4703_; lean_object* v___x_4704_; uint8_t v___x_4705_; 
v_one_4701_ = lean_unsigned_to_nat(1u);
v_n_4702_ = lean_nat_sub(v_x_4698_, v_one_4701_);
lean_dec(v_x_4698_);
v___x_4703_ = lean_array_fget_borrowed(v_as_4696_, v_n_4702_);
lean_inc_ref(v_inst_4695_);
lean_inc(v___x_4703_);
lean_inc(v_a_4697_);
v___x_4704_ = lean_apply_2(v_inst_4695_, v_a_4697_, v___x_4703_);
v___x_4705_ = lean_unbox(v___x_4704_);
if (v___x_4705_ == 0)
{
v_x_4698_ = v_n_4702_;
goto _start;
}
else
{
lean_dec(v_n_4702_);
lean_dec(v_a_4697_);
lean_dec_ref(v_inst_4695_);
return v_isZero_4700_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg___boxed(lean_object* v_inst_4707_, lean_object* v_as_4708_, lean_object* v_a_4709_, lean_object* v_x_4710_){
_start:
{
uint8_t v_res_4711_; lean_object* v_r_4712_; 
v_res_4711_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4707_, v_as_4708_, v_a_4709_, v_x_4710_);
lean_dec_ref(v_as_4708_);
v_r_4712_ = lean_box(v_res_4711_);
return v_r_4712_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux(lean_object* v_00_u03b1_4713_, lean_object* v_inst_4714_, lean_object* v_as_4715_, lean_object* v_a_4716_, lean_object* v_x_4717_, lean_object* v_x_4718_){
_start:
{
uint8_t v___x_4719_; 
v___x_4719_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4714_, v_as_4715_, v_a_4716_, v_x_4717_);
return v___x_4719_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___boxed(lean_object* v_00_u03b1_4720_, lean_object* v_inst_4721_, lean_object* v_as_4722_, lean_object* v_a_4723_, lean_object* v_x_4724_, lean_object* v_x_4725_){
_start:
{
uint8_t v_res_4726_; lean_object* v_r_4727_; 
v_res_4726_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux(v_00_u03b1_4720_, v_inst_4721_, v_as_4722_, v_a_4723_, v_x_4724_, v_x_4725_);
lean_dec_ref(v_as_4722_);
v_r_4727_ = lean_box(v_res_4726_);
return v_r_4727_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(lean_object* v_inst_4728_, lean_object* v_as_4729_, lean_object* v_i_4730_){
_start:
{
lean_object* v___x_4731_; uint8_t v___x_4732_; 
v___x_4731_ = lean_array_get_size(v_as_4729_);
v___x_4732_ = lean_nat_dec_lt(v_i_4730_, v___x_4731_);
if (v___x_4732_ == 0)
{
uint8_t v___x_4733_; 
lean_dec(v_i_4730_);
lean_dec_ref(v_inst_4728_);
v___x_4733_ = 1;
return v___x_4733_;
}
else
{
lean_object* v___x_4734_; uint8_t v___x_4735_; 
v___x_4734_ = lean_array_fget_borrowed(v_as_4729_, v_i_4730_);
lean_inc(v_i_4730_);
lean_inc(v___x_4734_);
lean_inc_ref(v_inst_4728_);
v___x_4735_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4728_, v_as_4729_, v___x_4734_, v_i_4730_);
if (v___x_4735_ == 0)
{
lean_dec(v_i_4730_);
lean_dec_ref(v_inst_4728_);
return v___x_4735_;
}
else
{
lean_object* v___x_4736_; lean_object* v___x_4737_; 
v___x_4736_ = lean_unsigned_to_nat(1u);
v___x_4737_ = lean_nat_add(v_i_4730_, v___x_4736_);
lean_dec(v_i_4730_);
v_i_4730_ = v___x_4737_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg___boxed(lean_object* v_inst_4739_, lean_object* v_as_4740_, lean_object* v_i_4741_){
_start:
{
uint8_t v_res_4742_; lean_object* v_r_4743_; 
v_res_4742_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4739_, v_as_4740_, v_i_4741_);
lean_dec_ref(v_as_4740_);
v_r_4743_ = lean_box(v_res_4742_);
return v_r_4743_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux(lean_object* v_00_u03b1_4744_, lean_object* v_inst_4745_, lean_object* v_as_4746_, lean_object* v_i_4747_){
_start:
{
uint8_t v___x_4748_; 
v___x_4748_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4745_, v_as_4746_, v_i_4747_);
return v___x_4748_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___boxed(lean_object* v_00_u03b1_4749_, lean_object* v_inst_4750_, lean_object* v_as_4751_, lean_object* v_i_4752_){
_start:
{
uint8_t v_res_4753_; lean_object* v_r_4754_; 
v_res_4753_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux(v_00_u03b1_4749_, v_inst_4750_, v_as_4751_, v_i_4752_);
lean_dec_ref(v_as_4751_);
v_r_4754_ = lean_box(v_res_4753_);
return v_r_4754_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff___redArg(lean_object* v_inst_4755_, lean_object* v_as_4756_){
_start:
{
lean_object* v___x_4757_; uint8_t v___x_4758_; 
v___x_4757_ = lean_unsigned_to_nat(0u);
v___x_4758_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4755_, v_as_4756_, v___x_4757_);
return v___x_4758_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___redArg___boxed(lean_object* v_inst_4759_, lean_object* v_as_4760_){
_start:
{
uint8_t v_res_4761_; lean_object* v_r_4762_; 
v_res_4761_ = l_Array_allDiff___redArg(v_inst_4759_, v_as_4760_);
lean_dec_ref(v_as_4760_);
v_r_4762_ = lean_box(v_res_4761_);
return v_r_4762_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff(lean_object* v_00_u03b1_4763_, lean_object* v_inst_4764_, lean_object* v_as_4765_){
_start:
{
uint8_t v___x_4766_; 
v___x_4766_ = l_Array_allDiff___redArg(v_inst_4764_, v_as_4765_);
return v___x_4766_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___boxed(lean_object* v_00_u03b1_4767_, lean_object* v_inst_4768_, lean_object* v_as_4769_){
_start:
{
uint8_t v_res_4770_; lean_object* v_r_4771_; 
v_res_4770_ = l_Array_allDiff(v_00_u03b1_4767_, v_inst_4768_, v_as_4769_);
lean_dec_ref(v_as_4769_);
v_r_4771_ = lean_box(v_res_4770_);
return v_r_4771_;
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0(uint8_t v___x_4772_, lean_object* v_x1_4773_, lean_object* v_x2_4774_){
_start:
{
lean_object* v_fst_4775_; uint8_t v___x_4776_; 
v_fst_4775_ = lean_ctor_get(v_x1_4773_, 0);
v___x_4776_ = lean_unbox(v_fst_4775_);
if (v___x_4776_ == 0)
{
lean_object* v_snd_4777_; lean_object* v___x_4779_; uint8_t v_isShared_4780_; uint8_t v_isSharedCheck_4785_; 
lean_dec(v_x2_4774_);
v_snd_4777_ = lean_ctor_get(v_x1_4773_, 1);
v_isSharedCheck_4785_ = !lean_is_exclusive(v_x1_4773_);
if (v_isSharedCheck_4785_ == 0)
{
lean_object* v_unused_4786_; 
v_unused_4786_ = lean_ctor_get(v_x1_4773_, 0);
lean_dec(v_unused_4786_);
v___x_4779_ = v_x1_4773_;
v_isShared_4780_ = v_isSharedCheck_4785_;
goto v_resetjp_4778_;
}
else
{
lean_inc(v_snd_4777_);
lean_dec(v_x1_4773_);
v___x_4779_ = lean_box(0);
v_isShared_4780_ = v_isSharedCheck_4785_;
goto v_resetjp_4778_;
}
v_resetjp_4778_:
{
lean_object* v___x_4781_; lean_object* v___x_4783_; 
v___x_4781_ = lean_box(v___x_4772_);
if (v_isShared_4780_ == 0)
{
lean_ctor_set(v___x_4779_, 0, v___x_4781_);
v___x_4783_ = v___x_4779_;
goto v_reusejp_4782_;
}
else
{
lean_object* v_reuseFailAlloc_4784_; 
v_reuseFailAlloc_4784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4784_, 0, v___x_4781_);
lean_ctor_set(v_reuseFailAlloc_4784_, 1, v_snd_4777_);
v___x_4783_ = v_reuseFailAlloc_4784_;
goto v_reusejp_4782_;
}
v_reusejp_4782_:
{
return v___x_4783_;
}
}
}
else
{
lean_object* v_snd_4787_; lean_object* v___x_4789_; uint8_t v_isShared_4790_; uint8_t v_isSharedCheck_4797_; 
v_snd_4787_ = lean_ctor_get(v_x1_4773_, 1);
v_isSharedCheck_4797_ = !lean_is_exclusive(v_x1_4773_);
if (v_isSharedCheck_4797_ == 0)
{
lean_object* v_unused_4798_; 
v_unused_4798_ = lean_ctor_get(v_x1_4773_, 0);
lean_dec(v_unused_4798_);
v___x_4789_ = v_x1_4773_;
v_isShared_4790_ = v_isSharedCheck_4797_;
goto v_resetjp_4788_;
}
else
{
lean_inc(v_snd_4787_);
lean_dec(v_x1_4773_);
v___x_4789_ = lean_box(0);
v_isShared_4790_ = v_isSharedCheck_4797_;
goto v_resetjp_4788_;
}
v_resetjp_4788_:
{
uint8_t v___x_4791_; lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4795_; 
v___x_4791_ = 0;
v___x_4792_ = lean_array_push(v_snd_4787_, v_x2_4774_);
v___x_4793_ = lean_box(v___x_4791_);
if (v_isShared_4790_ == 0)
{
lean_ctor_set(v___x_4789_, 1, v___x_4792_);
lean_ctor_set(v___x_4789_, 0, v___x_4793_);
v___x_4795_ = v___x_4789_;
goto v_reusejp_4794_;
}
else
{
lean_object* v_reuseFailAlloc_4796_; 
v_reuseFailAlloc_4796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4796_, 0, v___x_4793_);
lean_ctor_set(v_reuseFailAlloc_4796_, 1, v___x_4792_);
v___x_4795_ = v_reuseFailAlloc_4796_;
goto v_reusejp_4794_;
}
v_reusejp_4794_:
{
return v___x_4795_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0___boxed(lean_object* v___x_4799_, lean_object* v_x1_4800_, lean_object* v_x2_4801_){
_start:
{
uint8_t v___x_137__boxed_4802_; lean_object* v_res_4803_; 
v___x_137__boxed_4802_ = lean_unbox(v___x_4799_);
v_res_4803_ = l_Array_getEvenElems___redArg___lam__0(v___x_137__boxed_4802_, v_x1_4800_, v_x2_4801_);
return v_res_4803_;
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg(lean_object* v_as_4804_){
_start:
{
lean_object* v___x_4805_; lean_object* v___x_4806_; lean_object* v___x_4807_; lean_object* v___x_4808_; uint8_t v___x_4809_; 
v___x_4805_ = lean_unsigned_to_nat(0u);
v___x_4806_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_4807_ = lean_array_get_size(v_as_4804_);
v___x_4808_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4809_ = lean_nat_dec_lt(v___x_4805_, v___x_4807_);
if (v___x_4809_ == 0)
{
lean_dec_ref(v_as_4804_);
return v___x_4806_;
}
else
{
lean_object* v___x_4810_; lean_object* v___f_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; size_t v___x_4814_; size_t v___x_4815_; lean_object* v___x_4816_; lean_object* v_snd_4817_; 
v___x_4810_ = lean_box(v___x_4809_);
v___f_4811_ = lean_alloc_closure((void*)(l_Array_getEvenElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4811_, 0, v___x_4810_);
v___x_4812_ = lean_box(v___x_4809_);
v___x_4813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4813_, 0, v___x_4812_);
lean_ctor_set(v___x_4813_, 1, v___x_4806_);
v___x_4814_ = ((size_t)0ULL);
v___x_4815_ = lean_usize_of_nat(v___x_4807_);
v___x_4816_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4808_, v___f_4811_, v_as_4804_, v___x_4814_, v___x_4815_, v___x_4813_);
v_snd_4817_ = lean_ctor_get(v___x_4816_, 1);
lean_inc(v_snd_4817_);
lean_dec(v___x_4816_);
return v_snd_4817_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems(lean_object* v_00_u03b1_4818_, lean_object* v_as_4819_){
_start:
{
lean_object* v___x_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4823_; uint8_t v___x_4824_; 
v___x_4820_ = lean_unsigned_to_nat(0u);
v___x_4821_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_4822_ = lean_array_get_size(v_as_4819_);
v___x_4823_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4824_ = lean_nat_dec_lt(v___x_4820_, v___x_4822_);
if (v___x_4824_ == 0)
{
lean_dec_ref(v_as_4819_);
return v___x_4821_;
}
else
{
lean_object* v___x_4825_; lean_object* v___f_4826_; lean_object* v___x_4827_; lean_object* v___x_4828_; size_t v___x_4829_; size_t v___x_4830_; lean_object* v___x_4831_; lean_object* v_snd_4832_; 
v___x_4825_ = lean_box(v___x_4824_);
v___f_4826_ = lean_alloc_closure((void*)(l_Array_getEvenElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4826_, 0, v___x_4825_);
v___x_4827_ = lean_box(v___x_4824_);
v___x_4828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4828_, 0, v___x_4827_);
lean_ctor_set(v___x_4828_, 1, v___x_4821_);
v___x_4829_ = ((size_t)0ULL);
v___x_4830_ = lean_usize_of_nat(v___x_4822_);
v___x_4831_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4823_, v___f_4826_, v_as_4819_, v___x_4829_, v___x_4830_, v___x_4828_);
v_snd_4832_ = lean_ctor_get(v___x_4831_, 1);
lean_inc(v_snd_4832_);
lean_dec(v___x_4831_);
return v_snd_4832_;
}
}
}
static lean_object* _init_l_Array_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_4838_; lean_object* v___x_4839_; 
v___x_4838_ = ((lean_object*)(l_term_x23_x5b___x2c_x5d___closed__4));
v___x_4839_ = lean_string_length(v___x_4838_);
return v___x_4839_;
}
}
static lean_object* _init_l_Array_repr___redArg___closed__3(void){
_start:
{
lean_object* v___x_4840_; lean_object* v___x_4841_; 
v___x_4840_ = lean_obj_once(&l_Array_repr___redArg___closed__2, &l_Array_repr___redArg___closed__2_once, _init_l_Array_repr___redArg___closed__2);
v___x_4841_ = lean_nat_to_int(v___x_4840_);
return v___x_4841_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___redArg(lean_object* v_inst_4849_, lean_object* v_xs_4850_){
_start:
{
lean_object* v___x_4851_; lean_object* v___x_4852_; uint8_t v___x_4853_; 
v___x_4851_ = lean_array_get_size(v_xs_4850_);
v___x_4852_ = lean_unsigned_to_nat(0u);
v___x_4853_ = lean_nat_dec_eq(v___x_4851_, v___x_4852_);
if (v___x_4853_ == 0)
{
lean_object* v_x_4854_; lean_object* v___x_4855_; lean_object* v___x_4856_; lean_object* v___x_4857_; lean_object* v___x_4858_; lean_object* v___x_4859_; lean_object* v___x_4860_; lean_object* v___x_4861_; lean_object* v___x_4862_; lean_object* v___x_4863_; lean_object* v___x_4864_; 
v_x_4854_ = lean_alloc_closure((void*)(l_repr), 3, 2);
lean_closure_set(v_x_4854_, 0, lean_box(0));
lean_closure_set(v_x_4854_, 1, v_inst_4849_);
v___x_4855_ = lean_array_to_list(v_xs_4850_);
v___x_4856_ = ((lean_object*)(l_Array_repr___redArg___closed__1));
v___x_4857_ = l_Std_Format_joinSep___redArg(v_x_4854_, v___x_4855_, v___x_4856_);
v___x_4858_ = lean_obj_once(&l_Array_repr___redArg___closed__3, &l_Array_repr___redArg___closed__3_once, _init_l_Array_repr___redArg___closed__3);
v___x_4859_ = ((lean_object*)(l_Array_repr___redArg___closed__4));
v___x_4860_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4860_, 0, v___x_4859_);
lean_ctor_set(v___x_4860_, 1, v___x_4857_);
v___x_4861_ = ((lean_object*)(l_Array_repr___redArg___closed__5));
v___x_4862_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4862_, 0, v___x_4860_);
lean_ctor_set(v___x_4862_, 1, v___x_4861_);
v___x_4863_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4863_, 0, v___x_4858_);
lean_ctor_set(v___x_4863_, 1, v___x_4862_);
v___x_4864_ = l_Std_Format_fill(v___x_4863_);
return v___x_4864_;
}
else
{
lean_object* v___x_4865_; 
lean_dec_ref(v_xs_4850_);
lean_dec_ref(v_inst_4849_);
v___x_4865_ = ((lean_object*)(l_Array_repr___redArg___closed__7));
return v___x_4865_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr(lean_object* v_00_u03b1_4866_, lean_object* v_inst_4867_, lean_object* v_xs_4868_){
_start:
{
lean_object* v___x_4869_; 
v___x_4869_ = l_Array_repr___redArg(v_inst_4867_, v_xs_4868_);
return v___x_4869_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0(lean_object* v_inst_4870_, lean_object* v_xs_4871_, lean_object* v_x_4872_){
_start:
{
lean_object* v___x_4873_; 
v___x_4873_ = l_Array_repr___redArg(v_inst_4870_, v_xs_4871_);
return v___x_4873_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0___boxed(lean_object* v_inst_4874_, lean_object* v_xs_4875_, lean_object* v_x_4876_){
_start:
{
lean_object* v_res_4877_; 
v_res_4877_ = l_Array_instRepr___redArg___lam__0(v_inst_4874_, v_xs_4875_, v_x_4876_);
lean_dec(v_x_4876_);
return v_res_4877_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg(lean_object* v_inst_4878_){
_start:
{
lean_object* v___f_4879_; 
v___f_4879_ = lean_alloc_closure((void*)(l_Array_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4879_, 0, v_inst_4878_);
return v___f_4879_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr(lean_object* v_00_u03b1_4880_, lean_object* v_inst_4881_){
_start:
{
lean_object* v___f_4882_; 
v___f_4882_ = lean_alloc_closure((void*)(l_Array_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4882_, 0, v_inst_4881_);
return v___f_4882_;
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
