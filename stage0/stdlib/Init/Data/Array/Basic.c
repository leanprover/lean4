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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__GetElem_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__GetElem_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__GetElem_x3f_match__1_splitter___redArg(lean_object* v_x_140_, lean_object* v_h__1_141_, lean_object* v_h__2_142_){
_start:
{
if (lean_obj_tag(v_x_140_) == 0)
{
lean_object* v___x_143_; lean_object* v___x_144_; 
lean_dec(v_h__1_141_);
v___x_143_ = lean_box(0);
v___x_144_ = lean_apply_1(v_h__2_142_, v___x_143_);
return v___x_144_;
}
else
{
lean_object* v_val_145_; lean_object* v___x_146_; 
lean_dec(v_h__2_142_);
v_val_145_ = lean_ctor_get(v_x_140_, 0);
lean_inc(v_val_145_);
lean_dec_ref_known(v_x_140_, 1);
v___x_146_ = lean_apply_1(v_h__1_141_, v_val_145_);
return v___x_146_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__GetElem_x3f_match__1_splitter(lean_object* v_elem_147_, lean_object* v_motive_148_, lean_object* v_x_149_, lean_object* v_h__1_150_, lean_object* v_h__2_151_){
_start:
{
if (lean_obj_tag(v_x_149_) == 0)
{
lean_object* v___x_152_; lean_object* v___x_153_; 
lean_dec(v_h__1_150_);
v___x_152_ = lean_box(0);
v___x_153_ = lean_apply_1(v_h__2_151_, v___x_152_);
return v___x_153_;
}
else
{
lean_object* v_val_154_; lean_object* v___x_155_; 
lean_dec(v_h__2_151_);
v_val_154_ = lean_ctor_get(v_x_149_, 0);
lean_inc(v_val_154_);
lean_dec_ref_known(v_x_149_, 1);
v___x_155_ = lean_apply_1(v_h__1_150_, v_val_154_);
return v___x_155_;
}
}
}
LEAN_EXPORT lean_object* l_Array_usize___boxed(lean_object* v_00_u03b1_158_, lean_object* v_xs_159_){
_start:
{
size_t v_res_160_; lean_object* v_r_161_; 
v_res_160_ = lean_array_size(v_xs_159_);
lean_dec_ref(v_xs_159_);
v_r_161_ = lean_box_usize(v_res_160_);
return v_r_161_;
}
}
LEAN_EXPORT lean_object* l_Array_uget___boxed(lean_object* v_00_u03b1_166_, lean_object* v_xs_167_, lean_object* v_i_168_, lean_object* v_h_169_){
_start:
{
size_t v_i_boxed_170_; lean_object* v_res_171_; 
v_i_boxed_170_ = lean_unbox_usize(v_i_168_);
lean_dec(v_i_168_);
v_res_171_ = lean_array_uget(v_xs_167_, v_i_boxed_170_);
lean_dec_ref(v_xs_167_);
return v_res_171_;
}
}
LEAN_EXPORT lean_object* l_Array_ugetBorrowed___boxed(lean_object* v_00_u03b1_176_, lean_object* v_xs_177_, lean_object* v_i_178_, lean_object* v_h_179_){
_start:
{
size_t v_i_boxed_180_; lean_object* v_res_181_; 
v_i_boxed_180_ = lean_unbox_usize(v_i_178_);
lean_dec(v_i_178_);
v_res_181_ = lean_array_uget_borrowed(v_xs_177_, v_i_boxed_180_);
lean_dec_ref(v_xs_177_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Array_uset___boxed(lean_object* v_00_u03b1_187_, lean_object* v_xs_188_, lean_object* v_i_189_, lean_object* v_v_190_, lean_object* v_h_191_){
_start:
{
size_t v_i_boxed_192_; lean_object* v_res_193_; 
v_i_boxed_192_ = lean_unbox_usize(v_i_189_);
lean_dec(v_i_189_);
v_res_193_ = lean_array_uset(v_xs_188_, v_i_boxed_192_, v_v_190_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_Array_pop___boxed(lean_object* v_00_u03b1_196_, lean_object* v_xs_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = lean_array_pop(v_xs_197_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_Array_markLinear___boxed(lean_object* v_00_u03b1_201_, lean_object* v_xs_202_){
_start:
{
lean_object* v_res_203_; 
v_res_203_ = lean_array_mark_linear(v_xs_202_);
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l_Array_propagateMark___boxed(lean_object* v_00_u03b1_208_, lean_object* v_00_u03b2_209_, lean_object* v_xs_210_, lean_object* v_ys_211_){
_start:
{
lean_object* v_res_212_; 
v_res_212_ = lean_array_propagate_mark(v_xs_210_, v_ys_211_);
lean_dec_ref(v_xs_210_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l_Array_replicate___boxed(lean_object* v_00_u03b1_216_, lean_object* v_n_217_, lean_object* v_v_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = lean_mk_array(v_n_217_, v_v_218_);
return v_res_219_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__9(void){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; 
v___x_239_ = ((lean_object*)(l_Array_swap___auto__1___closed__8));
v___x_240_ = l_Lean_mkAtom(v___x_239_);
return v___x_240_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__10(void){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_241_ = lean_obj_once(&l_Array_swap___auto__1___closed__9, &l_Array_swap___auto__1___closed__9_once, _init_l_Array_swap___auto__1___closed__9);
v___x_242_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_243_ = lean_array_push(v___x_242_, v___x_241_);
return v___x_243_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__11(void){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_244_ = lean_obj_once(&l_Array_swap___auto__1___closed__10, &l_Array_swap___auto__1___closed__10_once, _init_l_Array_swap___auto__1___closed__10);
v___x_245_ = ((lean_object*)(l_Array_swap___auto__1___closed__7));
v___x_246_ = lean_box(2);
v___x_247_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_247_, 0, v___x_246_);
lean_ctor_set(v___x_247_, 1, v___x_245_);
lean_ctor_set(v___x_247_, 2, v___x_244_);
return v___x_247_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__12(void){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_248_ = lean_obj_once(&l_Array_swap___auto__1___closed__11, &l_Array_swap___auto__1___closed__11_once, _init_l_Array_swap___auto__1___closed__11);
v___x_249_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_250_ = lean_array_push(v___x_249_, v___x_248_);
return v___x_250_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__13(void){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_251_ = lean_obj_once(&l_Array_swap___auto__1___closed__12, &l_Array_swap___auto__1___closed__12_once, _init_l_Array_swap___auto__1___closed__12);
v___x_252_ = ((lean_object*)(l___aux__Init__Data__Array__Basic______macroRules__term_x23_x5b___x2c_x5d__1___closed__13));
v___x_253_ = lean_box(2);
v___x_254_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_254_, 0, v___x_253_);
lean_ctor_set(v___x_254_, 1, v___x_252_);
lean_ctor_set(v___x_254_, 2, v___x_251_);
return v___x_254_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__14(void){
_start:
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_255_ = lean_obj_once(&l_Array_swap___auto__1___closed__13, &l_Array_swap___auto__1___closed__13_once, _init_l_Array_swap___auto__1___closed__13);
v___x_256_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_257_ = lean_array_push(v___x_256_, v___x_255_);
return v___x_257_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__15(void){
_start:
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
v___x_258_ = lean_obj_once(&l_Array_swap___auto__1___closed__14, &l_Array_swap___auto__1___closed__14_once, _init_l_Array_swap___auto__1___closed__14);
v___x_259_ = ((lean_object*)(l_Array_swap___auto__1___closed__5));
v___x_260_ = lean_box(2);
v___x_261_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_261_, 0, v___x_260_);
lean_ctor_set(v___x_261_, 1, v___x_259_);
lean_ctor_set(v___x_261_, 2, v___x_258_);
return v___x_261_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__16(void){
_start:
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
v___x_262_ = lean_obj_once(&l_Array_swap___auto__1___closed__15, &l_Array_swap___auto__1___closed__15_once, _init_l_Array_swap___auto__1___closed__15);
v___x_263_ = ((lean_object*)(l_Array_swap___auto__1___closed__3));
v___x_264_ = lean_array_push(v___x_263_, v___x_262_);
return v___x_264_;
}
}
static lean_object* _init_l_Array_swap___auto__1___closed__17(void){
_start:
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_265_ = lean_obj_once(&l_Array_swap___auto__1___closed__16, &l_Array_swap___auto__1___closed__16_once, _init_l_Array_swap___auto__1___closed__16);
v___x_266_ = ((lean_object*)(l_Array_swap___auto__1___closed__2));
v___x_267_ = lean_box(2);
v___x_268_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_268_, 0, v___x_267_);
lean_ctor_set(v___x_268_, 1, v___x_266_);
lean_ctor_set(v___x_268_, 2, v___x_265_);
return v___x_268_;
}
}
static lean_object* _init_l_Array_swap___auto__1(void){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_269_;
}
}
static lean_object* _init_l_Array_swap___auto__3(void){
_start:
{
lean_object* v___x_270_; 
v___x_270_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Array_swap___boxed(lean_object* v_00_u03b1_277_, lean_object* v_xs_278_, lean_object* v_i_279_, lean_object* v_j_280_, lean_object* v_hi_281_, lean_object* v_hj_282_){
_start:
{
lean_object* v_res_283_; 
v_res_283_ = lean_array_fswap(v_xs_278_, v_i_279_, v_j_280_);
lean_dec(v_j_280_);
lean_dec(v_i_279_);
return v_res_283_;
}
}
LEAN_EXPORT lean_object* l_Array_swapIfInBounds___boxed(lean_object* v_00_u03b1_288_, lean_object* v_xs_289_, lean_object* v_i_290_, lean_object* v_j_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = lean_array_swap(v_xs_289_, v_i_290_, v_j_291_);
lean_dec(v_j_291_);
lean_dec(v_i_290_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0(lean_object* v_xs_293_, size_t v_i_294_, lean_object* v_h_295_){
_start:
{
lean_object* v___x_296_; 
v___x_296_ = lean_array_uget_borrowed(v_xs_293_, v_i_294_);
lean_inc(v___x_296_);
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0___boxed(lean_object* v_xs_297_, lean_object* v_i_298_, lean_object* v_h_299_){
_start:
{
size_t v_i_boxed_300_; lean_object* v_res_301_; 
v_i_boxed_300_ = lean_unbox_usize(v_i_298_);
lean_dec(v_i_298_);
v_res_301_ = l_Array_instGetElemUSizeLtNatToNatSize___redArg___lam__0(v_xs_297_, v_i_boxed_300_, v_h_299_);
lean_dec_ref(v_xs_297_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg(){
_start:
{
lean_object* v___f_304_; 
v___f_304_ = ((lean_object*)(l_Array_instGetElemUSizeLtNatToNatSize___redArg___closed__0));
return v___f_304_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize___redArg___boxed(lean_object* v___dummy_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l_Array_instGetElemUSizeLtNatToNatSize___redArg();
return v_res_306_;
}
}
LEAN_EXPORT lean_object* l_Array_instGetElemUSizeLtNatToNatSize(lean_object* v_00_u03b1_307_){
_start:
{
lean_object* v___f_308_; 
v___f_308_ = ((lean_object*)(l_Array_instGetElemUSizeLtNatToNatSize___redArg___closed__0));
return v___f_308_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_312_; 
v___x_312_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
return v___x_312_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection___redArg___boxed(lean_object* v___dummy_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = l_Array_instEmptyCollection___redArg();
return v_res_314_;
}
}
static lean_object* _init_l_Array_instEmptyCollection___closed__0(void){
_start:
{
lean_object* v___x_315_; 
v___x_315_ = l_Array_instEmptyCollection___redArg();
return v___x_315_;
}
}
LEAN_EXPORT lean_object* l_Array_instEmptyCollection(lean_object* v_00_u03b1_316_){
_start:
{
lean_object* v___x_317_; 
v___x_317_ = lean_obj_once(&l_Array_instEmptyCollection___closed__0, &l_Array_instEmptyCollection___closed__0_once, _init_l_Array_instEmptyCollection___closed__0);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited___redArg(){
_start:
{
lean_object* v___x_319_; 
v___x_319_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited___redArg___boxed(lean_object* v___dummy_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Array_instInhabited___redArg();
return v_res_321_;
}
}
static lean_object* _init_l_Array_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_322_; 
v___x_322_ = l_Array_instInhabited___redArg();
return v___x_322_;
}
}
LEAN_EXPORT lean_object* l_Array_instInhabited(lean_object* v_00_u03b1_323_){
_start:
{
lean_object* v___x_324_; 
v___x_324_ = lean_obj_once(&l_Array_instInhabited___closed__0, &l_Array_instInhabited___closed__0_once, _init_l_Array_instInhabited___closed__0);
return v___x_324_;
}
}
LEAN_EXPORT uint8_t l_Array_isEmpty___redArg(lean_object* v_xs_325_){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_326_ = lean_array_get_size(v_xs_325_);
v___x_327_ = lean_unsigned_to_nat(0u);
v___x_328_ = lean_nat_dec_eq(v___x_326_, v___x_327_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l_Array_isEmpty___redArg___boxed(lean_object* v_xs_329_){
_start:
{
uint8_t v_res_330_; lean_object* v_r_331_; 
v_res_330_ = l_Array_isEmpty___redArg(v_xs_329_);
lean_dec_ref(v_xs_329_);
v_r_331_ = lean_box(v_res_330_);
return v_r_331_;
}
}
LEAN_EXPORT uint8_t l_Array_isEmpty(lean_object* v_00_u03b1_332_, lean_object* v_xs_333_){
_start:
{
lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_334_ = lean_array_get_size(v_xs_333_);
v___x_335_ = lean_unsigned_to_nat(0u);
v___x_336_ = lean_nat_dec_eq(v___x_334_, v___x_335_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* l_Array_isEmpty___boxed(lean_object* v_00_u03b1_337_, lean_object* v_xs_338_){
_start:
{
uint8_t v_res_339_; lean_object* v_r_340_; 
v_res_339_ = l_Array_isEmpty(v_00_u03b1_337_, v_xs_338_);
lean_dec_ref(v_xs_338_);
v_r_340_ = lean_box(v_res_339_);
return v_r_340_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___redArg(lean_object* v_xs_341_, lean_object* v_ys_342_, lean_object* v_p_343_, lean_object* v_x_344_){
_start:
{
lean_object* v_zero_345_; uint8_t v_isZero_346_; 
v_zero_345_ = lean_unsigned_to_nat(0u);
v_isZero_346_ = lean_nat_dec_eq(v_x_344_, v_zero_345_);
if (v_isZero_346_ == 1)
{
lean_dec(v_x_344_);
lean_dec_ref(v_p_343_);
return v_isZero_346_;
}
else
{
lean_object* v_one_347_; lean_object* v_n_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
v_one_347_ = lean_unsigned_to_nat(1u);
v_n_348_ = lean_nat_sub(v_x_344_, v_one_347_);
lean_dec(v_x_344_);
v___x_349_ = lean_array_fget_borrowed(v_xs_341_, v_n_348_);
v___x_350_ = lean_array_fget_borrowed(v_ys_342_, v_n_348_);
lean_inc_ref(v_p_343_);
lean_inc(v___x_350_);
lean_inc(v___x_349_);
v___x_351_ = lean_apply_2(v_p_343_, v___x_349_, v___x_350_);
v___x_352_ = lean_unbox(v___x_351_);
if (v___x_352_ == 0)
{
uint8_t v___x_353_; 
lean_dec(v_n_348_);
lean_dec_ref(v_p_343_);
v___x_353_ = lean_unbox(v___x_351_);
return v___x_353_;
}
else
{
v_x_344_ = v_n_348_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___redArg___boxed(lean_object* v_xs_355_, lean_object* v_ys_356_, lean_object* v_p_357_, lean_object* v_x_358_){
_start:
{
uint8_t v_res_359_; lean_object* v_r_360_; 
v_res_359_ = l_Array_isEqvAux___redArg(v_xs_355_, v_ys_356_, v_p_357_, v_x_358_);
lean_dec_ref(v_ys_356_);
lean_dec_ref(v_xs_355_);
v_r_360_ = lean_box(v_res_359_);
return v_r_360_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux(lean_object* v_00_u03b1_361_, lean_object* v_xs_362_, lean_object* v_ys_363_, lean_object* v_hsz_364_, lean_object* v_p_365_, lean_object* v_x_366_, lean_object* v_x_367_){
_start:
{
uint8_t v___x_368_; 
v___x_368_ = l_Array_isEqvAux___redArg(v_xs_362_, v_ys_363_, v_p_365_, v_x_366_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___boxed(lean_object* v_00_u03b1_369_, lean_object* v_xs_370_, lean_object* v_ys_371_, lean_object* v_hsz_372_, lean_object* v_p_373_, lean_object* v_x_374_, lean_object* v_x_375_){
_start:
{
uint8_t v_res_376_; lean_object* v_r_377_; 
v_res_376_ = l_Array_isEqvAux(v_00_u03b1_369_, v_xs_370_, v_ys_371_, v_hsz_372_, v_p_373_, v_x_374_, v_x_375_);
lean_dec_ref(v_ys_371_);
lean_dec_ref(v_xs_370_);
v_r_377_ = lean_box(v_res_376_);
return v_r_377_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqv___redArg(lean_object* v_xs_378_, lean_object* v_ys_379_, lean_object* v_p_380_){
_start:
{
lean_object* v___x_381_; lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_381_ = lean_array_get_size(v_xs_378_);
v___x_382_ = lean_array_get_size(v_ys_379_);
v___x_383_ = lean_nat_dec_eq(v___x_381_, v___x_382_);
if (v___x_383_ == 0)
{
lean_dec_ref(v_p_380_);
return v___x_383_;
}
else
{
uint8_t v___x_384_; 
v___x_384_ = l_Array_isEqvAux___redArg(v_xs_378_, v_ys_379_, v_p_380_, v___x_381_);
return v___x_384_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqv___redArg___boxed(lean_object* v_xs_385_, lean_object* v_ys_386_, lean_object* v_p_387_){
_start:
{
uint8_t v_res_388_; lean_object* v_r_389_; 
v_res_388_ = l_Array_isEqv___redArg(v_xs_385_, v_ys_386_, v_p_387_);
lean_dec_ref(v_ys_386_);
lean_dec_ref(v_xs_385_);
v_r_389_ = lean_box(v_res_388_);
return v_r_389_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqv(lean_object* v_00_u03b1_390_, lean_object* v_xs_391_, lean_object* v_ys_392_, lean_object* v_p_393_){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; uint8_t v___x_396_; 
v___x_394_ = lean_array_get_size(v_xs_391_);
v___x_395_ = lean_array_get_size(v_ys_392_);
v___x_396_ = lean_nat_dec_eq(v___x_394_, v___x_395_);
if (v___x_396_ == 0)
{
lean_dec_ref(v_p_393_);
return v___x_396_;
}
else
{
uint8_t v___x_397_; 
v___x_397_ = l_Array_isEqvAux___redArg(v_xs_391_, v_ys_392_, v_p_393_, v___x_394_);
return v___x_397_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqv___boxed(lean_object* v_00_u03b1_398_, lean_object* v_xs_399_, lean_object* v_ys_400_, lean_object* v_p_401_){
_start:
{
uint8_t v_res_402_; lean_object* v_r_403_; 
v_res_402_ = l_Array_isEqv(v_00_u03b1_398_, v_xs_399_, v_ys_400_, v_p_401_);
lean_dec_ref(v_ys_400_);
lean_dec_ref(v_xs_399_);
v_r_403_ = lean_box(v_res_402_);
return v_r_403_;
}
}
LEAN_EXPORT uint8_t l_Array_instBEq___redArg___lam__0(lean_object* v_inst_404_, lean_object* v_xs_405_, lean_object* v_ys_406_){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; uint8_t v___x_409_; 
v___x_407_ = lean_array_get_size(v_xs_405_);
v___x_408_ = lean_array_get_size(v_ys_406_);
v___x_409_ = lean_nat_dec_eq(v___x_407_, v___x_408_);
if (v___x_409_ == 0)
{
lean_dec_ref(v_inst_404_);
return v___x_409_;
}
else
{
uint8_t v___x_410_; 
v___x_410_ = l_Array_isEqvAux___redArg(v_xs_405_, v_ys_406_, v_inst_404_, v___x_407_);
return v___x_410_;
}
}
}
LEAN_EXPORT lean_object* l_Array_instBEq___redArg___lam__0___boxed(lean_object* v_inst_411_, lean_object* v_xs_412_, lean_object* v_ys_413_){
_start:
{
uint8_t v_res_414_; lean_object* v_r_415_; 
v_res_414_ = l_Array_instBEq___redArg___lam__0(v_inst_411_, v_xs_412_, v_ys_413_);
lean_dec_ref(v_ys_413_);
lean_dec_ref(v_xs_412_);
v_r_415_ = lean_box(v_res_414_);
return v_r_415_;
}
}
LEAN_EXPORT lean_object* l_Array_instBEq___redArg(lean_object* v_inst_416_){
_start:
{
lean_object* v___f_417_; 
v___f_417_ = lean_alloc_closure((void*)(l_Array_instBEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_417_, 0, v_inst_416_);
return v___f_417_;
}
}
LEAN_EXPORT lean_object* l_Array_instBEq(lean_object* v_00_u03b1_418_, lean_object* v_inst_419_){
_start:
{
lean_object* v___f_420_; 
v___f_420_ = lean_alloc_closure((void*)(l_Array_instBEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_420_, 0, v_inst_419_);
return v___f_420_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___redArg(lean_object* v_n_421_, lean_object* v_f_422_, lean_object* v_acc_423_, lean_object* v_i_424_){
_start:
{
lean_object* v_zero_425_; uint8_t v_isZero_426_; 
v_zero_425_ = lean_unsigned_to_nat(0u);
v_isZero_426_ = lean_nat_dec_eq(v_i_424_, v_zero_425_);
if (v_isZero_426_ == 1)
{
lean_dec(v_i_424_);
lean_dec(v_f_422_);
return v_acc_423_;
}
else
{
lean_object* v_one_427_; lean_object* v_n_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
v_one_427_ = lean_unsigned_to_nat(1u);
v_n_428_ = lean_nat_sub(v_i_424_, v_one_427_);
lean_dec(v_i_424_);
v___x_429_ = lean_nat_sub(v_n_421_, v_n_428_);
v___x_430_ = lean_nat_sub(v___x_429_, v_one_427_);
lean_dec(v___x_429_);
lean_inc(v_f_422_);
v___x_431_ = lean_apply_1(v_f_422_, v___x_430_);
v___x_432_ = lean_array_push(v_acc_423_, v___x_431_);
v_acc_423_ = v___x_432_;
v_i_424_ = v_n_428_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___redArg___boxed(lean_object* v_n_434_, lean_object* v_f_435_, lean_object* v_acc_436_, lean_object* v_i_437_){
_start:
{
lean_object* v_res_438_; 
v_res_438_ = l_Array_ofFn_go___redArg(v_n_434_, v_f_435_, v_acc_436_, v_i_437_);
lean_dec(v_n_434_);
return v_res_438_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go(lean_object* v_00_u03b1_439_, lean_object* v_n_440_, lean_object* v_f_441_, lean_object* v_acc_442_, lean_object* v_i_443_, lean_object* v_a_444_){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_Array_ofFn_go___redArg(v_n_440_, v_f_441_, v_acc_442_, v_i_443_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn_go___boxed(lean_object* v_00_u03b1_446_, lean_object* v_n_447_, lean_object* v_f_448_, lean_object* v_acc_449_, lean_object* v_i_450_, lean_object* v_a_451_){
_start:
{
lean_object* v_res_452_; 
v_res_452_ = l_Array_ofFn_go(v_00_u03b1_446_, v_n_447_, v_f_448_, v_acc_449_, v_i_450_, v_a_451_);
lean_dec(v_n_447_);
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn___redArg(lean_object* v_n_453_, lean_object* v_f_454_){
_start:
{
lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_455_ = lean_mk_empty_array_with_capacity(v_n_453_);
lean_inc(v_n_453_);
v___x_456_ = l_Array_ofFn_go___redArg(v_n_453_, v_f_454_, v___x_455_, v_n_453_);
lean_dec(v_n_453_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Array_ofFn(lean_object* v_00_u03b1_457_, lean_object* v_n_458_, lean_object* v_f_459_){
_start:
{
lean_object* v___x_460_; 
v___x_460_ = l_Array_ofFn___redArg(v_n_458_, v_f_459_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_Array_range___lam__0(lean_object* v_i_461_){
_start:
{
lean_inc(v_i_461_);
return v_i_461_;
}
}
LEAN_EXPORT lean_object* l_Array_range___lam__0___boxed(lean_object* v_i_462_){
_start:
{
lean_object* v_res_463_; 
v_res_463_ = l_Array_range___lam__0(v_i_462_);
lean_dec(v_i_462_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Array_range(lean_object* v_n_465_){
_start:
{
lean_object* v___f_466_; lean_object* v___x_467_; 
v___f_466_ = ((lean_object*)(l_Array_range___closed__0));
v___x_467_ = l_Array_ofFn___redArg(v_n_465_, v___f_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27___lam__0(lean_object* v_step_468_, lean_object* v_start_469_, lean_object* v_i_470_){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_471_ = lean_nat_mul(v_step_468_, v_i_470_);
v___x_472_ = lean_nat_add(v_start_469_, v___x_471_);
lean_dec(v___x_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27___lam__0___boxed(lean_object* v_step_473_, lean_object* v_start_474_, lean_object* v_i_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l_Array_range_x27___lam__0(v_step_473_, v_start_474_, v_i_475_);
lean_dec(v_i_475_);
lean_dec(v_start_474_);
lean_dec(v_step_473_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_Array_range_x27(lean_object* v_start_477_, lean_object* v_size_478_, lean_object* v_step_479_){
_start:
{
lean_object* v___f_480_; lean_object* v___x_481_; 
v___f_480_ = lean_alloc_closure((void*)(l_Array_range_x27___lam__0___boxed), 3, 2);
lean_closure_set(v___f_480_, 0, v_step_479_);
lean_closure_set(v___f_480_, 1, v_start_477_);
v___x_481_ = l_Array_ofFn___redArg(v_size_478_, v___f_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Array_singleton___redArg(lean_object* v_v_482_){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_483_ = lean_unsigned_to_nat(1u);
v___x_484_ = lean_mk_empty_array_with_capacity(v___x_483_);
v___x_485_ = lean_array_push(v___x_484_, v_v_482_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Array_singleton(lean_object* v_00_u03b1_486_, lean_object* v_v_487_){
_start:
{
lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_488_ = lean_unsigned_to_nat(1u);
v___x_489_ = lean_mk_empty_array_with_capacity(v___x_488_);
v___x_490_ = lean_array_push(v___x_489_, v_v_487_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___redArg(lean_object* v_inst_491_, lean_object* v_xs_492_){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_493_ = lean_array_get_size(v_xs_492_);
v___x_494_ = lean_unsigned_to_nat(1u);
v___x_495_ = lean_nat_sub(v___x_493_, v___x_494_);
v___x_496_ = lean_array_get_borrowed(v_inst_491_, v_xs_492_, v___x_495_);
lean_dec(v___x_495_);
lean_inc(v___x_496_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___redArg___boxed(lean_object* v_inst_497_, lean_object* v_xs_498_){
_start:
{
lean_object* v_res_499_; 
v_res_499_ = l_Array_back_x21___redArg(v_inst_497_, v_xs_498_);
lean_dec_ref(v_xs_498_);
lean_dec(v_inst_497_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21(lean_object* v_00_u03b1_500_, lean_object* v_inst_501_, lean_object* v_xs_502_){
_start:
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_503_ = lean_array_get_size(v_xs_502_);
v___x_504_ = lean_unsigned_to_nat(1u);
v___x_505_ = lean_nat_sub(v___x_503_, v___x_504_);
v___x_506_ = lean_array_get_borrowed(v_inst_501_, v_xs_502_, v___x_505_);
lean_dec(v___x_505_);
lean_inc(v___x_506_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x21___boxed(lean_object* v_00_u03b1_507_, lean_object* v_inst_508_, lean_object* v_xs_509_){
_start:
{
lean_object* v_res_510_; 
v_res_510_ = l_Array_back_x21(v_00_u03b1_507_, v_inst_508_, v_xs_509_);
lean_dec_ref(v_xs_509_);
lean_dec(v_inst_508_);
return v_res_510_;
}
}
static lean_object* _init_l_Array_back___auto__1(void){
_start:
{
lean_object* v___x_511_; 
v___x_511_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_511_;
}
}
LEAN_EXPORT lean_object* l_Array_back___redArg(lean_object* v_xs_512_){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_513_ = lean_array_get_size(v_xs_512_);
v___x_514_ = lean_unsigned_to_nat(1u);
v___x_515_ = lean_nat_sub(v___x_513_, v___x_514_);
v___x_516_ = lean_array_fget_borrowed(v_xs_512_, v___x_515_);
lean_dec(v___x_515_);
lean_inc(v___x_516_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_Array_back___redArg___boxed(lean_object* v_xs_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l_Array_back___redArg(v_xs_517_);
lean_dec_ref(v_xs_517_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_Array_back(lean_object* v_00_u03b1_519_, lean_object* v_xs_520_, lean_object* v_h_521_){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_522_ = lean_array_get_size(v_xs_520_);
v___x_523_ = lean_unsigned_to_nat(1u);
v___x_524_ = lean_nat_sub(v___x_522_, v___x_523_);
v___x_525_ = lean_array_fget_borrowed(v_xs_520_, v___x_524_);
lean_dec(v___x_524_);
lean_inc(v___x_525_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_Array_back___boxed(lean_object* v_00_u03b1_526_, lean_object* v_xs_527_, lean_object* v_h_528_){
_start:
{
lean_object* v_res_529_; 
v_res_529_ = l_Array_back(v_00_u03b1_526_, v_xs_527_, v_h_528_);
lean_dec_ref(v_xs_527_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___redArg(lean_object* v_xs_530_){
_start:
{
lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; uint8_t v___x_534_; 
v___x_531_ = lean_array_get_size(v_xs_530_);
v___x_532_ = lean_unsigned_to_nat(1u);
v___x_533_ = lean_nat_sub(v___x_531_, v___x_532_);
v___x_534_ = lean_nat_dec_lt(v___x_533_, v___x_531_);
if (v___x_534_ == 0)
{
lean_object* v___x_535_; 
lean_dec(v___x_533_);
v___x_535_ = lean_box(0);
return v___x_535_;
}
else
{
lean_object* v___x_536_; lean_object* v___x_537_; 
v___x_536_ = lean_array_fget_borrowed(v_xs_530_, v___x_533_);
lean_dec(v___x_533_);
lean_inc(v___x_536_);
v___x_537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_537_, 0, v___x_536_);
return v___x_537_;
}
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___redArg___boxed(lean_object* v_xs_538_){
_start:
{
lean_object* v_res_539_; 
v_res_539_ = l_Array_back_x3f___redArg(v_xs_538_);
lean_dec_ref(v_xs_538_);
return v_res_539_;
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f(lean_object* v_00_u03b1_540_, lean_object* v_xs_541_){
_start:
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; uint8_t v___x_545_; 
v___x_542_ = lean_array_get_size(v_xs_541_);
v___x_543_ = lean_unsigned_to_nat(1u);
v___x_544_ = lean_nat_sub(v___x_542_, v___x_543_);
v___x_545_ = lean_nat_dec_lt(v___x_544_, v___x_542_);
if (v___x_545_ == 0)
{
lean_object* v___x_546_; 
lean_dec(v___x_544_);
v___x_546_ = lean_box(0);
return v___x_546_;
}
else
{
lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_547_ = lean_array_fget_borrowed(v_xs_541_, v___x_544_);
lean_dec(v___x_544_);
lean_inc(v___x_547_);
v___x_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_548_, 0, v___x_547_);
return v___x_548_;
}
}
}
LEAN_EXPORT lean_object* l_Array_back_x3f___boxed(lean_object* v_00_u03b1_549_, lean_object* v_xs_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_Array_back_x3f(v_00_u03b1_549_, v_xs_550_);
lean_dec_ref(v_xs_550_);
return v_res_551_;
}
}
static lean_object* _init_l_Array_swapAt___auto__1(void){
_start:
{
lean_object* v___x_552_; 
v___x_552_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___redArg(lean_object* v_xs_553_, lean_object* v_i_554_, lean_object* v_v_555_){
_start:
{
lean_object* v_e_556_; lean_object* v_xs_x27_557_; lean_object* v___x_558_; 
v_e_556_ = lean_array_fget(v_xs_553_, v_i_554_);
v_xs_x27_557_ = lean_array_fset(v_xs_553_, v_i_554_, v_v_555_);
v___x_558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_558_, 0, v_e_556_);
lean_ctor_set(v___x_558_, 1, v_xs_x27_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___redArg___boxed(lean_object* v_xs_559_, lean_object* v_i_560_, lean_object* v_v_561_){
_start:
{
lean_object* v_res_562_; 
v_res_562_ = l_Array_swapAt___redArg(v_xs_559_, v_i_560_, v_v_561_);
lean_dec(v_i_560_);
return v_res_562_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt(lean_object* v_00_u03b1_563_, lean_object* v_xs_564_, lean_object* v_i_565_, lean_object* v_v_566_, lean_object* v_hi_567_){
_start:
{
lean_object* v_e_568_; lean_object* v_xs_x27_569_; lean_object* v___x_570_; 
v_e_568_ = lean_array_fget(v_xs_564_, v_i_565_);
v_xs_x27_569_ = lean_array_fset(v_xs_564_, v_i_565_, v_v_566_);
v___x_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_570_, 0, v_e_568_);
lean_ctor_set(v___x_570_, 1, v_xs_x27_569_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___boxed(lean_object* v_00_u03b1_571_, lean_object* v_xs_572_, lean_object* v_i_573_, lean_object* v_v_574_, lean_object* v_hi_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l_Array_swapAt(v_00_u03b1_571_, v_xs_572_, v_i_573_, v_v_574_, v_hi_575_);
lean_dec(v_i_573_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg(lean_object* v_xs_581_, lean_object* v_i_582_, lean_object* v_v_583_){
_start:
{
lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_584_ = lean_array_get_size(v_xs_581_);
v___x_585_ = lean_nat_dec_lt(v_i_582_, v___x_584_);
if (v___x_585_ == 0)
{
lean_object* v_this_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; 
v_this_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_586_, 0, v_v_583_);
lean_ctor_set(v_this_586_, 1, v_xs_581_);
v___x_587_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_588_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__1));
v___x_589_ = lean_unsigned_to_nat(463u);
v___x_590_ = lean_unsigned_to_nat(4u);
v___x_591_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__2));
v___x_592_ = l_Nat_reprFast(v_i_582_);
v___x_593_ = lean_string_append(v___x_591_, v___x_592_);
lean_dec_ref(v___x_592_);
v___x_594_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__3));
v___x_595_ = lean_string_append(v___x_593_, v___x_594_);
v___x_596_ = l_mkPanicMessageWithDecl(v___x_587_, v___x_588_, v___x_589_, v___x_590_, v___x_595_);
lean_dec_ref(v___x_595_);
v___x_597_ = l_panic___redArg(v_this_586_, v___x_596_);
lean_dec_ref_known(v_this_586_, 2);
return v___x_597_;
}
else
{
lean_object* v_e_598_; lean_object* v_xs_x27_599_; lean_object* v___x_600_; 
v_e_598_ = lean_array_fget(v_xs_581_, v_i_582_);
v_xs_x27_599_ = lean_array_fset(v_xs_581_, v_i_582_, v_v_583_);
v___x_600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_600_, 0, v_e_598_);
lean_ctor_set(v___x_600_, 1, v_xs_x27_599_);
return v___x_600_;
}
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg___boxed(lean_object* v_xs_601_, lean_object* v_i_602_, lean_object* v_v_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l_Array_swapAt_x21___redArg(v_xs_601_, v_i_602_, v_v_603_);
lean_dec(v_i_602_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21(lean_object* v_00_u03b1_605_, lean_object* v_xs_606_, lean_object* v_i_607_, lean_object* v_v_608_){
_start:
{
lean_object* v___x_609_; uint8_t v___x_610_; 
v___x_609_ = lean_array_get_size(v_xs_606_);
v___x_610_ = lean_nat_dec_lt(v_i_607_, v___x_609_);
if (v___x_610_ == 0)
{
lean_object* v_this_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
v_this_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_611_, 0, v_v_608_);
lean_ctor_set(v_this_611_, 1, v_xs_606_);
v___x_612_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_613_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__1));
v___x_614_ = lean_unsigned_to_nat(463u);
v___x_615_ = lean_unsigned_to_nat(4u);
v___x_616_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__2));
v___x_617_ = l_Nat_reprFast(v_i_607_);
v___x_618_ = lean_string_append(v___x_616_, v___x_617_);
lean_dec_ref(v___x_617_);
v___x_619_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__3));
v___x_620_ = lean_string_append(v___x_618_, v___x_619_);
v___x_621_ = l_mkPanicMessageWithDecl(v___x_612_, v___x_613_, v___x_614_, v___x_615_, v___x_620_);
lean_dec_ref(v___x_620_);
v___x_622_ = l_panic___redArg(v_this_611_, v___x_621_);
lean_dec_ref_known(v_this_611_, 2);
return v___x_622_;
}
else
{
lean_object* v_e_623_; lean_object* v_xs_x27_624_; lean_object* v___x_625_; 
v_e_623_ = lean_array_fget(v_xs_606_, v_i_607_);
v_xs_x27_624_ = lean_array_fset(v_xs_606_, v_i_607_, v_v_608_);
v___x_625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_625_, 0, v_e_623_);
lean_ctor_set(v___x_625_, 1, v_xs_x27_624_);
return v___x_625_;
}
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___boxed(lean_object* v_00_u03b1_626_, lean_object* v_xs_627_, lean_object* v_i_628_, lean_object* v_v_629_){
_start:
{
lean_object* v_res_630_; 
v_res_630_ = l_Array_swapAt_x21(v_00_u03b1_626_, v_xs_627_, v_i_628_, v_v_629_);
lean_dec(v_i_628_);
return v_res_630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(lean_object* v_x_631_, lean_object* v_x_632_){
_start:
{
lean_object* v_zero_633_; uint8_t v_isZero_634_; 
v_zero_633_ = lean_unsigned_to_nat(0u);
v_isZero_634_ = lean_nat_dec_eq(v_x_631_, v_zero_633_);
if (v_isZero_634_ == 1)
{
lean_dec(v_x_631_);
return v_x_632_;
}
else
{
lean_object* v_one_635_; lean_object* v_n_636_; lean_object* v___x_637_; 
v_one_635_ = lean_unsigned_to_nat(1u);
v_n_636_ = lean_nat_sub(v_x_631_, v_one_635_);
lean_dec(v_x_631_);
v___x_637_ = lean_array_pop(v_x_632_);
v_x_631_ = v_n_636_;
v_x_632_ = v___x_637_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop(lean_object* v_00_u03b1_639_, lean_object* v_x_640_, lean_object* v_x_641_){
_start:
{
lean_object* v___x_642_; 
v___x_642_ = l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(v_x_640_, v_x_641_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___redArg(lean_object* v_xs_643_, lean_object* v_n_644_){
_start:
{
lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; 
v___x_645_ = lean_array_get_size(v_xs_643_);
v___x_646_ = lean_nat_sub(v___x_645_, v_n_644_);
v___x_647_ = l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(v___x_646_, v_xs_643_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___redArg___boxed(lean_object* v_xs_648_, lean_object* v_n_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_Array_shrink___redArg(v_xs_648_, v_n_649_);
lean_dec(v_n_649_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink(lean_object* v_00_u03b1_651_, lean_object* v_xs_652_, lean_object* v_n_653_){
_start:
{
lean_object* v___x_654_; 
v___x_654_ = l_Array_shrink___redArg(v_xs_652_, v_n_653_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___boxed(lean_object* v_00_u03b1_655_, lean_object* v_xs_656_, lean_object* v_n_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l_Array_shrink(v_00_u03b1_655_, v_xs_656_, v_n_657_);
lean_dec(v_n_657_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_Array_take___redArg(lean_object* v_xs_659_, lean_object* v_i_660_){
_start:
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = lean_unsigned_to_nat(0u);
v___x_662_ = l_Array_extract___redArg(v_xs_659_, v___x_661_, v_i_660_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Array_take___redArg___boxed(lean_object* v_xs_663_, lean_object* v_i_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l_Array_take___redArg(v_xs_663_, v_i_664_);
lean_dec_ref(v_xs_663_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Array_take(lean_object* v_00_u03b1_666_, lean_object* v_xs_667_, lean_object* v_i_668_){
_start:
{
lean_object* v___x_669_; lean_object* v___x_670_; 
v___x_669_ = lean_unsigned_to_nat(0u);
v___x_670_ = l_Array_extract___redArg(v_xs_667_, v___x_669_, v_i_668_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l_Array_take___boxed(lean_object* v_00_u03b1_671_, lean_object* v_xs_672_, lean_object* v_i_673_){
_start:
{
lean_object* v_res_674_; 
v_res_674_ = l_Array_take(v_00_u03b1_671_, v_xs_672_, v_i_673_);
lean_dec_ref(v_xs_672_);
return v_res_674_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___redArg(lean_object* v_xs_675_, lean_object* v_i_676_){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_677_ = lean_array_get_size(v_xs_675_);
v___x_678_ = l_Array_extract___redArg(v_xs_675_, v_i_676_, v___x_677_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___redArg___boxed(lean_object* v_xs_679_, lean_object* v_i_680_){
_start:
{
lean_object* v_res_681_; 
v_res_681_ = l_Array_drop___redArg(v_xs_679_, v_i_680_);
lean_dec_ref(v_xs_679_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l_Array_drop(lean_object* v_00_u03b1_682_, lean_object* v_xs_683_, lean_object* v_i_684_){
_start:
{
lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_685_ = lean_array_get_size(v_xs_683_);
v___x_686_ = l_Array_extract___redArg(v_xs_683_, v_i_684_, v___x_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___boxed(lean_object* v_00_u03b1_687_, lean_object* v_xs_688_, lean_object* v_i_689_){
_start:
{
lean_object* v_res_690_; 
v_res_690_ = l_Array_drop(v_00_u03b1_687_, v_xs_688_, v_i_689_);
lean_dec_ref(v_xs_688_);
return v_res_690_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0(lean_object* v_xs_x27_691_, lean_object* v_i_692_, lean_object* v_toPure_693_, lean_object* v_v_694_){
_start:
{
lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_695_ = lean_array_fset(v_xs_x27_691_, v_i_692_, v_v_694_);
v___x_696_ = lean_apply_2(v_toPure_693_, lean_box(0), v___x_695_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0___boxed(lean_object* v_xs_x27_697_, lean_object* v_i_698_, lean_object* v_toPure_699_, lean_object* v_v_700_){
_start:
{
lean_object* v_res_701_; 
v_res_701_ = l_Array_modifyMUnsafe___redArg___lam__0(v_xs_x27_697_, v_i_698_, v_toPure_699_, v_v_700_);
lean_dec(v_i_698_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg(lean_object* v_inst_702_, lean_object* v_xs_703_, lean_object* v_i_704_, lean_object* v_f_705_){
_start:
{
lean_object* v_toApplicative_706_; lean_object* v_toBind_707_; lean_object* v_toPure_708_; lean_object* v___x_709_; uint8_t v___x_710_; 
v_toApplicative_706_ = lean_ctor_get(v_inst_702_, 0);
lean_inc_ref(v_toApplicative_706_);
v_toBind_707_ = lean_ctor_get(v_inst_702_, 1);
lean_inc(v_toBind_707_);
lean_dec_ref(v_inst_702_);
v_toPure_708_ = lean_ctor_get(v_toApplicative_706_, 1);
lean_inc(v_toPure_708_);
lean_dec_ref(v_toApplicative_706_);
v___x_709_ = lean_array_get_size(v_xs_703_);
v___x_710_ = lean_nat_dec_lt(v_i_704_, v___x_709_);
if (v___x_710_ == 0)
{
lean_object* v___x_711_; 
lean_dec(v_toBind_707_);
lean_dec(v_f_705_);
lean_dec(v_i_704_);
v___x_711_ = lean_apply_2(v_toPure_708_, lean_box(0), v_xs_703_);
return v___x_711_;
}
else
{
lean_object* v_v_712_; lean_object* v___x_713_; lean_object* v_xs_x27_714_; lean_object* v___f_715_; lean_object* v___x_716_; lean_object* v___x_717_; 
v_v_712_ = lean_array_fget(v_xs_703_, v_i_704_);
v___x_713_ = lean_box(0);
v_xs_x27_714_ = lean_array_fset(v_xs_703_, v_i_704_, v___x_713_);
v___f_715_ = lean_alloc_closure((void*)(l_Array_modifyMUnsafe___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_715_, 0, v_xs_x27_714_);
lean_closure_set(v___f_715_, 1, v_i_704_);
lean_closure_set(v___f_715_, 2, v_toPure_708_);
v___x_716_ = lean_apply_1(v_f_705_, v_v_712_);
v___x_717_ = lean_apply_4(v_toBind_707_, lean_box(0), lean_box(0), v___x_716_, v___f_715_);
return v___x_717_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe(lean_object* v_00_u03b1_718_, lean_object* v_m_719_, lean_object* v_inst_720_, lean_object* v_xs_721_, lean_object* v_i_722_, lean_object* v_f_723_){
_start:
{
lean_object* v_toApplicative_724_; lean_object* v_toBind_725_; lean_object* v_toPure_726_; lean_object* v___x_727_; uint8_t v___x_728_; 
v_toApplicative_724_ = lean_ctor_get(v_inst_720_, 0);
lean_inc_ref(v_toApplicative_724_);
v_toBind_725_ = lean_ctor_get(v_inst_720_, 1);
lean_inc(v_toBind_725_);
lean_dec_ref(v_inst_720_);
v_toPure_726_ = lean_ctor_get(v_toApplicative_724_, 1);
lean_inc(v_toPure_726_);
lean_dec_ref(v_toApplicative_724_);
v___x_727_ = lean_array_get_size(v_xs_721_);
v___x_728_ = lean_nat_dec_lt(v_i_722_, v___x_727_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; 
lean_dec(v_toBind_725_);
lean_dec(v_f_723_);
lean_dec(v_i_722_);
v___x_729_ = lean_apply_2(v_toPure_726_, lean_box(0), v_xs_721_);
return v___x_729_;
}
else
{
lean_object* v_v_730_; lean_object* v___x_731_; lean_object* v_xs_x27_732_; lean_object* v___f_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v_v_730_ = lean_array_fget(v_xs_721_, v_i_722_);
v___x_731_ = lean_box(0);
v_xs_x27_732_ = lean_array_fset(v_xs_721_, v_i_722_, v___x_731_);
v___f_733_ = lean_alloc_closure((void*)(l_Array_modifyMUnsafe___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_733_, 0, v_xs_x27_732_);
lean_closure_set(v___f_733_, 1, v_i_722_);
lean_closure_set(v___f_733_, 2, v_toPure_726_);
v___x_734_ = lean_apply_1(v_f_723_, v_v_730_);
v___x_735_ = lean_apply_4(v_toBind_725_, lean_box(0), lean_box(0), v___x_734_, v___f_733_);
return v___x_735_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___redArg(lean_object* v_xs_736_, lean_object* v_i_737_, lean_object* v_f_738_){
_start:
{
lean_object* v___x_739_; uint8_t v___x_740_; 
v___x_739_ = lean_array_get_size(v_xs_736_);
v___x_740_ = lean_nat_dec_lt(v_i_737_, v___x_739_);
if (v___x_740_ == 0)
{
lean_dec(v_f_738_);
return v_xs_736_;
}
else
{
lean_object* v_v_741_; lean_object* v___x_742_; lean_object* v_xs_x27_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
v_v_741_ = lean_array_fget(v_xs_736_, v_i_737_);
v___x_742_ = lean_box(0);
v_xs_x27_743_ = lean_array_fset(v_xs_736_, v_i_737_, v___x_742_);
v___x_744_ = lean_apply_1(v_f_738_, v_v_741_);
v___x_745_ = lean_array_fset(v_xs_x27_743_, v_i_737_, v___x_744_);
return v___x_745_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___redArg___boxed(lean_object* v_xs_746_, lean_object* v_i_747_, lean_object* v_f_748_){
_start:
{
lean_object* v_res_749_; 
v_res_749_ = l_Array_modify___redArg(v_xs_746_, v_i_747_, v_f_748_);
lean_dec(v_i_747_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l_Array_modify(lean_object* v_00_u03b1_750_, lean_object* v_xs_751_, lean_object* v_i_752_, lean_object* v_f_753_){
_start:
{
lean_object* v___x_754_; uint8_t v___x_755_; 
v___x_754_ = lean_array_get_size(v_xs_751_);
v___x_755_ = lean_nat_dec_lt(v_i_752_, v___x_754_);
if (v___x_755_ == 0)
{
lean_dec(v_f_753_);
return v_xs_751_;
}
else
{
lean_object* v_v_756_; lean_object* v___x_757_; lean_object* v_xs_x27_758_; lean_object* v___x_759_; lean_object* v___x_760_; 
v_v_756_ = lean_array_fget(v_xs_751_, v_i_752_);
v___x_757_ = lean_box(0);
v_xs_x27_758_ = lean_array_fset(v_xs_751_, v_i_752_, v___x_757_);
v___x_759_ = lean_apply_1(v_f_753_, v_v_756_);
v___x_760_ = lean_array_fset(v_xs_x27_758_, v_i_752_, v___x_759_);
return v___x_760_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___boxed(lean_object* v_00_u03b1_761_, lean_object* v_xs_762_, lean_object* v_i_763_, lean_object* v_f_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l_Array_modify(v_00_u03b1_761_, v_xs_762_, v_i_763_, v_f_764_);
lean_dec(v_i_763_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg(lean_object* v_xs_766_, lean_object* v_idx_767_, lean_object* v_f_768_){
_start:
{
lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_769_ = lean_array_get_size(v_xs_766_);
v___x_770_ = lean_nat_dec_lt(v_idx_767_, v___x_769_);
if (v___x_770_ == 0)
{
lean_dec(v_f_768_);
return v_xs_766_;
}
else
{
lean_object* v_v_771_; lean_object* v___x_772_; lean_object* v_xs_x27_773_; lean_object* v___x_774_; lean_object* v___x_775_; 
v_v_771_ = lean_array_fget(v_xs_766_, v_idx_767_);
v___x_772_ = lean_box(0);
v_xs_x27_773_ = lean_array_fset(v_xs_766_, v_idx_767_, v___x_772_);
v___x_774_ = lean_apply_1(v_f_768_, v_v_771_);
v___x_775_ = lean_array_fset(v_xs_x27_773_, v_idx_767_, v___x_774_);
return v___x_775_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg___boxed(lean_object* v_xs_776_, lean_object* v_idx_777_, lean_object* v_f_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l_Array_modifyOp___redArg(v_xs_776_, v_idx_777_, v_f_778_);
lean_dec(v_idx_777_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp(lean_object* v_00_u03b1_780_, lean_object* v_xs_781_, lean_object* v_idx_782_, lean_object* v_f_783_){
_start:
{
lean_object* v___x_784_; uint8_t v___x_785_; 
v___x_784_ = lean_array_get_size(v_xs_781_);
v___x_785_ = lean_nat_dec_lt(v_idx_782_, v___x_784_);
if (v___x_785_ == 0)
{
lean_dec(v_f_783_);
return v_xs_781_;
}
else
{
lean_object* v_v_786_; lean_object* v___x_787_; lean_object* v_xs_x27_788_; lean_object* v___x_789_; lean_object* v___x_790_; 
v_v_786_ = lean_array_fget(v_xs_781_, v_idx_782_);
v___x_787_ = lean_box(0);
v_xs_x27_788_ = lean_array_fset(v_xs_781_, v_idx_782_, v___x_787_);
v___x_789_ = lean_apply_1(v_f_783_, v_v_786_);
v___x_790_ = lean_array_fset(v_xs_x27_788_, v_idx_782_, v___x_789_);
return v___x_790_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___boxed(lean_object* v_00_u03b1_791_, lean_object* v_xs_792_, lean_object* v_idx_793_, lean_object* v_f_794_){
_start:
{
lean_object* v_res_795_; 
v_res_795_ = l_Array_modifyOp(v_00_u03b1_791_, v_xs_792_, v_idx_793_, v_f_794_);
lean_dec(v_idx_793_);
return v_res_795_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0___boxed(lean_object* v_toPure_796_, lean_object* v_i_797_, lean_object* v_inst_798_, lean_object* v_as_799_, lean_object* v_f_800_, lean_object* v_sz_801_, lean_object* v_____do__lift_802_){
_start:
{
size_t v_i_boxed_803_; size_t v_sz_boxed_804_; lean_object* v_res_805_; 
v_i_boxed_803_ = lean_unbox_usize(v_i_797_);
lean_dec(v_i_797_);
v_sz_boxed_804_ = lean_unbox_usize(v_sz_801_);
lean_dec(v_sz_801_);
v_res_805_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0(v_toPure_796_, v_i_boxed_803_, v_inst_798_, v_as_799_, v_f_800_, v_sz_boxed_804_, v_____do__lift_802_);
return v_res_805_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(lean_object* v_inst_806_, lean_object* v_as_807_, lean_object* v_f_808_, size_t v_sz_809_, size_t v_i_810_, lean_object* v_b_811_){
_start:
{
lean_object* v_toApplicative_812_; lean_object* v_toBind_813_; lean_object* v_toPure_814_; uint8_t v___x_815_; 
v_toApplicative_812_ = lean_ctor_get(v_inst_806_, 0);
v_toBind_813_ = lean_ctor_get(v_inst_806_, 1);
lean_inc(v_toBind_813_);
v_toPure_814_ = lean_ctor_get(v_toApplicative_812_, 1);
lean_inc(v_toPure_814_);
v___x_815_ = lean_usize_dec_lt(v_i_810_, v_sz_809_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; 
lean_dec(v_toBind_813_);
lean_dec(v_f_808_);
lean_dec_ref(v_as_807_);
lean_dec_ref(v_inst_806_);
v___x_816_ = lean_apply_2(v_toPure_814_, lean_box(0), v_b_811_);
return v___x_816_;
}
else
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___f_819_; lean_object* v_a_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_817_ = lean_box_usize(v_i_810_);
v___x_818_ = lean_box_usize(v_sz_809_);
lean_inc(v_f_808_);
lean_inc_ref(v_as_807_);
v___f_819_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_819_, 0, v_toPure_814_);
lean_closure_set(v___f_819_, 1, v___x_817_);
lean_closure_set(v___f_819_, 2, v_inst_806_);
lean_closure_set(v___f_819_, 3, v_as_807_);
lean_closure_set(v___f_819_, 4, v_f_808_);
lean_closure_set(v___f_819_, 5, v___x_818_);
v_a_820_ = lean_array_uget(v_as_807_, v_i_810_);
lean_dec_ref(v_as_807_);
v___x_821_ = lean_apply_3(v_f_808_, v_a_820_, lean_box(0), v_b_811_);
v___x_822_ = lean_apply_4(v_toBind_813_, lean_box(0), lean_box(0), v___x_821_, v___f_819_);
return v___x_822_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0(lean_object* v_toPure_823_, size_t v_i_824_, lean_object* v_inst_825_, lean_object* v_as_826_, lean_object* v_f_827_, size_t v_sz_828_, lean_object* v_____do__lift_829_){
_start:
{
if (lean_obj_tag(v_____do__lift_829_) == 0)
{
lean_object* v_a_830_; lean_object* v___x_831_; 
lean_dec(v_f_827_);
lean_dec_ref(v_as_826_);
lean_dec_ref(v_inst_825_);
v_a_830_ = lean_ctor_get(v_____do__lift_829_, 0);
lean_inc(v_a_830_);
lean_dec_ref_known(v_____do__lift_829_, 1);
v___x_831_ = lean_apply_2(v_toPure_823_, lean_box(0), v_a_830_);
return v___x_831_;
}
else
{
lean_object* v_a_832_; size_t v___x_833_; size_t v___x_834_; lean_object* v___x_835_; 
lean_dec(v_toPure_823_);
v_a_832_ = lean_ctor_get(v_____do__lift_829_, 0);
lean_inc(v_a_832_);
lean_dec_ref_known(v_____do__lift_829_, 1);
v___x_833_ = ((size_t)1ULL);
v___x_834_ = lean_usize_add(v_i_824_, v___x_833_);
v___x_835_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_825_, v_as_826_, v_f_827_, v_sz_828_, v___x_834_, v_a_832_);
return v___x_835_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___boxed(lean_object* v_inst_836_, lean_object* v_as_837_, lean_object* v_f_838_, lean_object* v_sz_839_, lean_object* v_i_840_, lean_object* v_b_841_){
_start:
{
size_t v_sz_boxed_842_; size_t v_i_boxed_843_; lean_object* v_res_844_; 
v_sz_boxed_842_ = lean_unbox_usize(v_sz_839_);
lean_dec(v_sz_839_);
v_i_boxed_843_ = lean_unbox_usize(v_i_840_);
lean_dec(v_i_840_);
v_res_844_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_836_, v_as_837_, v_f_838_, v_sz_boxed_842_, v_i_boxed_843_, v_b_841_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object* v_00_u03b1_845_, lean_object* v_00_u03b2_846_, lean_object* v_m_847_, lean_object* v_inst_848_, lean_object* v_as_849_, lean_object* v_f_850_, size_t v_sz_851_, size_t v_i_852_, lean_object* v_b_853_){
_start:
{
lean_object* v___x_854_; 
v___x_854_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_848_, v_as_849_, v_f_850_, v_sz_851_, v_i_852_, v_b_853_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___boxed(lean_object* v_00_u03b1_855_, lean_object* v_00_u03b2_856_, lean_object* v_m_857_, lean_object* v_inst_858_, lean_object* v_as_859_, lean_object* v_f_860_, lean_object* v_sz_861_, lean_object* v_i_862_, lean_object* v_b_863_){
_start:
{
size_t v_sz_boxed_864_; size_t v_i_boxed_865_; lean_object* v_res_866_; 
v_sz_boxed_864_ = lean_unbox_usize(v_sz_861_);
lean_dec(v_sz_861_);
v_i_boxed_865_ = lean_unbox_usize(v_i_862_);
lean_dec(v_i_862_);
v_res_866_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(v_00_u03b1_855_, v_00_u03b2_856_, v_m_857_, v_inst_858_, v_as_859_, v_f_860_, v_sz_boxed_864_, v_i_boxed_865_, v_b_863_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe___redArg(lean_object* v_inst_867_, lean_object* v_as_868_, lean_object* v_b_869_, lean_object* v_f_870_){
_start:
{
size_t v_sz_871_; size_t v___x_872_; lean_object* v___x_873_; 
v_sz_871_ = lean_array_size(v_as_868_);
v___x_872_ = ((size_t)0ULL);
v___x_873_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_867_, v_as_868_, v_f_870_, v_sz_871_, v___x_872_, v_b_869_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe(lean_object* v_00_u03b1_874_, lean_object* v_00_u03b2_875_, lean_object* v_m_876_, lean_object* v_inst_877_, lean_object* v_as_878_, lean_object* v_b_879_, lean_object* v_f_880_){
_start:
{
size_t v_sz_881_; size_t v___x_882_; lean_object* v___x_883_; 
v_sz_881_ = lean_array_size(v_as_878_);
v___x_882_ = ((size_t)0ULL);
v___x_883_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_877_, v_as_878_, v_f_880_, v_sz_881_, v___x_882_, v_b_879_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0___boxed(lean_object* v_toPure_884_, lean_object* v_inst_885_, lean_object* v_as_886_, lean_object* v_f_887_, lean_object* v_n_888_, lean_object* v_____do__lift_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l_Array_forIn_x27_loop___redArg___lam__0(v_toPure_884_, v_inst_885_, v_as_886_, v_f_887_, v_n_888_, v_____do__lift_889_);
lean_dec(v_n_888_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg(lean_object* v_inst_891_, lean_object* v_as_892_, lean_object* v_f_893_, lean_object* v_i_894_, lean_object* v_b_895_){
_start:
{
lean_object* v_toApplicative_896_; lean_object* v_toBind_897_; lean_object* v_toPure_898_; lean_object* v_zero_899_; uint8_t v_isZero_900_; 
v_toApplicative_896_ = lean_ctor_get(v_inst_891_, 0);
v_toBind_897_ = lean_ctor_get(v_inst_891_, 1);
lean_inc(v_toBind_897_);
v_toPure_898_ = lean_ctor_get(v_toApplicative_896_, 1);
lean_inc(v_toPure_898_);
v_zero_899_ = lean_unsigned_to_nat(0u);
v_isZero_900_ = lean_nat_dec_eq(v_i_894_, v_zero_899_);
if (v_isZero_900_ == 1)
{
lean_object* v___x_901_; 
lean_dec(v_toBind_897_);
lean_dec(v_f_893_);
lean_dec_ref(v_as_892_);
lean_dec_ref(v_inst_891_);
v___x_901_ = lean_apply_2(v_toPure_898_, lean_box(0), v_b_895_);
return v___x_901_;
}
else
{
lean_object* v_one_902_; lean_object* v_n_903_; lean_object* v___f_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
v_one_902_ = lean_unsigned_to_nat(1u);
v_n_903_ = lean_nat_sub(v_i_894_, v_one_902_);
lean_inc(v_n_903_);
lean_inc(v_f_893_);
lean_inc_ref(v_as_892_);
v___f_904_ = lean_alloc_closure((void*)(l_Array_forIn_x27_loop___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_904_, 0, v_toPure_898_);
lean_closure_set(v___f_904_, 1, v_inst_891_);
lean_closure_set(v___f_904_, 2, v_as_892_);
lean_closure_set(v___f_904_, 3, v_f_893_);
lean_closure_set(v___f_904_, 4, v_n_903_);
v___x_905_ = lean_array_get_size(v_as_892_);
v___x_906_ = lean_nat_sub(v___x_905_, v_one_902_);
v___x_907_ = lean_nat_sub(v___x_906_, v_n_903_);
lean_dec(v_n_903_);
lean_dec(v___x_906_);
v___x_908_ = lean_array_fget(v_as_892_, v___x_907_);
lean_dec(v___x_907_);
lean_dec_ref(v_as_892_);
v___x_909_ = lean_apply_3(v_f_893_, v___x_908_, lean_box(0), v_b_895_);
v___x_910_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_909_, v___f_904_);
return v___x_910_;
}
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0(lean_object* v_toPure_911_, lean_object* v_inst_912_, lean_object* v_as_913_, lean_object* v_f_914_, lean_object* v_n_915_, lean_object* v_____do__lift_916_){
_start:
{
if (lean_obj_tag(v_____do__lift_916_) == 0)
{
lean_object* v_a_917_; lean_object* v___x_918_; 
lean_dec(v_f_914_);
lean_dec_ref(v_as_913_);
lean_dec_ref(v_inst_912_);
v_a_917_ = lean_ctor_get(v_____do__lift_916_, 0);
lean_inc(v_a_917_);
lean_dec_ref_known(v_____do__lift_916_, 1);
v___x_918_ = lean_apply_2(v_toPure_911_, lean_box(0), v_a_917_);
return v___x_918_;
}
else
{
lean_object* v_a_919_; lean_object* v___x_920_; 
lean_dec(v_toPure_911_);
v_a_919_ = lean_ctor_get(v_____do__lift_916_, 0);
lean_inc(v_a_919_);
lean_dec_ref_known(v_____do__lift_916_, 1);
v___x_920_ = l_Array_forIn_x27_loop___redArg(v_inst_912_, v_as_913_, v_f_914_, v_n_915_, v_a_919_);
return v___x_920_;
}
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___boxed(lean_object* v_inst_921_, lean_object* v_as_922_, lean_object* v_f_923_, lean_object* v_i_924_, lean_object* v_b_925_){
_start:
{
lean_object* v_res_926_; 
v_res_926_ = l_Array_forIn_x27_loop___redArg(v_inst_921_, v_as_922_, v_f_923_, v_i_924_, v_b_925_);
lean_dec(v_i_924_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop(lean_object* v_00_u03b1_927_, lean_object* v_00_u03b2_928_, lean_object* v_m_929_, lean_object* v_inst_930_, lean_object* v_as_931_, lean_object* v_f_932_, lean_object* v_i_933_, lean_object* v_h_934_, lean_object* v_b_935_){
_start:
{
lean_object* v___x_936_; 
v___x_936_ = l_Array_forIn_x27_loop___redArg(v_inst_930_, v_as_931_, v_f_932_, v_i_933_, v_b_935_);
return v___x_936_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___boxed(lean_object* v_00_u03b1_937_, lean_object* v_00_u03b2_938_, lean_object* v_m_939_, lean_object* v_inst_940_, lean_object* v_as_941_, lean_object* v_f_942_, lean_object* v_i_943_, lean_object* v_h_944_, lean_object* v_b_945_){
_start:
{
lean_object* v_res_946_; 
v_res_946_ = l_Array_forIn_x27_loop(v_00_u03b1_937_, v_00_u03b2_938_, v_m_939_, v_inst_940_, v_as_941_, v_f_942_, v_i_943_, v_h_944_, v_b_945_);
lean_dec(v_i_943_);
return v_res_946_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0(lean_object* v_inst_947_, lean_object* v_00_u03b2_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_){
_start:
{
size_t v_sz_952_; size_t v___x_953_; lean_object* v___x_954_; 
v_sz_952_ = lean_array_size(v___y_949_);
v___x_953_ = ((size_t)0ULL);
v___x_954_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_947_, v___y_949_, v___y_951_, v_sz_952_, v___x_953_, v___y_950_);
return v___x_954_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg(lean_object* v_inst_955_){
_start:
{
lean_object* v___f_956_; 
v___f_956_ = lean_alloc_closure((void*)(l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 5, 1);
lean_closure_set(v___f_956_, 0, v_inst_955_);
return v___f_956_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad(lean_object* v_00_u03b1_957_, lean_object* v_m_958_, lean_object* v_inst_959_){
_start:
{
lean_object* v___f_960_; 
v___f_960_ = lean_alloc_closure((void*)(l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 5, 1);
lean_closure_set(v___f_960_, 0, v_inst_959_);
return v___f_960_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0___boxed(lean_object* v_i_961_, lean_object* v_inst_962_, lean_object* v_f_963_, lean_object* v_as_964_, lean_object* v_stop_965_, lean_object* v_____do__lift_966_){
_start:
{
size_t v_i_boxed_967_; size_t v_stop_boxed_968_; lean_object* v_res_969_; 
v_i_boxed_967_ = lean_unbox_usize(v_i_961_);
lean_dec(v_i_961_);
v_stop_boxed_968_ = lean_unbox_usize(v_stop_965_);
lean_dec(v_stop_965_);
v_res_969_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0(v_i_boxed_967_, v_inst_962_, v_f_963_, v_as_964_, v_stop_boxed_968_, v_____do__lift_966_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(lean_object* v_inst_970_, lean_object* v_f_971_, lean_object* v_as_972_, size_t v_i_973_, size_t v_stop_974_, lean_object* v_b_975_){
_start:
{
lean_object* v_toApplicative_976_; lean_object* v_toBind_977_; lean_object* v_toPure_978_; uint8_t v___x_979_; 
v_toApplicative_976_ = lean_ctor_get(v_inst_970_, 0);
v_toBind_977_ = lean_ctor_get(v_inst_970_, 1);
lean_inc(v_toBind_977_);
v_toPure_978_ = lean_ctor_get(v_toApplicative_976_, 1);
v___x_979_ = lean_usize_dec_eq(v_i_973_, v_stop_974_);
if (v___x_979_ == 0)
{
lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___f_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_980_ = lean_box_usize(v_i_973_);
v___x_981_ = lean_box_usize(v_stop_974_);
lean_inc_ref(v_as_972_);
lean_inc(v_f_971_);
v___f_982_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_982_, 0, v___x_980_);
lean_closure_set(v___f_982_, 1, v_inst_970_);
lean_closure_set(v___f_982_, 2, v_f_971_);
lean_closure_set(v___f_982_, 3, v_as_972_);
lean_closure_set(v___f_982_, 4, v___x_981_);
v___x_983_ = lean_array_uget(v_as_972_, v_i_973_);
lean_dec_ref(v_as_972_);
v___x_984_ = lean_apply_2(v_f_971_, v_b_975_, v___x_983_);
v___x_985_ = lean_apply_4(v_toBind_977_, lean_box(0), lean_box(0), v___x_984_, v___f_982_);
return v___x_985_;
}
else
{
lean_object* v___x_986_; 
lean_inc(v_toPure_978_);
lean_dec(v_toBind_977_);
lean_dec_ref(v_as_972_);
lean_dec(v_f_971_);
lean_dec_ref(v_inst_970_);
v___x_986_ = lean_apply_2(v_toPure_978_, lean_box(0), v_b_975_);
return v___x_986_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0(size_t v_i_987_, lean_object* v_inst_988_, lean_object* v_f_989_, lean_object* v_as_990_, size_t v_stop_991_, lean_object* v_____do__lift_992_){
_start:
{
size_t v___x_993_; size_t v___x_994_; lean_object* v___x_995_; 
v___x_993_ = ((size_t)1ULL);
v___x_994_ = lean_usize_add(v_i_987_, v___x_993_);
v___x_995_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_988_, v_f_989_, v_as_990_, v___x_994_, v_stop_991_, v_____do__lift_992_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___boxed(lean_object* v_inst_996_, lean_object* v_f_997_, lean_object* v_as_998_, lean_object* v_i_999_, lean_object* v_stop_1000_, lean_object* v_b_1001_){
_start:
{
size_t v_i_boxed_1002_; size_t v_stop_boxed_1003_; lean_object* v_res_1004_; 
v_i_boxed_1002_ = lean_unbox_usize(v_i_999_);
lean_dec(v_i_999_);
v_stop_boxed_1003_ = lean_unbox_usize(v_stop_1000_);
lean_dec(v_stop_1000_);
v_res_1004_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_996_, v_f_997_, v_as_998_, v_i_boxed_1002_, v_stop_boxed_1003_, v_b_1001_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object* v_00_u03b1_1005_, lean_object* v_00_u03b2_1006_, lean_object* v_m_1007_, lean_object* v_inst_1008_, lean_object* v_f_1009_, lean_object* v_as_1010_, size_t v_i_1011_, size_t v_stop_1012_, lean_object* v_b_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1008_, v_f_1009_, v_as_1010_, v_i_1011_, v_stop_1012_, v_b_1013_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___boxed(lean_object* v_00_u03b1_1015_, lean_object* v_00_u03b2_1016_, lean_object* v_m_1017_, lean_object* v_inst_1018_, lean_object* v_f_1019_, lean_object* v_as_1020_, lean_object* v_i_1021_, lean_object* v_stop_1022_, lean_object* v_b_1023_){
_start:
{
size_t v_i_boxed_1024_; size_t v_stop_boxed_1025_; lean_object* v_res_1026_; 
v_i_boxed_1024_ = lean_unbox_usize(v_i_1021_);
lean_dec(v_i_1021_);
v_stop_boxed_1025_ = lean_unbox_usize(v_stop_1022_);
lean_dec(v_stop_1022_);
v_res_1026_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(v_00_u03b1_1015_, v_00_u03b2_1016_, v_m_1017_, v_inst_1018_, v_f_1019_, v_as_1020_, v_i_boxed_1024_, v_stop_boxed_1025_, v_b_1023_);
return v_res_1026_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg(lean_object* v_inst_1027_, lean_object* v_f_1028_, lean_object* v_init_1029_, lean_object* v_as_1030_, lean_object* v_start_1031_, lean_object* v_stop_1032_){
_start:
{
lean_object* v_toApplicative_1033_; lean_object* v_toPure_1034_; uint8_t v___x_1035_; 
v_toApplicative_1033_ = lean_ctor_get(v_inst_1027_, 0);
v_toPure_1034_ = lean_ctor_get(v_toApplicative_1033_, 1);
v___x_1035_ = lean_nat_dec_lt(v_start_1031_, v_stop_1032_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; 
lean_inc(v_toPure_1034_);
lean_dec_ref(v_as_1030_);
lean_dec(v_f_1028_);
lean_dec_ref(v_inst_1027_);
v___x_1036_ = lean_apply_2(v_toPure_1034_, lean_box(0), v_init_1029_);
return v___x_1036_;
}
else
{
lean_object* v___x_1037_; uint8_t v___x_1038_; 
v___x_1037_ = lean_array_get_size(v_as_1030_);
v___x_1038_ = lean_nat_dec_le(v_stop_1032_, v___x_1037_);
if (v___x_1038_ == 0)
{
uint8_t v___x_1039_; 
v___x_1039_ = lean_nat_dec_lt(v_start_1031_, v___x_1037_);
if (v___x_1039_ == 0)
{
lean_object* v___x_1040_; 
lean_inc(v_toPure_1034_);
lean_dec_ref(v_as_1030_);
lean_dec(v_f_1028_);
lean_dec_ref(v_inst_1027_);
v___x_1040_ = lean_apply_2(v_toPure_1034_, lean_box(0), v_init_1029_);
return v___x_1040_;
}
else
{
size_t v___x_1041_; size_t v___x_1042_; lean_object* v___x_1043_; 
v___x_1041_ = lean_usize_of_nat(v_start_1031_);
v___x_1042_ = lean_usize_of_nat(v___x_1037_);
v___x_1043_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1027_, v_f_1028_, v_as_1030_, v___x_1041_, v___x_1042_, v_init_1029_);
return v___x_1043_;
}
}
else
{
size_t v___x_1044_; size_t v___x_1045_; lean_object* v___x_1046_; 
v___x_1044_ = lean_usize_of_nat(v_start_1031_);
v___x_1045_ = lean_usize_of_nat(v_stop_1032_);
v___x_1046_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1027_, v_f_1028_, v_as_1030_, v___x_1044_, v___x_1045_, v_init_1029_);
return v___x_1046_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg___boxed(lean_object* v_inst_1047_, lean_object* v_f_1048_, lean_object* v_init_1049_, lean_object* v_as_1050_, lean_object* v_start_1051_, lean_object* v_stop_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l_Array_foldlMUnsafe___redArg(v_inst_1047_, v_f_1048_, v_init_1049_, v_as_1050_, v_start_1051_, v_stop_1052_);
lean_dec(v_stop_1052_);
lean_dec(v_start_1051_);
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe(lean_object* v_00_u03b1_1054_, lean_object* v_00_u03b2_1055_, lean_object* v_m_1056_, lean_object* v_inst_1057_, lean_object* v_f_1058_, lean_object* v_init_1059_, lean_object* v_as_1060_, lean_object* v_start_1061_, lean_object* v_stop_1062_){
_start:
{
lean_object* v_toApplicative_1063_; lean_object* v_toPure_1064_; uint8_t v___x_1065_; 
v_toApplicative_1063_ = lean_ctor_get(v_inst_1057_, 0);
v_toPure_1064_ = lean_ctor_get(v_toApplicative_1063_, 1);
v___x_1065_ = lean_nat_dec_lt(v_start_1061_, v_stop_1062_);
if (v___x_1065_ == 0)
{
lean_object* v___x_1066_; 
lean_inc(v_toPure_1064_);
lean_dec_ref(v_as_1060_);
lean_dec(v_f_1058_);
lean_dec_ref(v_inst_1057_);
v___x_1066_ = lean_apply_2(v_toPure_1064_, lean_box(0), v_init_1059_);
return v___x_1066_;
}
else
{
lean_object* v___x_1067_; uint8_t v___x_1068_; 
v___x_1067_ = lean_array_get_size(v_as_1060_);
v___x_1068_ = lean_nat_dec_le(v_stop_1062_, v___x_1067_);
if (v___x_1068_ == 0)
{
uint8_t v___x_1069_; 
v___x_1069_ = lean_nat_dec_lt(v_start_1061_, v___x_1067_);
if (v___x_1069_ == 0)
{
lean_object* v___x_1070_; 
lean_inc(v_toPure_1064_);
lean_dec_ref(v_as_1060_);
lean_dec(v_f_1058_);
lean_dec_ref(v_inst_1057_);
v___x_1070_ = lean_apply_2(v_toPure_1064_, lean_box(0), v_init_1059_);
return v___x_1070_;
}
else
{
size_t v___x_1071_; size_t v___x_1072_; lean_object* v___x_1073_; 
v___x_1071_ = lean_usize_of_nat(v_start_1061_);
v___x_1072_ = lean_usize_of_nat(v___x_1067_);
v___x_1073_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1057_, v_f_1058_, v_as_1060_, v___x_1071_, v___x_1072_, v_init_1059_);
return v___x_1073_;
}
}
else
{
size_t v___x_1074_; size_t v___x_1075_; lean_object* v___x_1076_; 
v___x_1074_ = lean_usize_of_nat(v_start_1061_);
v___x_1075_ = lean_usize_of_nat(v_stop_1062_);
v___x_1076_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1057_, v_f_1058_, v_as_1060_, v___x_1074_, v___x_1075_, v_init_1059_);
return v___x_1076_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___boxed(lean_object* v_00_u03b1_1077_, lean_object* v_00_u03b2_1078_, lean_object* v_m_1079_, lean_object* v_inst_1080_, lean_object* v_f_1081_, lean_object* v_init_1082_, lean_object* v_as_1083_, lean_object* v_start_1084_, lean_object* v_stop_1085_){
_start:
{
lean_object* v_res_1086_; 
v_res_1086_ = l_Array_foldlMUnsafe(v_00_u03b1_1077_, v_00_u03b2_1078_, v_m_1079_, v_inst_1080_, v_f_1081_, v_init_1082_, v_as_1083_, v_start_1084_, v_stop_1085_);
lean_dec(v_stop_1085_);
lean_dec(v_start_1084_);
return v_res_1086_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0___boxed(lean_object* v_j_1087_, lean_object* v_inst_1088_, lean_object* v_f_1089_, lean_object* v_as_1090_, lean_object* v_stop_1091_, lean_object* v_n_1092_, lean_object* v_____do__lift_1093_){
_start:
{
lean_object* v_res_1094_; 
v_res_1094_ = l_Array_foldlM_loop___redArg___lam__0(v_j_1087_, v_inst_1088_, v_f_1089_, v_as_1090_, v_stop_1091_, v_n_1092_, v_____do__lift_1093_);
lean_dec(v_n_1092_);
lean_dec(v_j_1087_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg(lean_object* v_inst_1095_, lean_object* v_f_1096_, lean_object* v_as_1097_, lean_object* v_stop_1098_, lean_object* v_i_1099_, lean_object* v_j_1100_, lean_object* v_b_1101_){
_start:
{
lean_object* v_toApplicative_1102_; lean_object* v_toBind_1103_; lean_object* v_toPure_1104_; uint8_t v___x_1105_; 
v_toApplicative_1102_ = lean_ctor_get(v_inst_1095_, 0);
v_toBind_1103_ = lean_ctor_get(v_inst_1095_, 1);
lean_inc(v_toBind_1103_);
v_toPure_1104_ = lean_ctor_get(v_toApplicative_1102_, 1);
v___x_1105_ = lean_nat_dec_lt(v_j_1100_, v_stop_1098_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1106_; 
lean_inc(v_toPure_1104_);
lean_dec(v_toBind_1103_);
lean_dec(v_j_1100_);
lean_dec(v_stop_1098_);
lean_dec_ref(v_as_1097_);
lean_dec(v_f_1096_);
lean_dec_ref(v_inst_1095_);
v___x_1106_ = lean_apply_2(v_toPure_1104_, lean_box(0), v_b_1101_);
return v___x_1106_;
}
else
{
lean_object* v_zero_1107_; uint8_t v_isZero_1108_; 
v_zero_1107_ = lean_unsigned_to_nat(0u);
v_isZero_1108_ = lean_nat_dec_eq(v_i_1099_, v_zero_1107_);
if (v_isZero_1108_ == 1)
{
lean_object* v___x_1109_; 
lean_inc(v_toPure_1104_);
lean_dec(v_toBind_1103_);
lean_dec(v_j_1100_);
lean_dec(v_stop_1098_);
lean_dec_ref(v_as_1097_);
lean_dec(v_f_1096_);
lean_dec_ref(v_inst_1095_);
v___x_1109_ = lean_apply_2(v_toPure_1104_, lean_box(0), v_b_1101_);
return v___x_1109_;
}
else
{
lean_object* v_one_1110_; lean_object* v_n_1111_; lean_object* v___f_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; 
v_one_1110_ = lean_unsigned_to_nat(1u);
v_n_1111_ = lean_nat_sub(v_i_1099_, v_one_1110_);
lean_inc_ref(v_as_1097_);
lean_inc(v_f_1096_);
lean_inc(v_j_1100_);
v___f_1112_ = lean_alloc_closure((void*)(l_Array_foldlM_loop___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1112_, 0, v_j_1100_);
lean_closure_set(v___f_1112_, 1, v_inst_1095_);
lean_closure_set(v___f_1112_, 2, v_f_1096_);
lean_closure_set(v___f_1112_, 3, v_as_1097_);
lean_closure_set(v___f_1112_, 4, v_stop_1098_);
lean_closure_set(v___f_1112_, 5, v_n_1111_);
v___x_1113_ = lean_array_fget(v_as_1097_, v_j_1100_);
lean_dec(v_j_1100_);
lean_dec_ref(v_as_1097_);
v___x_1114_ = lean_apply_2(v_f_1096_, v_b_1101_, v___x_1113_);
v___x_1115_ = lean_apply_4(v_toBind_1103_, lean_box(0), lean_box(0), v___x_1114_, v___f_1112_);
return v___x_1115_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0(lean_object* v_j_1116_, lean_object* v_inst_1117_, lean_object* v_f_1118_, lean_object* v_as_1119_, lean_object* v_stop_1120_, lean_object* v_n_1121_, lean_object* v_____do__lift_1122_){
_start:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1123_ = lean_unsigned_to_nat(1u);
v___x_1124_ = lean_nat_add(v_j_1116_, v___x_1123_);
v___x_1125_ = l_Array_foldlM_loop___redArg(v_inst_1117_, v_f_1118_, v_as_1119_, v_stop_1120_, v_n_1121_, v___x_1124_, v_____do__lift_1122_);
return v___x_1125_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___boxed(lean_object* v_inst_1126_, lean_object* v_f_1127_, lean_object* v_as_1128_, lean_object* v_stop_1129_, lean_object* v_i_1130_, lean_object* v_j_1131_, lean_object* v_b_1132_){
_start:
{
lean_object* v_res_1133_; 
v_res_1133_ = l_Array_foldlM_loop___redArg(v_inst_1126_, v_f_1127_, v_as_1128_, v_stop_1129_, v_i_1130_, v_j_1131_, v_b_1132_);
lean_dec(v_i_1130_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop(lean_object* v_00_u03b1_1134_, lean_object* v_00_u03b2_1135_, lean_object* v_m_1136_, lean_object* v_inst_1137_, lean_object* v_f_1138_, lean_object* v_as_1139_, lean_object* v_stop_1140_, lean_object* v_h_1141_, lean_object* v_i_1142_, lean_object* v_j_1143_, lean_object* v_b_1144_){
_start:
{
lean_object* v___x_1145_; 
v___x_1145_ = l_Array_foldlM_loop___redArg(v_inst_1137_, v_f_1138_, v_as_1139_, v_stop_1140_, v_i_1142_, v_j_1143_, v_b_1144_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___boxed(lean_object* v_00_u03b1_1146_, lean_object* v_00_u03b2_1147_, lean_object* v_m_1148_, lean_object* v_inst_1149_, lean_object* v_f_1150_, lean_object* v_as_1151_, lean_object* v_stop_1152_, lean_object* v_h_1153_, lean_object* v_i_1154_, lean_object* v_j_1155_, lean_object* v_b_1156_){
_start:
{
lean_object* v_res_1157_; 
v_res_1157_ = l_Array_foldlM_loop(v_00_u03b1_1146_, v_00_u03b2_1147_, v_m_1148_, v_inst_1149_, v_f_1150_, v_as_1151_, v_stop_1152_, v_h_1153_, v_i_1154_, v_j_1155_, v_b_1156_);
lean_dec(v_i_1154_);
return v_res_1157_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0___boxed(lean_object* v_inst_1158_, lean_object* v_f_1159_, lean_object* v_as_1160_, lean_object* v___x_1161_, lean_object* v_stop_1162_, lean_object* v_____do__lift_1163_){
_start:
{
size_t v___x_63__boxed_1164_; size_t v_stop_boxed_1165_; lean_object* v_res_1166_; 
v___x_63__boxed_1164_ = lean_unbox_usize(v___x_1161_);
lean_dec(v___x_1161_);
v_stop_boxed_1165_ = lean_unbox_usize(v_stop_1162_);
lean_dec(v_stop_1162_);
v_res_1166_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0(v_inst_1158_, v_f_1159_, v_as_1160_, v___x_63__boxed_1164_, v_stop_boxed_1165_, v_____do__lift_1163_);
return v_res_1166_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(lean_object* v_inst_1167_, lean_object* v_f_1168_, lean_object* v_as_1169_, size_t v_i_1170_, size_t v_stop_1171_, lean_object* v_b_1172_){
_start:
{
lean_object* v_toApplicative_1173_; lean_object* v_toBind_1174_; lean_object* v_toPure_1175_; uint8_t v___x_1176_; 
v_toApplicative_1173_ = lean_ctor_get(v_inst_1167_, 0);
v_toBind_1174_ = lean_ctor_get(v_inst_1167_, 1);
lean_inc(v_toBind_1174_);
v_toPure_1175_ = lean_ctor_get(v_toApplicative_1173_, 1);
v___x_1176_ = lean_usize_dec_eq(v_i_1170_, v_stop_1171_);
if (v___x_1176_ == 0)
{
size_t v___x_1177_; size_t v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___f_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
v___x_1177_ = ((size_t)1ULL);
v___x_1178_ = lean_usize_sub(v_i_1170_, v___x_1177_);
v___x_1179_ = lean_box_usize(v___x_1178_);
v___x_1180_ = lean_box_usize(v_stop_1171_);
lean_inc_ref(v_as_1169_);
lean_inc(v_f_1168_);
v___f_1181_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1181_, 0, v_inst_1167_);
lean_closure_set(v___f_1181_, 1, v_f_1168_);
lean_closure_set(v___f_1181_, 2, v_as_1169_);
lean_closure_set(v___f_1181_, 3, v___x_1179_);
lean_closure_set(v___f_1181_, 4, v___x_1180_);
v___x_1182_ = lean_array_uget(v_as_1169_, v___x_1178_);
lean_dec_ref(v_as_1169_);
v___x_1183_ = lean_apply_2(v_f_1168_, v___x_1182_, v_b_1172_);
v___x_1184_ = lean_apply_4(v_toBind_1174_, lean_box(0), lean_box(0), v___x_1183_, v___f_1181_);
return v___x_1184_;
}
else
{
lean_object* v___x_1185_; 
lean_inc(v_toPure_1175_);
lean_dec(v_toBind_1174_);
lean_dec_ref(v_as_1169_);
lean_dec(v_f_1168_);
lean_dec_ref(v_inst_1167_);
v___x_1185_ = lean_apply_2(v_toPure_1175_, lean_box(0), v_b_1172_);
return v___x_1185_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0(lean_object* v_inst_1186_, lean_object* v_f_1187_, lean_object* v_as_1188_, size_t v___x_1189_, size_t v_stop_1190_, lean_object* v_____do__lift_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1186_, v_f_1187_, v_as_1188_, v___x_1189_, v_stop_1190_, v_____do__lift_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___boxed(lean_object* v_inst_1193_, lean_object* v_f_1194_, lean_object* v_as_1195_, lean_object* v_i_1196_, lean_object* v_stop_1197_, lean_object* v_b_1198_){
_start:
{
size_t v_i_boxed_1199_; size_t v_stop_boxed_1200_; lean_object* v_res_1201_; 
v_i_boxed_1199_ = lean_unbox_usize(v_i_1196_);
lean_dec(v_i_1196_);
v_stop_boxed_1200_ = lean_unbox_usize(v_stop_1197_);
lean_dec(v_stop_1197_);
v_res_1201_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1193_, v_f_1194_, v_as_1195_, v_i_boxed_1199_, v_stop_boxed_1200_, v_b_1198_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object* v_00_u03b1_1202_, lean_object* v_00_u03b2_1203_, lean_object* v_m_1204_, lean_object* v_inst_1205_, lean_object* v_f_1206_, lean_object* v_as_1207_, size_t v_i_1208_, size_t v_stop_1209_, lean_object* v_b_1210_){
_start:
{
lean_object* v___x_1211_; 
v___x_1211_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1205_, v_f_1206_, v_as_1207_, v_i_1208_, v_stop_1209_, v_b_1210_);
return v___x_1211_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___boxed(lean_object* v_00_u03b1_1212_, lean_object* v_00_u03b2_1213_, lean_object* v_m_1214_, lean_object* v_inst_1215_, lean_object* v_f_1216_, lean_object* v_as_1217_, lean_object* v_i_1218_, lean_object* v_stop_1219_, lean_object* v_b_1220_){
_start:
{
size_t v_i_boxed_1221_; size_t v_stop_boxed_1222_; lean_object* v_res_1223_; 
v_i_boxed_1221_ = lean_unbox_usize(v_i_1218_);
lean_dec(v_i_1218_);
v_stop_boxed_1222_ = lean_unbox_usize(v_stop_1219_);
lean_dec(v_stop_1219_);
v_res_1223_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(v_00_u03b1_1212_, v_00_u03b2_1213_, v_m_1214_, v_inst_1215_, v_f_1216_, v_as_1217_, v_i_boxed_1221_, v_stop_boxed_1222_, v_b_1220_);
return v_res_1223_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg(lean_object* v_inst_1224_, lean_object* v_f_1225_, lean_object* v_init_1226_, lean_object* v_as_1227_, lean_object* v_start_1228_, lean_object* v_stop_1229_){
_start:
{
lean_object* v_toApplicative_1230_; lean_object* v_toPure_1231_; lean_object* v___x_1232_; uint8_t v___x_1233_; 
v_toApplicative_1230_ = lean_ctor_get(v_inst_1224_, 0);
v_toPure_1231_ = lean_ctor_get(v_toApplicative_1230_, 1);
v___x_1232_ = lean_array_get_size(v_as_1227_);
v___x_1233_ = lean_nat_dec_le(v_start_1228_, v___x_1232_);
if (v___x_1233_ == 0)
{
uint8_t v___x_1234_; 
v___x_1234_ = lean_nat_dec_lt(v_stop_1229_, v___x_1232_);
if (v___x_1234_ == 0)
{
lean_object* v___x_1235_; 
lean_inc(v_toPure_1231_);
lean_dec_ref(v_as_1227_);
lean_dec(v_f_1225_);
lean_dec_ref(v_inst_1224_);
v___x_1235_ = lean_apply_2(v_toPure_1231_, lean_box(0), v_init_1226_);
return v___x_1235_;
}
else
{
size_t v___x_1236_; size_t v___x_1237_; lean_object* v___x_1238_; 
v___x_1236_ = lean_usize_of_nat(v___x_1232_);
v___x_1237_ = lean_usize_of_nat(v_stop_1229_);
v___x_1238_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1224_, v_f_1225_, v_as_1227_, v___x_1236_, v___x_1237_, v_init_1226_);
return v___x_1238_;
}
}
else
{
uint8_t v___x_1239_; 
v___x_1239_ = lean_nat_dec_lt(v_stop_1229_, v_start_1228_);
if (v___x_1239_ == 0)
{
lean_object* v___x_1240_; 
lean_inc(v_toPure_1231_);
lean_dec_ref(v_as_1227_);
lean_dec(v_f_1225_);
lean_dec_ref(v_inst_1224_);
v___x_1240_ = lean_apply_2(v_toPure_1231_, lean_box(0), v_init_1226_);
return v___x_1240_;
}
else
{
size_t v___x_1241_; size_t v___x_1242_; lean_object* v___x_1243_; 
v___x_1241_ = lean_usize_of_nat(v_start_1228_);
v___x_1242_ = lean_usize_of_nat(v_stop_1229_);
v___x_1243_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1224_, v_f_1225_, v_as_1227_, v___x_1241_, v___x_1242_, v_init_1226_);
return v___x_1243_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg___boxed(lean_object* v_inst_1244_, lean_object* v_f_1245_, lean_object* v_init_1246_, lean_object* v_as_1247_, lean_object* v_start_1248_, lean_object* v_stop_1249_){
_start:
{
lean_object* v_res_1250_; 
v_res_1250_ = l_Array_foldrMUnsafe___redArg(v_inst_1244_, v_f_1245_, v_init_1246_, v_as_1247_, v_start_1248_, v_stop_1249_);
lean_dec(v_stop_1249_);
lean_dec(v_start_1248_);
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe(lean_object* v_00_u03b1_1251_, lean_object* v_00_u03b2_1252_, lean_object* v_m_1253_, lean_object* v_inst_1254_, lean_object* v_f_1255_, lean_object* v_init_1256_, lean_object* v_as_1257_, lean_object* v_start_1258_, lean_object* v_stop_1259_){
_start:
{
lean_object* v_toApplicative_1260_; lean_object* v_toPure_1261_; lean_object* v___x_1262_; uint8_t v___x_1263_; 
v_toApplicative_1260_ = lean_ctor_get(v_inst_1254_, 0);
v_toPure_1261_ = lean_ctor_get(v_toApplicative_1260_, 1);
v___x_1262_ = lean_array_get_size(v_as_1257_);
v___x_1263_ = lean_nat_dec_le(v_start_1258_, v___x_1262_);
if (v___x_1263_ == 0)
{
uint8_t v___x_1264_; 
v___x_1264_ = lean_nat_dec_lt(v_stop_1259_, v___x_1262_);
if (v___x_1264_ == 0)
{
lean_object* v___x_1265_; 
lean_inc(v_toPure_1261_);
lean_dec_ref(v_as_1257_);
lean_dec(v_f_1255_);
lean_dec_ref(v_inst_1254_);
v___x_1265_ = lean_apply_2(v_toPure_1261_, lean_box(0), v_init_1256_);
return v___x_1265_;
}
else
{
size_t v___x_1266_; size_t v___x_1267_; lean_object* v___x_1268_; 
v___x_1266_ = lean_usize_of_nat(v___x_1262_);
v___x_1267_ = lean_usize_of_nat(v_stop_1259_);
v___x_1268_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1254_, v_f_1255_, v_as_1257_, v___x_1266_, v___x_1267_, v_init_1256_);
return v___x_1268_;
}
}
else
{
uint8_t v___x_1269_; 
v___x_1269_ = lean_nat_dec_lt(v_stop_1259_, v_start_1258_);
if (v___x_1269_ == 0)
{
lean_object* v___x_1270_; 
lean_inc(v_toPure_1261_);
lean_dec_ref(v_as_1257_);
lean_dec(v_f_1255_);
lean_dec_ref(v_inst_1254_);
v___x_1270_ = lean_apply_2(v_toPure_1261_, lean_box(0), v_init_1256_);
return v___x_1270_;
}
else
{
size_t v___x_1271_; size_t v___x_1272_; lean_object* v___x_1273_; 
v___x_1271_ = lean_usize_of_nat(v_start_1258_);
v___x_1272_ = lean_usize_of_nat(v_stop_1259_);
v___x_1273_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1254_, v_f_1255_, v_as_1257_, v___x_1271_, v___x_1272_, v_init_1256_);
return v___x_1273_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___boxed(lean_object* v_00_u03b1_1274_, lean_object* v_00_u03b2_1275_, lean_object* v_m_1276_, lean_object* v_inst_1277_, lean_object* v_f_1278_, lean_object* v_init_1279_, lean_object* v_as_1280_, lean_object* v_start_1281_, lean_object* v_stop_1282_){
_start:
{
lean_object* v_res_1283_; 
v_res_1283_ = l_Array_foldrMUnsafe(v_00_u03b1_1274_, v_00_u03b2_1275_, v_m_1276_, v_inst_1277_, v_f_1278_, v_init_1279_, v_as_1280_, v_start_1281_, v_stop_1282_);
lean_dec(v_stop_1282_);
lean_dec(v_start_1281_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0___boxed(lean_object* v_inst_1284_, lean_object* v_f_1285_, lean_object* v_as_1286_, lean_object* v_stop_1287_, lean_object* v_n_1288_, lean_object* v_____do__lift_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l_Array_foldrM_fold___redArg___lam__0(v_inst_1284_, v_f_1285_, v_as_1286_, v_stop_1287_, v_n_1288_, v_____do__lift_1289_);
lean_dec(v_n_1288_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg(lean_object* v_inst_1291_, lean_object* v_f_1292_, lean_object* v_as_1293_, lean_object* v_stop_1294_, lean_object* v_i_1295_, lean_object* v_b_1296_){
_start:
{
lean_object* v_toApplicative_1297_; lean_object* v_toBind_1298_; lean_object* v_toPure_1299_; uint8_t v___x_1300_; 
v_toApplicative_1297_ = lean_ctor_get(v_inst_1291_, 0);
v_toBind_1298_ = lean_ctor_get(v_inst_1291_, 1);
lean_inc(v_toBind_1298_);
v_toPure_1299_ = lean_ctor_get(v_toApplicative_1297_, 1);
v___x_1300_ = lean_nat_dec_eq(v_i_1295_, v_stop_1294_);
if (v___x_1300_ == 0)
{
lean_object* v_zero_1301_; uint8_t v_isZero_1302_; 
v_zero_1301_ = lean_unsigned_to_nat(0u);
v_isZero_1302_ = lean_nat_dec_eq(v_i_1295_, v_zero_1301_);
if (v_isZero_1302_ == 1)
{
lean_object* v___x_1303_; 
lean_inc(v_toPure_1299_);
lean_dec(v_toBind_1298_);
lean_dec(v_stop_1294_);
lean_dec_ref(v_as_1293_);
lean_dec(v_f_1292_);
lean_dec_ref(v_inst_1291_);
v___x_1303_ = lean_apply_2(v_toPure_1299_, lean_box(0), v_b_1296_);
return v___x_1303_;
}
else
{
lean_object* v_one_1304_; lean_object* v_n_1305_; lean_object* v___f_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v_one_1304_ = lean_unsigned_to_nat(1u);
v_n_1305_ = lean_nat_sub(v_i_1295_, v_one_1304_);
lean_inc(v_n_1305_);
lean_inc_ref(v_as_1293_);
lean_inc(v_f_1292_);
v___f_1306_ = lean_alloc_closure((void*)(l_Array_foldrM_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1306_, 0, v_inst_1291_);
lean_closure_set(v___f_1306_, 1, v_f_1292_);
lean_closure_set(v___f_1306_, 2, v_as_1293_);
lean_closure_set(v___f_1306_, 3, v_stop_1294_);
lean_closure_set(v___f_1306_, 4, v_n_1305_);
v___x_1307_ = lean_array_fget(v_as_1293_, v_n_1305_);
lean_dec(v_n_1305_);
lean_dec_ref(v_as_1293_);
v___x_1308_ = lean_apply_2(v_f_1292_, v___x_1307_, v_b_1296_);
v___x_1309_ = lean_apply_4(v_toBind_1298_, lean_box(0), lean_box(0), v___x_1308_, v___f_1306_);
return v___x_1309_;
}
}
else
{
lean_object* v___x_1310_; 
lean_inc(v_toPure_1299_);
lean_dec(v_toBind_1298_);
lean_dec(v_stop_1294_);
lean_dec_ref(v_as_1293_);
lean_dec(v_f_1292_);
lean_dec_ref(v_inst_1291_);
v___x_1310_ = lean_apply_2(v_toPure_1299_, lean_box(0), v_b_1296_);
return v___x_1310_;
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0(lean_object* v_inst_1311_, lean_object* v_f_1312_, lean_object* v_as_1313_, lean_object* v_stop_1314_, lean_object* v_n_1315_, lean_object* v_____do__lift_1316_){
_start:
{
lean_object* v___x_1317_; 
v___x_1317_ = l_Array_foldrM_fold___redArg(v_inst_1311_, v_f_1312_, v_as_1313_, v_stop_1314_, v_n_1315_, v_____do__lift_1316_);
return v___x_1317_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___boxed(lean_object* v_inst_1318_, lean_object* v_f_1319_, lean_object* v_as_1320_, lean_object* v_stop_1321_, lean_object* v_i_1322_, lean_object* v_b_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_Array_foldrM_fold___redArg(v_inst_1318_, v_f_1319_, v_as_1320_, v_stop_1321_, v_i_1322_, v_b_1323_);
lean_dec(v_i_1322_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold(lean_object* v_00_u03b1_1325_, lean_object* v_00_u03b2_1326_, lean_object* v_m_1327_, lean_object* v_inst_1328_, lean_object* v_f_1329_, lean_object* v_as_1330_, lean_object* v_stop_1331_, lean_object* v_i_1332_, lean_object* v_h_1333_, lean_object* v_b_1334_){
_start:
{
lean_object* v___x_1335_; 
v___x_1335_ = l_Array_foldrM_fold___redArg(v_inst_1328_, v_f_1329_, v_as_1330_, v_stop_1331_, v_i_1332_, v_b_1334_);
return v___x_1335_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___boxed(lean_object* v_00_u03b1_1336_, lean_object* v_00_u03b2_1337_, lean_object* v_m_1338_, lean_object* v_inst_1339_, lean_object* v_f_1340_, lean_object* v_as_1341_, lean_object* v_stop_1342_, lean_object* v_i_1343_, lean_object* v_h_1344_, lean_object* v_b_1345_){
_start:
{
lean_object* v_res_1346_; 
v_res_1346_ = l_Array_foldrM_fold(v_00_u03b1_1336_, v_00_u03b2_1337_, v_m_1338_, v_inst_1339_, v_f_1340_, v_as_1341_, v_stop_1342_, v_i_1343_, v_h_1344_, v_b_1345_);
lean_dec(v_i_1343_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0___boxed(lean_object* v_i_1347_, lean_object* v_bs_x27_1348_, lean_object* v_inst_1349_, lean_object* v_f_1350_, lean_object* v_sz_1351_, lean_object* v_vNew_1352_){
_start:
{
size_t v_i_boxed_1353_; size_t v_sz_boxed_1354_; lean_object* v_res_1355_; 
v_i_boxed_1353_ = lean_unbox_usize(v_i_1347_);
lean_dec(v_i_1347_);
v_sz_boxed_1354_ = lean_unbox_usize(v_sz_1351_);
lean_dec(v_sz_1351_);
v_res_1355_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0(v_i_boxed_1353_, v_bs_x27_1348_, v_inst_1349_, v_f_1350_, v_sz_boxed_1354_, v_vNew_1352_);
return v_res_1355_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(lean_object* v_inst_1356_, lean_object* v_f_1357_, size_t v_sz_1358_, size_t v_i_1359_, lean_object* v_bs_1360_){
_start:
{
lean_object* v_toApplicative_1361_; lean_object* v_toBind_1362_; lean_object* v_toPure_1363_; uint8_t v___x_1364_; 
v_toApplicative_1361_ = lean_ctor_get(v_inst_1356_, 0);
v_toBind_1362_ = lean_ctor_get(v_inst_1356_, 1);
lean_inc(v_toBind_1362_);
v_toPure_1363_ = lean_ctor_get(v_toApplicative_1361_, 1);
v___x_1364_ = lean_usize_dec_lt(v_i_1359_, v_sz_1358_);
if (v___x_1364_ == 0)
{
lean_object* v___x_1365_; 
lean_inc(v_toPure_1363_);
lean_dec(v_toBind_1362_);
lean_dec(v_f_1357_);
lean_dec_ref(v_inst_1356_);
v___x_1365_ = lean_apply_2(v_toPure_1363_, lean_box(0), v_bs_1360_);
return v___x_1365_;
}
else
{
lean_object* v_v_1366_; lean_object* v___x_1367_; lean_object* v_bs_x27_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___f_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v_v_1366_ = lean_array_uget(v_bs_1360_, v_i_1359_);
v___x_1367_ = lean_unsigned_to_nat(0u);
v_bs_x27_1368_ = lean_array_uset(v_bs_1360_, v_i_1359_, v___x_1367_);
v___x_1369_ = lean_box_usize(v_i_1359_);
v___x_1370_ = lean_box_usize(v_sz_1358_);
lean_inc(v_f_1357_);
v___f_1371_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1371_, 0, v___x_1369_);
lean_closure_set(v___f_1371_, 1, v_bs_x27_1368_);
lean_closure_set(v___f_1371_, 2, v_inst_1356_);
lean_closure_set(v___f_1371_, 3, v_f_1357_);
lean_closure_set(v___f_1371_, 4, v___x_1370_);
v___x_1372_ = lean_apply_1(v_f_1357_, v_v_1366_);
v___x_1373_ = lean_apply_4(v_toBind_1362_, lean_box(0), lean_box(0), v___x_1372_, v___f_1371_);
return v___x_1373_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0(size_t v_i_1374_, lean_object* v_bs_x27_1375_, lean_object* v_inst_1376_, lean_object* v_f_1377_, size_t v_sz_1378_, lean_object* v_vNew_1379_){
_start:
{
size_t v___x_1380_; size_t v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1380_ = ((size_t)1ULL);
v___x_1381_ = lean_usize_add(v_i_1374_, v___x_1380_);
v___x_1382_ = lean_array_uset(v_bs_x27_1375_, v_i_1374_, v_vNew_1379_);
v___x_1383_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1376_, v_f_1377_, v_sz_1378_, v___x_1381_, v___x_1382_);
return v___x_1383_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___boxed(lean_object* v_inst_1384_, lean_object* v_f_1385_, lean_object* v_sz_1386_, lean_object* v_i_1387_, lean_object* v_bs_1388_){
_start:
{
size_t v_sz_boxed_1389_; size_t v_i_boxed_1390_; lean_object* v_res_1391_; 
v_sz_boxed_1389_ = lean_unbox_usize(v_sz_1386_);
lean_dec(v_sz_1386_);
v_i_boxed_1390_ = lean_unbox_usize(v_i_1387_);
lean_dec(v_i_1387_);
v_res_1391_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1384_, v_f_1385_, v_sz_boxed_1389_, v_i_boxed_1390_, v_bs_1388_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object* v_00_u03b1_1392_, lean_object* v_00_u03b2_1393_, lean_object* v_m_1394_, lean_object* v_inst_1395_, lean_object* v_f_1396_, size_t v_sz_1397_, size_t v_i_1398_, lean_object* v_bs_1399_){
_start:
{
lean_object* v___x_1400_; 
v___x_1400_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1395_, v_f_1396_, v_sz_1397_, v_i_1398_, v_bs_1399_);
return v___x_1400_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___boxed(lean_object* v_00_u03b1_1401_, lean_object* v_00_u03b2_1402_, lean_object* v_m_1403_, lean_object* v_inst_1404_, lean_object* v_f_1405_, lean_object* v_sz_1406_, lean_object* v_i_1407_, lean_object* v_bs_1408_){
_start:
{
size_t v_sz_boxed_1409_; size_t v_i_boxed_1410_; lean_object* v_res_1411_; 
v_sz_boxed_1409_ = lean_unbox_usize(v_sz_1406_);
lean_dec(v_sz_1406_);
v_i_boxed_1410_ = lean_unbox_usize(v_i_1407_);
lean_dec(v_i_1407_);
v_res_1411_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(v_00_u03b1_1401_, v_00_u03b2_1402_, v_m_1403_, v_inst_1404_, v_f_1405_, v_sz_boxed_1409_, v_i_boxed_1410_, v_bs_1408_);
return v_res_1411_;
}
}
LEAN_EXPORT lean_object* l_Array_mapMUnsafe___redArg(lean_object* v_inst_1412_, lean_object* v_f_1413_, lean_object* v_as_1414_){
_start:
{
size_t v_sz_1415_; size_t v___x_1416_; lean_object* v___x_1417_; 
v_sz_1415_ = lean_array_size(v_as_1414_);
v___x_1416_ = ((size_t)0ULL);
v___x_1417_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1412_, v_f_1413_, v_sz_1415_, v___x_1416_, v_as_1414_);
return v___x_1417_;
}
}
LEAN_EXPORT lean_object* l_Array_mapMUnsafe(lean_object* v_00_u03b1_1418_, lean_object* v_00_u03b2_1419_, lean_object* v_m_1420_, lean_object* v_inst_1421_, lean_object* v_f_1422_, lean_object* v_as_1423_){
_start:
{
size_t v_sz_1424_; size_t v___x_1425_; lean_object* v___x_1426_; 
v_sz_1424_ = lean_array_size(v_as_1423_);
v___x_1425_ = ((size_t)0ULL);
v___x_1426_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1421_, v_f_1422_, v_sz_1424_, v___x_1425_, v_as_1423_);
return v___x_1426_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0___boxed(lean_object* v_i_1427_, lean_object* v_bs_1428_, lean_object* v_inst_1429_, lean_object* v_f_1430_, lean_object* v_as_1431_, lean_object* v_____do__lift_1432_){
_start:
{
lean_object* v_res_1433_; 
v_res_1433_ = l_Array_mapM_map___redArg___lam__0(v_i_1427_, v_bs_1428_, v_inst_1429_, v_f_1430_, v_as_1431_, v_____do__lift_1432_);
lean_dec(v_i_1427_);
return v_res_1433_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg(lean_object* v_inst_1434_, lean_object* v_f_1435_, lean_object* v_as_1436_, lean_object* v_i_1437_, lean_object* v_bs_1438_){
_start:
{
lean_object* v_toApplicative_1439_; lean_object* v_toBind_1440_; lean_object* v_toPure_1441_; lean_object* v___x_1442_; uint8_t v___x_1443_; 
v_toApplicative_1439_ = lean_ctor_get(v_inst_1434_, 0);
v_toBind_1440_ = lean_ctor_get(v_inst_1434_, 1);
lean_inc(v_toBind_1440_);
v_toPure_1441_ = lean_ctor_get(v_toApplicative_1439_, 1);
v___x_1442_ = lean_array_get_size(v_as_1436_);
v___x_1443_ = lean_nat_dec_lt(v_i_1437_, v___x_1442_);
if (v___x_1443_ == 0)
{
lean_object* v___x_1444_; 
lean_inc(v_toPure_1441_);
lean_dec(v_toBind_1440_);
lean_dec(v_i_1437_);
lean_dec_ref(v_as_1436_);
lean_dec(v_f_1435_);
lean_dec_ref(v_inst_1434_);
v___x_1444_ = lean_apply_2(v_toPure_1441_, lean_box(0), v_bs_1438_);
return v___x_1444_;
}
else
{
lean_object* v___f_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; 
lean_inc_ref(v_as_1436_);
lean_inc(v_f_1435_);
lean_inc(v_i_1437_);
v___f_1445_ = lean_alloc_closure((void*)(l_Array_mapM_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1445_, 0, v_i_1437_);
lean_closure_set(v___f_1445_, 1, v_bs_1438_);
lean_closure_set(v___f_1445_, 2, v_inst_1434_);
lean_closure_set(v___f_1445_, 3, v_f_1435_);
lean_closure_set(v___f_1445_, 4, v_as_1436_);
v___x_1446_ = lean_array_fget(v_as_1436_, v_i_1437_);
lean_dec(v_i_1437_);
lean_dec_ref(v_as_1436_);
v___x_1447_ = lean_apply_1(v_f_1435_, v___x_1446_);
v___x_1448_ = lean_apply_4(v_toBind_1440_, lean_box(0), lean_box(0), v___x_1447_, v___f_1445_);
return v___x_1448_;
}
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0(lean_object* v_i_1449_, lean_object* v_bs_1450_, lean_object* v_inst_1451_, lean_object* v_f_1452_, lean_object* v_as_1453_, lean_object* v_____do__lift_1454_){
_start:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1455_ = lean_unsigned_to_nat(1u);
v___x_1456_ = lean_nat_add(v_i_1449_, v___x_1455_);
v___x_1457_ = lean_array_push(v_bs_1450_, v_____do__lift_1454_);
v___x_1458_ = l_Array_mapM_map___redArg(v_inst_1451_, v_f_1452_, v_as_1453_, v___x_1456_, v___x_1457_);
return v___x_1458_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map(lean_object* v_00_u03b1_1459_, lean_object* v_00_u03b2_1460_, lean_object* v_m_1461_, lean_object* v_inst_1462_, lean_object* v_f_1463_, lean_object* v_as_1464_, lean_object* v_i_1465_, lean_object* v_bs_1466_){
_start:
{
lean_object* v___x_1467_; 
v___x_1467_ = l_Array_mapM_map___redArg(v_inst_1462_, v_f_1463_, v_as_1464_, v_i_1465_, v_bs_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0___boxed(lean_object* v_i_1468_, lean_object* v_bs_x27_1469_, lean_object* v_inst_1470_, lean_object* v_f_1471_, lean_object* v_sz_1472_, lean_object* v_vNew_1473_){
_start:
{
size_t v_i_boxed_1474_; size_t v_sz_boxed_1475_; lean_object* v_res_1476_; 
v_i_boxed_1474_ = lean_unbox_usize(v_i_1468_);
lean_dec(v_i_1468_);
v_sz_boxed_1475_ = lean_unbox_usize(v_sz_1472_);
lean_dec(v_sz_1472_);
v_res_1476_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0(v_i_boxed_1474_, v_bs_x27_1469_, v_inst_1470_, v_f_1471_, v_sz_boxed_1475_, v_vNew_1473_);
return v_res_1476_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(lean_object* v_inst_1477_, lean_object* v_f_1478_, size_t v_sz_1479_, size_t v_i_1480_, lean_object* v_bs_1481_){
_start:
{
lean_object* v_toApplicative_1482_; lean_object* v_toBind_1483_; lean_object* v_toPure_1484_; uint8_t v___x_1485_; 
v_toApplicative_1482_ = lean_ctor_get(v_inst_1477_, 0);
v_toBind_1483_ = lean_ctor_get(v_inst_1477_, 1);
lean_inc(v_toBind_1483_);
v_toPure_1484_ = lean_ctor_get(v_toApplicative_1482_, 1);
v___x_1485_ = lean_usize_dec_lt(v_i_1480_, v_sz_1479_);
if (v___x_1485_ == 0)
{
lean_object* v___x_1486_; 
lean_inc(v_toPure_1484_);
lean_dec(v_toBind_1483_);
lean_dec(v_f_1478_);
lean_dec_ref(v_inst_1477_);
v___x_1486_ = lean_apply_2(v_toPure_1484_, lean_box(0), v_bs_1481_);
return v___x_1486_;
}
else
{
lean_object* v_v_1487_; lean_object* v___x_1488_; lean_object* v_bs_x27_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___f_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; 
v_v_1487_ = lean_array_uget(v_bs_1481_, v_i_1480_);
v___x_1488_ = lean_unsigned_to_nat(0u);
v_bs_x27_1489_ = lean_array_uset(v_bs_1481_, v_i_1480_, v___x_1488_);
v___x_1490_ = lean_box_usize(v_i_1480_);
v___x_1491_ = lean_box_usize(v_sz_1479_);
lean_inc(v_f_1478_);
v___f_1492_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1492_, 0, v___x_1490_);
lean_closure_set(v___f_1492_, 1, v_bs_x27_1489_);
lean_closure_set(v___f_1492_, 2, v_inst_1477_);
lean_closure_set(v___f_1492_, 3, v_f_1478_);
lean_closure_set(v___f_1492_, 4, v___x_1491_);
v___x_1493_ = lean_usize_to_nat(v_i_1480_);
v___x_1494_ = lean_apply_3(v_f_1478_, v___x_1493_, v_v_1487_, lean_box(0));
v___x_1495_ = lean_apply_4(v_toBind_1483_, lean_box(0), lean_box(0), v___x_1494_, v___f_1492_);
return v___x_1495_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0(size_t v_i_1496_, lean_object* v_bs_x27_1497_, lean_object* v_inst_1498_, lean_object* v_f_1499_, size_t v_sz_1500_, lean_object* v_vNew_1501_){
_start:
{
size_t v___x_1502_; size_t v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
v___x_1502_ = ((size_t)1ULL);
v___x_1503_ = lean_usize_add(v_i_1496_, v___x_1502_);
v___x_1504_ = lean_array_uset(v_bs_x27_1497_, v_i_1496_, v_vNew_1501_);
v___x_1505_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1498_, v_f_1499_, v_sz_1500_, v___x_1503_, v___x_1504_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___boxed(lean_object* v_inst_1506_, lean_object* v_f_1507_, lean_object* v_sz_1508_, lean_object* v_i_1509_, lean_object* v_bs_1510_){
_start:
{
size_t v_sz_boxed_1511_; size_t v_i_boxed_1512_; lean_object* v_res_1513_; 
v_sz_boxed_1511_ = lean_unbox_usize(v_sz_1508_);
lean_dec(v_sz_1508_);
v_i_boxed_1512_ = lean_unbox_usize(v_i_1509_);
lean_dec(v_i_1509_);
v_res_1513_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1506_, v_f_1507_, v_sz_boxed_1511_, v_i_boxed_1512_, v_bs_1510_);
return v_res_1513_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_object* v_00_u03b1_1514_, lean_object* v_00_u03b2_1515_, lean_object* v_m_1516_, lean_object* v_inst_1517_, lean_object* v_as_1518_, lean_object* v_f_1519_, size_t v_sz_1520_, size_t v_i_1521_, lean_object* v_bs_1522_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1517_, v_f_1519_, v_sz_1520_, v_i_1521_, v_bs_1522_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___boxed(lean_object* v_00_u03b1_1524_, lean_object* v_00_u03b2_1525_, lean_object* v_m_1526_, lean_object* v_inst_1527_, lean_object* v_as_1528_, lean_object* v_f_1529_, lean_object* v_sz_1530_, lean_object* v_i_1531_, lean_object* v_bs_1532_){
_start:
{
size_t v_sz_boxed_1533_; size_t v_i_boxed_1534_; lean_object* v_res_1535_; 
v_sz_boxed_1533_ = lean_unbox_usize(v_sz_1530_);
lean_dec(v_sz_1530_);
v_i_boxed_1534_ = lean_unbox_usize(v_i_1531_);
lean_dec(v_i_1531_);
v_res_1535_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(v_00_u03b1_1524_, v_00_u03b2_1525_, v_m_1526_, v_inst_1527_, v_as_1528_, v_f_1529_, v_sz_boxed_1533_, v_i_boxed_1534_, v_bs_1532_);
lean_dec_ref(v_as_1528_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe___redArg(lean_object* v_inst_1536_, lean_object* v_as_1537_, lean_object* v_f_1538_){
_start:
{
size_t v_sz_1539_; size_t v___x_1540_; lean_object* v___x_1541_; 
v_sz_1539_ = lean_array_size(v_as_1537_);
v___x_1540_ = ((size_t)0ULL);
v___x_1541_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1536_, v_f_1538_, v_sz_1539_, v___x_1540_, v_as_1537_);
return v___x_1541_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe(lean_object* v_00_u03b1_1542_, lean_object* v_00_u03b2_1543_, lean_object* v_m_1544_, lean_object* v_inst_1545_, lean_object* v_as_1546_, lean_object* v_f_1547_){
_start:
{
size_t v_sz_1548_; size_t v___x_1549_; lean_object* v___x_1550_; 
v_sz_1548_ = lean_array_size(v_as_1546_);
v___x_1549_ = ((size_t)0ULL);
v___x_1550_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1545_, v_f_1547_, v_sz_1548_, v___x_1549_, v_as_1546_);
return v___x_1550_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0___boxed(lean_object* v_j_1551_, lean_object* v_bs_1552_, lean_object* v_inst_1553_, lean_object* v_as_1554_, lean_object* v_f_1555_, lean_object* v_n_1556_, lean_object* v_____do__lift_1557_){
_start:
{
lean_object* v_res_1558_; 
v_res_1558_ = l_Array_mapFinIdxM_map___redArg___lam__0(v_j_1551_, v_bs_1552_, v_inst_1553_, v_as_1554_, v_f_1555_, v_n_1556_, v_____do__lift_1557_);
lean_dec(v_n_1556_);
lean_dec(v_j_1551_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg(lean_object* v_inst_1559_, lean_object* v_as_1560_, lean_object* v_f_1561_, lean_object* v_i_1562_, lean_object* v_j_1563_, lean_object* v_bs_1564_){
_start:
{
lean_object* v_toApplicative_1565_; lean_object* v_toBind_1566_; lean_object* v_toPure_1567_; lean_object* v_zero_1568_; uint8_t v_isZero_1569_; 
v_toApplicative_1565_ = lean_ctor_get(v_inst_1559_, 0);
v_toBind_1566_ = lean_ctor_get(v_inst_1559_, 1);
lean_inc(v_toBind_1566_);
v_toPure_1567_ = lean_ctor_get(v_toApplicative_1565_, 1);
v_zero_1568_ = lean_unsigned_to_nat(0u);
v_isZero_1569_ = lean_nat_dec_eq(v_i_1562_, v_zero_1568_);
if (v_isZero_1569_ == 1)
{
lean_object* v___x_1570_; 
lean_inc(v_toPure_1567_);
lean_dec(v_toBind_1566_);
lean_dec(v_j_1563_);
lean_dec(v_f_1561_);
lean_dec_ref(v_as_1560_);
lean_dec_ref(v_inst_1559_);
v___x_1570_ = lean_apply_2(v_toPure_1567_, lean_box(0), v_bs_1564_);
return v___x_1570_;
}
else
{
lean_object* v_one_1571_; lean_object* v_n_1572_; lean_object* v___f_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; 
v_one_1571_ = lean_unsigned_to_nat(1u);
v_n_1572_ = lean_nat_sub(v_i_1562_, v_one_1571_);
lean_inc(v_f_1561_);
lean_inc_ref(v_as_1560_);
lean_inc(v_j_1563_);
v___f_1573_ = lean_alloc_closure((void*)(l_Array_mapFinIdxM_map___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1573_, 0, v_j_1563_);
lean_closure_set(v___f_1573_, 1, v_bs_1564_);
lean_closure_set(v___f_1573_, 2, v_inst_1559_);
lean_closure_set(v___f_1573_, 3, v_as_1560_);
lean_closure_set(v___f_1573_, 4, v_f_1561_);
lean_closure_set(v___f_1573_, 5, v_n_1572_);
v___x_1574_ = lean_array_fget(v_as_1560_, v_j_1563_);
lean_dec_ref(v_as_1560_);
v___x_1575_ = lean_apply_3(v_f_1561_, v_j_1563_, v___x_1574_, lean_box(0));
v___x_1576_ = lean_apply_4(v_toBind_1566_, lean_box(0), lean_box(0), v___x_1575_, v___f_1573_);
return v___x_1576_;
}
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0(lean_object* v_j_1577_, lean_object* v_bs_1578_, lean_object* v_inst_1579_, lean_object* v_as_1580_, lean_object* v_f_1581_, lean_object* v_n_1582_, lean_object* v_____do__lift_1583_){
_start:
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; 
v___x_1584_ = lean_unsigned_to_nat(1u);
v___x_1585_ = lean_nat_add(v_j_1577_, v___x_1584_);
v___x_1586_ = lean_array_push(v_bs_1578_, v_____do__lift_1583_);
v___x_1587_ = l_Array_mapFinIdxM_map___redArg(v_inst_1579_, v_as_1580_, v_f_1581_, v_n_1582_, v___x_1585_, v___x_1586_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___boxed(lean_object* v_inst_1588_, lean_object* v_as_1589_, lean_object* v_f_1590_, lean_object* v_i_1591_, lean_object* v_j_1592_, lean_object* v_bs_1593_){
_start:
{
lean_object* v_res_1594_; 
v_res_1594_ = l_Array_mapFinIdxM_map___redArg(v_inst_1588_, v_as_1589_, v_f_1590_, v_i_1591_, v_j_1592_, v_bs_1593_);
lean_dec(v_i_1591_);
return v_res_1594_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map(lean_object* v_00_u03b1_1595_, lean_object* v_00_u03b2_1596_, lean_object* v_m_1597_, lean_object* v_inst_1598_, lean_object* v_as_1599_, lean_object* v_f_1600_, lean_object* v_i_1601_, lean_object* v_j_1602_, lean_object* v_inv_1603_, lean_object* v_bs_1604_){
_start:
{
lean_object* v___x_1605_; 
v___x_1605_ = l_Array_mapFinIdxM_map___redArg(v_inst_1598_, v_as_1599_, v_f_1600_, v_i_1601_, v_j_1602_, v_bs_1604_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___boxed(lean_object* v_00_u03b1_1606_, lean_object* v_00_u03b2_1607_, lean_object* v_m_1608_, lean_object* v_inst_1609_, lean_object* v_as_1610_, lean_object* v_f_1611_, lean_object* v_i_1612_, lean_object* v_j_1613_, lean_object* v_inv_1614_, lean_object* v_bs_1615_){
_start:
{
lean_object* v_res_1616_; 
v_res_1616_ = l_Array_mapFinIdxM_map(v_00_u03b1_1606_, v_00_u03b2_1607_, v_m_1608_, v_inst_1609_, v_as_1610_, v_f_1611_, v_i_1612_, v_j_1613_, v_inv_1614_, v_bs_1615_);
lean_dec(v_i_1612_);
return v_res_1616_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg___lam__0(lean_object* v_f_1617_, lean_object* v_i_1618_, lean_object* v_a_1619_, lean_object* v_x_1620_){
_start:
{
lean_object* v___x_1621_; 
v___x_1621_ = lean_apply_2(v_f_1617_, v_i_1618_, v_a_1619_);
return v___x_1621_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg(lean_object* v_inst_1622_, lean_object* v_f_1623_, lean_object* v_as_1624_){
_start:
{
lean_object* v___f_1625_; size_t v_sz_1626_; size_t v___x_1627_; lean_object* v___x_1628_; 
v___f_1625_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1625_, 0, v_f_1623_);
v_sz_1626_ = lean_array_size(v_as_1624_);
v___x_1627_ = ((size_t)0ULL);
v___x_1628_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1622_, v___f_1625_, v_sz_1626_, v___x_1627_, v_as_1624_);
return v___x_1628_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM(lean_object* v_00_u03b1_1629_, lean_object* v_00_u03b2_1630_, lean_object* v_m_1631_, lean_object* v_inst_1632_, lean_object* v_f_1633_, lean_object* v_as_1634_){
_start:
{
lean_object* v___f_1635_; size_t v_sz_1636_; size_t v___x_1637_; lean_object* v___x_1638_; 
v___f_1635_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1635_, 0, v_f_1633_);
v_sz_1636_ = lean_array_size(v_as_1634_);
v___x_1637_ = ((size_t)0ULL);
v___x_1638_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1632_, v___f_1635_, v_sz_1636_, v___x_1637_, v_as_1634_);
return v___x_1638_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0___boxed(lean_object* v_i_1639_, lean_object* v_inst_1640_, lean_object* v_f_1641_, lean_object* v_as_1642_, lean_object* v_x_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0(v_i_1639_, v_inst_1640_, v_f_1641_, v_as_1642_, v_x_1643_);
lean_dec(v_i_1639_);
return v_res_1644_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(lean_object* v_inst_1645_, lean_object* v_f_1646_, lean_object* v_as_1647_, lean_object* v_i_1648_){
_start:
{
lean_object* v___x_1649_; uint8_t v___x_1650_; 
v___x_1649_ = lean_array_get_size(v_as_1647_);
v___x_1650_ = lean_nat_dec_lt(v_i_1648_, v___x_1649_);
if (v___x_1650_ == 0)
{
lean_object* v_failure_1651_; lean_object* v___x_1652_; 
lean_dec(v_i_1648_);
lean_dec_ref(v_as_1647_);
lean_dec(v_f_1646_);
v_failure_1651_ = lean_ctor_get(v_inst_1645_, 1);
lean_inc(v_failure_1651_);
lean_dec_ref(v_inst_1645_);
v___x_1652_ = lean_apply_1(v_failure_1651_, lean_box(0));
return v___x_1652_;
}
else
{
lean_object* v_orElse_1653_; lean_object* v___f_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; 
v_orElse_1653_ = lean_ctor_get(v_inst_1645_, 2);
lean_inc(v_orElse_1653_);
lean_inc_ref(v_as_1647_);
lean_inc(v_f_1646_);
lean_inc(v_i_1648_);
v___f_1654_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1654_, 0, v_i_1648_);
lean_closure_set(v___f_1654_, 1, v_inst_1645_);
lean_closure_set(v___f_1654_, 2, v_f_1646_);
lean_closure_set(v___f_1654_, 3, v_as_1647_);
v___x_1655_ = lean_array_fget(v_as_1647_, v_i_1648_);
lean_dec(v_i_1648_);
lean_dec_ref(v_as_1647_);
v___x_1656_ = lean_apply_1(v_f_1646_, v___x_1655_);
v___x_1657_ = lean_apply_3(v_orElse_1653_, lean_box(0), v___x_1656_, v___f_1654_);
return v___x_1657_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0(lean_object* v_i_1658_, lean_object* v_inst_1659_, lean_object* v_f_1660_, lean_object* v_as_1661_, lean_object* v_x_1662_){
_start:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; 
v___x_1663_ = lean_unsigned_to_nat(1u);
v___x_1664_ = lean_nat_add(v_i_1658_, v___x_1663_);
v___x_1665_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1659_, v_f_1660_, v_as_1661_, v___x_1664_);
return v___x_1665_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_object* v_00_u03b2_1666_, lean_object* v_00_u03b1_1667_, lean_object* v_m_1668_, lean_object* v_inst_1669_, lean_object* v_f_1670_, lean_object* v_as_1671_, lean_object* v_i_1672_){
_start:
{
lean_object* v___x_1673_; 
v___x_1673_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1669_, v_f_1670_, v_as_1671_, v_i_1672_);
return v___x_1673_;
}
}
LEAN_EXPORT lean_object* l_Array_firstM___redArg(lean_object* v_inst_1674_, lean_object* v_f_1675_, lean_object* v_as_1676_){
_start:
{
lean_object* v___x_1677_; lean_object* v___x_1678_; 
v___x_1677_ = lean_unsigned_to_nat(0u);
v___x_1678_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1674_, v_f_1675_, v_as_1676_, v___x_1677_);
return v___x_1678_;
}
}
LEAN_EXPORT lean_object* l_Array_firstM(lean_object* v_00_u03b2_1679_, lean_object* v_00_u03b1_1680_, lean_object* v_m_1681_, lean_object* v_inst_1682_, lean_object* v_f_1683_, lean_object* v_as_1684_){
_start:
{
lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1685_ = lean_unsigned_to_nat(0u);
v___x_1686_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1682_, v_f_1683_, v_as_1684_, v___x_1685_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__0(lean_object* v___x_1687_, lean_object* v_toPure_1688_, lean_object* v___x_1689_, lean_object* v_____do__lift_1690_){
_start:
{
if (lean_obj_tag(v_____do__lift_1690_) == 1)
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; 
lean_dec_ref(v___x_1689_);
v___x_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1691_, 0, v_____do__lift_1690_);
v___x_1692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1692_, 0, v___x_1691_);
lean_ctor_set(v___x_1692_, 1, v___x_1687_);
v___x_1693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1692_);
v___x_1694_ = lean_apply_2(v_toPure_1688_, lean_box(0), v___x_1693_);
return v___x_1694_;
}
else
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
lean_dec(v_____do__lift_1690_);
v___x_1695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1689_);
v___x_1696_ = lean_apply_2(v_toPure_1688_, lean_box(0), v___x_1695_);
return v___x_1696_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1(lean_object* v_f_1697_, lean_object* v_toBind_1698_, lean_object* v___f_1699_, lean_object* v_a_1700_, lean_object* v_x_1701_, lean_object* v___y_1702_){
_start:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1703_ = lean_apply_1(v_f_1697_, v_a_1700_);
v___x_1704_ = lean_apply_4(v_toBind_1698_, lean_box(0), lean_box(0), v___x_1703_, v___f_1699_);
return v___x_1704_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1___boxed(lean_object* v_f_1705_, lean_object* v_toBind_1706_, lean_object* v___f_1707_, lean_object* v_a_1708_, lean_object* v_x_1709_, lean_object* v___y_1710_){
_start:
{
lean_object* v_res_1711_; 
v_res_1711_ = l_Array_findSomeM_x3f___redArg___lam__1(v_f_1705_, v_toBind_1706_, v___f_1707_, v_a_1708_, v_x_1709_, v___y_1710_);
lean_dec_ref(v___y_1710_);
return v_res_1711_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__2(lean_object* v_toPure_1712_, lean_object* v_____s_1713_){
_start:
{
lean_object* v_fst_1714_; 
v_fst_1714_ = lean_ctor_get(v_____s_1713_, 0);
lean_inc(v_fst_1714_);
lean_dec_ref(v_____s_1713_);
if (lean_obj_tag(v_fst_1714_) == 0)
{
lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1715_ = lean_box(0);
v___x_1716_ = lean_apply_2(v_toPure_1712_, lean_box(0), v___x_1715_);
return v___x_1716_;
}
else
{
lean_object* v_val_1717_; lean_object* v___x_1718_; 
v_val_1717_ = lean_ctor_get(v_fst_1714_, 0);
lean_inc(v_val_1717_);
lean_dec_ref_known(v_fst_1714_, 1);
v___x_1718_ = lean_apply_2(v_toPure_1712_, lean_box(0), v_val_1717_);
return v___x_1718_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg(lean_object* v_inst_1722_, lean_object* v_f_1723_, lean_object* v_as_1724_){
_start:
{
lean_object* v_toApplicative_1725_; lean_object* v_toBind_1726_; lean_object* v_toPure_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___f_1730_; lean_object* v___f_1731_; lean_object* v___f_1732_; size_t v_sz_1733_; size_t v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; 
v_toApplicative_1725_ = lean_ctor_get(v_inst_1722_, 0);
v_toBind_1726_ = lean_ctor_get(v_inst_1722_, 1);
lean_inc_n(v_toBind_1726_, 2);
v_toPure_1727_ = lean_ctor_get(v_toApplicative_1725_, 1);
v___x_1728_ = lean_box(0);
v___x_1729_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1727_, 2);
v___f_1730_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1730_, 0, v___x_1728_);
lean_closure_set(v___f_1730_, 1, v_toPure_1727_);
lean_closure_set(v___f_1730_, 2, v___x_1729_);
v___f_1731_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1731_, 0, v_f_1723_);
lean_closure_set(v___f_1731_, 1, v_toBind_1726_);
lean_closure_set(v___f_1731_, 2, v___f_1730_);
v___f_1732_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1732_, 0, v_toPure_1727_);
v_sz_1733_ = lean_array_size(v_as_1724_);
v___x_1734_ = ((size_t)0ULL);
v___x_1735_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1722_, v_as_1724_, v___f_1731_, v_sz_1733_, v___x_1734_, v___x_1729_);
v___x_1736_ = lean_apply_4(v_toBind_1726_, lean_box(0), lean_box(0), v___x_1735_, v___f_1732_);
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f(lean_object* v_00_u03b1_1737_, lean_object* v_00_u03b2_1738_, lean_object* v_m_1739_, lean_object* v_inst_1740_, lean_object* v_f_1741_, lean_object* v_as_1742_){
_start:
{
lean_object* v_toApplicative_1743_; lean_object* v_toBind_1744_; lean_object* v_toPure_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___f_1748_; lean_object* v___f_1749_; lean_object* v___f_1750_; size_t v_sz_1751_; size_t v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
v_toApplicative_1743_ = lean_ctor_get(v_inst_1740_, 0);
v_toBind_1744_ = lean_ctor_get(v_inst_1740_, 1);
lean_inc_n(v_toBind_1744_, 2);
v_toPure_1745_ = lean_ctor_get(v_toApplicative_1743_, 1);
v___x_1746_ = lean_box(0);
v___x_1747_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1745_, 2);
v___f_1748_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1748_, 0, v___x_1746_);
lean_closure_set(v___f_1748_, 1, v_toPure_1745_);
lean_closure_set(v___f_1748_, 2, v___x_1747_);
v___f_1749_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1749_, 0, v_f_1741_);
lean_closure_set(v___f_1749_, 1, v_toBind_1744_);
lean_closure_set(v___f_1749_, 2, v___f_1748_);
v___f_1750_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1750_, 0, v_toPure_1745_);
v_sz_1751_ = lean_array_size(v_as_1742_);
v___x_1752_ = ((size_t)0ULL);
v___x_1753_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1740_, v_as_1742_, v___f_1749_, v_sz_1751_, v___x_1752_, v___x_1747_);
v___x_1754_ = lean_apply_4(v_toBind_1744_, lean_box(0), lean_box(0), v___x_1753_, v___f_1750_);
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0(lean_object* v___x_1755_, lean_object* v_toPure_1756_, lean_object* v_a_1757_, lean_object* v___x_1758_, uint8_t v_____do__lift_1759_){
_start:
{
if (v_____do__lift_1759_ == 0)
{
lean_object* v___x_1760_; lean_object* v___x_1761_; 
lean_dec(v_a_1757_);
v___x_1760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1760_, 0, v___x_1755_);
v___x_1761_ = lean_apply_2(v_toPure_1756_, lean_box(0), v___x_1760_);
return v___x_1761_;
}
else
{
lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; 
lean_dec_ref(v___x_1755_);
v___x_1762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1762_, 0, v_a_1757_);
v___x_1763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1763_, 0, v___x_1762_);
v___x_1764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1764_, 0, v___x_1763_);
lean_ctor_set(v___x_1764_, 1, v___x_1758_);
v___x_1765_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1764_);
v___x_1766_ = lean_apply_2(v_toPure_1756_, lean_box(0), v___x_1765_);
return v___x_1766_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0___boxed(lean_object* v___x_1767_, lean_object* v_toPure_1768_, lean_object* v_a_1769_, lean_object* v___x_1770_, lean_object* v_____do__lift_1771_){
_start:
{
uint8_t v_____do__lift_184__boxed_1772_; lean_object* v_res_1773_; 
v_____do__lift_184__boxed_1772_ = lean_unbox(v_____do__lift_1771_);
v_res_1773_ = l_Array_findM_x3f___redArg___lam__0(v___x_1767_, v_toPure_1768_, v_a_1769_, v___x_1770_, v_____do__lift_184__boxed_1772_);
return v_res_1773_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1(lean_object* v___x_1774_, lean_object* v_toPure_1775_, lean_object* v___x_1776_, lean_object* v_p_1777_, lean_object* v_toBind_1778_, lean_object* v_a_1779_, lean_object* v_x_1780_, lean_object* v___y_1781_){
_start:
{
lean_object* v___f_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
lean_inc(v_a_1779_);
v___f_1782_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1782_, 0, v___x_1774_);
lean_closure_set(v___f_1782_, 1, v_toPure_1775_);
lean_closure_set(v___f_1782_, 2, v_a_1779_);
lean_closure_set(v___f_1782_, 3, v___x_1776_);
v___x_1783_ = lean_apply_1(v_p_1777_, v_a_1779_);
v___x_1784_ = lean_apply_4(v_toBind_1778_, lean_box(0), lean_box(0), v___x_1783_, v___f_1782_);
return v___x_1784_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1___boxed(lean_object* v___x_1785_, lean_object* v_toPure_1786_, lean_object* v___x_1787_, lean_object* v_p_1788_, lean_object* v_toBind_1789_, lean_object* v_a_1790_, lean_object* v_x_1791_, lean_object* v___y_1792_){
_start:
{
lean_object* v_res_1793_; 
v_res_1793_ = l_Array_findM_x3f___redArg___lam__1(v___x_1785_, v_toPure_1786_, v___x_1787_, v_p_1788_, v_toBind_1789_, v_a_1790_, v_x_1791_, v___y_1792_);
lean_dec_ref(v___y_1792_);
return v_res_1793_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg(lean_object* v_inst_1794_, lean_object* v_p_1795_, lean_object* v_as_1796_){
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
LEAN_EXPORT lean_object* l_Array_findM_x3f(lean_object* v_m_1808_, lean_object* v_00_u03b1_1809_, lean_object* v_inst_1810_, lean_object* v_p_1811_, lean_object* v_as_1812_){
_start:
{
lean_object* v_toApplicative_1813_; lean_object* v_toBind_1814_; lean_object* v_toPure_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___f_1818_; lean_object* v___f_1819_; size_t v_sz_1820_; size_t v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; 
v_toApplicative_1813_ = lean_ctor_get(v_inst_1810_, 0);
v_toBind_1814_ = lean_ctor_get(v_inst_1810_, 1);
lean_inc_n(v_toBind_1814_, 2);
v_toPure_1815_ = lean_ctor_get(v_toApplicative_1813_, 1);
v___x_1816_ = lean_box(0);
v___x_1817_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1815_, 2);
v___f_1818_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1818_, 0, v___x_1817_);
lean_closure_set(v___f_1818_, 1, v_toPure_1815_);
lean_closure_set(v___f_1818_, 2, v___x_1816_);
lean_closure_set(v___f_1818_, 3, v_p_1811_);
lean_closure_set(v___f_1818_, 4, v_toBind_1814_);
v___f_1819_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1819_, 0, v_toPure_1815_);
v_sz_1820_ = lean_array_size(v_as_1812_);
v___x_1821_ = ((size_t)0ULL);
v___x_1822_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1810_, v_as_1812_, v___f_1818_, v_sz_1820_, v___x_1821_, v___x_1817_);
v___x_1823_ = lean_apply_4(v_toBind_1814_, lean_box(0), lean_box(0), v___x_1822_, v___f_1819_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0(lean_object* v_snd_1824_, lean_object* v___x_1825_, lean_object* v_toPure_1826_, uint8_t v_____do__lift_1827_){
_start:
{
if (v_____do__lift_1827_ == 0)
{
lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1828_ = lean_unsigned_to_nat(1u);
v___x_1829_ = lean_nat_add(v_snd_1824_, v___x_1828_);
lean_dec(v_snd_1824_);
v___x_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1830_, 0, v___x_1825_);
lean_ctor_set(v___x_1830_, 1, v___x_1829_);
v___x_1831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1831_, 0, v___x_1830_);
v___x_1832_ = lean_apply_2(v_toPure_1826_, lean_box(0), v___x_1831_);
return v___x_1832_;
}
else
{
lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; 
lean_dec(v___x_1825_);
lean_inc(v_snd_1824_);
v___x_1833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1833_, 0, v_snd_1824_);
v___x_1834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1834_, 0, v___x_1833_);
v___x_1835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1835_, 0, v___x_1834_);
lean_ctor_set(v___x_1835_, 1, v_snd_1824_);
v___x_1836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1836_, 0, v___x_1835_);
v___x_1837_ = lean_apply_2(v_toPure_1826_, lean_box(0), v___x_1836_);
return v___x_1837_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0___boxed(lean_object* v_snd_1838_, lean_object* v___x_1839_, lean_object* v_toPure_1840_, lean_object* v_____do__lift_1841_){
_start:
{
uint8_t v_____do__lift_215__boxed_1842_; lean_object* v_res_1843_; 
v_____do__lift_215__boxed_1842_ = lean_unbox(v_____do__lift_1841_);
v_res_1843_ = l_Array_findIdxM_x3f___redArg___lam__0(v_snd_1838_, v___x_1839_, v_toPure_1840_, v_____do__lift_215__boxed_1842_);
return v_res_1843_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__1(lean_object* v___x_1844_, lean_object* v_toPure_1845_, lean_object* v_p_1846_, lean_object* v_toBind_1847_, lean_object* v_a_1848_, lean_object* v_x_1849_, lean_object* v___y_1850_){
_start:
{
lean_object* v_snd_1851_; lean_object* v___f_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; 
v_snd_1851_ = lean_ctor_get(v___y_1850_, 1);
lean_inc(v_snd_1851_);
lean_dec_ref(v___y_1850_);
v___f_1852_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1852_, 0, v_snd_1851_);
lean_closure_set(v___f_1852_, 1, v___x_1844_);
lean_closure_set(v___f_1852_, 2, v_toPure_1845_);
v___x_1853_ = lean_apply_1(v_p_1846_, v_a_1848_);
v___x_1854_ = lean_apply_4(v_toBind_1847_, lean_box(0), lean_box(0), v___x_1853_, v___f_1852_);
return v___x_1854_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__2(lean_object* v_toPure_1855_, lean_object* v_____s_1856_){
_start:
{
lean_object* v_fst_1857_; 
v_fst_1857_ = lean_ctor_get(v_____s_1856_, 0);
lean_inc(v_fst_1857_);
lean_dec_ref(v_____s_1856_);
if (lean_obj_tag(v_fst_1857_) == 0)
{
lean_object* v___x_1858_; lean_object* v___x_1859_; 
v___x_1858_ = lean_box(0);
v___x_1859_ = lean_apply_2(v_toPure_1855_, lean_box(0), v___x_1858_);
return v___x_1859_;
}
else
{
lean_object* v_val_1860_; lean_object* v___x_1861_; 
v_val_1860_ = lean_ctor_get(v_fst_1857_, 0);
lean_inc(v_val_1860_);
lean_dec_ref_known(v_fst_1857_, 1);
v___x_1861_ = lean_apply_2(v_toPure_1855_, lean_box(0), v_val_1860_);
return v___x_1861_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg(lean_object* v_inst_1865_, lean_object* v_p_1866_, lean_object* v_as_1867_){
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
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f(lean_object* v_00_u03b1_1879_, lean_object* v_m_1880_, lean_object* v_inst_1881_, lean_object* v_p_1882_, lean_object* v_as_1883_){
_start:
{
lean_object* v_toApplicative_1884_; lean_object* v_toBind_1885_; lean_object* v_toPure_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___f_1889_; lean_object* v___f_1890_; size_t v_sz_1891_; size_t v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; 
v_toApplicative_1884_ = lean_ctor_get(v_inst_1881_, 0);
v_toBind_1885_ = lean_ctor_get(v_inst_1881_, 1);
lean_inc_n(v_toBind_1885_, 2);
v_toPure_1886_ = lean_ctor_get(v_toApplicative_1884_, 1);
v___x_1887_ = lean_box(0);
v___x_1888_ = ((lean_object*)(l_Array_findIdxM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1886_, 2);
v___f_1889_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__1), 7, 4);
lean_closure_set(v___f_1889_, 0, v___x_1887_);
lean_closure_set(v___f_1889_, 1, v_toPure_1886_);
lean_closure_set(v___f_1889_, 2, v_p_1882_);
lean_closure_set(v___f_1889_, 3, v_toBind_1885_);
v___f_1890_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1890_, 0, v_toPure_1886_);
v_sz_1891_ = lean_array_size(v_as_1883_);
v___x_1892_ = ((size_t)0ULL);
v___x_1893_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1881_, v_as_1883_, v___f_1889_, v_sz_1891_, v___x_1892_, v___x_1888_);
v___x_1894_ = lean_apply_4(v_toBind_1885_, lean_box(0), lean_box(0), v___x_1893_, v___f_1890_);
return v___x_1894_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0___boxed(lean_object* v_i_1895_, lean_object* v_inst_1896_, lean_object* v_p_1897_, lean_object* v_as_1898_, lean_object* v_stop_1899_, lean_object* v_toPure_1900_, lean_object* v___x_1901_, lean_object* v_____do__lift_1902_){
_start:
{
size_t v_i_boxed_1903_; size_t v_stop_boxed_1904_; uint8_t v___x_78__boxed_1905_; uint8_t v_____do__lift_79__boxed_1906_; lean_object* v_res_1907_; 
v_i_boxed_1903_ = lean_unbox_usize(v_i_1895_);
lean_dec(v_i_1895_);
v_stop_boxed_1904_ = lean_unbox_usize(v_stop_1899_);
lean_dec(v_stop_1899_);
v___x_78__boxed_1905_ = lean_unbox(v___x_1901_);
v_____do__lift_79__boxed_1906_ = lean_unbox(v_____do__lift_1902_);
v_res_1907_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0(v_i_boxed_1903_, v_inst_1896_, v_p_1897_, v_as_1898_, v_stop_boxed_1904_, v_toPure_1900_, v___x_78__boxed_1905_, v_____do__lift_79__boxed_1906_);
return v_res_1907_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(lean_object* v_inst_1908_, lean_object* v_p_1909_, lean_object* v_as_1910_, size_t v_i_1911_, size_t v_stop_1912_){
_start:
{
lean_object* v_toApplicative_1913_; lean_object* v_toBind_1914_; lean_object* v_toPure_1915_; uint8_t v___x_1916_; 
v_toApplicative_1913_ = lean_ctor_get(v_inst_1908_, 0);
v_toBind_1914_ = lean_ctor_get(v_inst_1908_, 1);
lean_inc(v_toBind_1914_);
v_toPure_1915_ = lean_ctor_get(v_toApplicative_1913_, 1);
lean_inc(v_toPure_1915_);
v___x_1916_ = lean_usize_dec_eq(v_i_1911_, v_stop_1912_);
if (v___x_1916_ == 0)
{
uint8_t v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___f_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; 
v___x_1917_ = 1;
v___x_1918_ = lean_box_usize(v_i_1911_);
v___x_1919_ = lean_box_usize(v_stop_1912_);
v___x_1920_ = lean_box(v___x_1917_);
lean_inc_ref(v_as_1910_);
lean_inc(v_p_1909_);
v___f_1921_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_1921_, 0, v___x_1918_);
lean_closure_set(v___f_1921_, 1, v_inst_1908_);
lean_closure_set(v___f_1921_, 2, v_p_1909_);
lean_closure_set(v___f_1921_, 3, v_as_1910_);
lean_closure_set(v___f_1921_, 4, v___x_1919_);
lean_closure_set(v___f_1921_, 5, v_toPure_1915_);
lean_closure_set(v___f_1921_, 6, v___x_1920_);
v___x_1922_ = lean_array_uget(v_as_1910_, v_i_1911_);
lean_dec_ref(v_as_1910_);
v___x_1923_ = lean_apply_1(v_p_1909_, v___x_1922_);
v___x_1924_ = lean_apply_4(v_toBind_1914_, lean_box(0), lean_box(0), v___x_1923_, v___f_1921_);
return v___x_1924_;
}
else
{
uint8_t v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; 
lean_dec(v_toBind_1914_);
lean_dec_ref(v_as_1910_);
lean_dec(v_p_1909_);
lean_dec_ref(v_inst_1908_);
v___x_1925_ = 0;
v___x_1926_ = lean_box(v___x_1925_);
v___x_1927_ = lean_apply_2(v_toPure_1915_, lean_box(0), v___x_1926_);
return v___x_1927_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0(size_t v_i_1928_, lean_object* v_inst_1929_, lean_object* v_p_1930_, lean_object* v_as_1931_, size_t v_stop_1932_, lean_object* v_toPure_1933_, uint8_t v___x_1934_, uint8_t v_____do__lift_1935_){
_start:
{
if (v_____do__lift_1935_ == 0)
{
size_t v___x_1936_; size_t v___x_1937_; lean_object* v___x_1938_; 
lean_dec(v_toPure_1933_);
v___x_1936_ = ((size_t)1ULL);
v___x_1937_ = lean_usize_add(v_i_1928_, v___x_1936_);
v___x_1938_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1929_, v_p_1930_, v_as_1931_, v___x_1937_, v_stop_1932_);
return v___x_1938_;
}
else
{
lean_object* v___x_1939_; lean_object* v___x_1940_; 
lean_dec_ref(v_as_1931_);
lean_dec(v_p_1930_);
lean_dec_ref(v_inst_1929_);
v___x_1939_ = lean_box(v___x_1934_);
v___x_1940_ = lean_apply_2(v_toPure_1933_, lean_box(0), v___x_1939_);
return v___x_1940_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___boxed(lean_object* v_inst_1941_, lean_object* v_p_1942_, lean_object* v_as_1943_, lean_object* v_i_1944_, lean_object* v_stop_1945_){
_start:
{
size_t v_i_boxed_1946_; size_t v_stop_boxed_1947_; lean_object* v_res_1948_; 
v_i_boxed_1946_ = lean_unbox_usize(v_i_1944_);
lean_dec(v_i_1944_);
v_stop_boxed_1947_ = lean_unbox_usize(v_stop_1945_);
lean_dec(v_stop_1945_);
v_res_1948_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1941_, v_p_1942_, v_as_1943_, v_i_boxed_1946_, v_stop_boxed_1947_);
return v_res_1948_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object* v_00_u03b1_1949_, lean_object* v_m_1950_, lean_object* v_inst_1951_, lean_object* v_p_1952_, lean_object* v_as_1953_, size_t v_i_1954_, size_t v_stop_1955_){
_start:
{
lean_object* v___x_1956_; 
v___x_1956_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1951_, v_p_1952_, v_as_1953_, v_i_1954_, v_stop_1955_);
return v___x_1956_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___boxed(lean_object* v_00_u03b1_1957_, lean_object* v_m_1958_, lean_object* v_inst_1959_, lean_object* v_p_1960_, lean_object* v_as_1961_, lean_object* v_i_1962_, lean_object* v_stop_1963_){
_start:
{
size_t v_i_boxed_1964_; size_t v_stop_boxed_1965_; lean_object* v_res_1966_; 
v_i_boxed_1964_ = lean_unbox_usize(v_i_1962_);
lean_dec(v_i_1962_);
v_stop_boxed_1965_ = lean_unbox_usize(v_stop_1963_);
lean_dec(v_stop_1963_);
v_res_1966_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(v_00_u03b1_1957_, v_m_1958_, v_inst_1959_, v_p_1960_, v_as_1961_, v_i_boxed_1964_, v_stop_boxed_1965_);
return v_res_1966_;
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg(lean_object* v_inst_1967_, lean_object* v_p_1968_, lean_object* v_as_1969_, lean_object* v_start_1970_, lean_object* v_stop_1971_){
_start:
{
lean_object* v_toApplicative_1972_; lean_object* v_toPure_1973_; lean_object* v___y_1975_; uint8_t v___x_1982_; 
v_toApplicative_1972_ = lean_ctor_get(v_inst_1967_, 0);
v_toPure_1973_ = lean_ctor_get(v_toApplicative_1972_, 1);
v___x_1982_ = lean_nat_dec_lt(v_start_1970_, v_stop_1971_);
if (v___x_1982_ == 0)
{
lean_object* v___x_1983_; lean_object* v___x_1984_; 
lean_inc(v_toPure_1973_);
lean_dec(v_stop_1971_);
lean_dec_ref(v_as_1969_);
lean_dec(v_p_1968_);
lean_dec_ref(v_inst_1967_);
v___x_1983_ = lean_box(v___x_1982_);
v___x_1984_ = lean_apply_2(v_toPure_1973_, lean_box(0), v___x_1983_);
return v___x_1984_;
}
else
{
lean_object* v___x_1985_; uint8_t v___x_1986_; 
v___x_1985_ = lean_array_get_size(v_as_1969_);
v___x_1986_ = lean_nat_dec_le(v_stop_1971_, v___x_1985_);
if (v___x_1986_ == 0)
{
lean_dec(v_stop_1971_);
v___y_1975_ = v___x_1985_;
goto v___jp_1974_;
}
else
{
v___y_1975_ = v_stop_1971_;
goto v___jp_1974_;
}
}
v___jp_1974_:
{
uint8_t v___x_1976_; 
v___x_1976_ = lean_nat_dec_lt(v_start_1970_, v___y_1975_);
if (v___x_1976_ == 0)
{
lean_object* v___x_1977_; lean_object* v___x_1978_; 
lean_inc(v_toPure_1973_);
lean_dec(v___y_1975_);
lean_dec_ref(v_as_1969_);
lean_dec(v_p_1968_);
lean_dec_ref(v_inst_1967_);
v___x_1977_ = lean_box(v___x_1976_);
v___x_1978_ = lean_apply_2(v_toPure_1973_, lean_box(0), v___x_1977_);
return v___x_1978_;
}
else
{
size_t v___x_1979_; size_t v___x_1980_; lean_object* v___x_1981_; 
v___x_1979_ = lean_usize_of_nat(v_start_1970_);
v___x_1980_ = lean_usize_of_nat(v___y_1975_);
lean_dec(v___y_1975_);
v___x_1981_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1967_, v_p_1968_, v_as_1969_, v___x_1979_, v___x_1980_);
return v___x_1981_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg___boxed(lean_object* v_inst_1987_, lean_object* v_p_1988_, lean_object* v_as_1989_, lean_object* v_start_1990_, lean_object* v_stop_1991_){
_start:
{
lean_object* v_res_1992_; 
v_res_1992_ = l_Array_anyMUnsafe___redArg(v_inst_1987_, v_p_1988_, v_as_1989_, v_start_1990_, v_stop_1991_);
lean_dec(v_start_1990_);
return v_res_1992_;
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe(lean_object* v_00_u03b1_1993_, lean_object* v_m_1994_, lean_object* v_inst_1995_, lean_object* v_p_1996_, lean_object* v_as_1997_, lean_object* v_start_1998_, lean_object* v_stop_1999_){
_start:
{
lean_object* v_toApplicative_2000_; lean_object* v_toPure_2001_; lean_object* v___y_2003_; uint8_t v___x_2010_; 
v_toApplicative_2000_ = lean_ctor_get(v_inst_1995_, 0);
v_toPure_2001_ = lean_ctor_get(v_toApplicative_2000_, 1);
v___x_2010_ = lean_nat_dec_lt(v_start_1998_, v_stop_1999_);
if (v___x_2010_ == 0)
{
lean_object* v___x_2011_; lean_object* v___x_2012_; 
lean_inc(v_toPure_2001_);
lean_dec(v_stop_1999_);
lean_dec_ref(v_as_1997_);
lean_dec(v_p_1996_);
lean_dec_ref(v_inst_1995_);
v___x_2011_ = lean_box(v___x_2010_);
v___x_2012_ = lean_apply_2(v_toPure_2001_, lean_box(0), v___x_2011_);
return v___x_2012_;
}
else
{
lean_object* v___x_2013_; uint8_t v___x_2014_; 
v___x_2013_ = lean_array_get_size(v_as_1997_);
v___x_2014_ = lean_nat_dec_le(v_stop_1999_, v___x_2013_);
if (v___x_2014_ == 0)
{
lean_dec(v_stop_1999_);
v___y_2003_ = v___x_2013_;
goto v___jp_2002_;
}
else
{
v___y_2003_ = v_stop_1999_;
goto v___jp_2002_;
}
}
v___jp_2002_:
{
uint8_t v___x_2004_; 
v___x_2004_ = lean_nat_dec_lt(v_start_1998_, v___y_2003_);
if (v___x_2004_ == 0)
{
lean_object* v___x_2005_; lean_object* v___x_2006_; 
lean_inc(v_toPure_2001_);
lean_dec(v___y_2003_);
lean_dec_ref(v_as_1997_);
lean_dec(v_p_1996_);
lean_dec_ref(v_inst_1995_);
v___x_2005_ = lean_box(v___x_2004_);
v___x_2006_ = lean_apply_2(v_toPure_2001_, lean_box(0), v___x_2005_);
return v___x_2006_;
}
else
{
size_t v___x_2007_; size_t v___x_2008_; lean_object* v___x_2009_; 
v___x_2007_ = lean_usize_of_nat(v_start_1998_);
v___x_2008_ = lean_usize_of_nat(v___y_2003_);
lean_dec(v___y_2003_);
v___x_2009_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1995_, v_p_1996_, v_as_1997_, v___x_2007_, v___x_2008_);
return v___x_2009_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___boxed(lean_object* v_00_u03b1_2015_, lean_object* v_m_2016_, lean_object* v_inst_2017_, lean_object* v_p_2018_, lean_object* v_as_2019_, lean_object* v_start_2020_, lean_object* v_stop_2021_){
_start:
{
lean_object* v_res_2022_; 
v_res_2022_ = l_Array_anyMUnsafe(v_00_u03b1_2015_, v_m_2016_, v_inst_2017_, v_p_2018_, v_as_2019_, v_start_2020_, v_stop_2021_);
lean_dec(v_start_2020_);
return v_res_2022_;
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0___boxed(lean_object* v_j_2023_, lean_object* v_inst_2024_, lean_object* v_p_2025_, lean_object* v_as_2026_, lean_object* v_stop_2027_, lean_object* v_toPure_2028_, lean_object* v___x_2029_, lean_object* v_____do__lift_2030_){
_start:
{
uint8_t v___x_63__boxed_2031_; uint8_t v_____do__lift_64__boxed_2032_; lean_object* v_res_2033_; 
v___x_63__boxed_2031_ = lean_unbox(v___x_2029_);
v_____do__lift_64__boxed_2032_ = lean_unbox(v_____do__lift_2030_);
v_res_2033_ = l_Array_anyM_loop___redArg___lam__0(v_j_2023_, v_inst_2024_, v_p_2025_, v_as_2026_, v_stop_2027_, v_toPure_2028_, v___x_63__boxed_2031_, v_____do__lift_64__boxed_2032_);
lean_dec(v_j_2023_);
return v_res_2033_;
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg(lean_object* v_inst_2034_, lean_object* v_p_2035_, lean_object* v_as_2036_, lean_object* v_stop_2037_, lean_object* v_j_2038_){
_start:
{
lean_object* v_toApplicative_2039_; lean_object* v_toBind_2040_; lean_object* v_toPure_2041_; uint8_t v___x_2042_; 
v_toApplicative_2039_ = lean_ctor_get(v_inst_2034_, 0);
v_toBind_2040_ = lean_ctor_get(v_inst_2034_, 1);
lean_inc(v_toBind_2040_);
v_toPure_2041_ = lean_ctor_get(v_toApplicative_2039_, 1);
lean_inc(v_toPure_2041_);
v___x_2042_ = lean_nat_dec_lt(v_j_2038_, v_stop_2037_);
if (v___x_2042_ == 0)
{
lean_object* v___x_2043_; lean_object* v___x_2044_; 
lean_dec(v_toBind_2040_);
lean_dec(v_j_2038_);
lean_dec(v_stop_2037_);
lean_dec_ref(v_as_2036_);
lean_dec(v_p_2035_);
lean_dec_ref(v_inst_2034_);
v___x_2043_ = lean_box(v___x_2042_);
v___x_2044_ = lean_apply_2(v_toPure_2041_, lean_box(0), v___x_2043_);
return v___x_2044_;
}
else
{
lean_object* v___x_2045_; lean_object* v___f_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; 
v___x_2045_ = lean_box(v___x_2042_);
lean_inc_ref(v_as_2036_);
lean_inc(v_p_2035_);
lean_inc(v_j_2038_);
v___f_2046_ = lean_alloc_closure((void*)(l_Array_anyM_loop___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_2046_, 0, v_j_2038_);
lean_closure_set(v___f_2046_, 1, v_inst_2034_);
lean_closure_set(v___f_2046_, 2, v_p_2035_);
lean_closure_set(v___f_2046_, 3, v_as_2036_);
lean_closure_set(v___f_2046_, 4, v_stop_2037_);
lean_closure_set(v___f_2046_, 5, v_toPure_2041_);
lean_closure_set(v___f_2046_, 6, v___x_2045_);
v___x_2047_ = lean_array_fget(v_as_2036_, v_j_2038_);
lean_dec(v_j_2038_);
lean_dec_ref(v_as_2036_);
v___x_2048_ = lean_apply_1(v_p_2035_, v___x_2047_);
v___x_2049_ = lean_apply_4(v_toBind_2040_, lean_box(0), lean_box(0), v___x_2048_, v___f_2046_);
return v___x_2049_;
}
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0(lean_object* v_j_2050_, lean_object* v_inst_2051_, lean_object* v_p_2052_, lean_object* v_as_2053_, lean_object* v_stop_2054_, lean_object* v_toPure_2055_, uint8_t v___x_2056_, uint8_t v_____do__lift_2057_){
_start:
{
if (v_____do__lift_2057_ == 0)
{
lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; 
lean_dec(v_toPure_2055_);
v___x_2058_ = lean_unsigned_to_nat(1u);
v___x_2059_ = lean_nat_add(v_j_2050_, v___x_2058_);
v___x_2060_ = l_Array_anyM_loop___redArg(v_inst_2051_, v_p_2052_, v_as_2053_, v_stop_2054_, v___x_2059_);
return v___x_2060_;
}
else
{
lean_object* v___x_2061_; lean_object* v___x_2062_; 
lean_dec(v_stop_2054_);
lean_dec_ref(v_as_2053_);
lean_dec(v_p_2052_);
lean_dec_ref(v_inst_2051_);
v___x_2061_ = lean_box(v___x_2056_);
v___x_2062_ = lean_apply_2(v_toPure_2055_, lean_box(0), v___x_2061_);
return v___x_2062_;
}
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop(lean_object* v_00_u03b1_2063_, lean_object* v_m_2064_, lean_object* v_inst_2065_, lean_object* v_p_2066_, lean_object* v_as_2067_, lean_object* v_stop_2068_, lean_object* v_h_2069_, lean_object* v_j_2070_){
_start:
{
lean_object* v___x_2071_; 
v___x_2071_ = l_Array_anyM_loop___redArg(v_inst_2065_, v_p_2066_, v_as_2067_, v_stop_2068_, v_j_2070_);
return v___x_2071_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0(lean_object* v_toPure_2072_, uint8_t v_____do__lift_2073_){
_start:
{
if (v_____do__lift_2073_ == 0)
{
uint8_t v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; 
v___x_2074_ = 1;
v___x_2075_ = lean_box(v___x_2074_);
v___x_2076_ = lean_apply_2(v_toPure_2072_, lean_box(0), v___x_2075_);
return v___x_2076_;
}
else
{
uint8_t v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; 
v___x_2077_ = 0;
v___x_2078_ = lean_box(v___x_2077_);
v___x_2079_ = lean_apply_2(v_toPure_2072_, lean_box(0), v___x_2078_);
return v___x_2079_;
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0___boxed(lean_object* v_toPure_2080_, lean_object* v_____do__lift_2081_){
_start:
{
uint8_t v_____do__lift_117__boxed_2082_; lean_object* v_res_2083_; 
v_____do__lift_117__boxed_2082_ = lean_unbox(v_____do__lift_2081_);
v_res_2083_ = l_Array_allM___redArg___lam__0(v_toPure_2080_, v_____do__lift_117__boxed_2082_);
return v_res_2083_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1(lean_object* v_toPure_2084_, uint8_t v___x_2085_, uint8_t v_____do__lift_2086_){
_start:
{
if (v_____do__lift_2086_ == 0)
{
lean_object* v___x_2087_; lean_object* v___x_2088_; 
v___x_2087_ = lean_box(v___x_2085_);
v___x_2088_ = lean_apply_2(v_toPure_2084_, lean_box(0), v___x_2087_);
return v___x_2088_;
}
else
{
uint8_t v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; 
v___x_2089_ = 0;
v___x_2090_ = lean_box(v___x_2089_);
v___x_2091_ = lean_apply_2(v_toPure_2084_, lean_box(0), v___x_2090_);
return v___x_2091_;
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1___boxed(lean_object* v_toPure_2092_, lean_object* v___x_2093_, lean_object* v_____do__lift_2094_){
_start:
{
uint8_t v___x_132__boxed_2095_; uint8_t v_____do__lift_133__boxed_2096_; lean_object* v_res_2097_; 
v___x_132__boxed_2095_ = lean_unbox(v___x_2093_);
v_____do__lift_133__boxed_2096_ = lean_unbox(v_____do__lift_2094_);
v_res_2097_ = l_Array_allM___redArg___lam__1(v_toPure_2092_, v___x_132__boxed_2095_, v_____do__lift_133__boxed_2096_);
return v_res_2097_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__2(lean_object* v_p_2098_, lean_object* v_toBind_2099_, lean_object* v___f_2100_, lean_object* v_v_2101_){
_start:
{
lean_object* v___x_2102_; lean_object* v___x_2103_; 
v___x_2102_ = lean_apply_1(v_p_2098_, v_v_2101_);
v___x_2103_ = lean_apply_4(v_toBind_2099_, lean_box(0), lean_box(0), v___x_2102_, v___f_2100_);
return v___x_2103_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg(lean_object* v_inst_2104_, lean_object* v_p_2105_, lean_object* v_as_2106_, lean_object* v_start_2107_, lean_object* v_stop_2108_){
_start:
{
lean_object* v_toApplicative_2109_; lean_object* v_toBind_2110_; lean_object* v_toPure_2111_; lean_object* v___f_2112_; uint8_t v___x_2113_; 
v_toApplicative_2109_ = lean_ctor_get(v_inst_2104_, 0);
v_toBind_2110_ = lean_ctor_get(v_inst_2104_, 1);
lean_inc(v_toBind_2110_);
v_toPure_2111_ = lean_ctor_get(v_toApplicative_2109_, 1);
lean_inc(v_toPure_2111_);
v___f_2112_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2112_, 0, v_toPure_2111_);
v___x_2113_ = lean_nat_dec_lt(v_start_2107_, v_stop_2108_);
if (v___x_2113_ == 0)
{
lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; 
lean_inc(v_toPure_2111_);
lean_dec(v_stop_2108_);
lean_dec_ref(v_as_2106_);
lean_dec(v_p_2105_);
lean_dec_ref(v_inst_2104_);
v___x_2114_ = lean_box(v___x_2113_);
v___x_2115_ = lean_apply_2(v_toPure_2111_, lean_box(0), v___x_2114_);
v___x_2116_ = lean_apply_4(v_toBind_2110_, lean_box(0), lean_box(0), v___x_2115_, v___f_2112_);
return v___x_2116_;
}
else
{
lean_object* v___x_2117_; lean_object* v___f_2118_; lean_object* v___f_2119_; lean_object* v___y_2121_; lean_object* v___x_2130_; uint8_t v___x_2131_; 
v___x_2117_ = lean_box(v___x_2113_);
lean_inc(v_toPure_2111_);
v___f_2118_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2118_, 0, v_toPure_2111_);
lean_closure_set(v___f_2118_, 1, v___x_2117_);
lean_inc(v_toBind_2110_);
v___f_2119_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2119_, 0, v_p_2105_);
lean_closure_set(v___f_2119_, 1, v_toBind_2110_);
lean_closure_set(v___f_2119_, 2, v___f_2118_);
v___x_2130_ = lean_array_get_size(v_as_2106_);
v___x_2131_ = lean_nat_dec_le(v_stop_2108_, v___x_2130_);
if (v___x_2131_ == 0)
{
lean_dec(v_stop_2108_);
v___y_2121_ = v___x_2130_;
goto v___jp_2120_;
}
else
{
v___y_2121_ = v_stop_2108_;
goto v___jp_2120_;
}
v___jp_2120_:
{
uint8_t v___x_2122_; 
v___x_2122_ = lean_nat_dec_lt(v_start_2107_, v___y_2121_);
if (v___x_2122_ == 0)
{
lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; 
lean_inc(v_toPure_2111_);
lean_dec(v___y_2121_);
lean_dec_ref(v___f_2119_);
lean_dec_ref(v_as_2106_);
lean_dec_ref(v_inst_2104_);
v___x_2123_ = lean_box(v___x_2122_);
v___x_2124_ = lean_apply_2(v_toPure_2111_, lean_box(0), v___x_2123_);
v___x_2125_ = lean_apply_4(v_toBind_2110_, lean_box(0), lean_box(0), v___x_2124_, v___f_2112_);
return v___x_2125_;
}
else
{
size_t v___x_2126_; size_t v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; 
v___x_2126_ = lean_usize_of_nat(v_start_2107_);
v___x_2127_ = lean_usize_of_nat(v___y_2121_);
lean_dec(v___y_2121_);
v___x_2128_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_2104_, v___f_2119_, v_as_2106_, v___x_2126_, v___x_2127_);
v___x_2129_ = lean_apply_4(v_toBind_2110_, lean_box(0), lean_box(0), v___x_2128_, v___f_2112_);
return v___x_2129_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___boxed(lean_object* v_inst_2132_, lean_object* v_p_2133_, lean_object* v_as_2134_, lean_object* v_start_2135_, lean_object* v_stop_2136_){
_start:
{
lean_object* v_res_2137_; 
v_res_2137_ = l_Array_allM___redArg(v_inst_2132_, v_p_2133_, v_as_2134_, v_start_2135_, v_stop_2136_);
lean_dec(v_start_2135_);
return v_res_2137_;
}
}
LEAN_EXPORT lean_object* l_Array_allM(lean_object* v_00_u03b1_2138_, lean_object* v_m_2139_, lean_object* v_inst_2140_, lean_object* v_p_2141_, lean_object* v_as_2142_, lean_object* v_start_2143_, lean_object* v_stop_2144_){
_start:
{
lean_object* v_toApplicative_2145_; lean_object* v_toBind_2146_; lean_object* v_toPure_2147_; lean_object* v___f_2148_; uint8_t v___x_2149_; 
v_toApplicative_2145_ = lean_ctor_get(v_inst_2140_, 0);
v_toBind_2146_ = lean_ctor_get(v_inst_2140_, 1);
lean_inc(v_toBind_2146_);
v_toPure_2147_ = lean_ctor_get(v_toApplicative_2145_, 1);
lean_inc(v_toPure_2147_);
v___f_2148_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2148_, 0, v_toPure_2147_);
v___x_2149_ = lean_nat_dec_lt(v_start_2143_, v_stop_2144_);
if (v___x_2149_ == 0)
{
lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; 
lean_inc(v_toPure_2147_);
lean_dec(v_stop_2144_);
lean_dec_ref(v_as_2142_);
lean_dec(v_p_2141_);
lean_dec_ref(v_inst_2140_);
v___x_2150_ = lean_box(v___x_2149_);
v___x_2151_ = lean_apply_2(v_toPure_2147_, lean_box(0), v___x_2150_);
v___x_2152_ = lean_apply_4(v_toBind_2146_, lean_box(0), lean_box(0), v___x_2151_, v___f_2148_);
return v___x_2152_;
}
else
{
lean_object* v___x_2153_; lean_object* v___f_2154_; lean_object* v___f_2155_; lean_object* v___y_2157_; lean_object* v___x_2166_; uint8_t v___x_2167_; 
v___x_2153_ = lean_box(v___x_2149_);
lean_inc(v_toPure_2147_);
v___f_2154_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2154_, 0, v_toPure_2147_);
lean_closure_set(v___f_2154_, 1, v___x_2153_);
lean_inc(v_toBind_2146_);
v___f_2155_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2155_, 0, v_p_2141_);
lean_closure_set(v___f_2155_, 1, v_toBind_2146_);
lean_closure_set(v___f_2155_, 2, v___f_2154_);
v___x_2166_ = lean_array_get_size(v_as_2142_);
v___x_2167_ = lean_nat_dec_le(v_stop_2144_, v___x_2166_);
if (v___x_2167_ == 0)
{
lean_dec(v_stop_2144_);
v___y_2157_ = v___x_2166_;
goto v___jp_2156_;
}
else
{
v___y_2157_ = v_stop_2144_;
goto v___jp_2156_;
}
v___jp_2156_:
{
uint8_t v___x_2158_; 
v___x_2158_ = lean_nat_dec_lt(v_start_2143_, v___y_2157_);
if (v___x_2158_ == 0)
{
lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; 
lean_inc(v_toPure_2147_);
lean_dec(v___y_2157_);
lean_dec_ref(v___f_2155_);
lean_dec_ref(v_as_2142_);
lean_dec_ref(v_inst_2140_);
v___x_2159_ = lean_box(v___x_2158_);
v___x_2160_ = lean_apply_2(v_toPure_2147_, lean_box(0), v___x_2159_);
v___x_2161_ = lean_apply_4(v_toBind_2146_, lean_box(0), lean_box(0), v___x_2160_, v___f_2148_);
return v___x_2161_;
}
else
{
size_t v___x_2162_; size_t v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; 
v___x_2162_ = lean_usize_of_nat(v_start_2143_);
v___x_2163_ = lean_usize_of_nat(v___y_2157_);
lean_dec(v___y_2157_);
v___x_2164_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_2140_, v___f_2155_, v_as_2142_, v___x_2162_, v___x_2163_);
v___x_2165_ = lean_apply_4(v_toBind_2146_, lean_box(0), lean_box(0), v___x_2164_, v___f_2148_);
return v___x_2165_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___boxed(lean_object* v_00_u03b1_2168_, lean_object* v_m_2169_, lean_object* v_inst_2170_, lean_object* v_p_2171_, lean_object* v_as_2172_, lean_object* v_start_2173_, lean_object* v_stop_2174_){
_start:
{
lean_object* v_res_2175_; 
v_res_2175_ = l_Array_allM(v_00_u03b1_2168_, v_m_2169_, v_inst_2170_, v_p_2171_, v_as_2172_, v_start_2173_, v_stop_2174_);
lean_dec(v_start_2173_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0___boxed(lean_object* v_inst_2176_, lean_object* v_f_2177_, lean_object* v_as_2178_, lean_object* v_n_2179_, lean_object* v_toPure_2180_, lean_object* v_r_2181_){
_start:
{
lean_object* v_res_2182_; 
v_res_2182_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0(v_inst_2176_, v_f_2177_, v_as_2178_, v_n_2179_, v_toPure_2180_, v_r_2181_);
lean_dec(v_n_2179_);
return v_res_2182_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(lean_object* v_inst_2183_, lean_object* v_f_2184_, lean_object* v_as_2185_, lean_object* v_i_2186_){
_start:
{
lean_object* v_toApplicative_2187_; lean_object* v_toBind_2188_; lean_object* v_toPure_2189_; lean_object* v_zero_2190_; uint8_t v_isZero_2191_; 
v_toApplicative_2187_ = lean_ctor_get(v_inst_2183_, 0);
v_toBind_2188_ = lean_ctor_get(v_inst_2183_, 1);
lean_inc(v_toBind_2188_);
v_toPure_2189_ = lean_ctor_get(v_toApplicative_2187_, 1);
lean_inc(v_toPure_2189_);
v_zero_2190_ = lean_unsigned_to_nat(0u);
v_isZero_2191_ = lean_nat_dec_eq(v_i_2186_, v_zero_2190_);
if (v_isZero_2191_ == 1)
{
lean_object* v___x_2192_; lean_object* v___x_2193_; 
lean_dec(v_toBind_2188_);
lean_dec_ref(v_as_2185_);
lean_dec(v_f_2184_);
lean_dec_ref(v_inst_2183_);
v___x_2192_ = lean_box(0);
v___x_2193_ = lean_apply_2(v_toPure_2189_, lean_box(0), v___x_2192_);
return v___x_2193_;
}
else
{
lean_object* v_one_2194_; lean_object* v_n_2195_; lean_object* v___f_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; 
v_one_2194_ = lean_unsigned_to_nat(1u);
v_n_2195_ = lean_nat_sub(v_i_2186_, v_one_2194_);
lean_inc(v_n_2195_);
lean_inc_ref(v_as_2185_);
lean_inc(v_f_2184_);
v___f_2196_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2196_, 0, v_inst_2183_);
lean_closure_set(v___f_2196_, 1, v_f_2184_);
lean_closure_set(v___f_2196_, 2, v_as_2185_);
lean_closure_set(v___f_2196_, 3, v_n_2195_);
lean_closure_set(v___f_2196_, 4, v_toPure_2189_);
v___x_2197_ = lean_array_fget(v_as_2185_, v_n_2195_);
lean_dec(v_n_2195_);
lean_dec_ref(v_as_2185_);
v___x_2198_ = lean_apply_1(v_f_2184_, v___x_2197_);
v___x_2199_ = lean_apply_4(v_toBind_2188_, lean_box(0), lean_box(0), v___x_2198_, v___f_2196_);
return v___x_2199_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0(lean_object* v_inst_2200_, lean_object* v_f_2201_, lean_object* v_as_2202_, lean_object* v_n_2203_, lean_object* v_toPure_2204_, lean_object* v_r_2205_){
_start:
{
if (lean_obj_tag(v_r_2205_) == 0)
{
lean_object* v___x_2206_; 
lean_dec(v_toPure_2204_);
v___x_2206_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2200_, v_f_2201_, v_as_2202_, v_n_2203_);
return v___x_2206_;
}
else
{
lean_object* v___x_2207_; 
lean_dec_ref(v_as_2202_);
lean_dec(v_f_2201_);
lean_dec_ref(v_inst_2200_);
v___x_2207_ = lean_apply_2(v_toPure_2204_, lean_box(0), v_r_2205_);
return v___x_2207_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___boxed(lean_object* v_inst_2208_, lean_object* v_f_2209_, lean_object* v_as_2210_, lean_object* v_i_2211_){
_start:
{
lean_object* v_res_2212_; 
v_res_2212_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2208_, v_f_2209_, v_as_2210_, v_i_2211_);
lean_dec(v_i_2211_);
return v_res_2212_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_object* v_00_u03b1_2213_, lean_object* v_00_u03b2_2214_, lean_object* v_m_2215_, lean_object* v_inst_2216_, lean_object* v_f_2217_, lean_object* v_as_2218_, lean_object* v_i_2219_, lean_object* v_a_2220_){
_start:
{
lean_object* v___x_2221_; 
v___x_2221_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2216_, v_f_2217_, v_as_2218_, v_i_2219_);
return v___x_2221_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___boxed(lean_object* v_00_u03b1_2222_, lean_object* v_00_u03b2_2223_, lean_object* v_m_2224_, lean_object* v_inst_2225_, lean_object* v_f_2226_, lean_object* v_as_2227_, lean_object* v_i_2228_, lean_object* v_a_2229_){
_start:
{
lean_object* v_res_2230_; 
v_res_2230_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(v_00_u03b1_2222_, v_00_u03b2_2223_, v_m_2224_, v_inst_2225_, v_f_2226_, v_as_2227_, v_i_2228_, v_a_2229_);
lean_dec(v_i_2228_);
return v_res_2230_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f___redArg(lean_object* v_inst_2231_, lean_object* v_f_2232_, lean_object* v_as_2233_){
_start:
{
lean_object* v___x_2234_; lean_object* v___x_2235_; 
v___x_2234_ = lean_array_get_size(v_as_2233_);
v___x_2235_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2231_, v_f_2232_, v_as_2233_, v___x_2234_);
return v___x_2235_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f(lean_object* v_00_u03b1_2236_, lean_object* v_00_u03b2_2237_, lean_object* v_m_2238_, lean_object* v_inst_2239_, lean_object* v_f_2240_, lean_object* v_as_2241_){
_start:
{
lean_object* v___x_2242_; lean_object* v___x_2243_; 
v___x_2242_ = lean_array_get_size(v_as_2241_);
v___x_2243_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2239_, v_f_2240_, v_as_2241_, v___x_2242_);
return v___x_2243_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0(lean_object* v_toPure_2244_, lean_object* v_a_2245_, uint8_t v_____do__lift_2246_){
_start:
{
if (v_____do__lift_2246_ == 0)
{
lean_object* v___x_2247_; lean_object* v___x_2248_; 
lean_dec(v_a_2245_);
v___x_2247_ = lean_box(0);
v___x_2248_ = lean_apply_2(v_toPure_2244_, lean_box(0), v___x_2247_);
return v___x_2248_;
}
else
{
lean_object* v___x_2249_; lean_object* v___x_2250_; 
v___x_2249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2249_, 0, v_a_2245_);
v___x_2250_ = lean_apply_2(v_toPure_2244_, lean_box(0), v___x_2249_);
return v___x_2250_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0___boxed(lean_object* v_toPure_2251_, lean_object* v_a_2252_, lean_object* v_____do__lift_2253_){
_start:
{
uint8_t v_____do__lift_60__boxed_2254_; lean_object* v_res_2255_; 
v_____do__lift_60__boxed_2254_ = lean_unbox(v_____do__lift_2253_);
v_res_2255_ = l_Array_findRevM_x3f___redArg___lam__0(v_toPure_2251_, v_a_2252_, v_____do__lift_60__boxed_2254_);
return v_res_2255_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__1(lean_object* v_toPure_2256_, lean_object* v_p_2257_, lean_object* v_toBind_2258_, lean_object* v_a_2259_){
_start:
{
lean_object* v___f_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; 
lean_inc(v_a_2259_);
v___f_2260_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2260_, 0, v_toPure_2256_);
lean_closure_set(v___f_2260_, 1, v_a_2259_);
v___x_2261_ = lean_apply_1(v_p_2257_, v_a_2259_);
v___x_2262_ = lean_apply_4(v_toBind_2258_, lean_box(0), lean_box(0), v___x_2261_, v___f_2260_);
return v___x_2262_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg(lean_object* v_inst_2263_, lean_object* v_p_2264_, lean_object* v_as_2265_){
_start:
{
lean_object* v_toApplicative_2266_; lean_object* v_toBind_2267_; lean_object* v_toPure_2268_; lean_object* v___f_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; 
v_toApplicative_2266_ = lean_ctor_get(v_inst_2263_, 0);
v_toBind_2267_ = lean_ctor_get(v_inst_2263_, 1);
v_toPure_2268_ = lean_ctor_get(v_toApplicative_2266_, 1);
lean_inc(v_toBind_2267_);
lean_inc(v_toPure_2268_);
v___f_2269_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2269_, 0, v_toPure_2268_);
lean_closure_set(v___f_2269_, 1, v_p_2264_);
lean_closure_set(v___f_2269_, 2, v_toBind_2267_);
v___x_2270_ = lean_array_get_size(v_as_2265_);
v___x_2271_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2263_, v___f_2269_, v_as_2265_, v___x_2270_);
return v___x_2271_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f(lean_object* v_00_u03b1_2272_, lean_object* v_m_2273_, lean_object* v_inst_2274_, lean_object* v_p_2275_, lean_object* v_as_2276_){
_start:
{
lean_object* v_toApplicative_2277_; lean_object* v_toBind_2278_; lean_object* v_toPure_2279_; lean_object* v___f_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v_toApplicative_2277_ = lean_ctor_get(v_inst_2274_, 0);
v_toBind_2278_ = lean_ctor_get(v_inst_2274_, 1);
v_toPure_2279_ = lean_ctor_get(v_toApplicative_2277_, 1);
lean_inc(v_toBind_2278_);
lean_inc(v_toPure_2279_);
v___f_2280_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2280_, 0, v_toPure_2279_);
lean_closure_set(v___f_2280_, 1, v_p_2275_);
lean_closure_set(v___f_2280_, 2, v_toBind_2278_);
v___x_2281_ = lean_array_get_size(v_as_2276_);
v___x_2282_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2274_, v___f_2280_, v_as_2276_, v___x_2281_);
return v___x_2282_;
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg___lam__0(lean_object* v_f_2283_, lean_object* v_x_2284_, lean_object* v___y_2285_){
_start:
{
lean_object* v___x_2286_; 
v___x_2286_ = lean_apply_1(v_f_2283_, v___y_2285_);
return v___x_2286_;
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg(lean_object* v_inst_2287_, lean_object* v_f_2288_, lean_object* v_as_2289_, lean_object* v_start_2290_, lean_object* v_stop_2291_){
_start:
{
lean_object* v_toApplicative_2292_; lean_object* v_toPure_2293_; lean_object* v___x_2294_; uint8_t v___x_2295_; 
v_toApplicative_2292_ = lean_ctor_get(v_inst_2287_, 0);
v_toPure_2293_ = lean_ctor_get(v_toApplicative_2292_, 1);
v___x_2294_ = lean_box(0);
v___x_2295_ = lean_nat_dec_lt(v_start_2290_, v_stop_2291_);
if (v___x_2295_ == 0)
{
lean_object* v___x_2296_; 
lean_inc(v_toPure_2293_);
lean_dec_ref(v_as_2289_);
lean_dec(v_f_2288_);
lean_dec_ref(v_inst_2287_);
v___x_2296_ = lean_apply_2(v_toPure_2293_, lean_box(0), v___x_2294_);
return v___x_2296_;
}
else
{
lean_object* v___f_2297_; lean_object* v___x_2298_; uint8_t v___x_2299_; 
v___f_2297_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2297_, 0, v_f_2288_);
v___x_2298_ = lean_array_get_size(v_as_2289_);
v___x_2299_ = lean_nat_dec_le(v_stop_2291_, v___x_2298_);
if (v___x_2299_ == 0)
{
uint8_t v___x_2300_; 
v___x_2300_ = lean_nat_dec_lt(v_start_2290_, v___x_2298_);
if (v___x_2300_ == 0)
{
lean_object* v___x_2301_; 
lean_inc(v_toPure_2293_);
lean_dec_ref(v___f_2297_);
lean_dec_ref(v_as_2289_);
lean_dec_ref(v_inst_2287_);
v___x_2301_ = lean_apply_2(v_toPure_2293_, lean_box(0), v___x_2294_);
return v___x_2301_;
}
else
{
size_t v___x_2302_; size_t v___x_2303_; lean_object* v___x_2304_; 
v___x_2302_ = lean_usize_of_nat(v_start_2290_);
v___x_2303_ = lean_usize_of_nat(v___x_2298_);
v___x_2304_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2287_, v___f_2297_, v_as_2289_, v___x_2302_, v___x_2303_, v___x_2294_);
return v___x_2304_;
}
}
else
{
size_t v___x_2305_; size_t v___x_2306_; lean_object* v___x_2307_; 
v___x_2305_ = lean_usize_of_nat(v_start_2290_);
v___x_2306_ = lean_usize_of_nat(v_stop_2291_);
v___x_2307_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2287_, v___f_2297_, v_as_2289_, v___x_2305_, v___x_2306_, v___x_2294_);
return v___x_2307_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg___boxed(lean_object* v_inst_2308_, lean_object* v_f_2309_, lean_object* v_as_2310_, lean_object* v_start_2311_, lean_object* v_stop_2312_){
_start:
{
lean_object* v_res_2313_; 
v_res_2313_ = l_Array_forM___redArg(v_inst_2308_, v_f_2309_, v_as_2310_, v_start_2311_, v_stop_2312_);
lean_dec(v_stop_2312_);
lean_dec(v_start_2311_);
return v_res_2313_;
}
}
LEAN_EXPORT lean_object* l_Array_forM(lean_object* v_00_u03b1_2314_, lean_object* v_m_2315_, lean_object* v_inst_2316_, lean_object* v_f_2317_, lean_object* v_as_2318_, lean_object* v_start_2319_, lean_object* v_stop_2320_){
_start:
{
lean_object* v_toApplicative_2321_; lean_object* v_toPure_2322_; lean_object* v___x_2323_; uint8_t v___x_2324_; 
v_toApplicative_2321_ = lean_ctor_get(v_inst_2316_, 0);
v_toPure_2322_ = lean_ctor_get(v_toApplicative_2321_, 1);
v___x_2323_ = lean_box(0);
v___x_2324_ = lean_nat_dec_lt(v_start_2319_, v_stop_2320_);
if (v___x_2324_ == 0)
{
lean_object* v___x_2325_; 
lean_inc(v_toPure_2322_);
lean_dec_ref(v_as_2318_);
lean_dec(v_f_2317_);
lean_dec_ref(v_inst_2316_);
v___x_2325_ = lean_apply_2(v_toPure_2322_, lean_box(0), v___x_2323_);
return v___x_2325_;
}
else
{
lean_object* v___f_2326_; lean_object* v___x_2327_; uint8_t v___x_2328_; 
v___f_2326_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2326_, 0, v_f_2317_);
v___x_2327_ = lean_array_get_size(v_as_2318_);
v___x_2328_ = lean_nat_dec_le(v_stop_2320_, v___x_2327_);
if (v___x_2328_ == 0)
{
uint8_t v___x_2329_; 
v___x_2329_ = lean_nat_dec_lt(v_start_2319_, v___x_2327_);
if (v___x_2329_ == 0)
{
lean_object* v___x_2330_; 
lean_inc(v_toPure_2322_);
lean_dec_ref(v___f_2326_);
lean_dec_ref(v_as_2318_);
lean_dec_ref(v_inst_2316_);
v___x_2330_ = lean_apply_2(v_toPure_2322_, lean_box(0), v___x_2323_);
return v___x_2330_;
}
else
{
size_t v___x_2331_; size_t v___x_2332_; lean_object* v___x_2333_; 
v___x_2331_ = lean_usize_of_nat(v_start_2319_);
v___x_2332_ = lean_usize_of_nat(v___x_2327_);
v___x_2333_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2316_, v___f_2326_, v_as_2318_, v___x_2331_, v___x_2332_, v___x_2323_);
return v___x_2333_;
}
}
else
{
size_t v___x_2334_; size_t v___x_2335_; lean_object* v___x_2336_; 
v___x_2334_ = lean_usize_of_nat(v_start_2319_);
v___x_2335_ = lean_usize_of_nat(v_stop_2320_);
v___x_2336_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2316_, v___f_2326_, v_as_2318_, v___x_2334_, v___x_2335_, v___x_2323_);
return v___x_2336_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forM___boxed(lean_object* v_00_u03b1_2337_, lean_object* v_m_2338_, lean_object* v_inst_2339_, lean_object* v_f_2340_, lean_object* v_as_2341_, lean_object* v_start_2342_, lean_object* v_stop_2343_){
_start:
{
lean_object* v_res_2344_; 
v_res_2344_ = l_Array_forM(v_00_u03b1_2337_, v_m_2338_, v_inst_2339_, v_f_2340_, v_as_2341_, v_start_2342_, v_stop_2343_);
lean_dec(v_stop_2343_);
lean_dec(v_start_2342_);
return v_res_2344_;
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg___lam__1(lean_object* v_inst_2345_, lean_object* v_xs_2346_, lean_object* v_f_2347_){
_start:
{
lean_object* v_toApplicative_2348_; lean_object* v_toPure_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; uint8_t v___x_2353_; 
v_toApplicative_2348_ = lean_ctor_get(v_inst_2345_, 0);
v_toPure_2349_ = lean_ctor_get(v_toApplicative_2348_, 1);
v___x_2350_ = lean_unsigned_to_nat(0u);
v___x_2351_ = lean_array_get_size(v_xs_2346_);
v___x_2352_ = lean_box(0);
v___x_2353_ = lean_nat_dec_lt(v___x_2350_, v___x_2351_);
if (v___x_2353_ == 0)
{
lean_object* v___x_2354_; 
lean_inc(v_toPure_2349_);
lean_dec(v_f_2347_);
lean_dec_ref(v_xs_2346_);
lean_dec_ref(v_inst_2345_);
v___x_2354_ = lean_apply_2(v_toPure_2349_, lean_box(0), v___x_2352_);
return v___x_2354_;
}
else
{
lean_object* v___f_2355_; size_t v___x_2356_; size_t v___x_2357_; lean_object* v___x_2358_; 
v___f_2355_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2355_, 0, v_f_2347_);
v___x_2356_ = ((size_t)0ULL);
v___x_2357_ = lean_usize_of_nat(v___x_2351_);
v___x_2358_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2345_, v___f_2355_, v_xs_2346_, v___x_2356_, v___x_2357_, v___x_2352_);
return v___x_2358_;
}
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg(lean_object* v_inst_2359_){
_start:
{
lean_object* v___f_2360_; 
v___f_2360_ = lean_alloc_closure((void*)(l_Array_instForMOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2360_, 0, v_inst_2359_);
return v___f_2360_;
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad(lean_object* v_00_u03b1_2361_, lean_object* v_m_2362_, lean_object* v_inst_2363_){
_start:
{
lean_object* v___f_2364_; 
v___f_2364_ = lean_alloc_closure((void*)(l_Array_instForMOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2364_, 0, v_inst_2363_);
return v___f_2364_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___lam__0(lean_object* v_f_2365_, lean_object* v_a_2366_, lean_object* v_x_2367_){
_start:
{
lean_object* v___x_2368_; 
v___x_2368_ = lean_apply_1(v_f_2365_, v_a_2366_);
return v___x_2368_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg(lean_object* v_inst_2369_, lean_object* v_f_2370_, lean_object* v_as_2371_, lean_object* v_start_2372_, lean_object* v_stop_2373_){
_start:
{
lean_object* v_toApplicative_2374_; lean_object* v_toPure_2375_; lean_object* v___f_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; uint8_t v___x_2379_; 
v_toApplicative_2374_ = lean_ctor_get(v_inst_2369_, 0);
v_toPure_2375_ = lean_ctor_get(v_toApplicative_2374_, 1);
v___f_2376_ = lean_alloc_closure((void*)(l_Array_forRevM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2376_, 0, v_f_2370_);
v___x_2377_ = lean_box(0);
v___x_2378_ = lean_array_get_size(v_as_2371_);
v___x_2379_ = lean_nat_dec_le(v_start_2372_, v___x_2378_);
if (v___x_2379_ == 0)
{
uint8_t v___x_2380_; 
v___x_2380_ = lean_nat_dec_lt(v_stop_2373_, v___x_2378_);
if (v___x_2380_ == 0)
{
lean_object* v___x_2381_; 
lean_inc(v_toPure_2375_);
lean_dec_ref(v___f_2376_);
lean_dec_ref(v_as_2371_);
lean_dec_ref(v_inst_2369_);
v___x_2381_ = lean_apply_2(v_toPure_2375_, lean_box(0), v___x_2377_);
return v___x_2381_;
}
else
{
size_t v___x_2382_; size_t v___x_2383_; lean_object* v___x_2384_; 
v___x_2382_ = lean_usize_of_nat(v___x_2378_);
v___x_2383_ = lean_usize_of_nat(v_stop_2373_);
v___x_2384_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2369_, v___f_2376_, v_as_2371_, v___x_2382_, v___x_2383_, v___x_2377_);
return v___x_2384_;
}
}
else
{
uint8_t v___x_2385_; 
v___x_2385_ = lean_nat_dec_lt(v_stop_2373_, v_start_2372_);
if (v___x_2385_ == 0)
{
lean_object* v___x_2386_; 
lean_inc(v_toPure_2375_);
lean_dec_ref(v___f_2376_);
lean_dec_ref(v_as_2371_);
lean_dec_ref(v_inst_2369_);
v___x_2386_ = lean_apply_2(v_toPure_2375_, lean_box(0), v___x_2377_);
return v___x_2386_;
}
else
{
size_t v___x_2387_; size_t v___x_2388_; lean_object* v___x_2389_; 
v___x_2387_ = lean_usize_of_nat(v_start_2372_);
v___x_2388_ = lean_usize_of_nat(v_stop_2373_);
v___x_2389_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2369_, v___f_2376_, v_as_2371_, v___x_2387_, v___x_2388_, v___x_2377_);
return v___x_2389_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___boxed(lean_object* v_inst_2390_, lean_object* v_f_2391_, lean_object* v_as_2392_, lean_object* v_start_2393_, lean_object* v_stop_2394_){
_start:
{
lean_object* v_res_2395_; 
v_res_2395_ = l_Array_forRevM___redArg(v_inst_2390_, v_f_2391_, v_as_2392_, v_start_2393_, v_stop_2394_);
lean_dec(v_stop_2394_);
lean_dec(v_start_2393_);
return v_res_2395_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM(lean_object* v_00_u03b1_2396_, lean_object* v_m_2397_, lean_object* v_inst_2398_, lean_object* v_f_2399_, lean_object* v_as_2400_, lean_object* v_start_2401_, lean_object* v_stop_2402_){
_start:
{
lean_object* v_toApplicative_2403_; lean_object* v_toPure_2404_; lean_object* v___f_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; uint8_t v___x_2408_; 
v_toApplicative_2403_ = lean_ctor_get(v_inst_2398_, 0);
v_toPure_2404_ = lean_ctor_get(v_toApplicative_2403_, 1);
v___f_2405_ = lean_alloc_closure((void*)(l_Array_forRevM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2405_, 0, v_f_2399_);
v___x_2406_ = lean_box(0);
v___x_2407_ = lean_array_get_size(v_as_2400_);
v___x_2408_ = lean_nat_dec_le(v_start_2401_, v___x_2407_);
if (v___x_2408_ == 0)
{
uint8_t v___x_2409_; 
v___x_2409_ = lean_nat_dec_lt(v_stop_2402_, v___x_2407_);
if (v___x_2409_ == 0)
{
lean_object* v___x_2410_; 
lean_inc(v_toPure_2404_);
lean_dec_ref(v___f_2405_);
lean_dec_ref(v_as_2400_);
lean_dec_ref(v_inst_2398_);
v___x_2410_ = lean_apply_2(v_toPure_2404_, lean_box(0), v___x_2406_);
return v___x_2410_;
}
else
{
size_t v___x_2411_; size_t v___x_2412_; lean_object* v___x_2413_; 
v___x_2411_ = lean_usize_of_nat(v___x_2407_);
v___x_2412_ = lean_usize_of_nat(v_stop_2402_);
v___x_2413_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2398_, v___f_2405_, v_as_2400_, v___x_2411_, v___x_2412_, v___x_2406_);
return v___x_2413_;
}
}
else
{
uint8_t v___x_2414_; 
v___x_2414_ = lean_nat_dec_lt(v_stop_2402_, v_start_2401_);
if (v___x_2414_ == 0)
{
lean_object* v___x_2415_; 
lean_inc(v_toPure_2404_);
lean_dec_ref(v___f_2405_);
lean_dec_ref(v_as_2400_);
lean_dec_ref(v_inst_2398_);
v___x_2415_ = lean_apply_2(v_toPure_2404_, lean_box(0), v___x_2406_);
return v___x_2415_;
}
else
{
size_t v___x_2416_; size_t v___x_2417_; lean_object* v___x_2418_; 
v___x_2416_ = lean_usize_of_nat(v_start_2401_);
v___x_2417_ = lean_usize_of_nat(v_stop_2402_);
v___x_2418_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2398_, v___f_2405_, v_as_2400_, v___x_2416_, v___x_2417_, v___x_2406_);
return v___x_2418_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___boxed(lean_object* v_00_u03b1_2419_, lean_object* v_m_2420_, lean_object* v_inst_2421_, lean_object* v_f_2422_, lean_object* v_as_2423_, lean_object* v_start_2424_, lean_object* v_stop_2425_){
_start:
{
lean_object* v_res_2426_; 
v_res_2426_ = l_Array_forRevM(v_00_u03b1_2419_, v_m_2420_, v_inst_2421_, v_f_2422_, v_as_2423_, v_start_2424_, v_stop_2425_);
lean_dec(v_stop_2425_);
lean_dec(v_start_2424_);
return v_res_2426_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg___lam__0(lean_object* v_f_2427_, lean_object* v_x1_2428_, lean_object* v_x2_2429_){
_start:
{
lean_object* v___x_2430_; 
v___x_2430_ = lean_apply_2(v_f_2427_, v_x1_2428_, v_x2_2429_);
return v___x_2430_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg(lean_object* v_f_2450_, lean_object* v_init_2451_, lean_object* v_as_2452_, lean_object* v_start_2453_, lean_object* v_stop_2454_){
_start:
{
lean_object* v___x_2455_; uint8_t v___x_2456_; 
v___x_2455_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2456_ = lean_nat_dec_lt(v_start_2453_, v_stop_2454_);
if (v___x_2456_ == 0)
{
lean_dec_ref(v_as_2452_);
lean_dec(v_f_2450_);
return v_init_2451_;
}
else
{
lean_object* v___f_2457_; lean_object* v___x_2458_; uint8_t v___x_2459_; 
v___f_2457_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2457_, 0, v_f_2450_);
v___x_2458_ = lean_array_get_size(v_as_2452_);
v___x_2459_ = lean_nat_dec_le(v_stop_2454_, v___x_2458_);
if (v___x_2459_ == 0)
{
uint8_t v___x_2460_; 
v___x_2460_ = lean_nat_dec_lt(v_start_2453_, v___x_2458_);
if (v___x_2460_ == 0)
{
lean_dec_ref(v___f_2457_);
lean_dec_ref(v_as_2452_);
return v_init_2451_;
}
else
{
size_t v___x_2461_; size_t v___x_2462_; lean_object* v___x_2463_; 
v___x_2461_ = lean_usize_of_nat(v_start_2453_);
v___x_2462_ = lean_usize_of_nat(v___x_2458_);
v___x_2463_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2455_, v___f_2457_, v_as_2452_, v___x_2461_, v___x_2462_, v_init_2451_);
return v___x_2463_;
}
}
else
{
size_t v___x_2464_; size_t v___x_2465_; lean_object* v___x_2466_; 
v___x_2464_ = lean_usize_of_nat(v_start_2453_);
v___x_2465_ = lean_usize_of_nat(v_stop_2454_);
v___x_2466_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2455_, v___f_2457_, v_as_2452_, v___x_2464_, v___x_2465_, v_init_2451_);
return v___x_2466_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg___boxed(lean_object* v_f_2467_, lean_object* v_init_2468_, lean_object* v_as_2469_, lean_object* v_start_2470_, lean_object* v_stop_2471_){
_start:
{
lean_object* v_res_2472_; 
v_res_2472_ = l_Array_foldl___redArg(v_f_2467_, v_init_2468_, v_as_2469_, v_start_2470_, v_stop_2471_);
lean_dec(v_stop_2471_);
lean_dec(v_start_2470_);
return v_res_2472_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl(lean_object* v_00_u03b1_2473_, lean_object* v_00_u03b2_2474_, lean_object* v_f_2475_, lean_object* v_init_2476_, lean_object* v_as_2477_, lean_object* v_start_2478_, lean_object* v_stop_2479_){
_start:
{
lean_object* v___x_2480_; uint8_t v___x_2481_; 
v___x_2480_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2481_ = lean_nat_dec_lt(v_start_2478_, v_stop_2479_);
if (v___x_2481_ == 0)
{
lean_dec_ref(v_as_2477_);
lean_dec(v_f_2475_);
return v_init_2476_;
}
else
{
lean_object* v___f_2482_; lean_object* v___x_2483_; uint8_t v___x_2484_; 
v___f_2482_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2482_, 0, v_f_2475_);
v___x_2483_ = lean_array_get_size(v_as_2477_);
v___x_2484_ = lean_nat_dec_le(v_stop_2479_, v___x_2483_);
if (v___x_2484_ == 0)
{
uint8_t v___x_2485_; 
v___x_2485_ = lean_nat_dec_lt(v_start_2478_, v___x_2483_);
if (v___x_2485_ == 0)
{
lean_dec_ref(v___f_2482_);
lean_dec_ref(v_as_2477_);
return v_init_2476_;
}
else
{
size_t v___x_2486_; size_t v___x_2487_; lean_object* v___x_2488_; 
v___x_2486_ = lean_usize_of_nat(v_start_2478_);
v___x_2487_ = lean_usize_of_nat(v___x_2483_);
v___x_2488_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2480_, v___f_2482_, v_as_2477_, v___x_2486_, v___x_2487_, v_init_2476_);
return v___x_2488_;
}
}
else
{
size_t v___x_2489_; size_t v___x_2490_; lean_object* v___x_2491_; 
v___x_2489_ = lean_usize_of_nat(v_start_2478_);
v___x_2490_ = lean_usize_of_nat(v_stop_2479_);
v___x_2491_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2480_, v___f_2482_, v_as_2477_, v___x_2489_, v___x_2490_, v_init_2476_);
return v___x_2491_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldl___boxed(lean_object* v_00_u03b1_2492_, lean_object* v_00_u03b2_2493_, lean_object* v_f_2494_, lean_object* v_init_2495_, lean_object* v_as_2496_, lean_object* v_start_2497_, lean_object* v_stop_2498_){
_start:
{
lean_object* v_res_2499_; 
v_res_2499_ = l_Array_foldl(v_00_u03b1_2492_, v_00_u03b2_2493_, v_f_2494_, v_init_2495_, v_as_2496_, v_start_2497_, v_stop_2498_);
lean_dec(v_stop_2498_);
lean_dec(v_start_2497_);
return v_res_2499_;
}
}
LEAN_EXPORT lean_object* l_Array_foldr___redArg(lean_object* v_f_2500_, lean_object* v_init_2501_, lean_object* v_as_2502_, lean_object* v_start_2503_, lean_object* v_stop_2504_){
_start:
{
lean_object* v___f_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; uint8_t v___x_2508_; 
v___f_2505_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2505_, 0, v_f_2500_);
v___x_2506_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2507_ = lean_array_get_size(v_as_2502_);
v___x_2508_ = lean_nat_dec_le(v_start_2503_, v___x_2507_);
if (v___x_2508_ == 0)
{
uint8_t v___x_2509_; 
v___x_2509_ = lean_nat_dec_lt(v_stop_2504_, v___x_2507_);
if (v___x_2509_ == 0)
{
lean_dec_ref(v___f_2505_);
lean_dec_ref(v_as_2502_);
return v_init_2501_;
}
else
{
size_t v___x_2510_; size_t v___x_2511_; lean_object* v___x_2512_; 
v___x_2510_ = lean_usize_of_nat(v___x_2507_);
v___x_2511_ = lean_usize_of_nat(v_stop_2504_);
v___x_2512_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2506_, v___f_2505_, v_as_2502_, v___x_2510_, v___x_2511_, v_init_2501_);
return v___x_2512_;
}
}
else
{
uint8_t v___x_2513_; 
v___x_2513_ = lean_nat_dec_lt(v_stop_2504_, v_start_2503_);
if (v___x_2513_ == 0)
{
lean_dec_ref(v___f_2505_);
lean_dec_ref(v_as_2502_);
return v_init_2501_;
}
else
{
size_t v___x_2514_; size_t v___x_2515_; lean_object* v___x_2516_; 
v___x_2514_ = lean_usize_of_nat(v_start_2503_);
v___x_2515_ = lean_usize_of_nat(v_stop_2504_);
v___x_2516_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2506_, v___f_2505_, v_as_2502_, v___x_2514_, v___x_2515_, v_init_2501_);
return v___x_2516_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldr___redArg___boxed(lean_object* v_f_2517_, lean_object* v_init_2518_, lean_object* v_as_2519_, lean_object* v_start_2520_, lean_object* v_stop_2521_){
_start:
{
lean_object* v_res_2522_; 
v_res_2522_ = l_Array_foldr___redArg(v_f_2517_, v_init_2518_, v_as_2519_, v_start_2520_, v_stop_2521_);
lean_dec(v_stop_2521_);
lean_dec(v_start_2520_);
return v_res_2522_;
}
}
LEAN_EXPORT lean_object* l_Array_foldr(lean_object* v_00_u03b1_2523_, lean_object* v_00_u03b2_2524_, lean_object* v_f_2525_, lean_object* v_init_2526_, lean_object* v_as_2527_, lean_object* v_start_2528_, lean_object* v_stop_2529_){
_start:
{
lean_object* v___f_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; uint8_t v___x_2533_; 
v___f_2530_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2530_, 0, v_f_2525_);
v___x_2531_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2532_ = lean_array_get_size(v_as_2527_);
v___x_2533_ = lean_nat_dec_le(v_start_2528_, v___x_2532_);
if (v___x_2533_ == 0)
{
uint8_t v___x_2534_; 
v___x_2534_ = lean_nat_dec_lt(v_stop_2529_, v___x_2532_);
if (v___x_2534_ == 0)
{
lean_dec_ref(v___f_2530_);
lean_dec_ref(v_as_2527_);
return v_init_2526_;
}
else
{
size_t v___x_2535_; size_t v___x_2536_; lean_object* v___x_2537_; 
v___x_2535_ = lean_usize_of_nat(v___x_2532_);
v___x_2536_ = lean_usize_of_nat(v_stop_2529_);
v___x_2537_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2531_, v___f_2530_, v_as_2527_, v___x_2535_, v___x_2536_, v_init_2526_);
return v___x_2537_;
}
}
else
{
uint8_t v___x_2538_; 
v___x_2538_ = lean_nat_dec_lt(v_stop_2529_, v_start_2528_);
if (v___x_2538_ == 0)
{
lean_dec_ref(v___f_2530_);
lean_dec_ref(v_as_2527_);
return v_init_2526_;
}
else
{
size_t v___x_2539_; size_t v___x_2540_; lean_object* v___x_2541_; 
v___x_2539_ = lean_usize_of_nat(v_start_2528_);
v___x_2540_ = lean_usize_of_nat(v_stop_2529_);
v___x_2541_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2531_, v___f_2530_, v_as_2527_, v___x_2539_, v___x_2540_, v_init_2526_);
return v___x_2541_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldr___boxed(lean_object* v_00_u03b1_2542_, lean_object* v_00_u03b2_2543_, lean_object* v_f_2544_, lean_object* v_init_2545_, lean_object* v_as_2546_, lean_object* v_start_2547_, lean_object* v_stop_2548_){
_start:
{
lean_object* v_res_2549_; 
v_res_2549_ = l_Array_foldr(v_00_u03b1_2542_, v_00_u03b2_2543_, v_f_2544_, v_init_2545_, v_as_2546_, v_start_2547_, v_stop_2548_);
lean_dec(v_stop_2548_);
lean_dec(v_start_2547_);
return v_res_2549_;
}
}
LEAN_EXPORT lean_object* l_Array_sum___redArg___lam__0(lean_object* v_inst_2550_, lean_object* v_x1_2551_, lean_object* v_x2_2552_){
_start:
{
lean_object* v___x_2553_; 
v___x_2553_ = lean_apply_2(v_inst_2550_, v_x1_2551_, v_x2_2552_);
return v___x_2553_;
}
}
LEAN_EXPORT lean_object* l_Array_sum___redArg(lean_object* v_inst_2554_, lean_object* v_inst_2555_, lean_object* v_as_2556_){
_start:
{
lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; uint8_t v___x_2560_; 
v___x_2557_ = lean_array_get_size(v_as_2556_);
v___x_2558_ = lean_unsigned_to_nat(0u);
v___x_2559_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2560_ = lean_nat_dec_lt(v___x_2558_, v___x_2557_);
if (v___x_2560_ == 0)
{
lean_dec_ref(v_as_2556_);
lean_dec(v_inst_2554_);
return v_inst_2555_;
}
else
{
lean_object* v___f_2561_; size_t v___x_2562_; size_t v___x_2563_; lean_object* v___x_2564_; 
v___f_2561_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2561_, 0, v_inst_2554_);
v___x_2562_ = lean_usize_of_nat(v___x_2557_);
v___x_2563_ = ((size_t)0ULL);
v___x_2564_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2559_, v___f_2561_, v_as_2556_, v___x_2562_, v___x_2563_, v_inst_2555_);
return v___x_2564_;
}
}
}
LEAN_EXPORT lean_object* l_Array_sum(lean_object* v_00_u03b1_2565_, lean_object* v_inst_2566_, lean_object* v_inst_2567_, lean_object* v_as_2568_){
_start:
{
lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; uint8_t v___x_2572_; 
v___x_2569_ = lean_array_get_size(v_as_2568_);
v___x_2570_ = lean_unsigned_to_nat(0u);
v___x_2571_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2572_ = lean_nat_dec_lt(v___x_2570_, v___x_2569_);
if (v___x_2572_ == 0)
{
lean_dec_ref(v_as_2568_);
lean_dec(v_inst_2566_);
return v_inst_2567_;
}
else
{
lean_object* v___f_2573_; size_t v___x_2574_; size_t v___x_2575_; lean_object* v___x_2576_; 
v___f_2573_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2573_, 0, v_inst_2566_);
v___x_2574_ = lean_usize_of_nat(v___x_2569_);
v___x_2575_ = ((size_t)0ULL);
v___x_2576_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2571_, v___f_2573_, v_as_2568_, v___x_2574_, v___x_2575_, v_inst_2567_);
return v___x_2576_;
}
}
}
LEAN_EXPORT lean_object* l_Array_prod___redArg(lean_object* v_inst_2577_, lean_object* v_inst_2578_, lean_object* v_as_2579_){
_start:
{
lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; uint8_t v___x_2583_; 
v___x_2580_ = lean_array_get_size(v_as_2579_);
v___x_2581_ = lean_unsigned_to_nat(0u);
v___x_2582_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2583_ = lean_nat_dec_lt(v___x_2581_, v___x_2580_);
if (v___x_2583_ == 0)
{
lean_dec_ref(v_as_2579_);
lean_dec(v_inst_2577_);
return v_inst_2578_;
}
else
{
lean_object* v___f_2584_; size_t v___x_2585_; size_t v___x_2586_; lean_object* v___x_2587_; 
v___f_2584_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2584_, 0, v_inst_2577_);
v___x_2585_ = lean_usize_of_nat(v___x_2580_);
v___x_2586_ = ((size_t)0ULL);
v___x_2587_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2582_, v___f_2584_, v_as_2579_, v___x_2585_, v___x_2586_, v_inst_2578_);
return v___x_2587_;
}
}
}
LEAN_EXPORT lean_object* l_Array_prod(lean_object* v_00_u03b1_2588_, lean_object* v_inst_2589_, lean_object* v_inst_2590_, lean_object* v_as_2591_){
_start:
{
lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; uint8_t v___x_2595_; 
v___x_2592_ = lean_array_get_size(v_as_2591_);
v___x_2593_ = lean_unsigned_to_nat(0u);
v___x_2594_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2595_ = lean_nat_dec_lt(v___x_2593_, v___x_2592_);
if (v___x_2595_ == 0)
{
lean_dec_ref(v_as_2591_);
lean_dec(v_inst_2589_);
return v_inst_2590_;
}
else
{
lean_object* v___f_2596_; size_t v___x_2597_; size_t v___x_2598_; lean_object* v___x_2599_; 
v___f_2596_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2596_, 0, v_inst_2589_);
v___x_2597_ = lean_usize_of_nat(v___x_2592_);
v___x_2598_ = ((size_t)0ULL);
v___x_2599_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2594_, v___f_2596_, v_as_2591_, v___x_2597_, v___x_2598_, v_inst_2590_);
return v___x_2599_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0(lean_object* v_p_2600_, lean_object* v_x1_2601_, lean_object* v_x2_2602_){
_start:
{
lean_object* v___x_2603_; uint8_t v___x_2604_; 
v___x_2603_ = lean_apply_1(v_p_2600_, v_x1_2601_);
v___x_2604_ = lean_unbox(v___x_2603_);
if (v___x_2604_ == 0)
{
lean_inc(v_x2_2602_);
return v_x2_2602_;
}
else
{
lean_object* v___x_2605_; lean_object* v___x_2606_; 
v___x_2605_ = lean_unsigned_to_nat(1u);
v___x_2606_ = lean_nat_add(v_x2_2602_, v___x_2605_);
return v___x_2606_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0___boxed(lean_object* v_p_2607_, lean_object* v_x1_2608_, lean_object* v_x2_2609_){
_start:
{
lean_object* v_res_2610_; 
v_res_2610_ = l_Array_countP___redArg___lam__0(v_p_2607_, v_x1_2608_, v_x2_2609_);
lean_dec(v_x2_2609_);
return v_res_2610_;
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg(lean_object* v_p_2611_, lean_object* v_as_2612_){
_start:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; uint8_t v___x_2616_; 
v___x_2613_ = lean_unsigned_to_nat(0u);
v___x_2614_ = lean_array_get_size(v_as_2612_);
v___x_2615_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2616_ = lean_nat_dec_lt(v___x_2613_, v___x_2614_);
if (v___x_2616_ == 0)
{
lean_dec_ref(v_as_2612_);
lean_dec_ref(v_p_2611_);
return v___x_2613_;
}
else
{
lean_object* v___f_2617_; size_t v___x_2618_; size_t v___x_2619_; lean_object* v___x_2620_; 
v___f_2617_ = lean_alloc_closure((void*)(l_Array_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2617_, 0, v_p_2611_);
v___x_2618_ = lean_usize_of_nat(v___x_2614_);
v___x_2619_ = ((size_t)0ULL);
v___x_2620_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2615_, v___f_2617_, v_as_2612_, v___x_2618_, v___x_2619_, v___x_2613_);
return v___x_2620_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP(lean_object* v_00_u03b1_2621_, lean_object* v_p_2622_, lean_object* v_as_2623_){
_start:
{
lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; uint8_t v___x_2627_; 
v___x_2624_ = lean_unsigned_to_nat(0u);
v___x_2625_ = lean_array_get_size(v_as_2623_);
v___x_2626_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2627_ = lean_nat_dec_lt(v___x_2624_, v___x_2625_);
if (v___x_2627_ == 0)
{
lean_dec_ref(v_as_2623_);
lean_dec_ref(v_p_2622_);
return v___x_2624_;
}
else
{
lean_object* v___f_2628_; size_t v___x_2629_; size_t v___x_2630_; lean_object* v___x_2631_; 
v___f_2628_ = lean_alloc_closure((void*)(l_Array_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2628_, 0, v_p_2622_);
v___x_2629_ = lean_usize_of_nat(v___x_2625_);
v___x_2630_ = ((size_t)0ULL);
v___x_2631_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2626_, v___f_2628_, v_as_2623_, v___x_2629_, v___x_2630_, v___x_2624_);
return v___x_2631_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0(lean_object* v_inst_2632_, lean_object* v_a_2633_, lean_object* v_x1_2634_, lean_object* v_x2_2635_){
_start:
{
lean_object* v___x_2636_; uint8_t v___x_2637_; 
v___x_2636_ = lean_apply_2(v_inst_2632_, v_x1_2634_, v_a_2633_);
v___x_2637_ = lean_unbox(v___x_2636_);
if (v___x_2637_ == 0)
{
lean_inc(v_x2_2635_);
return v_x2_2635_;
}
else
{
lean_object* v___x_2638_; lean_object* v___x_2639_; 
v___x_2638_ = lean_unsigned_to_nat(1u);
v___x_2639_ = lean_nat_add(v_x2_2635_, v___x_2638_);
return v___x_2639_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0___boxed(lean_object* v_inst_2640_, lean_object* v_a_2641_, lean_object* v_x1_2642_, lean_object* v_x2_2643_){
_start:
{
lean_object* v_res_2644_; 
v_res_2644_ = l_Array_count___redArg___lam__0(v_inst_2640_, v_a_2641_, v_x1_2642_, v_x2_2643_);
lean_dec(v_x2_2643_);
return v_res_2644_;
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg(lean_object* v_inst_2645_, lean_object* v_a_2646_, lean_object* v_as_2647_){
_start:
{
lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; uint8_t v___x_2651_; 
v___x_2648_ = lean_unsigned_to_nat(0u);
v___x_2649_ = lean_array_get_size(v_as_2647_);
v___x_2650_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2651_ = lean_nat_dec_lt(v___x_2648_, v___x_2649_);
if (v___x_2651_ == 0)
{
lean_dec_ref(v_as_2647_);
lean_dec(v_a_2646_);
lean_dec_ref(v_inst_2645_);
return v___x_2648_;
}
else
{
lean_object* v___f_2652_; size_t v___x_2653_; size_t v___x_2654_; lean_object* v___x_2655_; 
v___f_2652_ = lean_alloc_closure((void*)(l_Array_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2652_, 0, v_inst_2645_);
lean_closure_set(v___f_2652_, 1, v_a_2646_);
v___x_2653_ = lean_usize_of_nat(v___x_2649_);
v___x_2654_ = ((size_t)0ULL);
v___x_2655_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2650_, v___f_2652_, v_as_2647_, v___x_2653_, v___x_2654_, v___x_2648_);
return v___x_2655_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count(lean_object* v_00_u03b1_2656_, lean_object* v_inst_2657_, lean_object* v_a_2658_, lean_object* v_as_2659_){
_start:
{
lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; uint8_t v___x_2663_; 
v___x_2660_ = lean_unsigned_to_nat(0u);
v___x_2661_ = lean_array_get_size(v_as_2659_);
v___x_2662_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2663_ = lean_nat_dec_lt(v___x_2660_, v___x_2661_);
if (v___x_2663_ == 0)
{
lean_dec_ref(v_as_2659_);
lean_dec(v_a_2658_);
lean_dec_ref(v_inst_2657_);
return v___x_2660_;
}
else
{
lean_object* v___f_2664_; size_t v___x_2665_; size_t v___x_2666_; lean_object* v___x_2667_; 
v___f_2664_ = lean_alloc_closure((void*)(l_Array_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2664_, 0, v_inst_2657_);
lean_closure_set(v___f_2664_, 1, v_a_2658_);
v___x_2665_ = lean_usize_of_nat(v___x_2661_);
v___x_2666_ = ((size_t)0ULL);
v___x_2667_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2662_, v___f_2664_, v_as_2659_, v___x_2665_, v___x_2666_, v___x_2660_);
return v___x_2667_;
}
}
}
LEAN_EXPORT lean_object* l_Array_map___redArg___lam__0(lean_object* v_f_2668_, lean_object* v_x_2669_){
_start:
{
lean_object* v___x_2670_; 
v___x_2670_ = lean_apply_1(v_f_2668_, v_x_2669_);
return v___x_2670_;
}
}
LEAN_EXPORT lean_object* l_Array_map___redArg(lean_object* v_f_2671_, lean_object* v_as_2672_){
_start:
{
lean_object* v___f_2673_; lean_object* v___x_2674_; size_t v_sz_2675_; size_t v___x_2676_; lean_object* v___x_2677_; 
v___f_2673_ = lean_alloc_closure((void*)(l_Array_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2673_, 0, v_f_2671_);
v___x_2674_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2675_ = lean_array_size(v_as_2672_);
v___x_2676_ = ((size_t)0ULL);
v___x_2677_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2674_, v___f_2673_, v_sz_2675_, v___x_2676_, v_as_2672_);
return v___x_2677_;
}
}
LEAN_EXPORT lean_object* l_Array_map(lean_object* v_00_u03b1_2678_, lean_object* v_00_u03b2_2679_, lean_object* v_f_2680_, lean_object* v_as_2681_){
_start:
{
lean_object* v___f_2682_; lean_object* v___x_2683_; size_t v_sz_2684_; size_t v___x_2685_; lean_object* v___x_2686_; 
v___f_2682_ = lean_alloc_closure((void*)(l_Array_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2682_, 0, v_f_2680_);
v___x_2683_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2684_ = lean_array_size(v_as_2681_);
v___x_2685_ = ((size_t)0ULL);
v___x_2686_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2683_, v___f_2682_, v_sz_2684_, v___x_2685_, v_as_2681_);
return v___x_2686_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0(lean_object* v___y_2687_, lean_object* v_x_2688_){
_start:
{
lean_inc(v___y_2687_);
return v___y_2687_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0___boxed(lean_object* v___y_2689_, lean_object* v_x_2690_){
_start:
{
lean_object* v_res_2691_; 
v_res_2691_ = l_Array_instFunctor___lam__0(v___y_2689_, v_x_2690_);
lean_dec(v_x_2690_);
lean_dec(v___y_2689_);
return v_res_2691_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__1(lean_object* v_00_u03b1_2692_, lean_object* v_00_u03b2_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_){
_start:
{
lean_object* v___f_2696_; lean_object* v___x_2697_; size_t v_sz_2698_; size_t v___x_2699_; lean_object* v___x_2700_; 
v___f_2696_ = lean_alloc_closure((void*)(l_Array_instFunctor___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2696_, 0, v___y_2694_);
v___x_2697_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2698_ = lean_array_size(v___y_2695_);
v___x_2699_ = ((size_t)0ULL);
v___x_2700_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2697_, v___f_2696_, v_sz_2698_, v___x_2699_, v___y_2695_);
return v___x_2700_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg___lam__0(lean_object* v_f_2707_, lean_object* v_x1_2708_, lean_object* v_x2_2709_, lean_object* v_x3_2710_){
_start:
{
lean_object* v___x_2711_; 
v___x_2711_ = lean_apply_3(v_f_2707_, v_x1_2708_, v_x2_2709_, lean_box(0));
return v___x_2711_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg(lean_object* v_as_2712_, lean_object* v_f_2713_){
_start:
{
lean_object* v___f_2714_; lean_object* v___x_2715_; size_t v_sz_2716_; size_t v___x_2717_; lean_object* v___x_2718_; 
v___f_2714_ = lean_alloc_closure((void*)(l_Array_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2714_, 0, v_f_2713_);
v___x_2715_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2716_ = lean_array_size(v_as_2712_);
v___x_2717_ = ((size_t)0ULL);
v___x_2718_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2715_, v___f_2714_, v_sz_2716_, v___x_2717_, v_as_2712_);
return v___x_2718_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx(lean_object* v_00_u03b1_2719_, lean_object* v_00_u03b2_2720_, lean_object* v_as_2721_, lean_object* v_f_2722_){
_start:
{
lean_object* v___f_2723_; lean_object* v___x_2724_; size_t v_sz_2725_; size_t v___x_2726_; lean_object* v___x_2727_; 
v___f_2723_ = lean_alloc_closure((void*)(l_Array_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2723_, 0, v_f_2722_);
v___x_2724_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2725_ = lean_array_size(v_as_2721_);
v___x_2726_ = ((size_t)0ULL);
v___x_2727_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2724_, v___f_2723_, v_sz_2725_, v___x_2726_, v_as_2721_);
return v___x_2727_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdx___redArg(lean_object* v_f_2728_, lean_object* v_as_2729_){
_start:
{
lean_object* v___f_2730_; lean_object* v___x_2731_; size_t v_sz_2732_; size_t v___x_2733_; lean_object* v___x_2734_; 
v___f_2730_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2730_, 0, v_f_2728_);
v___x_2731_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2732_ = lean_array_size(v_as_2729_);
v___x_2733_ = ((size_t)0ULL);
v___x_2734_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2731_, v___f_2730_, v_sz_2732_, v___x_2733_, v_as_2729_);
return v___x_2734_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdx(lean_object* v_00_u03b1_2735_, lean_object* v_00_u03b2_2736_, lean_object* v_f_2737_, lean_object* v_as_2738_){
_start:
{
lean_object* v___f_2739_; lean_object* v___x_2740_; size_t v_sz_2741_; size_t v___x_2742_; lean_object* v___x_2743_; 
v___f_2739_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2739_, 0, v_f_2737_);
v___x_2740_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2741_ = lean_array_size(v_as_2738_);
v___x_2742_ = ((size_t)0ULL);
v___x_2743_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2740_, v___f_2739_, v_sz_2741_, v___x_2742_, v_as_2738_);
return v___x_2743_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(lean_object* v_start_2744_, size_t v_sz_2745_, size_t v_i_2746_, lean_object* v_bs_2747_){
_start:
{
uint8_t v___x_2748_; 
v___x_2748_ = lean_usize_dec_lt(v_i_2746_, v_sz_2745_);
if (v___x_2748_ == 0)
{
return v_bs_2747_;
}
else
{
lean_object* v_v_2749_; lean_object* v___x_2750_; lean_object* v_bs_x27_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; size_t v___x_2755_; size_t v___x_2756_; lean_object* v___x_2757_; 
v_v_2749_ = lean_array_uget(v_bs_2747_, v_i_2746_);
v___x_2750_ = lean_unsigned_to_nat(0u);
v_bs_x27_2751_ = lean_array_uset(v_bs_2747_, v_i_2746_, v___x_2750_);
v___x_2752_ = lean_usize_to_nat(v_i_2746_);
v___x_2753_ = lean_nat_add(v_start_2744_, v___x_2752_);
lean_dec(v___x_2752_);
v___x_2754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2754_, 0, v_v_2749_);
lean_ctor_set(v___x_2754_, 1, v___x_2753_);
v___x_2755_ = ((size_t)1ULL);
v___x_2756_ = lean_usize_add(v_i_2746_, v___x_2755_);
v___x_2757_ = lean_array_uset(v_bs_x27_2751_, v_i_2746_, v___x_2754_);
v_i_2746_ = v___x_2756_;
v_bs_2747_ = v___x_2757_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg___boxed(lean_object* v_start_2759_, lean_object* v_sz_2760_, lean_object* v_i_2761_, lean_object* v_bs_2762_){
_start:
{
size_t v_sz_boxed_2763_; size_t v_i_boxed_2764_; lean_object* v_res_2765_; 
v_sz_boxed_2763_ = lean_unbox_usize(v_sz_2760_);
lean_dec(v_sz_2760_);
v_i_boxed_2764_ = lean_unbox_usize(v_i_2761_);
lean_dec(v_i_2761_);
v_res_2765_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2759_, v_sz_boxed_2763_, v_i_boxed_2764_, v_bs_2762_);
lean_dec(v_start_2759_);
return v_res_2765_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg(lean_object* v_xs_2766_, lean_object* v_start_2767_){
_start:
{
size_t v_sz_2768_; size_t v___x_2769_; lean_object* v___x_2770_; 
v_sz_2768_ = lean_array_size(v_xs_2766_);
v___x_2769_ = ((size_t)0ULL);
v___x_2770_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2767_, v_sz_2768_, v___x_2769_, v_xs_2766_);
return v___x_2770_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg___boxed(lean_object* v_xs_2771_, lean_object* v_start_2772_){
_start:
{
lean_object* v_res_2773_; 
v_res_2773_ = l_Array_zipIdx___redArg(v_xs_2771_, v_start_2772_);
lean_dec(v_start_2772_);
return v_res_2773_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx(lean_object* v_00_u03b1_2774_, lean_object* v_xs_2775_, lean_object* v_start_2776_){
_start:
{
lean_object* v___x_2777_; 
v___x_2777_ = l_Array_zipIdx___redArg(v_xs_2775_, v_start_2776_);
return v___x_2777_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___boxed(lean_object* v_00_u03b1_2778_, lean_object* v_xs_2779_, lean_object* v_start_2780_){
_start:
{
lean_object* v_res_2781_; 
v_res_2781_ = l_Array_zipIdx(v_00_u03b1_2778_, v_xs_2779_, v_start_2780_);
lean_dec(v_start_2780_);
return v_res_2781_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0(lean_object* v_00_u03b1_2782_, lean_object* v_start_2783_, lean_object* v_as_2784_, size_t v_sz_2785_, size_t v_i_2786_, lean_object* v_bs_2787_){
_start:
{
lean_object* v___x_2788_; 
v___x_2788_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2783_, v_sz_2785_, v_i_2786_, v_bs_2787_);
return v___x_2788_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___boxed(lean_object* v_00_u03b1_2789_, lean_object* v_start_2790_, lean_object* v_as_2791_, lean_object* v_sz_2792_, lean_object* v_i_2793_, lean_object* v_bs_2794_){
_start:
{
size_t v_sz_boxed_2795_; size_t v_i_boxed_2796_; lean_object* v_res_2797_; 
v_sz_boxed_2795_ = lean_unbox_usize(v_sz_2792_);
lean_dec(v_sz_2792_);
v_i_boxed_2796_ = lean_unbox_usize(v_i_2793_);
lean_dec(v_i_2793_);
v_res_2797_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0(v_00_u03b1_2789_, v_start_2790_, v_as_2791_, v_sz_boxed_2795_, v_i_boxed_2796_, v_bs_2794_);
lean_dec_ref(v_as_2791_);
lean_dec(v_start_2790_);
return v_res_2797_;
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0(lean_object* v_p_2798_, lean_object* v___x_2799_, lean_object* v___x_2800_, lean_object* v_a_2801_, lean_object* v_x_2802_, lean_object* v___y_2803_){
_start:
{
lean_object* v___x_2804_; uint8_t v___x_2805_; 
lean_inc(v_a_2801_);
v___x_2804_ = lean_apply_1(v_p_2798_, v_a_2801_);
v___x_2805_ = lean_unbox(v___x_2804_);
if (v___x_2805_ == 0)
{
lean_object* v___x_2806_; 
lean_dec(v_a_2801_);
v___x_2806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2806_, 0, v___x_2799_);
return v___x_2806_;
}
else
{
lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; 
lean_dec_ref(v___x_2799_);
v___x_2807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2807_, 0, v_a_2801_);
v___x_2808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2808_, 0, v___x_2807_);
v___x_2809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2809_, 0, v___x_2808_);
lean_ctor_set(v___x_2809_, 1, v___x_2800_);
v___x_2810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2810_, 0, v___x_2809_);
return v___x_2810_;
}
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0___boxed(lean_object* v_p_2811_, lean_object* v___x_2812_, lean_object* v___x_2813_, lean_object* v_a_2814_, lean_object* v_x_2815_, lean_object* v___y_2816_){
_start:
{
lean_object* v_res_2817_; 
v_res_2817_ = l_Array_find_x3f___redArg___lam__0(v_p_2811_, v___x_2812_, v___x_2813_, v_a_2814_, v_x_2815_, v___y_2816_);
lean_dec_ref(v___y_2816_);
return v_res_2817_;
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg(lean_object* v_p_2818_, lean_object* v_as_2819_){
_start:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___f_2824_; size_t v_sz_2825_; size_t v___x_2826_; lean_object* v___x_2827_; lean_object* v_fst_2828_; 
v___x_2820_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2821_ = lean_box(0);
v___x_2822_ = lean_box(0);
v___x_2823_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2824_ = lean_alloc_closure((void*)(l_Array_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2824_, 0, v_p_2818_);
lean_closure_set(v___f_2824_, 1, v___x_2823_);
lean_closure_set(v___f_2824_, 2, v___x_2822_);
v_sz_2825_ = lean_array_size(v_as_2819_);
v___x_2826_ = ((size_t)0ULL);
v___x_2827_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2820_, v_as_2819_, v___f_2824_, v_sz_2825_, v___x_2826_, v___x_2823_);
v_fst_2828_ = lean_ctor_get(v___x_2827_, 0);
lean_inc(v_fst_2828_);
lean_dec(v___x_2827_);
if (lean_obj_tag(v_fst_2828_) == 0)
{
return v___x_2821_;
}
else
{
lean_object* v_val_2829_; 
v_val_2829_ = lean_ctor_get(v_fst_2828_, 0);
lean_inc(v_val_2829_);
lean_dec_ref_known(v_fst_2828_, 1);
return v_val_2829_;
}
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f(lean_object* v_00_u03b1_2830_, lean_object* v_p_2831_, lean_object* v_as_2832_){
_start:
{
lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___f_2837_; size_t v_sz_2838_; size_t v___x_2839_; lean_object* v___x_2840_; lean_object* v_fst_2841_; 
v___x_2833_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2834_ = lean_box(0);
v___x_2835_ = lean_box(0);
v___x_2836_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2837_ = lean_alloc_closure((void*)(l_Array_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2837_, 0, v_p_2831_);
lean_closure_set(v___f_2837_, 1, v___x_2836_);
lean_closure_set(v___f_2837_, 2, v___x_2835_);
v_sz_2838_ = lean_array_size(v_as_2832_);
v___x_2839_ = ((size_t)0ULL);
v___x_2840_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2833_, v_as_2832_, v___f_2837_, v_sz_2838_, v___x_2839_, v___x_2836_);
v_fst_2841_ = lean_ctor_get(v___x_2840_, 0);
lean_inc(v_fst_2841_);
lean_dec(v___x_2840_);
if (lean_obj_tag(v_fst_2841_) == 0)
{
return v___x_2834_;
}
else
{
lean_object* v_val_2842_; 
v_val_2842_ = lean_ctor_get(v_fst_2841_, 0);
lean_inc(v_val_2842_);
lean_dec_ref_known(v_fst_2841_, 1);
return v_val_2842_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0(lean_object* v_f_2843_, lean_object* v___x_2844_, lean_object* v___x_2845_, lean_object* v_a_2846_, lean_object* v_x_2847_, lean_object* v___y_2848_){
_start:
{
lean_object* v___x_2849_; 
v___x_2849_ = lean_apply_1(v_f_2843_, v_a_2846_);
if (lean_obj_tag(v___x_2849_) == 1)
{
lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; 
lean_dec_ref(v___x_2845_);
v___x_2850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2850_, 0, v___x_2849_);
v___x_2851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2851_, 0, v___x_2850_);
lean_ctor_set(v___x_2851_, 1, v___x_2844_);
v___x_2852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2852_, 0, v___x_2851_);
return v___x_2852_;
}
else
{
lean_object* v___x_2853_; 
lean_dec(v___x_2849_);
v___x_2853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2853_, 0, v___x_2845_);
return v___x_2853_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0___boxed(lean_object* v_f_2854_, lean_object* v___x_2855_, lean_object* v___x_2856_, lean_object* v_a_2857_, lean_object* v_x_2858_, lean_object* v___y_2859_){
_start:
{
lean_object* v_res_2860_; 
v_res_2860_ = l_Array_findSome_x3f___redArg___lam__0(v_f_2854_, v___x_2855_, v___x_2856_, v_a_2857_, v_x_2858_, v___y_2859_);
lean_dec_ref(v___y_2859_);
return v_res_2860_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg(lean_object* v_f_2861_, lean_object* v_as_2862_){
_start:
{
lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___f_2867_; size_t v_sz_2868_; size_t v___x_2869_; lean_object* v___x_2870_; lean_object* v_fst_2871_; 
v___x_2863_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2864_ = lean_box(0);
v___x_2865_ = lean_box(0);
v___x_2866_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2867_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2867_, 0, v_f_2861_);
lean_closure_set(v___f_2867_, 1, v___x_2865_);
lean_closure_set(v___f_2867_, 2, v___x_2866_);
v_sz_2868_ = lean_array_size(v_as_2862_);
v___x_2869_ = ((size_t)0ULL);
v___x_2870_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2863_, v_as_2862_, v___f_2867_, v_sz_2868_, v___x_2869_, v___x_2866_);
v_fst_2871_ = lean_ctor_get(v___x_2870_, 0);
lean_inc(v_fst_2871_);
lean_dec(v___x_2870_);
if (lean_obj_tag(v_fst_2871_) == 0)
{
return v___x_2864_;
}
else
{
lean_object* v_val_2872_; 
v_val_2872_ = lean_ctor_get(v_fst_2871_, 0);
lean_inc(v_val_2872_);
lean_dec_ref_known(v_fst_2871_, 1);
return v_val_2872_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f(lean_object* v_00_u03b1_2873_, lean_object* v_00_u03b2_2874_, lean_object* v_f_2875_, lean_object* v_as_2876_){
_start:
{
lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___f_2881_; size_t v_sz_2882_; size_t v___x_2883_; lean_object* v___x_2884_; lean_object* v_fst_2885_; 
v___x_2877_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2878_ = lean_box(0);
v___x_2879_ = lean_box(0);
v___x_2880_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2881_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2881_, 0, v_f_2875_);
lean_closure_set(v___f_2881_, 1, v___x_2879_);
lean_closure_set(v___f_2881_, 2, v___x_2880_);
v_sz_2882_ = lean_array_size(v_as_2876_);
v___x_2883_ = ((size_t)0ULL);
v___x_2884_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2877_, v_as_2876_, v___f_2881_, v_sz_2882_, v___x_2883_, v___x_2880_);
v_fst_2885_ = lean_ctor_get(v___x_2884_, 0);
lean_inc(v_fst_2885_);
lean_dec(v___x_2884_);
if (lean_obj_tag(v_fst_2885_) == 0)
{
return v___x_2878_;
}
else
{
lean_object* v_val_2886_; 
v_val_2886_ = lean_ctor_get(v_fst_2885_, 0);
lean_inc(v_val_2886_);
lean_dec_ref_known(v_fst_2885_, 1);
return v_val_2886_;
}
}
}
static lean_object* _init_l_Array_findSome_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; 
v___x_2889_ = ((lean_object*)(l_Array_findSome_x21___redArg___closed__1));
v___x_2890_ = lean_unsigned_to_nat(14u);
v___x_2891_ = lean_unsigned_to_nat(1286u);
v___x_2892_ = ((lean_object*)(l_Array_findSome_x21___redArg___closed__0));
v___x_2893_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_2894_ = l_mkPanicMessageWithDecl(v___x_2893_, v___x_2892_, v___x_2891_, v___x_2890_, v___x_2889_);
return v___x_2894_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg(lean_object* v_inst_2895_, lean_object* v_f_2896_, lean_object* v_xs_2897_){
_start:
{
lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___f_2904_; size_t v_sz_2905_; size_t v___x_2906_; lean_object* v___x_2907_; lean_object* v_fst_2908_; 
v___x_2901_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2902_ = lean_box(0);
v___x_2903_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2904_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2904_, 0, v_f_2896_);
lean_closure_set(v___f_2904_, 1, v___x_2902_);
lean_closure_set(v___f_2904_, 2, v___x_2903_);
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
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg___boxed(lean_object* v_inst_2911_, lean_object* v_f_2912_, lean_object* v_xs_2913_){
_start:
{
lean_object* v_res_2914_; 
v_res_2914_ = l_Array_findSome_x21___redArg(v_inst_2911_, v_f_2912_, v_xs_2913_);
lean_dec(v_inst_2911_);
return v_res_2914_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21(lean_object* v_00_u03b1_2915_, lean_object* v_00_u03b2_2916_, lean_object* v_inst_2917_, lean_object* v_f_2918_, lean_object* v_xs_2919_){
_start:
{
lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___f_2926_; size_t v_sz_2927_; size_t v___x_2928_; lean_object* v___x_2929_; lean_object* v_fst_2930_; 
v___x_2923_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2924_ = lean_box(0);
v___x_2925_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2926_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2926_, 0, v_f_2918_);
lean_closure_set(v___f_2926_, 1, v___x_2924_);
lean_closure_set(v___f_2926_, 2, v___x_2925_);
v_sz_2927_ = lean_array_size(v_xs_2919_);
v___x_2928_ = ((size_t)0ULL);
v___x_2929_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2923_, v_xs_2919_, v___f_2926_, v_sz_2927_, v___x_2928_, v___x_2925_);
v_fst_2930_ = lean_ctor_get(v___x_2929_, 0);
lean_inc(v_fst_2930_);
lean_dec(v___x_2929_);
if (lean_obj_tag(v_fst_2930_) == 0)
{
goto v___jp_2920_;
}
else
{
lean_object* v_val_2931_; 
v_val_2931_ = lean_ctor_get(v_fst_2930_, 0);
lean_inc(v_val_2931_);
lean_dec_ref_known(v_fst_2930_, 1);
if (lean_obj_tag(v_val_2931_) == 0)
{
goto v___jp_2920_;
}
else
{
lean_object* v_val_2932_; 
v_val_2932_ = lean_ctor_get(v_val_2931_, 0);
lean_inc(v_val_2932_);
lean_dec_ref_known(v_val_2931_, 1);
return v_val_2932_;
}
}
v___jp_2920_:
{
lean_object* v___x_2921_; lean_object* v___x_2922_; 
v___x_2921_ = lean_obj_once(&l_Array_findSome_x21___redArg___closed__2, &l_Array_findSome_x21___redArg___closed__2_once, _init_l_Array_findSome_x21___redArg___closed__2);
v___x_2922_ = l_panic___redArg(v_inst_2917_, v___x_2921_);
return v___x_2922_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___boxed(lean_object* v_00_u03b1_2933_, lean_object* v_00_u03b2_2934_, lean_object* v_inst_2935_, lean_object* v_f_2936_, lean_object* v_xs_2937_){
_start:
{
lean_object* v_res_2938_; 
v_res_2938_ = l_Array_findSome_x21(v_00_u03b1_2933_, v_00_u03b2_2934_, v_inst_2935_, v_f_2936_, v_xs_2937_);
lean_dec(v_inst_2935_);
return v_res_2938_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg___lam__0(lean_object* v_f_2939_, lean_object* v_x_2940_){
_start:
{
lean_object* v___x_2941_; 
v___x_2941_ = lean_apply_1(v_f_2939_, v_x_2940_);
return v___x_2941_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg(lean_object* v_f_2942_, lean_object* v_as_2943_){
_start:
{
lean_object* v___f_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; 
v___f_2944_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2944_, 0, v_f_2942_);
v___x_2945_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2946_ = lean_array_get_size(v_as_2943_);
v___x_2947_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2945_, v___f_2944_, v_as_2943_, v___x_2946_);
return v___x_2947_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f(lean_object* v_00_u03b1_2948_, lean_object* v_00_u03b2_2949_, lean_object* v_f_2950_, lean_object* v_as_2951_){
_start:
{
lean_object* v___f_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; 
v___f_2952_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2952_, 0, v_f_2950_);
v___x_2953_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2954_ = lean_array_get_size(v_as_2951_);
v___x_2955_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2953_, v___f_2952_, v_as_2951_, v___x_2954_);
return v___x_2955_;
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg___lam__0(lean_object* v_p_2956_, lean_object* v_a_2957_){
_start:
{
lean_object* v___x_2958_; uint8_t v___x_2959_; 
lean_inc(v_a_2957_);
v___x_2958_ = lean_apply_1(v_p_2956_, v_a_2957_);
v___x_2959_ = lean_unbox(v___x_2958_);
if (v___x_2959_ == 0)
{
lean_object* v___x_2960_; 
lean_dec(v_a_2957_);
v___x_2960_ = lean_box(0);
return v___x_2960_;
}
else
{
lean_object* v___x_2961_; 
v___x_2961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2961_, 0, v_a_2957_);
return v___x_2961_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg(lean_object* v_p_2962_, lean_object* v_as_2963_){
_start:
{
lean_object* v___f_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; 
v___f_2964_ = lean_alloc_closure((void*)(l_Array_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2964_, 0, v_p_2962_);
v___x_2965_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2966_ = lean_array_get_size(v_as_2963_);
v___x_2967_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2965_, v___f_2964_, v_as_2963_, v___x_2966_);
return v___x_2967_;
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f(lean_object* v_00_u03b1_2968_, lean_object* v_p_2969_, lean_object* v_as_2970_){
_start:
{
lean_object* v___f_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; 
v___f_2971_ = lean_alloc_closure((void*)(l_Array_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2971_, 0, v_p_2969_);
v___x_2972_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2973_ = lean_array_get_size(v_as_2970_);
v___x_2974_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2972_, v___f_2971_, v_as_2970_, v___x_2973_);
return v___x_2974_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg(lean_object* v_p_2975_, lean_object* v_as_2976_, lean_object* v_j_2977_){
_start:
{
lean_object* v___x_2978_; uint8_t v___x_2979_; 
v___x_2978_ = lean_array_get_size(v_as_2976_);
v___x_2979_ = lean_nat_dec_lt(v_j_2977_, v___x_2978_);
if (v___x_2979_ == 0)
{
lean_object* v___x_2980_; 
lean_dec(v_j_2977_);
lean_dec_ref(v_p_2975_);
v___x_2980_ = lean_box(0);
return v___x_2980_;
}
else
{
lean_object* v___x_2981_; lean_object* v___x_2982_; uint8_t v___x_2983_; 
v___x_2981_ = lean_array_fget_borrowed(v_as_2976_, v_j_2977_);
lean_inc_ref(v_p_2975_);
lean_inc(v___x_2981_);
v___x_2982_ = lean_apply_1(v_p_2975_, v___x_2981_);
v___x_2983_ = lean_unbox(v___x_2982_);
if (v___x_2983_ == 0)
{
lean_object* v___x_2984_; lean_object* v___x_2985_; 
v___x_2984_ = lean_unsigned_to_nat(1u);
v___x_2985_ = lean_nat_add(v_j_2977_, v___x_2984_);
lean_dec(v_j_2977_);
v_j_2977_ = v___x_2985_;
goto _start;
}
else
{
lean_object* v___x_2987_; 
lean_dec_ref(v_p_2975_);
v___x_2987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2987_, 0, v_j_2977_);
return v___x_2987_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg___boxed(lean_object* v_p_2988_, lean_object* v_as_2989_, lean_object* v_j_2990_){
_start:
{
lean_object* v_res_2991_; 
v_res_2991_ = l_Array_findIdx_x3f_loop___redArg(v_p_2988_, v_as_2989_, v_j_2990_);
lean_dec_ref(v_as_2989_);
return v_res_2991_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop(lean_object* v_00_u03b1_2992_, lean_object* v_p_2993_, lean_object* v_as_2994_, lean_object* v_j_2995_){
_start:
{
lean_object* v___x_2996_; 
v___x_2996_ = l_Array_findIdx_x3f_loop___redArg(v_p_2993_, v_as_2994_, v_j_2995_);
return v___x_2996_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___boxed(lean_object* v_00_u03b1_2997_, lean_object* v_p_2998_, lean_object* v_as_2999_, lean_object* v_j_3000_){
_start:
{
lean_object* v_res_3001_; 
v_res_3001_ = l_Array_findIdx_x3f_loop(v_00_u03b1_2997_, v_p_2998_, v_as_2999_, v_j_3000_);
lean_dec_ref(v_as_2999_);
return v_res_3001_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg(lean_object* v_p_3002_, lean_object* v_as_3003_){
_start:
{
lean_object* v___x_3004_; lean_object* v___x_3005_; 
v___x_3004_ = lean_unsigned_to_nat(0u);
v___x_3005_ = l_Array_findIdx_x3f_loop___redArg(v_p_3002_, v_as_3003_, v___x_3004_);
return v___x_3005_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg___boxed(lean_object* v_p_3006_, lean_object* v_as_3007_){
_start:
{
lean_object* v_res_3008_; 
v_res_3008_ = l_Array_findIdx_x3f___redArg(v_p_3006_, v_as_3007_);
lean_dec_ref(v_as_3007_);
return v_res_3008_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f(lean_object* v_00_u03b1_3009_, lean_object* v_p_3010_, lean_object* v_as_3011_){
_start:
{
lean_object* v___x_3012_; lean_object* v___x_3013_; 
v___x_3012_ = lean_unsigned_to_nat(0u);
v___x_3013_ = l_Array_findIdx_x3f_loop___redArg(v_p_3010_, v_as_3011_, v___x_3012_);
return v___x_3013_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___boxed(lean_object* v_00_u03b1_3014_, lean_object* v_p_3015_, lean_object* v_as_3016_){
_start:
{
lean_object* v_res_3017_; 
v_res_3017_ = l_Array_findIdx_x3f(v_00_u03b1_3014_, v_p_3015_, v_as_3016_);
lean_dec_ref(v_as_3016_);
return v_res_3017_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(lean_object* v_p_3018_, lean_object* v_as_3019_, lean_object* v_j_3020_){
_start:
{
lean_object* v___x_3021_; uint8_t v___x_3022_; 
v___x_3021_ = lean_array_get_size(v_as_3019_);
v___x_3022_ = lean_nat_dec_lt(v_j_3020_, v___x_3021_);
if (v___x_3022_ == 0)
{
lean_object* v___x_3023_; 
lean_dec(v_j_3020_);
lean_dec_ref(v_p_3018_);
v___x_3023_ = lean_box(0);
return v___x_3023_;
}
else
{
lean_object* v___x_3024_; lean_object* v___x_3025_; uint8_t v___x_3026_; 
v___x_3024_ = lean_array_fget_borrowed(v_as_3019_, v_j_3020_);
lean_inc_ref(v_p_3018_);
lean_inc(v___x_3024_);
v___x_3025_ = lean_apply_1(v_p_3018_, v___x_3024_);
v___x_3026_ = lean_unbox(v___x_3025_);
if (v___x_3026_ == 0)
{
lean_object* v___x_3027_; lean_object* v___x_3028_; 
v___x_3027_ = lean_unsigned_to_nat(1u);
v___x_3028_ = lean_nat_add(v_j_3020_, v___x_3027_);
lean_dec(v_j_3020_);
v_j_3020_ = v___x_3028_;
goto _start;
}
else
{
lean_object* v___x_3030_; 
lean_dec_ref(v_p_3018_);
v___x_3030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3030_, 0, v_j_3020_);
return v___x_3030_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg___boxed(lean_object* v_p_3031_, lean_object* v_as_3032_, lean_object* v_j_3033_){
_start:
{
lean_object* v_res_3034_; 
v_res_3034_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3031_, v_as_3032_, v_j_3033_);
lean_dec_ref(v_as_3032_);
return v_res_3034_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_object* v_00_u03b1_3035_, lean_object* v_p_3036_, lean_object* v_as_3037_, lean_object* v_j_3038_){
_start:
{
lean_object* v___x_3039_; 
v___x_3039_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3036_, v_as_3037_, v_j_3038_);
return v___x_3039_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___boxed(lean_object* v_00_u03b1_3040_, lean_object* v_p_3041_, lean_object* v_as_3042_, lean_object* v_j_3043_){
_start:
{
lean_object* v_res_3044_; 
v_res_3044_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(v_00_u03b1_3040_, v_p_3041_, v_as_3042_, v_j_3043_);
lean_dec_ref(v_as_3042_);
return v_res_3044_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg(lean_object* v_p_3045_, lean_object* v_as_3046_){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; 
v___x_3047_ = lean_unsigned_to_nat(0u);
v___x_3048_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3045_, v_as_3046_, v___x_3047_);
return v___x_3048_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg___boxed(lean_object* v_p_3049_, lean_object* v_as_3050_){
_start:
{
lean_object* v_res_3051_; 
v_res_3051_ = l_Array_findFinIdx_x3f___redArg(v_p_3049_, v_as_3050_);
lean_dec_ref(v_as_3050_);
return v_res_3051_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f(lean_object* v_00_u03b1_3052_, lean_object* v_p_3053_, lean_object* v_as_3054_){
_start:
{
lean_object* v___x_3055_; lean_object* v___x_3056_; 
v___x_3055_ = lean_unsigned_to_nat(0u);
v___x_3056_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3053_, v_as_3054_, v___x_3055_);
return v___x_3056_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___boxed(lean_object* v_00_u03b1_3057_, lean_object* v_p_3058_, lean_object* v_as_3059_){
_start:
{
lean_object* v_res_3060_; 
v_res_3060_ = l_Array_findFinIdx_x3f(v_00_u03b1_3057_, v_p_3058_, v_as_3059_);
lean_dec_ref(v_as_3059_);
return v_res_3060_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___redArg(lean_object* v_p_3061_, lean_object* v_as_3062_){
_start:
{
lean_object* v___x_3063_; lean_object* v___x_3064_; 
v___x_3063_ = lean_unsigned_to_nat(0u);
v___x_3064_ = l_Array_findIdx_x3f_loop___redArg(v_p_3061_, v_as_3062_, v___x_3063_);
if (lean_obj_tag(v___x_3064_) == 0)
{
lean_object* v___x_3065_; 
v___x_3065_ = lean_array_get_size(v_as_3062_);
return v___x_3065_;
}
else
{
lean_object* v_val_3066_; 
v_val_3066_ = lean_ctor_get(v___x_3064_, 0);
lean_inc(v_val_3066_);
lean_dec_ref_known(v___x_3064_, 1);
return v_val_3066_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___redArg___boxed(lean_object* v_p_3067_, lean_object* v_as_3068_){
_start:
{
lean_object* v_res_3069_; 
v_res_3069_ = l_Array_findIdx___redArg(v_p_3067_, v_as_3068_);
lean_dec_ref(v_as_3068_);
return v_res_3069_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx(lean_object* v_00_u03b1_3070_, lean_object* v_p_3071_, lean_object* v_as_3072_){
_start:
{
lean_object* v___x_3073_; lean_object* v___x_3074_; 
v___x_3073_ = lean_unsigned_to_nat(0u);
v___x_3074_ = l_Array_findIdx_x3f_loop___redArg(v_p_3071_, v_as_3072_, v___x_3073_);
if (lean_obj_tag(v___x_3074_) == 0)
{
lean_object* v___x_3075_; 
v___x_3075_ = lean_array_get_size(v_as_3072_);
return v___x_3075_;
}
else
{
lean_object* v_val_3076_; 
v_val_3076_ = lean_ctor_get(v___x_3074_, 0);
lean_inc(v_val_3076_);
lean_dec_ref_known(v___x_3074_, 1);
return v_val_3076_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___boxed(lean_object* v_00_u03b1_3077_, lean_object* v_p_3078_, lean_object* v_as_3079_){
_start:
{
lean_object* v_res_3080_; 
v_res_3080_ = l_Array_findIdx(v_00_u03b1_3077_, v_p_3078_, v_as_3079_);
lean_dec_ref(v_as_3079_);
return v_res_3080_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg(lean_object* v_inst_3081_, lean_object* v_xs_3082_, lean_object* v_v_3083_, lean_object* v_i_3084_){
_start:
{
lean_object* v___x_3085_; uint8_t v___x_3086_; 
v___x_3085_ = lean_array_get_size(v_xs_3082_);
v___x_3086_ = lean_nat_dec_lt(v_i_3084_, v___x_3085_);
if (v___x_3086_ == 0)
{
lean_object* v___x_3087_; 
lean_dec(v_i_3084_);
lean_dec(v_v_3083_);
lean_dec_ref(v_inst_3081_);
v___x_3087_ = lean_box(0);
return v___x_3087_;
}
else
{
lean_object* v___x_3088_; lean_object* v___x_3089_; uint8_t v___x_3090_; 
v___x_3088_ = lean_array_fget_borrowed(v_xs_3082_, v_i_3084_);
lean_inc_ref(v_inst_3081_);
lean_inc(v_v_3083_);
lean_inc(v___x_3088_);
v___x_3089_ = lean_apply_2(v_inst_3081_, v___x_3088_, v_v_3083_);
v___x_3090_ = lean_unbox(v___x_3089_);
if (v___x_3090_ == 0)
{
lean_object* v___x_3091_; lean_object* v___x_3092_; 
v___x_3091_ = lean_unsigned_to_nat(1u);
v___x_3092_ = lean_nat_add(v_i_3084_, v___x_3091_);
lean_dec(v_i_3084_);
v_i_3084_ = v___x_3092_;
goto _start;
}
else
{
lean_object* v___x_3094_; 
lean_dec(v_v_3083_);
lean_dec_ref(v_inst_3081_);
v___x_3094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3094_, 0, v_i_3084_);
return v___x_3094_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg___boxed(lean_object* v_inst_3095_, lean_object* v_xs_3096_, lean_object* v_v_3097_, lean_object* v_i_3098_){
_start:
{
lean_object* v_res_3099_; 
v_res_3099_ = l_Array_idxOfAux___redArg(v_inst_3095_, v_xs_3096_, v_v_3097_, v_i_3098_);
lean_dec_ref(v_xs_3096_);
return v_res_3099_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux(lean_object* v_00_u03b1_3100_, lean_object* v_inst_3101_, lean_object* v_xs_3102_, lean_object* v_v_3103_, lean_object* v_i_3104_){
_start:
{
lean_object* v___x_3105_; 
v___x_3105_ = l_Array_idxOfAux___redArg(v_inst_3101_, v_xs_3102_, v_v_3103_, v_i_3104_);
return v___x_3105_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___boxed(lean_object* v_00_u03b1_3106_, lean_object* v_inst_3107_, lean_object* v_xs_3108_, lean_object* v_v_3109_, lean_object* v_i_3110_){
_start:
{
lean_object* v_res_3111_; 
v_res_3111_ = l_Array_idxOfAux(v_00_u03b1_3106_, v_inst_3107_, v_xs_3108_, v_v_3109_, v_i_3110_);
lean_dec_ref(v_xs_3108_);
return v_res_3111_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg(lean_object* v_inst_3112_, lean_object* v_xs_3113_, lean_object* v_v_3114_){
_start:
{
lean_object* v___x_3115_; lean_object* v___x_3116_; 
v___x_3115_ = lean_unsigned_to_nat(0u);
v___x_3116_ = l_Array_idxOfAux___redArg(v_inst_3112_, v_xs_3113_, v_v_3114_, v___x_3115_);
return v___x_3116_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg___boxed(lean_object* v_inst_3117_, lean_object* v_xs_3118_, lean_object* v_v_3119_){
_start:
{
lean_object* v_res_3120_; 
v_res_3120_ = l_Array_finIdxOf_x3f___redArg(v_inst_3117_, v_xs_3118_, v_v_3119_);
lean_dec_ref(v_xs_3118_);
return v_res_3120_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f(lean_object* v_00_u03b1_3121_, lean_object* v_inst_3122_, lean_object* v_xs_3123_, lean_object* v_v_3124_){
_start:
{
lean_object* v___x_3125_; 
v___x_3125_ = l_Array_finIdxOf_x3f___redArg(v_inst_3122_, v_xs_3123_, v_v_3124_);
return v___x_3125_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___boxed(lean_object* v_00_u03b1_3126_, lean_object* v_inst_3127_, lean_object* v_xs_3128_, lean_object* v_v_3129_){
_start:
{
lean_object* v_res_3130_; 
v_res_3130_ = l_Array_finIdxOf_x3f(v_00_u03b1_3126_, v_inst_3127_, v_xs_3128_, v_v_3129_);
lean_dec_ref(v_xs_3128_);
return v_res_3130_;
}
}
LEAN_EXPORT uint8_t l_Array_idxOf___redArg___lam__0(lean_object* v_inst_3131_, lean_object* v_a_3132_, lean_object* v_x_3133_){
_start:
{
lean_object* v___x_3134_; uint8_t v___x_3135_; 
v___x_3134_ = lean_apply_2(v_inst_3131_, v_x_3133_, v_a_3132_);
v___x_3135_ = lean_unbox(v___x_3134_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___lam__0___boxed(lean_object* v_inst_3136_, lean_object* v_a_3137_, lean_object* v_x_3138_){
_start:
{
uint8_t v_res_3139_; lean_object* v_r_3140_; 
v_res_3139_ = l_Array_idxOf___redArg___lam__0(v_inst_3136_, v_a_3137_, v_x_3138_);
v_r_3140_ = lean_box(v_res_3139_);
return v_r_3140_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg(lean_object* v_inst_3141_, lean_object* v_a_3142_, lean_object* v_as_3143_){
_start:
{
lean_object* v___f_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; 
v___f_3144_ = lean_alloc_closure((void*)(l_Array_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3144_, 0, v_inst_3141_);
lean_closure_set(v___f_3144_, 1, v_a_3142_);
v___x_3145_ = lean_unsigned_to_nat(0u);
v___x_3146_ = l_Array_findIdx_x3f_loop___redArg(v___f_3144_, v_as_3143_, v___x_3145_);
if (lean_obj_tag(v___x_3146_) == 0)
{
lean_object* v___x_3147_; 
v___x_3147_ = lean_array_get_size(v_as_3143_);
return v___x_3147_;
}
else
{
lean_object* v_val_3148_; 
v_val_3148_ = lean_ctor_get(v___x_3146_, 0);
lean_inc(v_val_3148_);
lean_dec_ref_known(v___x_3146_, 1);
return v_val_3148_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___boxed(lean_object* v_inst_3149_, lean_object* v_a_3150_, lean_object* v_as_3151_){
_start:
{
lean_object* v_res_3152_; 
v_res_3152_ = l_Array_idxOf___redArg(v_inst_3149_, v_a_3150_, v_as_3151_);
lean_dec_ref(v_as_3151_);
return v_res_3152_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf(lean_object* v_00_u03b1_3153_, lean_object* v_inst_3154_, lean_object* v_a_3155_, lean_object* v_as_3156_){
_start:
{
lean_object* v___x_3157_; 
v___x_3157_ = l_Array_idxOf___redArg(v_inst_3154_, v_a_3155_, v_as_3156_);
return v___x_3157_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___boxed(lean_object* v_00_u03b1_3158_, lean_object* v_inst_3159_, lean_object* v_a_3160_, lean_object* v_as_3161_){
_start:
{
lean_object* v_res_3162_; 
v_res_3162_ = l_Array_idxOf(v_00_u03b1_3158_, v_inst_3159_, v_a_3160_, v_as_3161_);
lean_dec_ref(v_as_3161_);
return v_res_3162_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg(lean_object* v_inst_3163_, lean_object* v_xs_3164_, lean_object* v_v_3165_){
_start:
{
lean_object* v___x_3166_; 
v___x_3166_ = l_Array_finIdxOf_x3f___redArg(v_inst_3163_, v_xs_3164_, v_v_3165_);
if (lean_obj_tag(v___x_3166_) == 0)
{
lean_object* v___x_3167_; 
v___x_3167_ = lean_box(0);
return v___x_3167_;
}
else
{
lean_object* v_val_3168_; lean_object* v___x_3170_; uint8_t v_isShared_3171_; uint8_t v_isSharedCheck_3175_; 
v_val_3168_ = lean_ctor_get(v___x_3166_, 0);
v_isSharedCheck_3175_ = !lean_is_exclusive(v___x_3166_);
if (v_isSharedCheck_3175_ == 0)
{
v___x_3170_ = v___x_3166_;
v_isShared_3171_ = v_isSharedCheck_3175_;
goto v_resetjp_3169_;
}
else
{
lean_inc(v_val_3168_);
lean_dec(v___x_3166_);
v___x_3170_ = lean_box(0);
v_isShared_3171_ = v_isSharedCheck_3175_;
goto v_resetjp_3169_;
}
v_resetjp_3169_:
{
lean_object* v___x_3173_; 
if (v_isShared_3171_ == 0)
{
v___x_3173_ = v___x_3170_;
goto v_reusejp_3172_;
}
else
{
lean_object* v_reuseFailAlloc_3174_; 
v_reuseFailAlloc_3174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3174_, 0, v_val_3168_);
v___x_3173_ = v_reuseFailAlloc_3174_;
goto v_reusejp_3172_;
}
v_reusejp_3172_:
{
return v___x_3173_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg___boxed(lean_object* v_inst_3176_, lean_object* v_xs_3177_, lean_object* v_v_3178_){
_start:
{
lean_object* v_res_3179_; 
v_res_3179_ = l_Array_idxOf_x3f___redArg(v_inst_3176_, v_xs_3177_, v_v_3178_);
lean_dec_ref(v_xs_3177_);
return v_res_3179_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f(lean_object* v_00_u03b1_3180_, lean_object* v_inst_3181_, lean_object* v_xs_3182_, lean_object* v_v_3183_){
_start:
{
lean_object* v___x_3184_; 
v___x_3184_ = l_Array_idxOf_x3f___redArg(v_inst_3181_, v_xs_3182_, v_v_3183_);
return v___x_3184_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___boxed(lean_object* v_00_u03b1_3185_, lean_object* v_inst_3186_, lean_object* v_xs_3187_, lean_object* v_v_3188_){
_start:
{
lean_object* v_res_3189_; 
v_res_3189_ = l_Array_idxOf_x3f(v_00_u03b1_3185_, v_inst_3186_, v_xs_3187_, v_v_3188_);
lean_dec_ref(v_xs_3187_);
return v_res_3189_;
}
}
LEAN_EXPORT uint8_t l_Array_any___redArg___lam__0(lean_object* v_p_3190_, lean_object* v_x_3191_){
_start:
{
lean_object* v___x_3192_; uint8_t v___x_3193_; 
v___x_3192_ = lean_apply_1(v_p_3190_, v_x_3191_);
v___x_3193_ = lean_unbox(v___x_3192_);
return v___x_3193_;
}
}
LEAN_EXPORT lean_object* l_Array_any___redArg___lam__0___boxed(lean_object* v_p_3194_, lean_object* v_x_3195_){
_start:
{
uint8_t v_res_3196_; lean_object* v_r_3197_; 
v_res_3196_ = l_Array_any___redArg___lam__0(v_p_3194_, v_x_3195_);
v_r_3197_ = lean_box(v_res_3196_);
return v_r_3197_;
}
}
LEAN_EXPORT uint8_t l_Array_any___redArg(lean_object* v_as_3198_, lean_object* v_p_3199_, lean_object* v_start_3200_, lean_object* v_stop_3201_){
_start:
{
lean_object* v___x_3202_; uint8_t v___x_3203_; 
v___x_3202_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3203_ = lean_nat_dec_lt(v_start_3200_, v_stop_3201_);
if (v___x_3203_ == 0)
{
lean_dec(v_stop_3201_);
lean_dec_ref(v_p_3199_);
lean_dec_ref(v_as_3198_);
return v___x_3203_;
}
else
{
lean_object* v___f_3204_; lean_object* v___y_3206_; lean_object* v___x_3212_; uint8_t v___x_3213_; 
v___f_3204_ = lean_alloc_closure((void*)(l_Array_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3204_, 0, v_p_3199_);
v___x_3212_ = lean_array_get_size(v_as_3198_);
v___x_3213_ = lean_nat_dec_le(v_stop_3201_, v___x_3212_);
if (v___x_3213_ == 0)
{
lean_dec(v_stop_3201_);
v___y_3206_ = v___x_3212_;
goto v___jp_3205_;
}
else
{
v___y_3206_ = v_stop_3201_;
goto v___jp_3205_;
}
v___jp_3205_:
{
uint8_t v___x_3207_; 
v___x_3207_ = lean_nat_dec_lt(v_start_3200_, v___y_3206_);
if (v___x_3207_ == 0)
{
lean_dec(v___y_3206_);
lean_dec_ref(v___f_3204_);
lean_dec_ref(v_as_3198_);
return v___x_3207_;
}
else
{
size_t v___x_3208_; size_t v___x_3209_; lean_object* v___x_3210_; uint8_t v___x_3211_; 
v___x_3208_ = lean_usize_of_nat(v_start_3200_);
v___x_3209_ = lean_usize_of_nat(v___y_3206_);
lean_dec(v___y_3206_);
v___x_3210_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3202_, v___f_3204_, v_as_3198_, v___x_3208_, v___x_3209_);
v___x_3211_ = lean_unbox(v___x_3210_);
lean_dec(v___x_3210_);
return v___x_3211_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_any___redArg___boxed(lean_object* v_as_3214_, lean_object* v_p_3215_, lean_object* v_start_3216_, lean_object* v_stop_3217_){
_start:
{
uint8_t v_res_3218_; lean_object* v_r_3219_; 
v_res_3218_ = l_Array_any___redArg(v_as_3214_, v_p_3215_, v_start_3216_, v_stop_3217_);
lean_dec(v_start_3216_);
v_r_3219_ = lean_box(v_res_3218_);
return v_r_3219_;
}
}
LEAN_EXPORT uint8_t l_Array_any(lean_object* v_00_u03b1_3220_, lean_object* v_as_3221_, lean_object* v_p_3222_, lean_object* v_start_3223_, lean_object* v_stop_3224_){
_start:
{
lean_object* v___x_3225_; uint8_t v___x_3226_; 
v___x_3225_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3226_ = lean_nat_dec_lt(v_start_3223_, v_stop_3224_);
if (v___x_3226_ == 0)
{
lean_dec(v_stop_3224_);
lean_dec_ref(v_p_3222_);
lean_dec_ref(v_as_3221_);
return v___x_3226_;
}
else
{
lean_object* v___f_3227_; lean_object* v___y_3229_; lean_object* v___x_3235_; uint8_t v___x_3236_; 
v___f_3227_ = lean_alloc_closure((void*)(l_Array_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3227_, 0, v_p_3222_);
v___x_3235_ = lean_array_get_size(v_as_3221_);
v___x_3236_ = lean_nat_dec_le(v_stop_3224_, v___x_3235_);
if (v___x_3236_ == 0)
{
lean_dec(v_stop_3224_);
v___y_3229_ = v___x_3235_;
goto v___jp_3228_;
}
else
{
v___y_3229_ = v_stop_3224_;
goto v___jp_3228_;
}
v___jp_3228_:
{
uint8_t v___x_3230_; 
v___x_3230_ = lean_nat_dec_lt(v_start_3223_, v___y_3229_);
if (v___x_3230_ == 0)
{
lean_dec(v___y_3229_);
lean_dec_ref(v___f_3227_);
lean_dec_ref(v_as_3221_);
return v___x_3230_;
}
else
{
size_t v___x_3231_; size_t v___x_3232_; lean_object* v___x_3233_; uint8_t v___x_3234_; 
v___x_3231_ = lean_usize_of_nat(v_start_3223_);
v___x_3232_ = lean_usize_of_nat(v___y_3229_);
lean_dec(v___y_3229_);
v___x_3233_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3225_, v___f_3227_, v_as_3221_, v___x_3231_, v___x_3232_);
v___x_3234_ = lean_unbox(v___x_3233_);
lean_dec(v___x_3233_);
return v___x_3234_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_any___boxed(lean_object* v_00_u03b1_3237_, lean_object* v_as_3238_, lean_object* v_p_3239_, lean_object* v_start_3240_, lean_object* v_stop_3241_){
_start:
{
uint8_t v_res_3242_; lean_object* v_r_3243_; 
v_res_3242_ = l_Array_any(v_00_u03b1_3237_, v_as_3238_, v_p_3239_, v_start_3240_, v_stop_3241_);
lean_dec(v_start_3240_);
v_r_3243_ = lean_box(v_res_3242_);
return v_r_3243_;
}
}
LEAN_EXPORT uint8_t l_Array_all___redArg___lam__0(lean_object* v_p_3244_, uint8_t v___x_3245_, lean_object* v_v_3246_){
_start:
{
lean_object* v___x_3247_; uint8_t v___x_3248_; 
v___x_3247_ = lean_apply_1(v_p_3244_, v_v_3246_);
v___x_3248_ = lean_unbox(v___x_3247_);
if (v___x_3248_ == 0)
{
return v___x_3245_;
}
else
{
uint8_t v___x_3249_; 
v___x_3249_ = 0;
return v___x_3249_;
}
}
}
LEAN_EXPORT lean_object* l_Array_all___redArg___lam__0___boxed(lean_object* v_p_3250_, lean_object* v___x_3251_, lean_object* v_v_3252_){
_start:
{
uint8_t v___x_335__boxed_3253_; uint8_t v_res_3254_; lean_object* v_r_3255_; 
v___x_335__boxed_3253_ = lean_unbox(v___x_3251_);
v_res_3254_ = l_Array_all___redArg___lam__0(v_p_3250_, v___x_335__boxed_3253_, v_v_3252_);
v_r_3255_ = lean_box(v_res_3254_);
return v_r_3255_;
}
}
LEAN_EXPORT uint8_t l_Array_all___redArg(lean_object* v_as_3256_, lean_object* v_p_3257_, lean_object* v_start_3258_, lean_object* v_stop_3259_){
_start:
{
lean_object* v___x_3260_; uint8_t v___x_3261_; 
v___x_3260_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3261_ = lean_nat_dec_lt(v_start_3258_, v_stop_3259_);
if (v___x_3261_ == 0)
{
uint8_t v___x_3262_; 
lean_dec(v_stop_3259_);
lean_dec_ref(v_p_3257_);
lean_dec_ref(v_as_3256_);
v___x_3262_ = 1;
return v___x_3262_;
}
else
{
lean_object* v___x_3263_; lean_object* v___f_3264_; lean_object* v___y_3266_; lean_object* v___x_3273_; uint8_t v___x_3274_; 
v___x_3263_ = lean_box(v___x_3261_);
v___f_3264_ = lean_alloc_closure((void*)(l_Array_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3264_, 0, v_p_3257_);
lean_closure_set(v___f_3264_, 1, v___x_3263_);
v___x_3273_ = lean_array_get_size(v_as_3256_);
v___x_3274_ = lean_nat_dec_le(v_stop_3259_, v___x_3273_);
if (v___x_3274_ == 0)
{
lean_dec(v_stop_3259_);
v___y_3266_ = v___x_3273_;
goto v___jp_3265_;
}
else
{
v___y_3266_ = v_stop_3259_;
goto v___jp_3265_;
}
v___jp_3265_:
{
uint8_t v___x_3267_; 
v___x_3267_ = lean_nat_dec_lt(v_start_3258_, v___y_3266_);
if (v___x_3267_ == 0)
{
lean_dec(v___y_3266_);
lean_dec_ref(v___f_3264_);
lean_dec_ref(v_as_3256_);
return v___x_3261_;
}
else
{
size_t v___x_3268_; size_t v___x_3269_; lean_object* v___x_3270_; uint8_t v___x_3271_; 
v___x_3268_ = lean_usize_of_nat(v_start_3258_);
v___x_3269_ = lean_usize_of_nat(v___y_3266_);
lean_dec(v___y_3266_);
v___x_3270_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3260_, v___f_3264_, v_as_3256_, v___x_3268_, v___x_3269_);
v___x_3271_ = lean_unbox(v___x_3270_);
lean_dec(v___x_3270_);
if (v___x_3271_ == 0)
{
return v___x_3267_;
}
else
{
uint8_t v___x_3272_; 
v___x_3272_ = 0;
return v___x_3272_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_all___redArg___boxed(lean_object* v_as_3275_, lean_object* v_p_3276_, lean_object* v_start_3277_, lean_object* v_stop_3278_){
_start:
{
uint8_t v_res_3279_; lean_object* v_r_3280_; 
v_res_3279_ = l_Array_all___redArg(v_as_3275_, v_p_3276_, v_start_3277_, v_stop_3278_);
lean_dec(v_start_3277_);
v_r_3280_ = lean_box(v_res_3279_);
return v_r_3280_;
}
}
LEAN_EXPORT uint8_t l_Array_all(lean_object* v_00_u03b1_3281_, lean_object* v_as_3282_, lean_object* v_p_3283_, lean_object* v_start_3284_, lean_object* v_stop_3285_){
_start:
{
lean_object* v___x_3286_; uint8_t v___x_3287_; 
v___x_3286_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3287_ = lean_nat_dec_lt(v_start_3284_, v_stop_3285_);
if (v___x_3287_ == 0)
{
uint8_t v___x_3288_; 
lean_dec(v_stop_3285_);
lean_dec_ref(v_p_3283_);
lean_dec_ref(v_as_3282_);
v___x_3288_ = 1;
return v___x_3288_;
}
else
{
lean_object* v___x_3289_; lean_object* v___f_3290_; lean_object* v___y_3292_; lean_object* v___x_3299_; uint8_t v___x_3300_; 
v___x_3289_ = lean_box(v___x_3287_);
v___f_3290_ = lean_alloc_closure((void*)(l_Array_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3290_, 0, v_p_3283_);
lean_closure_set(v___f_3290_, 1, v___x_3289_);
v___x_3299_ = lean_array_get_size(v_as_3282_);
v___x_3300_ = lean_nat_dec_le(v_stop_3285_, v___x_3299_);
if (v___x_3300_ == 0)
{
lean_dec(v_stop_3285_);
v___y_3292_ = v___x_3299_;
goto v___jp_3291_;
}
else
{
v___y_3292_ = v_stop_3285_;
goto v___jp_3291_;
}
v___jp_3291_:
{
uint8_t v___x_3293_; 
v___x_3293_ = lean_nat_dec_lt(v_start_3284_, v___y_3292_);
if (v___x_3293_ == 0)
{
lean_dec(v___y_3292_);
lean_dec_ref(v___f_3290_);
lean_dec_ref(v_as_3282_);
return v___x_3287_;
}
else
{
size_t v___x_3294_; size_t v___x_3295_; lean_object* v___x_3296_; uint8_t v___x_3297_; 
v___x_3294_ = lean_usize_of_nat(v_start_3284_);
v___x_3295_ = lean_usize_of_nat(v___y_3292_);
lean_dec(v___y_3292_);
v___x_3296_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3286_, v___f_3290_, v_as_3282_, v___x_3294_, v___x_3295_);
v___x_3297_ = lean_unbox(v___x_3296_);
lean_dec(v___x_3296_);
if (v___x_3297_ == 0)
{
return v___x_3293_;
}
else
{
uint8_t v___x_3298_; 
v___x_3298_ = 0;
return v___x_3298_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_all___boxed(lean_object* v_00_u03b1_3301_, lean_object* v_as_3302_, lean_object* v_p_3303_, lean_object* v_start_3304_, lean_object* v_stop_3305_){
_start:
{
uint8_t v_res_3306_; lean_object* v_r_3307_; 
v_res_3306_ = l_Array_all(v_00_u03b1_3301_, v_as_3302_, v_p_3303_, v_start_3304_, v_stop_3305_);
lean_dec(v_start_3304_);
v_r_3307_ = lean_box(v_res_3306_);
return v_r_3307_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___redArg___lam__0(lean_object* v_inst_3308_, lean_object* v_a_3309_, lean_object* v_x_3310_){
_start:
{
lean_object* v___x_3311_; uint8_t v___x_3312_; 
v___x_3311_ = lean_apply_2(v_inst_3308_, v_a_3309_, v_x_3310_);
v___x_3312_ = lean_unbox(v___x_3311_);
return v___x_3312_;
}
}
LEAN_EXPORT lean_object* l_Array_contains___redArg___lam__0___boxed(lean_object* v_inst_3313_, lean_object* v_a_3314_, lean_object* v_x_3315_){
_start:
{
uint8_t v_res_3316_; lean_object* v_r_3317_; 
v_res_3316_ = l_Array_contains___redArg___lam__0(v_inst_3313_, v_a_3314_, v_x_3315_);
v_r_3317_ = lean_box(v_res_3316_);
return v_r_3317_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___redArg(lean_object* v_inst_3318_, lean_object* v_as_3319_, lean_object* v_a_3320_){
_start:
{
lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; uint8_t v___x_3324_; 
v___x_3321_ = lean_unsigned_to_nat(0u);
v___x_3322_ = lean_array_get_size(v_as_3319_);
v___x_3323_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3324_ = lean_nat_dec_lt(v___x_3321_, v___x_3322_);
if (v___x_3324_ == 0)
{
lean_dec(v_a_3320_);
lean_dec_ref(v_as_3319_);
lean_dec_ref(v_inst_3318_);
return v___x_3324_;
}
else
{
if (v___x_3324_ == 0)
{
lean_dec(v_a_3320_);
lean_dec_ref(v_as_3319_);
lean_dec_ref(v_inst_3318_);
return v___x_3324_;
}
else
{
lean_object* v___f_3325_; size_t v___x_3326_; size_t v___x_3327_; lean_object* v___x_3328_; uint8_t v___x_3329_; 
v___f_3325_ = lean_alloc_closure((void*)(l_Array_contains___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3325_, 0, v_inst_3318_);
lean_closure_set(v___f_3325_, 1, v_a_3320_);
v___x_3326_ = ((size_t)0ULL);
v___x_3327_ = lean_usize_of_nat(v___x_3322_);
v___x_3328_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3323_, v___f_3325_, v_as_3319_, v___x_3326_, v___x_3327_);
v___x_3329_ = lean_unbox(v___x_3328_);
lean_dec(v___x_3328_);
return v___x_3329_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___redArg___boxed(lean_object* v_inst_3330_, lean_object* v_as_3331_, lean_object* v_a_3332_){
_start:
{
uint8_t v_res_3333_; lean_object* v_r_3334_; 
v_res_3333_ = l_Array_contains___redArg(v_inst_3330_, v_as_3331_, v_a_3332_);
v_r_3334_ = lean_box(v_res_3333_);
return v_r_3334_;
}
}
LEAN_EXPORT uint8_t l_Array_contains(lean_object* v_00_u03b1_3335_, lean_object* v_inst_3336_, lean_object* v_as_3337_, lean_object* v_a_3338_){
_start:
{
uint8_t v___x_3339_; 
v___x_3339_ = l_Array_contains___redArg(v_inst_3336_, v_as_3337_, v_a_3338_);
return v___x_3339_;
}
}
LEAN_EXPORT lean_object* l_Array_contains___boxed(lean_object* v_00_u03b1_3340_, lean_object* v_inst_3341_, lean_object* v_as_3342_, lean_object* v_a_3343_){
_start:
{
uint8_t v_res_3344_; lean_object* v_r_3345_; 
v_res_3344_ = l_Array_contains(v_00_u03b1_3340_, v_inst_3341_, v_as_3342_, v_a_3343_);
v_r_3345_ = lean_box(v_res_3344_);
return v_r_3345_;
}
}
LEAN_EXPORT uint8_t l_Array_elem___redArg(lean_object* v_inst_3346_, lean_object* v_a_3347_, lean_object* v_as_3348_){
_start:
{
uint8_t v___x_3349_; 
v___x_3349_ = l_Array_contains___redArg(v_inst_3346_, v_as_3348_, v_a_3347_);
return v___x_3349_;
}
}
LEAN_EXPORT lean_object* l_Array_elem___redArg___boxed(lean_object* v_inst_3350_, lean_object* v_a_3351_, lean_object* v_as_3352_){
_start:
{
uint8_t v_res_3353_; lean_object* v_r_3354_; 
v_res_3353_ = l_Array_elem___redArg(v_inst_3350_, v_a_3351_, v_as_3352_);
v_r_3354_ = lean_box(v_res_3353_);
return v_r_3354_;
}
}
LEAN_EXPORT uint8_t l_Array_elem(lean_object* v_00_u03b1_3355_, lean_object* v_inst_3356_, lean_object* v_a_3357_, lean_object* v_as_3358_){
_start:
{
uint8_t v___x_3359_; 
v___x_3359_ = l_Array_contains___redArg(v_inst_3356_, v_as_3358_, v_a_3357_);
return v___x_3359_;
}
}
LEAN_EXPORT lean_object* l_Array_elem___boxed(lean_object* v_00_u03b1_3360_, lean_object* v_inst_3361_, lean_object* v_a_3362_, lean_object* v_as_3363_){
_start:
{
uint8_t v_res_3364_; lean_object* v_r_3365_; 
v_res_3364_ = l_Array_elem(v_00_u03b1_3360_, v_inst_3361_, v_a_3362_, v_as_3363_);
v_r_3365_ = lean_box(v_res_3364_);
return v_r_3365_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(lean_object* v_as_3366_, size_t v_i_3367_, size_t v_stop_3368_, lean_object* v_b_3369_){
_start:
{
uint8_t v___x_3370_; 
v___x_3370_ = lean_usize_dec_eq(v_i_3367_, v_stop_3368_);
if (v___x_3370_ == 0)
{
size_t v___x_3371_; size_t v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; 
v___x_3371_ = ((size_t)1ULL);
v___x_3372_ = lean_usize_sub(v_i_3367_, v___x_3371_);
v___x_3373_ = lean_array_uget_borrowed(v_as_3366_, v___x_3372_);
lean_inc(v___x_3373_);
v___x_3374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3374_, 0, v___x_3373_);
lean_ctor_set(v___x_3374_, 1, v_b_3369_);
v_i_3367_ = v___x_3372_;
v_b_3369_ = v___x_3374_;
goto _start;
}
else
{
return v_b_3369_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg___boxed(lean_object* v_as_3376_, lean_object* v_i_3377_, lean_object* v_stop_3378_, lean_object* v_b_3379_){
_start:
{
size_t v_i_boxed_3380_; size_t v_stop_boxed_3381_; lean_object* v_res_3382_; 
v_i_boxed_3380_ = lean_unbox_usize(v_i_3377_);
lean_dec(v_i_3377_);
v_stop_boxed_3381_ = lean_unbox_usize(v_stop_3378_);
lean_dec(v_stop_3378_);
v_res_3382_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3376_, v_i_boxed_3380_, v_stop_boxed_3381_, v_b_3379_);
lean_dec_ref(v_as_3376_);
return v_res_3382_;
}
}
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg(lean_object* v_as_3383_){
_start:
{
lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; uint8_t v___x_3387_; 
v___x_3384_ = lean_box(0);
v___x_3385_ = lean_array_get_size(v_as_3383_);
v___x_3386_ = lean_unsigned_to_nat(0u);
v___x_3387_ = lean_nat_dec_lt(v___x_3386_, v___x_3385_);
if (v___x_3387_ == 0)
{
return v___x_3384_;
}
else
{
size_t v___x_3388_; size_t v___x_3389_; lean_object* v___x_3390_; 
v___x_3388_ = lean_usize_of_nat(v___x_3385_);
v___x_3389_ = ((size_t)0ULL);
v___x_3390_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3383_, v___x_3388_, v___x_3389_, v___x_3384_);
return v___x_3390_;
}
}
}
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg___boxed(lean_object* v_as_3391_){
_start:
{
lean_object* v_res_3392_; 
v_res_3392_ = l_Array_toListImpl___redArg(v_as_3391_);
lean_dec_ref(v_as_3391_);
return v_res_3392_;
}
}
LEAN_EXPORT lean_object* lean_array_to_list_impl(lean_object* v_00_u03b1_3393_, lean_object* v_as_3394_){
_start:
{
lean_object* v___x_3395_; 
v___x_3395_ = l_Array_toListImpl___redArg(v_as_3394_);
lean_dec_ref(v_as_3394_);
return v___x_3395_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0(lean_object* v_00_u03b1_3396_, lean_object* v_as_3397_, size_t v_i_3398_, size_t v_stop_3399_, lean_object* v_b_3400_){
_start:
{
lean_object* v___x_3401_; 
v___x_3401_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3397_, v_i_3398_, v_stop_3399_, v_b_3400_);
return v___x_3401_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___boxed(lean_object* v_00_u03b1_3402_, lean_object* v_as_3403_, lean_object* v_i_3404_, lean_object* v_stop_3405_, lean_object* v_b_3406_){
_start:
{
size_t v_i_boxed_3407_; size_t v_stop_boxed_3408_; lean_object* v_res_3409_; 
v_i_boxed_3407_ = lean_unbox_usize(v_i_3404_);
lean_dec(v_i_3404_);
v_stop_boxed_3408_ = lean_unbox_usize(v_stop_3405_);
lean_dec(v_stop_3405_);
v_res_3409_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0(v_00_u03b1_3402_, v_as_3403_, v_i_boxed_3407_, v_stop_boxed_3408_, v_b_3406_);
lean_dec_ref(v_as_3403_);
return v_res_3409_;
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg___lam__0(lean_object* v_x1_3410_, lean_object* v_x2_3411_){
_start:
{
lean_object* v___x_3412_; 
v___x_3412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3412_, 0, v_x1_3410_);
lean_ctor_set(v___x_3412_, 1, v_x2_3411_);
return v___x_3412_;
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg(lean_object* v_as_3414_, lean_object* v_l_3415_){
_start:
{
lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; uint8_t v___x_3419_; 
v___x_3416_ = lean_array_get_size(v_as_3414_);
v___x_3417_ = lean_unsigned_to_nat(0u);
v___x_3418_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3419_ = lean_nat_dec_lt(v___x_3417_, v___x_3416_);
if (v___x_3419_ == 0)
{
lean_dec_ref(v_as_3414_);
return v_l_3415_;
}
else
{
lean_object* v___f_3420_; size_t v___x_3421_; size_t v___x_3422_; lean_object* v___x_3423_; 
v___f_3420_ = ((lean_object*)(l_Array_toListAppend___redArg___closed__0));
v___x_3421_ = lean_usize_of_nat(v___x_3416_);
v___x_3422_ = ((size_t)0ULL);
v___x_3423_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_3418_, v___f_3420_, v_as_3414_, v___x_3421_, v___x_3422_, v_l_3415_);
return v___x_3423_;
}
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend(lean_object* v_00_u03b1_3424_, lean_object* v_as_3425_, lean_object* v_l_3426_){
_start:
{
lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; uint8_t v___x_3430_; 
v___x_3427_ = lean_array_get_size(v_as_3425_);
v___x_3428_ = lean_unsigned_to_nat(0u);
v___x_3429_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3430_ = lean_nat_dec_lt(v___x_3428_, v___x_3427_);
if (v___x_3430_ == 0)
{
lean_dec_ref(v_as_3425_);
return v_l_3426_;
}
else
{
lean_object* v___f_3431_; size_t v___x_3432_; size_t v___x_3433_; lean_object* v___x_3434_; 
v___f_3431_ = ((lean_object*)(l_Array_toListAppend___redArg___closed__0));
v___x_3432_ = lean_usize_of_nat(v___x_3427_);
v___x_3433_ = ((size_t)0ULL);
v___x_3434_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_3429_, v___f_3431_, v_as_3425_, v___x_3432_, v___x_3433_, v_l_3426_);
return v___x_3434_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(lean_object* v_as_3435_, size_t v_i_3436_, size_t v_stop_3437_, lean_object* v_b_3438_){
_start:
{
uint8_t v___x_3439_; 
v___x_3439_ = lean_usize_dec_eq(v_i_3436_, v_stop_3437_);
if (v___x_3439_ == 0)
{
lean_object* v___x_3440_; lean_object* v___x_3441_; size_t v___x_3442_; size_t v___x_3443_; 
v___x_3440_ = lean_array_uget_borrowed(v_as_3435_, v_i_3436_);
lean_inc(v___x_3440_);
v___x_3441_ = lean_array_push(v_b_3438_, v___x_3440_);
v___x_3442_ = ((size_t)1ULL);
v___x_3443_ = lean_usize_add(v_i_3436_, v___x_3442_);
v_i_3436_ = v___x_3443_;
v_b_3438_ = v___x_3441_;
goto _start;
}
else
{
return v_b_3438_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg___boxed(lean_object* v_as_3445_, lean_object* v_i_3446_, lean_object* v_stop_3447_, lean_object* v_b_3448_){
_start:
{
size_t v_i_boxed_3449_; size_t v_stop_boxed_3450_; lean_object* v_res_3451_; 
v_i_boxed_3449_ = lean_unbox_usize(v_i_3446_);
lean_dec(v_i_3446_);
v_stop_boxed_3450_ = lean_unbox_usize(v_stop_3447_);
lean_dec(v_stop_3447_);
v_res_3451_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_as_3445_, v_i_boxed_3449_, v_stop_boxed_3450_, v_b_3448_);
lean_dec_ref(v_as_3445_);
return v_res_3451_;
}
}
LEAN_EXPORT lean_object* l_Array_append___redArg(lean_object* v_as_3452_, lean_object* v_bs_3453_){
_start:
{
lean_object* v___x_3454_; lean_object* v___x_3455_; uint8_t v___x_3456_; 
v___x_3454_ = lean_unsigned_to_nat(0u);
v___x_3455_ = lean_array_get_size(v_bs_3453_);
v___x_3456_ = lean_nat_dec_lt(v___x_3454_, v___x_3455_);
if (v___x_3456_ == 0)
{
return v_as_3452_;
}
else
{
size_t v___x_3457_; size_t v___x_3458_; lean_object* v___x_3459_; 
v___x_3457_ = ((size_t)0ULL);
v___x_3458_ = lean_usize_of_nat(v___x_3455_);
v___x_3459_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_bs_3453_, v___x_3457_, v___x_3458_, v_as_3452_);
return v___x_3459_;
}
}
}
LEAN_EXPORT lean_object* l_Array_append___redArg___boxed(lean_object* v_as_3460_, lean_object* v_bs_3461_){
_start:
{
lean_object* v_res_3462_; 
v_res_3462_ = l_Array_append___redArg(v_as_3460_, v_bs_3461_);
lean_dec_ref(v_bs_3461_);
return v_res_3462_;
}
}
LEAN_EXPORT lean_object* l_Array_append(lean_object* v_00_u03b1_3463_, lean_object* v_as_3464_, lean_object* v_bs_3465_){
_start:
{
lean_object* v___x_3466_; 
v___x_3466_ = l_Array_append___redArg(v_as_3464_, v_bs_3465_);
return v___x_3466_;
}
}
LEAN_EXPORT lean_object* l_Array_append___boxed(lean_object* v_00_u03b1_3467_, lean_object* v_as_3468_, lean_object* v_bs_3469_){
_start:
{
lean_object* v_res_3470_; 
v_res_3470_ = l_Array_append(v_00_u03b1_3467_, v_as_3468_, v_bs_3469_);
lean_dec_ref(v_bs_3469_);
return v_res_3470_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0(lean_object* v_00_u03b1_3471_, lean_object* v_as_3472_, size_t v_i_3473_, size_t v_stop_3474_, lean_object* v_b_3475_){
_start:
{
lean_object* v___x_3476_; 
v___x_3476_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_as_3472_, v_i_3473_, v_stop_3474_, v_b_3475_);
return v___x_3476_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___boxed(lean_object* v_00_u03b1_3477_, lean_object* v_as_3478_, lean_object* v_i_3479_, lean_object* v_stop_3480_, lean_object* v_b_3481_){
_start:
{
size_t v_i_boxed_3482_; size_t v_stop_boxed_3483_; lean_object* v_res_3484_; 
v_i_boxed_3482_ = lean_unbox_usize(v_i_3479_);
lean_dec(v_i_3479_);
v_stop_boxed_3483_ = lean_unbox_usize(v_stop_3480_);
lean_dec(v_stop_3480_);
v_res_3484_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0(v_00_u03b1_3477_, v_as_3478_, v_i_boxed_3482_, v_stop_boxed_3483_, v_b_3481_);
lean_dec_ref(v_as_3478_);
return v_res_3484_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend___redArg(){
_start:
{
lean_object* v___x_3487_; 
v___x_3487_ = ((lean_object*)(l_Array_instAppend___redArg___closed__0));
return v___x_3487_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend___redArg___boxed(lean_object* v___dummy_3488_){
_start:
{
lean_object* v_res_3489_; 
v_res_3489_ = l_Array_instAppend___redArg();
return v_res_3489_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend(lean_object* v_00_u03b1_3490_){
_start:
{
lean_object* v___x_3491_; 
v___x_3491_ = ((lean_object*)(l_Array_instAppend___redArg___closed__0));
return v___x_3491_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object* v_x_3492_, lean_object* v_x_3493_){
_start:
{
if (lean_obj_tag(v_x_3493_) == 0)
{
return v_x_3492_;
}
else
{
lean_object* v_head_3494_; lean_object* v_tail_3495_; lean_object* v___x_3496_; 
v_head_3494_ = lean_ctor_get(v_x_3493_, 0);
lean_inc(v_head_3494_);
v_tail_3495_ = lean_ctor_get(v_x_3493_, 1);
lean_inc(v_tail_3495_);
lean_dec_ref_known(v_x_3493_, 2);
v___x_3496_ = lean_array_push(v_x_3492_, v_head_3494_);
v_x_3492_ = v___x_3496_;
v_x_3493_ = v_tail_3495_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_appendList___redArg(lean_object* v_as_3498_, lean_object* v_bs_3499_){
_start:
{
lean_object* v___x_3500_; 
v___x_3500_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_as_3498_, v_bs_3499_);
return v___x_3500_;
}
}
LEAN_EXPORT lean_object* l_Array_appendList(lean_object* v_00_u03b1_3501_, lean_object* v_as_3502_, lean_object* v_bs_3503_){
_start:
{
lean_object* v___x_3504_; 
v___x_3504_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_as_3502_, v_bs_3503_);
return v___x_3504_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0(lean_object* v_00_u03b1_3505_, lean_object* v_x_3506_, lean_object* v_x_3507_){
_start:
{
lean_object* v___x_3508_; 
v___x_3508_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_x_3506_, v_x_3507_);
return v___x_3508_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg(){
_start:
{
lean_object* v___x_3511_; 
v___x_3511_ = ((lean_object*)(l_Array_instHAppendList___redArg___closed__0));
return v___x_3511_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg___boxed(lean_object* v___dummy_3512_){
_start:
{
lean_object* v_res_3513_; 
v_res_3513_ = l_Array_instHAppendList___redArg();
return v_res_3513_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList(lean_object* v_00_u03b1_3514_){
_start:
{
lean_object* v___x_3515_; 
v___x_3515_ = ((lean_object*)(l_Array_instHAppendList___redArg___closed__0));
return v___x_3515_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0(lean_object* v_bs_3516_, lean_object* v_toPure_3517_, lean_object* v_____do__lift_3518_){
_start:
{
lean_object* v___x_3519_; lean_object* v___x_3520_; 
v___x_3519_ = l_Array_append___redArg(v_bs_3516_, v_____do__lift_3518_);
v___x_3520_ = lean_apply_2(v_toPure_3517_, lean_box(0), v___x_3519_);
return v___x_3520_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0___boxed(lean_object* v_bs_3521_, lean_object* v_toPure_3522_, lean_object* v_____do__lift_3523_){
_start:
{
lean_object* v_res_3524_; 
v_res_3524_ = l_Array_flatMapM___redArg___lam__0(v_bs_3521_, v_toPure_3522_, v_____do__lift_3523_);
lean_dec_ref(v_____do__lift_3523_);
return v_res_3524_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__1(lean_object* v_toPure_3525_, lean_object* v_f_3526_, lean_object* v_toBind_3527_, lean_object* v_bs_3528_, lean_object* v_a_3529_){
_start:
{
lean_object* v___f_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; 
v___f_3530_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3530_, 0, v_bs_3528_);
lean_closure_set(v___f_3530_, 1, v_toPure_3525_);
v___x_3531_ = lean_apply_1(v_f_3526_, v_a_3529_);
v___x_3532_ = lean_apply_4(v_toBind_3527_, lean_box(0), lean_box(0), v___x_3531_, v___f_3530_);
return v___x_3532_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg(lean_object* v_inst_3533_, lean_object* v_f_3534_, lean_object* v_as_3535_){
_start:
{
lean_object* v_toApplicative_3536_; lean_object* v_toBind_3537_; lean_object* v_toPure_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; uint8_t v___x_3542_; 
v_toApplicative_3536_ = lean_ctor_get(v_inst_3533_, 0);
v_toBind_3537_ = lean_ctor_get(v_inst_3533_, 1);
v_toPure_3538_ = lean_ctor_get(v_toApplicative_3536_, 1);
v___x_3539_ = lean_unsigned_to_nat(0u);
v___x_3540_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3541_ = lean_array_get_size(v_as_3535_);
v___x_3542_ = lean_nat_dec_lt(v___x_3539_, v___x_3541_);
if (v___x_3542_ == 0)
{
lean_object* v___x_3543_; 
lean_inc(v_toPure_3538_);
lean_dec_ref(v_as_3535_);
lean_dec(v_f_3534_);
lean_dec_ref(v_inst_3533_);
v___x_3543_ = lean_apply_2(v_toPure_3538_, lean_box(0), v___x_3540_);
return v___x_3543_;
}
else
{
lean_object* v___f_3544_; size_t v___x_3545_; size_t v___x_3546_; lean_object* v___x_3547_; 
lean_inc(v_toBind_3537_);
lean_inc(v_toPure_3538_);
v___f_3544_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3544_, 0, v_toPure_3538_);
lean_closure_set(v___f_3544_, 1, v_f_3534_);
lean_closure_set(v___f_3544_, 2, v_toBind_3537_);
v___x_3545_ = ((size_t)0ULL);
v___x_3546_ = lean_usize_of_nat(v___x_3541_);
v___x_3547_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3533_, v___f_3544_, v_as_3535_, v___x_3545_, v___x_3546_, v___x_3540_);
return v___x_3547_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM(lean_object* v_00_u03b1_3548_, lean_object* v_m_3549_, lean_object* v_00_u03b2_3550_, lean_object* v_inst_3551_, lean_object* v_f_3552_, lean_object* v_as_3553_){
_start:
{
lean_object* v_toApplicative_3554_; lean_object* v_toBind_3555_; lean_object* v_toPure_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; uint8_t v___x_3560_; 
v_toApplicative_3554_ = lean_ctor_get(v_inst_3551_, 0);
v_toBind_3555_ = lean_ctor_get(v_inst_3551_, 1);
v_toPure_3556_ = lean_ctor_get(v_toApplicative_3554_, 1);
v___x_3557_ = lean_unsigned_to_nat(0u);
v___x_3558_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3559_ = lean_array_get_size(v_as_3553_);
v___x_3560_ = lean_nat_dec_lt(v___x_3557_, v___x_3559_);
if (v___x_3560_ == 0)
{
lean_object* v___x_3561_; 
lean_inc(v_toPure_3556_);
lean_dec_ref(v_as_3553_);
lean_dec(v_f_3552_);
lean_dec_ref(v_inst_3551_);
v___x_3561_ = lean_apply_2(v_toPure_3556_, lean_box(0), v___x_3558_);
return v___x_3561_;
}
else
{
lean_object* v___f_3562_; size_t v___x_3563_; size_t v___x_3564_; lean_object* v___x_3565_; 
lean_inc(v_toBind_3555_);
lean_inc(v_toPure_3556_);
v___f_3562_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3562_, 0, v_toPure_3556_);
lean_closure_set(v___f_3562_, 1, v_f_3552_);
lean_closure_set(v___f_3562_, 2, v_toBind_3555_);
v___x_3563_ = ((size_t)0ULL);
v___x_3564_ = lean_usize_of_nat(v___x_3559_);
v___x_3565_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3551_, v___f_3562_, v_as_3553_, v___x_3563_, v___x_3564_, v___x_3558_);
return v___x_3565_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMap___redArg___lam__0(lean_object* v_f_3566_, lean_object* v_x1_3567_, lean_object* v_x2_3568_){
_start:
{
lean_object* v___x_3569_; lean_object* v___x_3570_; 
v___x_3569_ = lean_apply_1(v_f_3566_, v_x2_3568_);
v___x_3570_ = l_Array_append___redArg(v_x1_3567_, v___x_3569_);
lean_dec_ref(v___x_3569_);
return v___x_3570_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMap___redArg(lean_object* v_f_3571_, lean_object* v_as_3572_){
_start:
{
lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; uint8_t v___x_3577_; 
v___x_3573_ = lean_unsigned_to_nat(0u);
v___x_3574_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3575_ = lean_array_get_size(v_as_3572_);
v___x_3576_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3577_ = lean_nat_dec_lt(v___x_3573_, v___x_3575_);
if (v___x_3577_ == 0)
{
lean_dec_ref(v_as_3572_);
lean_dec_ref(v_f_3571_);
return v___x_3574_;
}
else
{
lean_object* v___f_3578_; size_t v___x_3579_; size_t v___x_3580_; lean_object* v___x_3581_; 
v___f_3578_ = lean_alloc_closure((void*)(l_Array_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3578_, 0, v_f_3571_);
v___x_3579_ = ((size_t)0ULL);
v___x_3580_ = lean_usize_of_nat(v___x_3575_);
v___x_3581_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3576_, v___f_3578_, v_as_3572_, v___x_3579_, v___x_3580_, v___x_3574_);
return v___x_3581_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMap(lean_object* v_00_u03b1_3582_, lean_object* v_00_u03b2_3583_, lean_object* v_f_3584_, lean_object* v_as_3585_){
_start:
{
lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; uint8_t v___x_3590_; 
v___x_3586_ = lean_unsigned_to_nat(0u);
v___x_3587_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3588_ = lean_array_get_size(v_as_3585_);
v___x_3589_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3590_ = lean_nat_dec_lt(v___x_3586_, v___x_3588_);
if (v___x_3590_ == 0)
{
lean_dec_ref(v_as_3585_);
lean_dec_ref(v_f_3584_);
return v___x_3587_;
}
else
{
lean_object* v___f_3591_; size_t v___x_3592_; size_t v___x_3593_; lean_object* v___x_3594_; 
v___f_3591_ = lean_alloc_closure((void*)(l_Array_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3591_, 0, v_f_3584_);
v___x_3592_ = ((size_t)0ULL);
v___x_3593_ = lean_usize_of_nat(v___x_3588_);
v___x_3594_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3589_, v___f_3591_, v_as_3585_, v___x_3592_, v___x_3593_, v___x_3587_);
return v___x_3594_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatten___redArg(lean_object* v_xss_3596_){
_start:
{
lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; uint8_t v___x_3601_; 
v___x_3597_ = lean_unsigned_to_nat(0u);
v___x_3598_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3599_ = lean_array_get_size(v_xss_3596_);
v___x_3600_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3601_ = lean_nat_dec_lt(v___x_3597_, v___x_3599_);
if (v___x_3601_ == 0)
{
lean_dec_ref(v_xss_3596_);
return v___x_3598_;
}
else
{
lean_object* v___f_3602_; size_t v___x_3603_; size_t v___x_3604_; lean_object* v___x_3605_; 
v___f_3602_ = ((lean_object*)(l_Array_flatten___redArg___closed__0));
v___x_3603_ = ((size_t)0ULL);
v___x_3604_ = lean_usize_of_nat(v___x_3599_);
v___x_3605_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3600_, v___f_3602_, v_xss_3596_, v___x_3603_, v___x_3604_, v___x_3598_);
return v___x_3605_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatten(lean_object* v_00_u03b1_3606_, lean_object* v_xss_3607_){
_start:
{
lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; uint8_t v___x_3612_; 
v___x_3608_ = lean_unsigned_to_nat(0u);
v___x_3609_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3610_ = lean_array_get_size(v_xss_3607_);
v___x_3611_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3612_ = lean_nat_dec_lt(v___x_3608_, v___x_3610_);
if (v___x_3612_ == 0)
{
lean_dec_ref(v_xss_3607_);
return v___x_3609_;
}
else
{
lean_object* v___f_3613_; size_t v___x_3614_; size_t v___x_3615_; lean_object* v___x_3616_; 
v___f_3613_ = ((lean_object*)(l_Array_flatten___redArg___closed__0));
v___x_3614_ = ((size_t)0ULL);
v___x_3615_ = lean_usize_of_nat(v___x_3610_);
v___x_3616_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3611_, v___f_3613_, v_xss_3607_, v___x_3614_, v___x_3615_, v___x_3609_);
return v___x_3616_;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse_loop___redArg(lean_object* v_as_3617_, lean_object* v_i_3618_, lean_object* v_j_3619_){
_start:
{
uint8_t v___x_3620_; 
v___x_3620_ = lean_nat_dec_lt(v_i_3618_, v_j_3619_);
if (v___x_3620_ == 0)
{
lean_dec(v_j_3619_);
lean_dec(v_i_3618_);
return v_as_3617_;
}
else
{
lean_object* v_as_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; 
v_as_3621_ = lean_array_fswap(v_as_3617_, v_i_3618_, v_j_3619_);
v___x_3622_ = lean_unsigned_to_nat(1u);
v___x_3623_ = lean_nat_add(v_i_3618_, v___x_3622_);
lean_dec(v_i_3618_);
v___x_3624_ = lean_nat_sub(v_j_3619_, v___x_3622_);
lean_dec(v_j_3619_);
v_as_3617_ = v_as_3621_;
v_i_3618_ = v___x_3623_;
v_j_3619_ = v___x_3624_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse_loop(lean_object* v_00_u03b1_3626_, lean_object* v_as_3627_, lean_object* v_i_3628_, lean_object* v_j_3629_){
_start:
{
lean_object* v___x_3630_; 
v___x_3630_ = l_Array_reverse_loop___redArg(v_as_3627_, v_i_3628_, v_j_3629_);
return v___x_3630_;
}
}
LEAN_EXPORT lean_object* l_Array_reverse___redArg(lean_object* v_as_3631_){
_start:
{
lean_object* v___x_3632_; lean_object* v___x_3633_; uint8_t v___x_3634_; 
v___x_3632_ = lean_array_get_size(v_as_3631_);
v___x_3633_ = lean_unsigned_to_nat(1u);
v___x_3634_ = lean_nat_dec_le(v___x_3632_, v___x_3633_);
if (v___x_3634_ == 0)
{
lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; 
v___x_3635_ = lean_unsigned_to_nat(0u);
v___x_3636_ = lean_nat_sub(v___x_3632_, v___x_3633_);
v___x_3637_ = l_Array_reverse_loop___redArg(v_as_3631_, v___x_3635_, v___x_3636_);
return v___x_3637_;
}
else
{
return v_as_3631_;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse(lean_object* v_00_u03b1_3638_, lean_object* v_as_3639_){
_start:
{
lean_object* v___x_3640_; 
v___x_3640_ = l_Array_reverse___redArg(v_as_3639_);
return v___x_3640_;
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg___lam__0(lean_object* v_p_3641_, lean_object* v_x1_3642_, lean_object* v_x2_3643_){
_start:
{
lean_object* v___x_3644_; uint8_t v___x_3645_; 
lean_inc(v_x2_3643_);
v___x_3644_ = lean_apply_1(v_p_3641_, v_x2_3643_);
v___x_3645_ = lean_unbox(v___x_3644_);
if (v___x_3645_ == 0)
{
lean_dec(v_x2_3643_);
return v_x1_3642_;
}
else
{
lean_object* v___x_3646_; 
v___x_3646_ = lean_array_push(v_x1_3642_, v_x2_3643_);
return v___x_3646_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg(lean_object* v_p_3649_, lean_object* v_as_3650_, lean_object* v_start_3651_, lean_object* v_stop_3652_){
_start:
{
lean_object* v___x_3653_; lean_object* v___x_3654_; uint8_t v___x_3655_; 
v___x_3653_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3654_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3655_ = lean_nat_dec_lt(v_start_3651_, v_stop_3652_);
if (v___x_3655_ == 0)
{
lean_dec_ref(v_as_3650_);
lean_dec_ref(v_p_3649_);
return v___x_3653_;
}
else
{
lean_object* v___f_3656_; lean_object* v___x_3657_; uint8_t v___x_3658_; 
v___f_3656_ = lean_alloc_closure((void*)(l_Array_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3656_, 0, v_p_3649_);
v___x_3657_ = lean_array_get_size(v_as_3650_);
v___x_3658_ = lean_nat_dec_le(v_stop_3652_, v___x_3657_);
if (v___x_3658_ == 0)
{
uint8_t v___x_3659_; 
v___x_3659_ = lean_nat_dec_lt(v_start_3651_, v___x_3657_);
if (v___x_3659_ == 0)
{
lean_dec_ref(v___f_3656_);
lean_dec_ref(v_as_3650_);
return v___x_3653_;
}
else
{
size_t v___x_3660_; size_t v___x_3661_; lean_object* v___x_3662_; 
v___x_3660_ = lean_usize_of_nat(v_start_3651_);
v___x_3661_ = lean_usize_of_nat(v___x_3657_);
v___x_3662_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3654_, v___f_3656_, v_as_3650_, v___x_3660_, v___x_3661_, v___x_3653_);
return v___x_3662_;
}
}
else
{
size_t v___x_3663_; size_t v___x_3664_; lean_object* v___x_3665_; 
v___x_3663_ = lean_usize_of_nat(v_start_3651_);
v___x_3664_ = lean_usize_of_nat(v_stop_3652_);
v___x_3665_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3654_, v___f_3656_, v_as_3650_, v___x_3663_, v___x_3664_, v___x_3653_);
return v___x_3665_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg___boxed(lean_object* v_p_3666_, lean_object* v_as_3667_, lean_object* v_start_3668_, lean_object* v_stop_3669_){
_start:
{
lean_object* v_res_3670_; 
v_res_3670_ = l_Array_filter___redArg(v_p_3666_, v_as_3667_, v_start_3668_, v_stop_3669_);
lean_dec(v_stop_3669_);
lean_dec(v_start_3668_);
return v_res_3670_;
}
}
LEAN_EXPORT lean_object* l_Array_filter(lean_object* v_00_u03b1_3671_, lean_object* v_p_3672_, lean_object* v_as_3673_, lean_object* v_start_3674_, lean_object* v_stop_3675_){
_start:
{
lean_object* v___x_3676_; lean_object* v___x_3677_; uint8_t v___x_3678_; 
v___x_3676_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3677_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3678_ = lean_nat_dec_lt(v_start_3674_, v_stop_3675_);
if (v___x_3678_ == 0)
{
lean_dec_ref(v_as_3673_);
lean_dec_ref(v_p_3672_);
return v___x_3676_;
}
else
{
lean_object* v___f_3679_; lean_object* v___x_3680_; uint8_t v___x_3681_; 
v___f_3679_ = lean_alloc_closure((void*)(l_Array_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3679_, 0, v_p_3672_);
v___x_3680_ = lean_array_get_size(v_as_3673_);
v___x_3681_ = lean_nat_dec_le(v_stop_3675_, v___x_3680_);
if (v___x_3681_ == 0)
{
uint8_t v___x_3682_; 
v___x_3682_ = lean_nat_dec_lt(v_start_3674_, v___x_3680_);
if (v___x_3682_ == 0)
{
lean_dec_ref(v___f_3679_);
lean_dec_ref(v_as_3673_);
return v___x_3676_;
}
else
{
size_t v___x_3683_; size_t v___x_3684_; lean_object* v___x_3685_; 
v___x_3683_ = lean_usize_of_nat(v_start_3674_);
v___x_3684_ = lean_usize_of_nat(v___x_3680_);
v___x_3685_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3677_, v___f_3679_, v_as_3673_, v___x_3683_, v___x_3684_, v___x_3676_);
return v___x_3685_;
}
}
else
{
size_t v___x_3686_; size_t v___x_3687_; lean_object* v___x_3688_; 
v___x_3686_ = lean_usize_of_nat(v_start_3674_);
v___x_3687_ = lean_usize_of_nat(v_stop_3675_);
v___x_3688_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3677_, v___f_3679_, v_as_3673_, v___x_3686_, v___x_3687_, v___x_3676_);
return v___x_3688_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___boxed(lean_object* v_00_u03b1_3689_, lean_object* v_p_3690_, lean_object* v_as_3691_, lean_object* v_start_3692_, lean_object* v_stop_3693_){
_start:
{
lean_object* v_res_3694_; 
v_res_3694_ = l_Array_filter(v_00_u03b1_3689_, v_p_3690_, v_as_3691_, v_start_3692_, v_stop_3693_);
lean_dec(v_stop_3693_);
lean_dec(v_start_3692_);
return v_res_3694_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0(lean_object* v_toPure_3695_, lean_object* v_acc_3696_, lean_object* v_a_3697_, uint8_t v_____do__lift_3698_){
_start:
{
if (v_____do__lift_3698_ == 0)
{
lean_object* v___x_3699_; 
lean_dec(v_a_3697_);
v___x_3699_ = lean_apply_2(v_toPure_3695_, lean_box(0), v_acc_3696_);
return v___x_3699_;
}
else
{
lean_object* v___x_3700_; lean_object* v___x_3701_; 
v___x_3700_ = lean_array_push(v_acc_3696_, v_a_3697_);
v___x_3701_ = lean_apply_2(v_toPure_3695_, lean_box(0), v___x_3700_);
return v___x_3701_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0___boxed(lean_object* v_toPure_3702_, lean_object* v_acc_3703_, lean_object* v_a_3704_, lean_object* v_____do__lift_3705_){
_start:
{
uint8_t v_____do__lift_91__boxed_3706_; lean_object* v_res_3707_; 
v_____do__lift_91__boxed_3706_ = lean_unbox(v_____do__lift_3705_);
v_res_3707_ = l_Array_filterM___redArg___lam__0(v_toPure_3702_, v_acc_3703_, v_a_3704_, v_____do__lift_91__boxed_3706_);
return v_res_3707_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__1(lean_object* v_toPure_3708_, lean_object* v_p_3709_, lean_object* v_toBind_3710_, lean_object* v_acc_3711_, lean_object* v_a_3712_){
_start:
{
lean_object* v___f_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; 
lean_inc(v_a_3712_);
v___f_3713_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3713_, 0, v_toPure_3708_);
lean_closure_set(v___f_3713_, 1, v_acc_3711_);
lean_closure_set(v___f_3713_, 2, v_a_3712_);
v___x_3714_ = lean_apply_1(v_p_3709_, v_a_3712_);
v___x_3715_ = lean_apply_4(v_toBind_3710_, lean_box(0), lean_box(0), v___x_3714_, v___f_3713_);
return v___x_3715_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg(lean_object* v_inst_3716_, lean_object* v_p_3717_, lean_object* v_as_3718_, lean_object* v_start_3719_, lean_object* v_stop_3720_){
_start:
{
lean_object* v_toApplicative_3721_; lean_object* v_toBind_3722_; lean_object* v_toPure_3723_; lean_object* v___x_3724_; uint8_t v___x_3725_; 
v_toApplicative_3721_ = lean_ctor_get(v_inst_3716_, 0);
v_toBind_3722_ = lean_ctor_get(v_inst_3716_, 1);
v_toPure_3723_ = lean_ctor_get(v_toApplicative_3721_, 1);
v___x_3724_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3725_ = lean_nat_dec_lt(v_start_3719_, v_stop_3720_);
if (v___x_3725_ == 0)
{
lean_object* v___x_3726_; 
lean_inc(v_toPure_3723_);
lean_dec_ref(v_as_3718_);
lean_dec(v_p_3717_);
lean_dec_ref(v_inst_3716_);
v___x_3726_ = lean_apply_2(v_toPure_3723_, lean_box(0), v___x_3724_);
return v___x_3726_;
}
else
{
lean_object* v___f_3727_; lean_object* v___x_3728_; uint8_t v___x_3729_; 
lean_inc(v_toBind_3722_);
lean_inc(v_toPure_3723_);
v___f_3727_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3727_, 0, v_toPure_3723_);
lean_closure_set(v___f_3727_, 1, v_p_3717_);
lean_closure_set(v___f_3727_, 2, v_toBind_3722_);
v___x_3728_ = lean_array_get_size(v_as_3718_);
v___x_3729_ = lean_nat_dec_le(v_stop_3720_, v___x_3728_);
if (v___x_3729_ == 0)
{
uint8_t v___x_3730_; 
v___x_3730_ = lean_nat_dec_lt(v_start_3719_, v___x_3728_);
if (v___x_3730_ == 0)
{
lean_object* v___x_3731_; 
lean_inc(v_toPure_3723_);
lean_dec_ref(v___f_3727_);
lean_dec_ref(v_as_3718_);
lean_dec_ref(v_inst_3716_);
v___x_3731_ = lean_apply_2(v_toPure_3723_, lean_box(0), v___x_3724_);
return v___x_3731_;
}
else
{
size_t v___x_3732_; size_t v___x_3733_; lean_object* v___x_3734_; 
v___x_3732_ = lean_usize_of_nat(v_start_3719_);
v___x_3733_ = lean_usize_of_nat(v___x_3728_);
v___x_3734_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3716_, v___f_3727_, v_as_3718_, v___x_3732_, v___x_3733_, v___x_3724_);
return v___x_3734_;
}
}
else
{
size_t v___x_3735_; size_t v___x_3736_; lean_object* v___x_3737_; 
v___x_3735_ = lean_usize_of_nat(v_start_3719_);
v___x_3736_ = lean_usize_of_nat(v_stop_3720_);
v___x_3737_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3716_, v___f_3727_, v_as_3718_, v___x_3735_, v___x_3736_, v___x_3724_);
return v___x_3737_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___boxed(lean_object* v_inst_3738_, lean_object* v_p_3739_, lean_object* v_as_3740_, lean_object* v_start_3741_, lean_object* v_stop_3742_){
_start:
{
lean_object* v_res_3743_; 
v_res_3743_ = l_Array_filterM___redArg(v_inst_3738_, v_p_3739_, v_as_3740_, v_start_3741_, v_stop_3742_);
lean_dec(v_stop_3742_);
lean_dec(v_start_3741_);
return v_res_3743_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM(lean_object* v_m_3744_, lean_object* v_00_u03b1_3745_, lean_object* v_inst_3746_, lean_object* v_p_3747_, lean_object* v_as_3748_, lean_object* v_start_3749_, lean_object* v_stop_3750_){
_start:
{
lean_object* v_toApplicative_3751_; lean_object* v_toBind_3752_; lean_object* v_toPure_3753_; lean_object* v___x_3754_; uint8_t v___x_3755_; 
v_toApplicative_3751_ = lean_ctor_get(v_inst_3746_, 0);
v_toBind_3752_ = lean_ctor_get(v_inst_3746_, 1);
v_toPure_3753_ = lean_ctor_get(v_toApplicative_3751_, 1);
v___x_3754_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3755_ = lean_nat_dec_lt(v_start_3749_, v_stop_3750_);
if (v___x_3755_ == 0)
{
lean_object* v___x_3756_; 
lean_inc(v_toPure_3753_);
lean_dec_ref(v_as_3748_);
lean_dec(v_p_3747_);
lean_dec_ref(v_inst_3746_);
v___x_3756_ = lean_apply_2(v_toPure_3753_, lean_box(0), v___x_3754_);
return v___x_3756_;
}
else
{
lean_object* v___f_3757_; lean_object* v___x_3758_; uint8_t v___x_3759_; 
lean_inc(v_toBind_3752_);
lean_inc(v_toPure_3753_);
v___f_3757_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3757_, 0, v_toPure_3753_);
lean_closure_set(v___f_3757_, 1, v_p_3747_);
lean_closure_set(v___f_3757_, 2, v_toBind_3752_);
v___x_3758_ = lean_array_get_size(v_as_3748_);
v___x_3759_ = lean_nat_dec_le(v_stop_3750_, v___x_3758_);
if (v___x_3759_ == 0)
{
uint8_t v___x_3760_; 
v___x_3760_ = lean_nat_dec_lt(v_start_3749_, v___x_3758_);
if (v___x_3760_ == 0)
{
lean_object* v___x_3761_; 
lean_inc(v_toPure_3753_);
lean_dec_ref(v___f_3757_);
lean_dec_ref(v_as_3748_);
lean_dec_ref(v_inst_3746_);
v___x_3761_ = lean_apply_2(v_toPure_3753_, lean_box(0), v___x_3754_);
return v___x_3761_;
}
else
{
size_t v___x_3762_; size_t v___x_3763_; lean_object* v___x_3764_; 
v___x_3762_ = lean_usize_of_nat(v_start_3749_);
v___x_3763_ = lean_usize_of_nat(v___x_3758_);
v___x_3764_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3746_, v___f_3757_, v_as_3748_, v___x_3762_, v___x_3763_, v___x_3754_);
return v___x_3764_;
}
}
else
{
size_t v___x_3765_; size_t v___x_3766_; lean_object* v___x_3767_; 
v___x_3765_ = lean_usize_of_nat(v_start_3749_);
v___x_3766_ = lean_usize_of_nat(v_stop_3750_);
v___x_3767_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3746_, v___f_3757_, v_as_3748_, v___x_3765_, v___x_3766_, v___x_3754_);
return v___x_3767_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___boxed(lean_object* v_m_3768_, lean_object* v_00_u03b1_3769_, lean_object* v_inst_3770_, lean_object* v_p_3771_, lean_object* v_as_3772_, lean_object* v_start_3773_, lean_object* v_stop_3774_){
_start:
{
lean_object* v_res_3775_; 
v_res_3775_ = l_Array_filterM(v_m_3768_, v_00_u03b1_3769_, v_inst_3770_, v_p_3771_, v_as_3772_, v_start_3773_, v_stop_3774_);
lean_dec(v_stop_3774_);
lean_dec(v_start_3773_);
return v_res_3775_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___lam__1(lean_object* v_toPure_3776_, lean_object* v_p_3777_, lean_object* v_toBind_3778_, lean_object* v_a_3779_, lean_object* v_acc_3780_){
_start:
{
lean_object* v___f_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; 
lean_inc(v_a_3779_);
v___f_3781_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3781_, 0, v_toPure_3776_);
lean_closure_set(v___f_3781_, 1, v_acc_3780_);
lean_closure_set(v___f_3781_, 2, v_a_3779_);
v___x_3782_ = lean_apply_1(v_p_3777_, v_a_3779_);
v___x_3783_ = lean_apply_4(v_toBind_3778_, lean_box(0), lean_box(0), v___x_3782_, v___f_3781_);
return v___x_3783_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg(lean_object* v_inst_3785_, lean_object* v_p_3786_, lean_object* v_as_3787_, lean_object* v_start_3788_, lean_object* v_stop_3789_){
_start:
{
lean_object* v_toApplicative_3790_; lean_object* v_toFunctor_3791_; lean_object* v_toBind_3792_; lean_object* v_toPure_3793_; lean_object* v_map_3794_; lean_object* v___f_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; uint8_t v___x_3799_; 
v_toApplicative_3790_ = lean_ctor_get(v_inst_3785_, 0);
v_toFunctor_3791_ = lean_ctor_get(v_toApplicative_3790_, 0);
v_toBind_3792_ = lean_ctor_get(v_inst_3785_, 1);
v_toPure_3793_ = lean_ctor_get(v_toApplicative_3790_, 1);
v_map_3794_ = lean_ctor_get(v_toFunctor_3791_, 0);
lean_inc(v_map_3794_);
lean_inc(v_toBind_3792_);
lean_inc(v_toPure_3793_);
v___f_3795_ = lean_alloc_closure((void*)(l_Array_filterRevM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3795_, 0, v_toPure_3793_);
lean_closure_set(v___f_3795_, 1, v_p_3786_);
lean_closure_set(v___f_3795_, 2, v_toBind_3792_);
v___x_3796_ = ((lean_object*)(l_Array_filterRevM___redArg___closed__0));
v___x_3797_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3798_ = lean_array_get_size(v_as_3787_);
v___x_3799_ = lean_nat_dec_le(v_start_3788_, v___x_3798_);
if (v___x_3799_ == 0)
{
uint8_t v___x_3800_; 
v___x_3800_ = lean_nat_dec_lt(v_stop_3789_, v___x_3798_);
if (v___x_3800_ == 0)
{
lean_object* v___x_3801_; lean_object* v___x_3802_; 
lean_inc(v_toPure_3793_);
lean_dec_ref(v___f_3795_);
lean_dec_ref(v_as_3787_);
lean_dec_ref(v_inst_3785_);
v___x_3801_ = lean_apply_2(v_toPure_3793_, lean_box(0), v___x_3797_);
v___x_3802_ = lean_apply_4(v_map_3794_, lean_box(0), lean_box(0), v___x_3796_, v___x_3801_);
return v___x_3802_;
}
else
{
size_t v___x_3803_; size_t v___x_3804_; lean_object* v___x_3805_; lean_object* v___x_3806_; 
v___x_3803_ = lean_usize_of_nat(v___x_3798_);
v___x_3804_ = lean_usize_of_nat(v_stop_3789_);
v___x_3805_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3785_, v___f_3795_, v_as_3787_, v___x_3803_, v___x_3804_, v___x_3797_);
v___x_3806_ = lean_apply_4(v_map_3794_, lean_box(0), lean_box(0), v___x_3796_, v___x_3805_);
return v___x_3806_;
}
}
else
{
uint8_t v___x_3807_; 
v___x_3807_ = lean_nat_dec_lt(v_stop_3789_, v_start_3788_);
if (v___x_3807_ == 0)
{
lean_object* v___x_3808_; lean_object* v___x_3809_; 
lean_inc(v_toPure_3793_);
lean_dec_ref(v___f_3795_);
lean_dec_ref(v_as_3787_);
lean_dec_ref(v_inst_3785_);
v___x_3808_ = lean_apply_2(v_toPure_3793_, lean_box(0), v___x_3797_);
v___x_3809_ = lean_apply_4(v_map_3794_, lean_box(0), lean_box(0), v___x_3796_, v___x_3808_);
return v___x_3809_;
}
else
{
size_t v___x_3810_; size_t v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; 
v___x_3810_ = lean_usize_of_nat(v_start_3788_);
v___x_3811_ = lean_usize_of_nat(v_stop_3789_);
v___x_3812_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3785_, v___f_3795_, v_as_3787_, v___x_3810_, v___x_3811_, v___x_3797_);
v___x_3813_ = lean_apply_4(v_map_3794_, lean_box(0), lean_box(0), v___x_3796_, v___x_3812_);
return v___x_3813_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___boxed(lean_object* v_inst_3814_, lean_object* v_p_3815_, lean_object* v_as_3816_, lean_object* v_start_3817_, lean_object* v_stop_3818_){
_start:
{
lean_object* v_res_3819_; 
v_res_3819_ = l_Array_filterRevM___redArg(v_inst_3814_, v_p_3815_, v_as_3816_, v_start_3817_, v_stop_3818_);
lean_dec(v_stop_3818_);
lean_dec(v_start_3817_);
return v_res_3819_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM(lean_object* v_m_3820_, lean_object* v_00_u03b1_3821_, lean_object* v_inst_3822_, lean_object* v_p_3823_, lean_object* v_as_3824_, lean_object* v_start_3825_, lean_object* v_stop_3826_){
_start:
{
lean_object* v_toApplicative_3827_; lean_object* v_toFunctor_3828_; lean_object* v_toBind_3829_; lean_object* v_toPure_3830_; lean_object* v_map_3831_; lean_object* v___f_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; uint8_t v___x_3836_; 
v_toApplicative_3827_ = lean_ctor_get(v_inst_3822_, 0);
v_toFunctor_3828_ = lean_ctor_get(v_toApplicative_3827_, 0);
v_toBind_3829_ = lean_ctor_get(v_inst_3822_, 1);
v_toPure_3830_ = lean_ctor_get(v_toApplicative_3827_, 1);
v_map_3831_ = lean_ctor_get(v_toFunctor_3828_, 0);
lean_inc(v_map_3831_);
lean_inc(v_toBind_3829_);
lean_inc(v_toPure_3830_);
v___f_3832_ = lean_alloc_closure((void*)(l_Array_filterRevM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3832_, 0, v_toPure_3830_);
lean_closure_set(v___f_3832_, 1, v_p_3823_);
lean_closure_set(v___f_3832_, 2, v_toBind_3829_);
v___x_3833_ = ((lean_object*)(l_Array_filterRevM___redArg___closed__0));
v___x_3834_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3835_ = lean_array_get_size(v_as_3824_);
v___x_3836_ = lean_nat_dec_le(v_start_3825_, v___x_3835_);
if (v___x_3836_ == 0)
{
uint8_t v___x_3837_; 
v___x_3837_ = lean_nat_dec_lt(v_stop_3826_, v___x_3835_);
if (v___x_3837_ == 0)
{
lean_object* v___x_3838_; lean_object* v___x_3839_; 
lean_inc(v_toPure_3830_);
lean_dec_ref(v___f_3832_);
lean_dec_ref(v_as_3824_);
lean_dec_ref(v_inst_3822_);
v___x_3838_ = lean_apply_2(v_toPure_3830_, lean_box(0), v___x_3834_);
v___x_3839_ = lean_apply_4(v_map_3831_, lean_box(0), lean_box(0), v___x_3833_, v___x_3838_);
return v___x_3839_;
}
else
{
size_t v___x_3840_; size_t v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; 
v___x_3840_ = lean_usize_of_nat(v___x_3835_);
v___x_3841_ = lean_usize_of_nat(v_stop_3826_);
v___x_3842_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3822_, v___f_3832_, v_as_3824_, v___x_3840_, v___x_3841_, v___x_3834_);
v___x_3843_ = lean_apply_4(v_map_3831_, lean_box(0), lean_box(0), v___x_3833_, v___x_3842_);
return v___x_3843_;
}
}
else
{
uint8_t v___x_3844_; 
v___x_3844_ = lean_nat_dec_lt(v_stop_3826_, v_start_3825_);
if (v___x_3844_ == 0)
{
lean_object* v___x_3845_; lean_object* v___x_3846_; 
lean_inc(v_toPure_3830_);
lean_dec_ref(v___f_3832_);
lean_dec_ref(v_as_3824_);
lean_dec_ref(v_inst_3822_);
v___x_3845_ = lean_apply_2(v_toPure_3830_, lean_box(0), v___x_3834_);
v___x_3846_ = lean_apply_4(v_map_3831_, lean_box(0), lean_box(0), v___x_3833_, v___x_3845_);
return v___x_3846_;
}
else
{
size_t v___x_3847_; size_t v___x_3848_; lean_object* v___x_3849_; lean_object* v___x_3850_; 
v___x_3847_ = lean_usize_of_nat(v_start_3825_);
v___x_3848_ = lean_usize_of_nat(v_stop_3826_);
v___x_3849_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3822_, v___f_3832_, v_as_3824_, v___x_3847_, v___x_3848_, v___x_3834_);
v___x_3850_ = lean_apply_4(v_map_3831_, lean_box(0), lean_box(0), v___x_3833_, v___x_3849_);
return v___x_3850_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___boxed(lean_object* v_m_3851_, lean_object* v_00_u03b1_3852_, lean_object* v_inst_3853_, lean_object* v_p_3854_, lean_object* v_as_3855_, lean_object* v_start_3856_, lean_object* v_stop_3857_){
_start:
{
lean_object* v_res_3858_; 
v_res_3858_ = l_Array_filterRevM(v_m_3851_, v_00_u03b1_3852_, v_inst_3853_, v_p_3854_, v_as_3855_, v_start_3856_, v_stop_3857_);
lean_dec(v_stop_3857_);
lean_dec(v_start_3856_);
return v_res_3858_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__0(lean_object* v_toPure_3859_, lean_object* v_bs_3860_, lean_object* v_____do__lift_3861_){
_start:
{
if (lean_obj_tag(v_____do__lift_3861_) == 0)
{
lean_object* v___x_3862_; 
v___x_3862_ = lean_apply_2(v_toPure_3859_, lean_box(0), v_bs_3860_);
return v___x_3862_;
}
else
{
lean_object* v_val_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; 
v_val_3863_ = lean_ctor_get(v_____do__lift_3861_, 0);
lean_inc(v_val_3863_);
lean_dec_ref_known(v_____do__lift_3861_, 1);
v___x_3864_ = lean_array_push(v_bs_3860_, v_val_3863_);
v___x_3865_ = lean_apply_2(v_toPure_3859_, lean_box(0), v___x_3864_);
return v___x_3865_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__1(lean_object* v_toPure_3866_, lean_object* v_f_3867_, lean_object* v_toBind_3868_, lean_object* v_bs_3869_, lean_object* v_a_3870_){
_start:
{
lean_object* v___f_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; 
v___f_3871_ = lean_alloc_closure((void*)(l_Array_filterMapM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3871_, 0, v_toPure_3866_);
lean_closure_set(v___f_3871_, 1, v_bs_3869_);
v___x_3872_ = lean_apply_1(v_f_3867_, v_a_3870_);
v___x_3873_ = lean_apply_4(v_toBind_3868_, lean_box(0), lean_box(0), v___x_3872_, v___f_3871_);
return v___x_3873_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg(lean_object* v_inst_3874_, lean_object* v_f_3875_, lean_object* v_as_3876_, lean_object* v_start_3877_, lean_object* v_stop_3878_){
_start:
{
lean_object* v_toApplicative_3879_; lean_object* v_toBind_3880_; lean_object* v_toPure_3881_; lean_object* v___x_3882_; uint8_t v___x_3883_; 
v_toApplicative_3879_ = lean_ctor_get(v_inst_3874_, 0);
v_toBind_3880_ = lean_ctor_get(v_inst_3874_, 1);
v_toPure_3881_ = lean_ctor_get(v_toApplicative_3879_, 1);
v___x_3882_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3883_ = lean_nat_dec_lt(v_start_3877_, v_stop_3878_);
if (v___x_3883_ == 0)
{
lean_object* v___x_3884_; 
lean_inc(v_toPure_3881_);
lean_dec_ref(v_as_3876_);
lean_dec(v_f_3875_);
lean_dec_ref(v_inst_3874_);
v___x_3884_ = lean_apply_2(v_toPure_3881_, lean_box(0), v___x_3882_);
return v___x_3884_;
}
else
{
lean_object* v___f_3885_; lean_object* v___x_3886_; uint8_t v___x_3887_; 
lean_inc(v_toBind_3880_);
lean_inc(v_toPure_3881_);
v___f_3885_ = lean_alloc_closure((void*)(l_Array_filterMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3885_, 0, v_toPure_3881_);
lean_closure_set(v___f_3885_, 1, v_f_3875_);
lean_closure_set(v___f_3885_, 2, v_toBind_3880_);
v___x_3886_ = lean_array_get_size(v_as_3876_);
v___x_3887_ = lean_nat_dec_le(v_stop_3878_, v___x_3886_);
if (v___x_3887_ == 0)
{
uint8_t v___x_3888_; 
v___x_3888_ = lean_nat_dec_lt(v_start_3877_, v___x_3886_);
if (v___x_3888_ == 0)
{
lean_object* v___x_3889_; 
lean_inc(v_toPure_3881_);
lean_dec_ref(v___f_3885_);
lean_dec_ref(v_as_3876_);
lean_dec_ref(v_inst_3874_);
v___x_3889_ = lean_apply_2(v_toPure_3881_, lean_box(0), v___x_3882_);
return v___x_3889_;
}
else
{
size_t v___x_3890_; size_t v___x_3891_; lean_object* v___x_3892_; 
v___x_3890_ = lean_usize_of_nat(v_start_3877_);
v___x_3891_ = lean_usize_of_nat(v___x_3886_);
v___x_3892_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3874_, v___f_3885_, v_as_3876_, v___x_3890_, v___x_3891_, v___x_3882_);
return v___x_3892_;
}
}
else
{
size_t v___x_3893_; size_t v___x_3894_; lean_object* v___x_3895_; 
v___x_3893_ = lean_usize_of_nat(v_start_3877_);
v___x_3894_ = lean_usize_of_nat(v_stop_3878_);
v___x_3895_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3874_, v___f_3885_, v_as_3876_, v___x_3893_, v___x_3894_, v___x_3882_);
return v___x_3895_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___boxed(lean_object* v_inst_3896_, lean_object* v_f_3897_, lean_object* v_as_3898_, lean_object* v_start_3899_, lean_object* v_stop_3900_){
_start:
{
lean_object* v_res_3901_; 
v_res_3901_ = l_Array_filterMapM___redArg(v_inst_3896_, v_f_3897_, v_as_3898_, v_start_3899_, v_stop_3900_);
lean_dec(v_stop_3900_);
lean_dec(v_start_3899_);
return v_res_3901_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM(lean_object* v_00_u03b1_3902_, lean_object* v_m_3903_, lean_object* v_00_u03b2_3904_, lean_object* v_inst_3905_, lean_object* v_f_3906_, lean_object* v_as_3907_, lean_object* v_start_3908_, lean_object* v_stop_3909_){
_start:
{
lean_object* v___x_3910_; 
v___x_3910_ = l_Array_filterMapM___redArg(v_inst_3905_, v_f_3906_, v_as_3907_, v_start_3908_, v_stop_3909_);
return v___x_3910_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___boxed(lean_object* v_00_u03b1_3911_, lean_object* v_m_3912_, lean_object* v_00_u03b2_3913_, lean_object* v_inst_3914_, lean_object* v_f_3915_, lean_object* v_as_3916_, lean_object* v_start_3917_, lean_object* v_stop_3918_){
_start:
{
lean_object* v_res_3919_; 
v_res_3919_ = l_Array_filterMapM(v_00_u03b1_3911_, v_m_3912_, v_00_u03b2_3913_, v_inst_3914_, v_f_3915_, v_as_3916_, v_start_3917_, v_stop_3918_);
lean_dec(v_stop_3918_);
lean_dec(v_start_3917_);
return v_res_3919_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___redArg(lean_object* v_f_3920_, lean_object* v_as_3921_, lean_object* v_start_3922_, lean_object* v_stop_3923_){
_start:
{
lean_object* v___f_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; 
v___f_3924_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3924_, 0, v_f_3920_);
v___x_3925_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3926_ = l_Array_filterMapM___redArg(v___x_3925_, v___f_3924_, v_as_3921_, v_start_3922_, v_stop_3923_);
return v___x_3926_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___redArg___boxed(lean_object* v_f_3927_, lean_object* v_as_3928_, lean_object* v_start_3929_, lean_object* v_stop_3930_){
_start:
{
lean_object* v_res_3931_; 
v_res_3931_ = l_Array_filterMap___redArg(v_f_3927_, v_as_3928_, v_start_3929_, v_stop_3930_);
lean_dec(v_stop_3930_);
lean_dec(v_start_3929_);
return v_res_3931_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap(lean_object* v_00_u03b1_3932_, lean_object* v_00_u03b2_3933_, lean_object* v_f_3934_, lean_object* v_as_3935_, lean_object* v_start_3936_, lean_object* v_stop_3937_){
_start:
{
lean_object* v___f_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; 
v___f_3938_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3938_, 0, v_f_3934_);
v___x_3939_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3940_ = l_Array_filterMapM___redArg(v___x_3939_, v___f_3938_, v_as_3935_, v_start_3936_, v_stop_3937_);
return v___x_3940_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___boxed(lean_object* v_00_u03b1_3941_, lean_object* v_00_u03b2_3942_, lean_object* v_f_3943_, lean_object* v_as_3944_, lean_object* v_start_3945_, lean_object* v_stop_3946_){
_start:
{
lean_object* v_res_3947_; 
v_res_3947_ = l_Array_filterMap(v_00_u03b1_3941_, v_00_u03b2_3942_, v_f_3943_, v_as_3944_, v_start_3945_, v_stop_3946_);
lean_dec(v_stop_3946_);
lean_dec(v_start_3945_);
return v_res_3947_;
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg___lam__0(lean_object* v_lt_3948_, lean_object* v_x1_3949_, lean_object* v_x2_3950_){
_start:
{
lean_object* v___x_3951_; uint8_t v___x_3952_; 
lean_inc(v_x2_3950_);
lean_inc(v_x1_3949_);
v___x_3951_ = lean_apply_2(v_lt_3948_, v_x1_3949_, v_x2_3950_);
v___x_3952_ = lean_unbox(v___x_3951_);
if (v___x_3952_ == 0)
{
lean_dec(v_x2_3950_);
return v_x1_3949_;
}
else
{
lean_dec(v_x1_3949_);
return v_x2_3950_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg(lean_object* v_as_3953_, lean_object* v_lt_3954_){
_start:
{
lean_object* v___x_3955_; lean_object* v___x_3956_; uint8_t v___x_3957_; 
v___x_3955_ = lean_unsigned_to_nat(0u);
v___x_3956_ = lean_array_get_size(v_as_3953_);
v___x_3957_ = lean_nat_dec_lt(v___x_3955_, v___x_3956_);
if (v___x_3957_ == 0)
{
lean_object* v___x_3958_; 
lean_dec_ref(v_lt_3954_);
lean_dec_ref(v_as_3953_);
v___x_3958_ = lean_box(0);
return v___x_3958_;
}
else
{
lean_object* v_a0_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; uint8_t v___x_3962_; 
v_a0_3959_ = lean_array_fget(v_as_3953_, v___x_3955_);
v___x_3960_ = lean_unsigned_to_nat(1u);
v___x_3961_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3962_ = lean_nat_dec_lt(v___x_3960_, v___x_3956_);
if (v___x_3962_ == 0)
{
lean_object* v___x_3963_; 
lean_dec_ref(v_lt_3954_);
lean_dec_ref(v_as_3953_);
v___x_3963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3963_, 0, v_a0_3959_);
return v___x_3963_;
}
else
{
lean_object* v___f_3964_; size_t v___x_3965_; size_t v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; 
v___f_3964_ = lean_alloc_closure((void*)(l_Array_getMax_x3f___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3964_, 0, v_lt_3954_);
v___x_3965_ = ((size_t)1ULL);
v___x_3966_ = lean_usize_of_nat(v___x_3956_);
v___x_3967_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3961_, v___f_3964_, v_as_3953_, v___x_3965_, v___x_3966_, v_a0_3959_);
v___x_3968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3968_, 0, v___x_3967_);
return v___x_3968_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f(lean_object* v_00_u03b1_3969_, lean_object* v_as_3970_, lean_object* v_lt_3971_){
_start:
{
lean_object* v___x_3972_; 
v___x_3972_ = l_Array_getMax_x3f___redArg(v_as_3970_, v_lt_3971_);
return v___x_3972_;
}
}
LEAN_EXPORT lean_object* l_Array_partition___redArg___lam__0(lean_object* v_p_3973_, lean_object* v_a_3974_, lean_object* v_x_3975_, lean_object* v___y_3976_){
_start:
{
lean_object* v_fst_3977_; lean_object* v_snd_3978_; lean_object* v___x_3980_; uint8_t v_isShared_3981_; uint8_t v_isSharedCheck_3994_; 
v_fst_3977_ = lean_ctor_get(v___y_3976_, 0);
v_snd_3978_ = lean_ctor_get(v___y_3976_, 1);
v_isSharedCheck_3994_ = !lean_is_exclusive(v___y_3976_);
if (v_isSharedCheck_3994_ == 0)
{
v___x_3980_ = v___y_3976_;
v_isShared_3981_ = v_isSharedCheck_3994_;
goto v_resetjp_3979_;
}
else
{
lean_inc(v_snd_3978_);
lean_inc(v_fst_3977_);
lean_dec(v___y_3976_);
v___x_3980_ = lean_box(0);
v_isShared_3981_ = v_isSharedCheck_3994_;
goto v_resetjp_3979_;
}
v_resetjp_3979_:
{
lean_object* v___x_3982_; uint8_t v___x_3983_; 
lean_inc(v_a_3974_);
v___x_3982_ = lean_apply_1(v_p_3973_, v_a_3974_);
v___x_3983_ = lean_unbox(v___x_3982_);
if (v___x_3983_ == 0)
{
lean_object* v___x_3984_; lean_object* v___x_3986_; 
v___x_3984_ = lean_array_push(v_snd_3978_, v_a_3974_);
if (v_isShared_3981_ == 0)
{
lean_ctor_set(v___x_3980_, 1, v___x_3984_);
v___x_3986_ = v___x_3980_;
goto v_reusejp_3985_;
}
else
{
lean_object* v_reuseFailAlloc_3988_; 
v_reuseFailAlloc_3988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3988_, 0, v_fst_3977_);
lean_ctor_set(v_reuseFailAlloc_3988_, 1, v___x_3984_);
v___x_3986_ = v_reuseFailAlloc_3988_;
goto v_reusejp_3985_;
}
v_reusejp_3985_:
{
lean_object* v___x_3987_; 
v___x_3987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3987_, 0, v___x_3986_);
return v___x_3987_;
}
}
else
{
lean_object* v___x_3989_; lean_object* v___x_3991_; 
v___x_3989_ = lean_array_push(v_fst_3977_, v_a_3974_);
if (v_isShared_3981_ == 0)
{
lean_ctor_set(v___x_3980_, 0, v___x_3989_);
v___x_3991_ = v___x_3980_;
goto v_reusejp_3990_;
}
else
{
lean_object* v_reuseFailAlloc_3993_; 
v_reuseFailAlloc_3993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3993_, 0, v___x_3989_);
lean_ctor_set(v_reuseFailAlloc_3993_, 1, v_snd_3978_);
v___x_3991_ = v_reuseFailAlloc_3993_;
goto v_reusejp_3990_;
}
v_reusejp_3990_:
{
lean_object* v___x_3992_; 
v___x_3992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3992_, 0, v___x_3991_);
return v___x_3992_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_partition___redArg(lean_object* v_p_3997_, lean_object* v_as_3998_){
_start:
{
lean_object* v___f_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; size_t v_sz_4002_; size_t v___x_4003_; lean_object* v___x_4004_; lean_object* v_fst_4005_; lean_object* v_snd_4006_; lean_object* v___x_4008_; uint8_t v_isShared_4009_; uint8_t v_isSharedCheck_4013_; 
v___f_3999_ = lean_alloc_closure((void*)(l_Array_partition___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3999_, 0, v_p_3997_);
v___x_4000_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4001_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v_sz_4002_ = lean_array_size(v_as_3998_);
v___x_4003_ = ((size_t)0ULL);
v___x_4004_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_4000_, v_as_3998_, v___f_3999_, v_sz_4002_, v___x_4003_, v___x_4001_);
v_fst_4005_ = lean_ctor_get(v___x_4004_, 0);
v_snd_4006_ = lean_ctor_get(v___x_4004_, 1);
v_isSharedCheck_4013_ = !lean_is_exclusive(v___x_4004_);
if (v_isSharedCheck_4013_ == 0)
{
v___x_4008_ = v___x_4004_;
v_isShared_4009_ = v_isSharedCheck_4013_;
goto v_resetjp_4007_;
}
else
{
lean_inc(v_snd_4006_);
lean_inc(v_fst_4005_);
lean_dec(v___x_4004_);
v___x_4008_ = lean_box(0);
v_isShared_4009_ = v_isSharedCheck_4013_;
goto v_resetjp_4007_;
}
v_resetjp_4007_:
{
lean_object* v___x_4011_; 
if (v_isShared_4009_ == 0)
{
v___x_4011_ = v___x_4008_;
goto v_reusejp_4010_;
}
else
{
lean_object* v_reuseFailAlloc_4012_; 
v_reuseFailAlloc_4012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4012_, 0, v_fst_4005_);
lean_ctor_set(v_reuseFailAlloc_4012_, 1, v_snd_4006_);
v___x_4011_ = v_reuseFailAlloc_4012_;
goto v_reusejp_4010_;
}
v_reusejp_4010_:
{
return v___x_4011_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_partition(lean_object* v_00_u03b1_4014_, lean_object* v_p_4015_, lean_object* v_as_4016_){
_start:
{
lean_object* v___f_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; size_t v_sz_4020_; size_t v___x_4021_; lean_object* v___x_4022_; lean_object* v_fst_4023_; lean_object* v_snd_4024_; lean_object* v___x_4026_; uint8_t v_isShared_4027_; uint8_t v_isSharedCheck_4031_; 
v___f_4017_ = lean_alloc_closure((void*)(l_Array_partition___redArg___lam__0), 4, 1);
lean_closure_set(v___f_4017_, 0, v_p_4015_);
v___x_4018_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4019_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v_sz_4020_ = lean_array_size(v_as_4016_);
v___x_4021_ = ((size_t)0ULL);
v___x_4022_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_4018_, v_as_4016_, v___f_4017_, v_sz_4020_, v___x_4021_, v___x_4019_);
v_fst_4023_ = lean_ctor_get(v___x_4022_, 0);
v_snd_4024_ = lean_ctor_get(v___x_4022_, 1);
v_isSharedCheck_4031_ = !lean_is_exclusive(v___x_4022_);
if (v_isSharedCheck_4031_ == 0)
{
v___x_4026_ = v___x_4022_;
v_isShared_4027_ = v_isSharedCheck_4031_;
goto v_resetjp_4025_;
}
else
{
lean_inc(v_snd_4024_);
lean_inc(v_fst_4023_);
lean_dec(v___x_4022_);
v___x_4026_ = lean_box(0);
v_isShared_4027_ = v_isSharedCheck_4031_;
goto v_resetjp_4025_;
}
v_resetjp_4025_:
{
lean_object* v___x_4029_; 
if (v_isShared_4027_ == 0)
{
v___x_4029_ = v___x_4026_;
goto v_reusejp_4028_;
}
else
{
lean_object* v_reuseFailAlloc_4030_; 
v_reuseFailAlloc_4030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4030_, 0, v_fst_4023_);
lean_ctor_set(v_reuseFailAlloc_4030_, 1, v_snd_4024_);
v___x_4029_ = v_reuseFailAlloc_4030_;
goto v_reusejp_4028_;
}
v_reusejp_4028_:
{
return v___x_4029_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_popWhile___redArg(lean_object* v_p_4032_, lean_object* v_as_4033_){
_start:
{
lean_object* v___x_4034_; lean_object* v___x_4035_; uint8_t v___x_4036_; 
v___x_4034_ = lean_unsigned_to_nat(0u);
v___x_4035_ = lean_array_get_size(v_as_4033_);
v___x_4036_ = lean_nat_dec_lt(v___x_4034_, v___x_4035_);
if (v___x_4036_ == 0)
{
lean_dec_ref(v_p_4032_);
return v_as_4033_;
}
else
{
lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; uint8_t v___x_4041_; 
v___x_4037_ = lean_unsigned_to_nat(1u);
v___x_4038_ = lean_nat_sub(v___x_4035_, v___x_4037_);
v___x_4039_ = lean_array_fget_borrowed(v_as_4033_, v___x_4038_);
lean_dec(v___x_4038_);
lean_inc_ref(v_p_4032_);
lean_inc(v___x_4039_);
v___x_4040_ = lean_apply_1(v_p_4032_, v___x_4039_);
v___x_4041_ = lean_unbox(v___x_4040_);
if (v___x_4041_ == 0)
{
lean_dec_ref(v_p_4032_);
return v_as_4033_;
}
else
{
lean_object* v___x_4042_; 
v___x_4042_ = lean_array_pop(v_as_4033_);
v_as_4033_ = v___x_4042_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_popWhile(lean_object* v_00_u03b1_4044_, lean_object* v_p_4045_, lean_object* v_as_4046_){
_start:
{
lean_object* v___x_4047_; 
v___x_4047_ = l_Array_popWhile___redArg(v_p_4045_, v_as_4046_);
return v___x_4047_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(lean_object* v_p_4048_, lean_object* v_as_4049_, lean_object* v_i_4050_, lean_object* v_acc_4051_){
_start:
{
lean_object* v___x_4052_; uint8_t v___x_4053_; 
v___x_4052_ = lean_array_get_size(v_as_4049_);
v___x_4053_ = lean_nat_dec_lt(v_i_4050_, v___x_4052_);
if (v___x_4053_ == 0)
{
lean_dec(v_i_4050_);
lean_dec_ref(v_p_4048_);
return v_acc_4051_;
}
else
{
lean_object* v_a_4054_; lean_object* v___x_4055_; uint8_t v___x_4056_; 
v_a_4054_ = lean_array_fget_borrowed(v_as_4049_, v_i_4050_);
lean_inc_ref(v_p_4048_);
lean_inc(v_a_4054_);
v___x_4055_ = lean_apply_1(v_p_4048_, v_a_4054_);
v___x_4056_ = lean_unbox(v___x_4055_);
if (v___x_4056_ == 0)
{
lean_dec(v_i_4050_);
lean_dec_ref(v_p_4048_);
return v_acc_4051_;
}
else
{
lean_object* v___x_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; 
v___x_4057_ = lean_unsigned_to_nat(1u);
v___x_4058_ = lean_nat_add(v_i_4050_, v___x_4057_);
lean_dec(v_i_4050_);
lean_inc(v_a_4054_);
v___x_4059_ = lean_array_push(v_acc_4051_, v_a_4054_);
v_i_4050_ = v___x_4058_;
v_acc_4051_ = v___x_4059_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg___boxed(lean_object* v_p_4061_, lean_object* v_as_4062_, lean_object* v_i_4063_, lean_object* v_acc_4064_){
_start:
{
lean_object* v_res_4065_; 
v_res_4065_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4061_, v_as_4062_, v_i_4063_, v_acc_4064_);
lean_dec_ref(v_as_4062_);
return v_res_4065_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go(lean_object* v_00_u03b1_4066_, lean_object* v_p_4067_, lean_object* v_as_4068_, lean_object* v_i_4069_, lean_object* v_acc_4070_){
_start:
{
lean_object* v___x_4071_; 
v___x_4071_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4067_, v_as_4068_, v_i_4069_, v_acc_4070_);
return v___x_4071_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___boxed(lean_object* v_00_u03b1_4072_, lean_object* v_p_4073_, lean_object* v_as_4074_, lean_object* v_i_4075_, lean_object* v_acc_4076_){
_start:
{
lean_object* v_res_4077_; 
v_res_4077_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go(v_00_u03b1_4072_, v_p_4073_, v_as_4074_, v_i_4075_, v_acc_4076_);
lean_dec_ref(v_as_4074_);
return v_res_4077_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg(lean_object* v_p_4078_, lean_object* v_as_4079_){
_start:
{
lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; 
v___x_4080_ = lean_unsigned_to_nat(0u);
v___x_4081_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4082_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4078_, v_as_4079_, v___x_4080_, v___x_4081_);
return v___x_4082_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg___boxed(lean_object* v_p_4083_, lean_object* v_as_4084_){
_start:
{
lean_object* v_res_4085_; 
v_res_4085_ = l_Array_takeWhile___redArg(v_p_4083_, v_as_4084_);
lean_dec_ref(v_as_4084_);
return v_res_4085_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile(lean_object* v_00_u03b1_4086_, lean_object* v_p_4087_, lean_object* v_as_4088_){
_start:
{
lean_object* v___x_4089_; 
v___x_4089_ = l_Array_takeWhile___redArg(v_p_4087_, v_as_4088_);
return v___x_4089_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___boxed(lean_object* v_00_u03b1_4090_, lean_object* v_p_4091_, lean_object* v_as_4092_){
_start:
{
lean_object* v_res_4093_; 
v_res_4093_ = l_Array_takeWhile(v_00_u03b1_4090_, v_p_4091_, v_as_4092_);
lean_dec_ref(v_as_4092_);
return v_res_4093_;
}
}
static lean_object* _init_l_Array_eraseIdx___auto__1(void){
_start:
{
lean_object* v___x_4094_; 
v___x_4094_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_4094_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx___redArg(lean_object* v_xs_4095_, lean_object* v_i_4096_){
_start:
{
lean_object* v___x_4097_; lean_object* v___x_4098_; lean_object* v___x_4099_; uint8_t v___x_4100_; 
v___x_4097_ = lean_unsigned_to_nat(1u);
v___x_4098_ = lean_nat_add(v_i_4096_, v___x_4097_);
v___x_4099_ = lean_array_get_size(v_xs_4095_);
v___x_4100_ = lean_nat_dec_lt(v___x_4098_, v___x_4099_);
if (v___x_4100_ == 0)
{
lean_object* v___x_4101_; 
lean_dec(v___x_4098_);
lean_dec(v_i_4096_);
v___x_4101_ = lean_array_pop(v_xs_4095_);
return v___x_4101_;
}
else
{
lean_object* v_xs_x27_4102_; 
v_xs_x27_4102_ = lean_array_fswap(v_xs_4095_, v___x_4098_, v_i_4096_);
lean_dec(v_i_4096_);
v_xs_4095_ = v_xs_x27_4102_;
v_i_4096_ = v___x_4098_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx(lean_object* v_00_u03b1_4104_, lean_object* v_xs_4105_, lean_object* v_i_4106_, lean_object* v_h_4107_){
_start:
{
lean_object* v___x_4108_; 
v___x_4108_ = l_Array_eraseIdx___redArg(v_xs_4105_, v_i_4106_);
return v___x_4108_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds___redArg(lean_object* v_xs_4109_, lean_object* v_i_4110_){
_start:
{
lean_object* v___x_4111_; uint8_t v___x_4112_; 
v___x_4111_ = lean_array_get_size(v_xs_4109_);
v___x_4112_ = lean_nat_dec_lt(v_i_4110_, v___x_4111_);
if (v___x_4112_ == 0)
{
lean_dec(v_i_4110_);
return v_xs_4109_;
}
else
{
lean_object* v___x_4113_; 
v___x_4113_ = l_Array_eraseIdx___redArg(v_xs_4109_, v_i_4110_);
return v___x_4113_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds(lean_object* v_00_u03b1_4114_, lean_object* v_xs_4115_, lean_object* v_i_4116_){
_start:
{
lean_object* v___x_4117_; 
v___x_4117_ = l_Array_eraseIdxIfInBounds___redArg(v_xs_4115_, v_i_4116_);
return v___x_4117_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(lean_object* v_msg_4118_){
_start:
{
lean_object* v___x_4119_; lean_object* v___x_4120_; 
v___x_4119_ = lean_obj_once(&l_Array_instInhabited___closed__0, &l_Array_instInhabited___closed__0_once, _init_l_Array_instInhabited___closed__0);
v___x_4120_ = lean_panic_fn_borrowed(v___x_4119_, v_msg_4118_);
return v___x_4120_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0(lean_object* v_00_u03b1_4121_, lean_object* v_msg_4122_){
_start:
{
lean_object* v___x_4123_; 
v___x_4123_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v_msg_4122_);
return v___x_4123_;
}
}
static lean_object* _init_l_Array_eraseIdx_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_4126_; lean_object* v___x_4127_; lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___x_4130_; lean_object* v___x_4131_; 
v___x_4126_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__1));
v___x_4127_ = lean_unsigned_to_nat(47u);
v___x_4128_ = lean_unsigned_to_nat(1874u);
v___x_4129_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__0));
v___x_4130_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_4131_ = l_mkPanicMessageWithDecl(v___x_4130_, v___x_4129_, v___x_4128_, v___x_4127_, v___x_4126_);
return v___x_4131_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21___redArg(lean_object* v_xs_4132_, lean_object* v_i_4133_){
_start:
{
lean_object* v___x_4134_; uint8_t v___x_4135_; 
v___x_4134_ = lean_array_get_size(v_xs_4132_);
v___x_4135_ = lean_nat_dec_lt(v_i_4133_, v___x_4134_);
if (v___x_4135_ == 0)
{
lean_object* v___x_4136_; lean_object* v___x_4137_; 
lean_dec(v_i_4133_);
lean_dec_ref(v_xs_4132_);
v___x_4136_ = lean_obj_once(&l_Array_eraseIdx_x21___redArg___closed__2, &l_Array_eraseIdx_x21___redArg___closed__2_once, _init_l_Array_eraseIdx_x21___redArg___closed__2);
v___x_4137_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v___x_4136_);
return v___x_4137_;
}
else
{
lean_object* v___x_4138_; 
v___x_4138_ = l_Array_eraseIdx___redArg(v_xs_4132_, v_i_4133_);
return v___x_4138_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21(lean_object* v_00_u03b1_4139_, lean_object* v_xs_4140_, lean_object* v_i_4141_){
_start:
{
lean_object* v___x_4142_; 
v___x_4142_ = l_Array_eraseIdx_x21___redArg(v_xs_4140_, v_i_4141_);
return v___x_4142_;
}
}
LEAN_EXPORT lean_object* l_Array_erase___redArg(lean_object* v_inst_4143_, lean_object* v_as_4144_, lean_object* v_a_4145_){
_start:
{
lean_object* v___x_4146_; 
v___x_4146_ = l_Array_finIdxOf_x3f___redArg(v_inst_4143_, v_as_4144_, v_a_4145_);
if (lean_obj_tag(v___x_4146_) == 0)
{
return v_as_4144_;
}
else
{
lean_object* v_val_4147_; lean_object* v___x_4148_; 
v_val_4147_ = lean_ctor_get(v___x_4146_, 0);
lean_inc(v_val_4147_);
lean_dec_ref_known(v___x_4146_, 1);
v___x_4148_ = l_Array_eraseIdx___redArg(v_as_4144_, v_val_4147_);
return v___x_4148_;
}
}
}
LEAN_EXPORT lean_object* l_Array_erase(lean_object* v_00_u03b1_4149_, lean_object* v_inst_4150_, lean_object* v_as_4151_, lean_object* v_a_4152_){
_start:
{
lean_object* v___x_4153_; 
v___x_4153_ = l_Array_erase___redArg(v_inst_4150_, v_as_4151_, v_a_4152_);
return v___x_4153_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseP___redArg(lean_object* v_as_4154_, lean_object* v_p_4155_){
_start:
{
lean_object* v___x_4156_; lean_object* v___x_4157_; 
v___x_4156_ = lean_unsigned_to_nat(0u);
v___x_4157_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_4155_, v_as_4154_, v___x_4156_);
if (lean_obj_tag(v___x_4157_) == 0)
{
return v_as_4154_;
}
else
{
lean_object* v_val_4158_; lean_object* v___x_4159_; 
v_val_4158_ = lean_ctor_get(v___x_4157_, 0);
lean_inc(v_val_4158_);
lean_dec_ref_known(v___x_4157_, 1);
v___x_4159_ = l_Array_eraseIdx___redArg(v_as_4154_, v_val_4158_);
return v___x_4159_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseP(lean_object* v_00_u03b1_4160_, lean_object* v_as_4161_, lean_object* v_p_4162_){
_start:
{
lean_object* v___x_4163_; 
v___x_4163_ = l_Array_eraseP___redArg(v_as_4161_, v_p_4162_);
return v___x_4163_;
}
}
static lean_object* _init_l_Array_insertIdx___auto__1(void){
_start:
{
lean_object* v___x_4164_; 
v___x_4164_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_4164_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(lean_object* v_i_4165_, lean_object* v_as_4166_, lean_object* v_j_4167_){
_start:
{
uint8_t v___x_4168_; 
v___x_4168_ = lean_nat_dec_lt(v_i_4165_, v_j_4167_);
if (v___x_4168_ == 0)
{
lean_dec(v_j_4167_);
return v_as_4166_;
}
else
{
lean_object* v___x_4169_; lean_object* v___x_4170_; lean_object* v_as_4171_; 
v___x_4169_ = lean_unsigned_to_nat(1u);
v___x_4170_ = lean_nat_sub(v_j_4167_, v___x_4169_);
v_as_4171_ = lean_array_fswap(v_as_4166_, v___x_4170_, v_j_4167_);
lean_dec(v_j_4167_);
v_as_4166_ = v_as_4171_;
v_j_4167_ = v___x_4170_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg___boxed(lean_object* v_i_4173_, lean_object* v_as_4174_, lean_object* v_j_4175_){
_start:
{
lean_object* v_res_4176_; 
v_res_4176_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4173_, v_as_4174_, v_j_4175_);
lean_dec(v_i_4173_);
return v_res_4176_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_object* v_00_u03b1_4177_, lean_object* v_i_4178_, lean_object* v_as_4179_, lean_object* v_j_4180_){
_start:
{
lean_object* v___x_4181_; 
v___x_4181_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4178_, v_as_4179_, v_j_4180_);
return v___x_4181_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___boxed(lean_object* v_00_u03b1_4182_, lean_object* v_i_4183_, lean_object* v_as_4184_, lean_object* v_j_4185_){
_start:
{
lean_object* v_res_4186_; 
v_res_4186_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(v_00_u03b1_4182_, v_i_4183_, v_as_4184_, v_j_4185_);
lean_dec(v_i_4183_);
return v_res_4186_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg(lean_object* v_as_4187_, lean_object* v_i_4188_, lean_object* v_a_4189_){
_start:
{
lean_object* v_j_4190_; lean_object* v_as_4191_; lean_object* v___x_4192_; 
v_j_4190_ = lean_array_get_size(v_as_4187_);
v_as_4191_ = lean_array_push(v_as_4187_, v_a_4189_);
v___x_4192_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4188_, v_as_4191_, v_j_4190_);
return v___x_4192_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg___boxed(lean_object* v_as_4193_, lean_object* v_i_4194_, lean_object* v_a_4195_){
_start:
{
lean_object* v_res_4196_; 
v_res_4196_ = l_Array_insertIdx___redArg(v_as_4193_, v_i_4194_, v_a_4195_);
lean_dec(v_i_4194_);
return v_res_4196_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx(lean_object* v_00_u03b1_4197_, lean_object* v_as_4198_, lean_object* v_i_4199_, lean_object* v_a_4200_, lean_object* v_x_4201_){
_start:
{
lean_object* v_j_4202_; lean_object* v_as_4203_; lean_object* v___x_4204_; 
v_j_4202_ = lean_array_get_size(v_as_4198_);
v_as_4203_ = lean_array_push(v_as_4198_, v_a_4200_);
v___x_4204_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4199_, v_as_4203_, v_j_4202_);
return v___x_4204_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___boxed(lean_object* v_00_u03b1_4205_, lean_object* v_as_4206_, lean_object* v_i_4207_, lean_object* v_a_4208_, lean_object* v_x_4209_){
_start:
{
lean_object* v_res_4210_; 
v_res_4210_ = l_Array_insertIdx(v_00_u03b1_4205_, v_as_4206_, v_i_4207_, v_a_4208_, v_x_4209_);
lean_dec(v_i_4207_);
return v_res_4210_;
}
}
static lean_object* _init_l_Array_insertIdx_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; lean_object* v___x_4217_; 
v___x_4212_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__1));
v___x_4213_ = lean_unsigned_to_nat(7u);
v___x_4214_ = lean_unsigned_to_nat(1956u);
v___x_4215_ = ((lean_object*)(l_Array_insertIdx_x21___redArg___closed__0));
v___x_4216_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_4217_ = l_mkPanicMessageWithDecl(v___x_4216_, v___x_4215_, v___x_4214_, v___x_4213_, v___x_4212_);
return v___x_4217_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg(lean_object* v_as_4218_, lean_object* v_i_4219_, lean_object* v_a_4220_){
_start:
{
lean_object* v___x_4221_; uint8_t v___x_4222_; 
v___x_4221_ = lean_array_get_size(v_as_4218_);
v___x_4222_ = lean_nat_dec_le(v_i_4219_, v___x_4221_);
if (v___x_4222_ == 0)
{
lean_object* v___x_4223_; lean_object* v___x_4224_; 
lean_dec(v_a_4220_);
lean_dec_ref(v_as_4218_);
v___x_4223_ = lean_obj_once(&l_Array_insertIdx_x21___redArg___closed__1, &l_Array_insertIdx_x21___redArg___closed__1_once, _init_l_Array_insertIdx_x21___redArg___closed__1);
v___x_4224_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v___x_4223_);
return v___x_4224_;
}
else
{
lean_object* v_as_4225_; lean_object* v___x_4226_; 
v_as_4225_ = lean_array_push(v_as_4218_, v_a_4220_);
v___x_4226_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4219_, v_as_4225_, v___x_4221_);
return v___x_4226_;
}
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg___boxed(lean_object* v_as_4227_, lean_object* v_i_4228_, lean_object* v_a_4229_){
_start:
{
lean_object* v_res_4230_; 
v_res_4230_ = l_Array_insertIdx_x21___redArg(v_as_4227_, v_i_4228_, v_a_4229_);
lean_dec(v_i_4228_);
return v_res_4230_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21(lean_object* v_00_u03b1_4231_, lean_object* v_as_4232_, lean_object* v_i_4233_, lean_object* v_a_4234_){
_start:
{
lean_object* v___x_4235_; 
v___x_4235_ = l_Array_insertIdx_x21___redArg(v_as_4232_, v_i_4233_, v_a_4234_);
return v___x_4235_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___boxed(lean_object* v_00_u03b1_4236_, lean_object* v_as_4237_, lean_object* v_i_4238_, lean_object* v_a_4239_){
_start:
{
lean_object* v_res_4240_; 
v_res_4240_ = l_Array_insertIdx_x21(v_00_u03b1_4236_, v_as_4237_, v_i_4238_, v_a_4239_);
lean_dec(v_i_4238_);
return v_res_4240_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg(lean_object* v_as_4241_, lean_object* v_i_4242_, lean_object* v_a_4243_){
_start:
{
lean_object* v___x_4244_; uint8_t v___x_4245_; 
v___x_4244_ = lean_array_get_size(v_as_4241_);
v___x_4245_ = lean_nat_dec_le(v_i_4242_, v___x_4244_);
if (v___x_4245_ == 0)
{
lean_dec(v_a_4243_);
return v_as_4241_;
}
else
{
lean_object* v_as_4246_; lean_object* v___x_4247_; 
v_as_4246_ = lean_array_push(v_as_4241_, v_a_4243_);
v___x_4247_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4242_, v_as_4246_, v___x_4244_);
return v___x_4247_;
}
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg___boxed(lean_object* v_as_4248_, lean_object* v_i_4249_, lean_object* v_a_4250_){
_start:
{
lean_object* v_res_4251_; 
v_res_4251_ = l_Array_insertIdxIfInBounds___redArg(v_as_4248_, v_i_4249_, v_a_4250_);
lean_dec(v_i_4249_);
return v_res_4251_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds(lean_object* v_00_u03b1_4252_, lean_object* v_as_4253_, lean_object* v_i_4254_, lean_object* v_a_4255_){
_start:
{
lean_object* v___x_4256_; 
v___x_4256_ = l_Array_insertIdxIfInBounds___redArg(v_as_4253_, v_i_4254_, v_a_4255_);
return v___x_4256_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___boxed(lean_object* v_00_u03b1_4257_, lean_object* v_as_4258_, lean_object* v_i_4259_, lean_object* v_a_4260_){
_start:
{
lean_object* v_res_4261_; 
v_res_4261_ = l_Array_insertIdxIfInBounds(v_00_u03b1_4257_, v_as_4258_, v_i_4259_, v_a_4260_);
lean_dec(v_i_4259_);
return v_res_4261_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux___redArg(lean_object* v_inst_4262_, lean_object* v_as_4263_, lean_object* v_bs_4264_, lean_object* v_i_4265_){
_start:
{
lean_object* v___x_4266_; uint8_t v___x_4267_; 
v___x_4266_ = lean_array_get_size(v_as_4263_);
v___x_4267_ = lean_nat_dec_lt(v_i_4265_, v___x_4266_);
if (v___x_4267_ == 0)
{
uint8_t v___x_4268_; 
lean_dec(v_i_4265_);
lean_dec_ref(v_inst_4262_);
v___x_4268_ = 1;
return v___x_4268_;
}
else
{
lean_object* v_a_4269_; lean_object* v_b_4270_; lean_object* v___x_4271_; uint8_t v___x_4272_; 
v_a_4269_ = lean_array_fget_borrowed(v_as_4263_, v_i_4265_);
v_b_4270_ = lean_array_fget_borrowed(v_bs_4264_, v_i_4265_);
lean_inc_ref(v_inst_4262_);
lean_inc(v_b_4270_);
lean_inc(v_a_4269_);
v___x_4271_ = lean_apply_2(v_inst_4262_, v_a_4269_, v_b_4270_);
v___x_4272_ = lean_unbox(v___x_4271_);
if (v___x_4272_ == 0)
{
uint8_t v___x_4273_; 
lean_dec(v_i_4265_);
lean_dec_ref(v_inst_4262_);
v___x_4273_ = lean_unbox(v___x_4271_);
return v___x_4273_;
}
else
{
lean_object* v___x_4274_; lean_object* v___x_4275_; 
v___x_4274_ = lean_unsigned_to_nat(1u);
v___x_4275_ = lean_nat_add(v_i_4265_, v___x_4274_);
lean_dec(v_i_4265_);
v_i_4265_ = v___x_4275_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___redArg___boxed(lean_object* v_inst_4277_, lean_object* v_as_4278_, lean_object* v_bs_4279_, lean_object* v_i_4280_){
_start:
{
uint8_t v_res_4281_; lean_object* v_r_4282_; 
v_res_4281_ = l_Array_isPrefixOfAux___redArg(v_inst_4277_, v_as_4278_, v_bs_4279_, v_i_4280_);
lean_dec_ref(v_bs_4279_);
lean_dec_ref(v_as_4278_);
v_r_4282_ = lean_box(v_res_4281_);
return v_r_4282_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux(lean_object* v_00_u03b1_4283_, lean_object* v_inst_4284_, lean_object* v_as_4285_, lean_object* v_bs_4286_, lean_object* v_hle_4287_, lean_object* v_i_4288_){
_start:
{
uint8_t v___x_4289_; 
v___x_4289_ = l_Array_isPrefixOfAux___redArg(v_inst_4284_, v_as_4285_, v_bs_4286_, v_i_4288_);
return v___x_4289_;
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___boxed(lean_object* v_00_u03b1_4290_, lean_object* v_inst_4291_, lean_object* v_as_4292_, lean_object* v_bs_4293_, lean_object* v_hle_4294_, lean_object* v_i_4295_){
_start:
{
uint8_t v_res_4296_; lean_object* v_r_4297_; 
v_res_4296_ = l_Array_isPrefixOfAux(v_00_u03b1_4290_, v_inst_4291_, v_as_4292_, v_bs_4293_, v_hle_4294_, v_i_4295_);
lean_dec_ref(v_bs_4293_);
lean_dec_ref(v_as_4292_);
v_r_4297_ = lean_box(v_res_4296_);
return v_r_4297_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOf___redArg(lean_object* v_inst_4298_, lean_object* v_as_4299_, lean_object* v_bs_4300_){
_start:
{
lean_object* v___x_4301_; lean_object* v___x_4302_; uint8_t v___x_4303_; 
v___x_4301_ = lean_array_get_size(v_as_4299_);
v___x_4302_ = lean_array_get_size(v_bs_4300_);
v___x_4303_ = lean_nat_dec_le(v___x_4301_, v___x_4302_);
if (v___x_4303_ == 0)
{
lean_dec_ref(v_inst_4298_);
return v___x_4303_;
}
else
{
lean_object* v___x_4304_; uint8_t v___x_4305_; 
v___x_4304_ = lean_unsigned_to_nat(0u);
v___x_4305_ = l_Array_isPrefixOfAux___redArg(v_inst_4298_, v_as_4299_, v_bs_4300_, v___x_4304_);
return v___x_4305_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOf___redArg___boxed(lean_object* v_inst_4306_, lean_object* v_as_4307_, lean_object* v_bs_4308_){
_start:
{
uint8_t v_res_4309_; lean_object* v_r_4310_; 
v_res_4309_ = l_Array_isPrefixOf___redArg(v_inst_4306_, v_as_4307_, v_bs_4308_);
lean_dec_ref(v_bs_4308_);
lean_dec_ref(v_as_4307_);
v_r_4310_ = lean_box(v_res_4309_);
return v_r_4310_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOf(lean_object* v_00_u03b1_4311_, lean_object* v_inst_4312_, lean_object* v_as_4313_, lean_object* v_bs_4314_){
_start:
{
uint8_t v___x_4315_; 
v___x_4315_ = l_Array_isPrefixOf___redArg(v_inst_4312_, v_as_4313_, v_bs_4314_);
return v___x_4315_;
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOf___boxed(lean_object* v_00_u03b1_4316_, lean_object* v_inst_4317_, lean_object* v_as_4318_, lean_object* v_bs_4319_){
_start:
{
uint8_t v_res_4320_; lean_object* v_r_4321_; 
v_res_4320_ = l_Array_isPrefixOf(v_00_u03b1_4316_, v_inst_4317_, v_as_4318_, v_bs_4319_);
lean_dec_ref(v_bs_4319_);
lean_dec_ref(v_as_4318_);
v_r_4321_ = lean_box(v_res_4320_);
return v_r_4321_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0___boxed(lean_object* v_i_4322_, lean_object* v_cs_4323_, lean_object* v_inst_4324_, lean_object* v_as_4325_, lean_object* v_bs_4326_, lean_object* v_f_4327_, lean_object* v_____do__lift_4328_){
_start:
{
lean_object* v_res_4329_; 
v_res_4329_ = l_Array_zipWithMAux___redArg___lam__0(v_i_4322_, v_cs_4323_, v_inst_4324_, v_as_4325_, v_bs_4326_, v_f_4327_, v_____do__lift_4328_);
lean_dec(v_i_4322_);
return v_res_4329_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg(lean_object* v_inst_4330_, lean_object* v_as_4331_, lean_object* v_bs_4332_, lean_object* v_f_4333_, lean_object* v_i_4334_, lean_object* v_cs_4335_){
_start:
{
lean_object* v_toApplicative_4336_; lean_object* v_toBind_4337_; lean_object* v_toPure_4338_; lean_object* v___x_4339_; uint8_t v___x_4340_; 
v_toApplicative_4336_ = lean_ctor_get(v_inst_4330_, 0);
v_toBind_4337_ = lean_ctor_get(v_inst_4330_, 1);
lean_inc(v_toBind_4337_);
v_toPure_4338_ = lean_ctor_get(v_toApplicative_4336_, 1);
v___x_4339_ = lean_array_get_size(v_as_4331_);
v___x_4340_ = lean_nat_dec_lt(v_i_4334_, v___x_4339_);
if (v___x_4340_ == 0)
{
lean_object* v___x_4341_; 
lean_inc(v_toPure_4338_);
lean_dec(v_toBind_4337_);
lean_dec(v_i_4334_);
lean_dec(v_f_4333_);
lean_dec_ref(v_bs_4332_);
lean_dec_ref(v_as_4331_);
lean_dec_ref(v_inst_4330_);
v___x_4341_ = lean_apply_2(v_toPure_4338_, lean_box(0), v_cs_4335_);
return v___x_4341_;
}
else
{
lean_object* v___x_4342_; uint8_t v___x_4343_; 
v___x_4342_ = lean_array_get_size(v_bs_4332_);
v___x_4343_ = lean_nat_dec_lt(v_i_4334_, v___x_4342_);
if (v___x_4343_ == 0)
{
lean_object* v___x_4344_; 
lean_inc(v_toPure_4338_);
lean_dec(v_toBind_4337_);
lean_dec(v_i_4334_);
lean_dec(v_f_4333_);
lean_dec_ref(v_bs_4332_);
lean_dec_ref(v_as_4331_);
lean_dec_ref(v_inst_4330_);
v___x_4344_ = lean_apply_2(v_toPure_4338_, lean_box(0), v_cs_4335_);
return v___x_4344_;
}
else
{
lean_object* v___f_4345_; lean_object* v_a_4346_; lean_object* v_b_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; 
lean_inc(v_f_4333_);
lean_inc_ref(v_bs_4332_);
lean_inc_ref(v_as_4331_);
lean_inc(v_i_4334_);
v___f_4345_ = lean_alloc_closure((void*)(l_Array_zipWithMAux___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_4345_, 0, v_i_4334_);
lean_closure_set(v___f_4345_, 1, v_cs_4335_);
lean_closure_set(v___f_4345_, 2, v_inst_4330_);
lean_closure_set(v___f_4345_, 3, v_as_4331_);
lean_closure_set(v___f_4345_, 4, v_bs_4332_);
lean_closure_set(v___f_4345_, 5, v_f_4333_);
v_a_4346_ = lean_array_fget(v_as_4331_, v_i_4334_);
lean_dec_ref(v_as_4331_);
v_b_4347_ = lean_array_fget(v_bs_4332_, v_i_4334_);
lean_dec(v_i_4334_);
lean_dec_ref(v_bs_4332_);
v___x_4348_ = lean_apply_2(v_f_4333_, v_a_4346_, v_b_4347_);
v___x_4349_ = lean_apply_4(v_toBind_4337_, lean_box(0), lean_box(0), v___x_4348_, v___f_4345_);
return v___x_4349_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0(lean_object* v_i_4350_, lean_object* v_cs_4351_, lean_object* v_inst_4352_, lean_object* v_as_4353_, lean_object* v_bs_4354_, lean_object* v_f_4355_, lean_object* v_____do__lift_4356_){
_start:
{
lean_object* v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; 
v___x_4357_ = lean_unsigned_to_nat(1u);
v___x_4358_ = lean_nat_add(v_i_4350_, v___x_4357_);
v___x_4359_ = lean_array_push(v_cs_4351_, v_____do__lift_4356_);
v___x_4360_ = l_Array_zipWithMAux___redArg(v_inst_4352_, v_as_4353_, v_bs_4354_, v_f_4355_, v___x_4358_, v___x_4359_);
return v___x_4360_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux(lean_object* v_00_u03b1_4361_, lean_object* v_00_u03b2_4362_, lean_object* v_00_u03b3_4363_, lean_object* v_m_4364_, lean_object* v_inst_4365_, lean_object* v_as_4366_, lean_object* v_bs_4367_, lean_object* v_f_4368_, lean_object* v_i_4369_, lean_object* v_cs_4370_){
_start:
{
lean_object* v___x_4371_; 
v___x_4371_ = l_Array_zipWithMAux___redArg(v_inst_4365_, v_as_4366_, v_bs_4367_, v_f_4368_, v_i_4369_, v_cs_4370_);
return v___x_4371_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWith___redArg(lean_object* v_f_4372_, lean_object* v_as_4373_, lean_object* v_bs_4374_){
_start:
{
lean_object* v___f_4375_; lean_object* v___x_4376_; lean_object* v___x_4377_; lean_object* v___x_4378_; lean_object* v___x_4379_; 
v___f_4375_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4375_, 0, v_f_4372_);
v___x_4376_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4377_ = lean_unsigned_to_nat(0u);
v___x_4378_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4379_ = l_Array_zipWithMAux___redArg(v___x_4376_, v_as_4373_, v_bs_4374_, v___f_4375_, v___x_4377_, v___x_4378_);
return v___x_4379_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWith(lean_object* v_00_u03b1_4380_, lean_object* v_00_u03b2_4381_, lean_object* v_00_u03b3_4382_, lean_object* v_f_4383_, lean_object* v_as_4384_, lean_object* v_bs_4385_){
_start:
{
lean_object* v___f_4386_; lean_object* v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; 
v___f_4386_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4386_, 0, v_f_4383_);
v___x_4387_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4388_ = lean_unsigned_to_nat(0u);
v___x_4389_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4390_ = l_Array_zipWithMAux___redArg(v___x_4387_, v_as_4384_, v_bs_4385_, v___f_4386_, v___x_4388_, v___x_4389_);
return v___x_4390_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(lean_object* v_as_4391_, lean_object* v_bs_4392_, lean_object* v_i_4393_, lean_object* v_cs_4394_){
_start:
{
lean_object* v___x_4395_; uint8_t v___x_4396_; 
v___x_4395_ = lean_array_get_size(v_as_4391_);
v___x_4396_ = lean_nat_dec_lt(v_i_4393_, v___x_4395_);
if (v___x_4396_ == 0)
{
lean_dec(v_i_4393_);
return v_cs_4394_;
}
else
{
lean_object* v___x_4397_; uint8_t v___x_4398_; 
v___x_4397_ = lean_array_get_size(v_bs_4392_);
v___x_4398_ = lean_nat_dec_lt(v_i_4393_, v___x_4397_);
if (v___x_4398_ == 0)
{
lean_dec(v_i_4393_);
return v_cs_4394_;
}
else
{
lean_object* v_a_4399_; lean_object* v_b_4400_; lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; 
v_a_4399_ = lean_array_fget_borrowed(v_as_4391_, v_i_4393_);
v_b_4400_ = lean_array_fget_borrowed(v_bs_4392_, v_i_4393_);
lean_inc(v_b_4400_);
lean_inc(v_a_4399_);
v___x_4401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4401_, 0, v_a_4399_);
lean_ctor_set(v___x_4401_, 1, v_b_4400_);
v___x_4402_ = lean_unsigned_to_nat(1u);
v___x_4403_ = lean_nat_add(v_i_4393_, v___x_4402_);
lean_dec(v_i_4393_);
v___x_4404_ = lean_array_push(v_cs_4394_, v___x_4401_);
v_i_4393_ = v___x_4403_;
v_cs_4394_ = v___x_4404_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg___boxed(lean_object* v_as_4406_, lean_object* v_bs_4407_, lean_object* v_i_4408_, lean_object* v_cs_4409_){
_start:
{
lean_object* v_res_4410_; 
v_res_4410_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4406_, v_bs_4407_, v_i_4408_, v_cs_4409_);
lean_dec_ref(v_bs_4407_);
lean_dec_ref(v_as_4406_);
return v_res_4410_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___redArg(lean_object* v_as_4413_, lean_object* v_bs_4414_){
_start:
{
lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; 
v___x_4415_ = lean_unsigned_to_nat(0u);
v___x_4416_ = ((lean_object*)(l_Array_zip___redArg___closed__0));
v___x_4417_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4413_, v_bs_4414_, v___x_4415_, v___x_4416_);
return v___x_4417_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___redArg___boxed(lean_object* v_as_4418_, lean_object* v_bs_4419_){
_start:
{
lean_object* v_res_4420_; 
v_res_4420_ = l_Array_zip___redArg(v_as_4418_, v_bs_4419_);
lean_dec_ref(v_bs_4419_);
lean_dec_ref(v_as_4418_);
return v_res_4420_;
}
}
LEAN_EXPORT lean_object* l_Array_zip(lean_object* v_00_u03b1_4421_, lean_object* v_00_u03b2_4422_, lean_object* v_as_4423_, lean_object* v_bs_4424_){
_start:
{
lean_object* v___x_4425_; 
v___x_4425_ = l_Array_zip___redArg(v_as_4423_, v_bs_4424_);
return v___x_4425_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___boxed(lean_object* v_00_u03b1_4426_, lean_object* v_00_u03b2_4427_, lean_object* v_as_4428_, lean_object* v_bs_4429_){
_start:
{
lean_object* v_res_4430_; 
v_res_4430_ = l_Array_zip(v_00_u03b1_4426_, v_00_u03b2_4427_, v_as_4428_, v_bs_4429_);
lean_dec_ref(v_bs_4429_);
lean_dec_ref(v_as_4428_);
return v_res_4430_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0(lean_object* v_00_u03b1_4431_, lean_object* v_00_u03b2_4432_, lean_object* v_as_4433_, lean_object* v_bs_4434_, lean_object* v_i_4435_, lean_object* v_cs_4436_){
_start:
{
lean_object* v___x_4437_; 
v___x_4437_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4433_, v_bs_4434_, v_i_4435_, v_cs_4436_);
return v___x_4437_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___boxed(lean_object* v_00_u03b1_4438_, lean_object* v_00_u03b2_4439_, lean_object* v_as_4440_, lean_object* v_bs_4441_, lean_object* v_i_4442_, lean_object* v_cs_4443_){
_start:
{
lean_object* v_res_4444_; 
v_res_4444_ = l_Array_zipWithMAux___at___00Array_zip_spec__0(v_00_u03b1_4438_, v_00_u03b2_4439_, v_as_4440_, v_bs_4441_, v_i_4442_, v_cs_4443_);
lean_dec_ref(v_bs_4441_);
lean_dec_ref(v_as_4440_);
return v_res_4444_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(lean_object* v_f_4445_, lean_object* v_as_4446_, lean_object* v_bs_4447_, lean_object* v_i_4448_, lean_object* v_cs_4449_){
_start:
{
lean_object* v___y_4451_; lean_object* v___y_4452_; lean_object* v___y_4459_; lean_object* v___y_4466_; lean_object* v___x_4473_; lean_object* v___x_4474_; uint8_t v___x_4475_; 
v___x_4473_ = lean_array_get_size(v_as_4446_);
v___x_4474_ = lean_array_get_size(v_bs_4447_);
v___x_4475_ = lean_nat_dec_le(v___x_4473_, v___x_4474_);
if (v___x_4475_ == 0)
{
v___y_4466_ = v___x_4473_;
goto v___jp_4465_;
}
else
{
v___y_4466_ = v___x_4474_;
goto v___jp_4465_;
}
v___jp_4450_:
{
lean_object* v___x_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___x_4456_; 
v___x_4453_ = lean_unsigned_to_nat(1u);
v___x_4454_ = lean_nat_add(v_i_4448_, v___x_4453_);
lean_dec(v_i_4448_);
lean_inc(v_f_4445_);
v___x_4455_ = lean_apply_2(v_f_4445_, v___y_4451_, v___y_4452_);
v___x_4456_ = lean_array_push(v_cs_4449_, v___x_4455_);
v_i_4448_ = v___x_4454_;
v_cs_4449_ = v___x_4456_;
goto _start;
}
v___jp_4458_:
{
lean_object* v___x_4460_; uint8_t v___x_4461_; 
v___x_4460_ = lean_array_get_size(v_bs_4447_);
v___x_4461_ = lean_nat_dec_lt(v_i_4448_, v___x_4460_);
if (v___x_4461_ == 0)
{
lean_object* v___x_4462_; 
v___x_4462_ = lean_box(0);
v___y_4451_ = v___y_4459_;
v___y_4452_ = v___x_4462_;
goto v___jp_4450_;
}
else
{
lean_object* v___x_4463_; lean_object* v___x_4464_; 
v___x_4463_ = lean_array_fget_borrowed(v_bs_4447_, v_i_4448_);
lean_inc(v___x_4463_);
v___x_4464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4464_, 0, v___x_4463_);
v___y_4451_ = v___y_4459_;
v___y_4452_ = v___x_4464_;
goto v___jp_4450_;
}
}
v___jp_4465_:
{
uint8_t v___x_4467_; 
v___x_4467_ = lean_nat_dec_lt(v_i_4448_, v___y_4466_);
lean_dec(v___y_4466_);
if (v___x_4467_ == 0)
{
lean_dec(v_i_4448_);
lean_dec(v_f_4445_);
return v_cs_4449_;
}
else
{
lean_object* v___x_4468_; uint8_t v___x_4469_; 
v___x_4468_ = lean_array_get_size(v_as_4446_);
v___x_4469_ = lean_nat_dec_lt(v_i_4448_, v___x_4468_);
if (v___x_4469_ == 0)
{
lean_object* v___x_4470_; 
v___x_4470_ = lean_box(0);
v___y_4459_ = v___x_4470_;
goto v___jp_4458_;
}
else
{
lean_object* v___x_4471_; lean_object* v___x_4472_; 
v___x_4471_ = lean_array_fget_borrowed(v_as_4446_, v_i_4448_);
lean_inc(v___x_4471_);
v___x_4472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4472_, 0, v___x_4471_);
v___y_4459_ = v___x_4472_;
goto v___jp_4458_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg___boxed(lean_object* v_f_4476_, lean_object* v_as_4477_, lean_object* v_bs_4478_, lean_object* v_i_4479_, lean_object* v_cs_4480_){
_start:
{
lean_object* v_res_4481_; 
v_res_4481_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4476_, v_as_4477_, v_bs_4478_, v_i_4479_, v_cs_4480_);
lean_dec_ref(v_bs_4478_);
lean_dec_ref(v_as_4477_);
return v_res_4481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go(lean_object* v_00_u03b1_4482_, lean_object* v_00_u03b2_4483_, lean_object* v_00_u03b3_4484_, lean_object* v_f_4485_, lean_object* v_as_4486_, lean_object* v_bs_4487_, lean_object* v_i_4488_, lean_object* v_cs_4489_){
_start:
{
lean_object* v___x_4490_; 
v___x_4490_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4485_, v_as_4486_, v_bs_4487_, v_i_4488_, v_cs_4489_);
return v___x_4490_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___boxed(lean_object* v_00_u03b1_4491_, lean_object* v_00_u03b2_4492_, lean_object* v_00_u03b3_4493_, lean_object* v_f_4494_, lean_object* v_as_4495_, lean_object* v_bs_4496_, lean_object* v_i_4497_, lean_object* v_cs_4498_){
_start:
{
lean_object* v_res_4499_; 
v_res_4499_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go(v_00_u03b1_4491_, v_00_u03b2_4492_, v_00_u03b3_4493_, v_f_4494_, v_as_4495_, v_bs_4496_, v_i_4497_, v_cs_4498_);
lean_dec_ref(v_bs_4496_);
lean_dec_ref(v_as_4495_);
return v_res_4499_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg(lean_object* v_f_4500_, lean_object* v_as_4501_, lean_object* v_bs_4502_){
_start:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___x_4505_; 
v___x_4503_ = lean_unsigned_to_nat(0u);
v___x_4504_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4505_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4500_, v_as_4501_, v_bs_4502_, v___x_4503_, v___x_4504_);
return v___x_4505_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg___boxed(lean_object* v_f_4506_, lean_object* v_as_4507_, lean_object* v_bs_4508_){
_start:
{
lean_object* v_res_4509_; 
v_res_4509_ = l_Array_zipWithAll___redArg(v_f_4506_, v_as_4507_, v_bs_4508_);
lean_dec_ref(v_bs_4508_);
lean_dec_ref(v_as_4507_);
return v_res_4509_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll(lean_object* v_00_u03b1_4510_, lean_object* v_00_u03b2_4511_, lean_object* v_00_u03b3_4512_, lean_object* v_f_4513_, lean_object* v_as_4514_, lean_object* v_bs_4515_){
_start:
{
lean_object* v___x_4516_; 
v___x_4516_ = l_Array_zipWithAll___redArg(v_f_4513_, v_as_4514_, v_bs_4515_);
return v___x_4516_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___boxed(lean_object* v_00_u03b1_4517_, lean_object* v_00_u03b2_4518_, lean_object* v_00_u03b3_4519_, lean_object* v_f_4520_, lean_object* v_as_4521_, lean_object* v_bs_4522_){
_start:
{
lean_object* v_res_4523_; 
v_res_4523_ = l_Array_zipWithAll(v_00_u03b1_4517_, v_00_u03b2_4518_, v_00_u03b3_4519_, v_f_4520_, v_as_4521_, v_bs_4522_);
lean_dec_ref(v_bs_4522_);
lean_dec_ref(v_as_4521_);
return v_res_4523_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithM___redArg(lean_object* v_inst_4524_, lean_object* v_f_4525_, lean_object* v_as_4526_, lean_object* v_bs_4527_){
_start:
{
lean_object* v___x_4528_; lean_object* v___x_4529_; lean_object* v___x_4530_; 
v___x_4528_ = lean_unsigned_to_nat(0u);
v___x_4529_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4530_ = l_Array_zipWithMAux___redArg(v_inst_4524_, v_as_4526_, v_bs_4527_, v_f_4525_, v___x_4528_, v___x_4529_);
return v___x_4530_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithM(lean_object* v_00_u03b1_4531_, lean_object* v_00_u03b2_4532_, lean_object* v_00_u03b3_4533_, lean_object* v_m_4534_, lean_object* v_inst_4535_, lean_object* v_f_4536_, lean_object* v_as_4537_, lean_object* v_bs_4538_){
_start:
{
lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; 
v___x_4539_ = lean_unsigned_to_nat(0u);
v___x_4540_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4541_ = l_Array_zipWithMAux___redArg(v_inst_4535_, v_as_4537_, v_bs_4538_, v_f_4536_, v___x_4539_, v___x_4540_);
return v___x_4541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(lean_object* v_as_4542_, size_t v_i_4543_, size_t v_stop_4544_, lean_object* v_b_4545_){
_start:
{
uint8_t v___x_4546_; 
v___x_4546_ = lean_usize_dec_eq(v_i_4543_, v_stop_4544_);
if (v___x_4546_ == 0)
{
lean_object* v_fst_4547_; lean_object* v_snd_4548_; lean_object* v___x_4549_; lean_object* v_fst_4550_; lean_object* v_snd_4551_; lean_object* v___x_4553_; uint8_t v_isShared_4554_; uint8_t v_isSharedCheck_4563_; 
v_fst_4547_ = lean_ctor_get(v_b_4545_, 0);
lean_inc(v_fst_4547_);
v_snd_4548_ = lean_ctor_get(v_b_4545_, 1);
lean_inc(v_snd_4548_);
lean_dec_ref(v_b_4545_);
v___x_4549_ = lean_array_uget(v_as_4542_, v_i_4543_);
v_fst_4550_ = lean_ctor_get(v___x_4549_, 0);
v_snd_4551_ = lean_ctor_get(v___x_4549_, 1);
v_isSharedCheck_4563_ = !lean_is_exclusive(v___x_4549_);
if (v_isSharedCheck_4563_ == 0)
{
v___x_4553_ = v___x_4549_;
v_isShared_4554_ = v_isSharedCheck_4563_;
goto v_resetjp_4552_;
}
else
{
lean_inc(v_snd_4551_);
lean_inc(v_fst_4550_);
lean_dec(v___x_4549_);
v___x_4553_ = lean_box(0);
v_isShared_4554_ = v_isSharedCheck_4563_;
goto v_resetjp_4552_;
}
v_resetjp_4552_:
{
lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4558_; 
v___x_4555_ = lean_array_push(v_fst_4547_, v_fst_4550_);
v___x_4556_ = lean_array_push(v_snd_4548_, v_snd_4551_);
if (v_isShared_4554_ == 0)
{
lean_ctor_set(v___x_4553_, 1, v___x_4556_);
lean_ctor_set(v___x_4553_, 0, v___x_4555_);
v___x_4558_ = v___x_4553_;
goto v_reusejp_4557_;
}
else
{
lean_object* v_reuseFailAlloc_4562_; 
v_reuseFailAlloc_4562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4562_, 0, v___x_4555_);
lean_ctor_set(v_reuseFailAlloc_4562_, 1, v___x_4556_);
v___x_4558_ = v_reuseFailAlloc_4562_;
goto v_reusejp_4557_;
}
v_reusejp_4557_:
{
size_t v___x_4559_; size_t v___x_4560_; 
v___x_4559_ = ((size_t)1ULL);
v___x_4560_ = lean_usize_add(v_i_4543_, v___x_4559_);
v_i_4543_ = v___x_4560_;
v_b_4545_ = v___x_4558_;
goto _start;
}
}
}
else
{
return v_b_4545_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg___boxed(lean_object* v_as_4564_, lean_object* v_i_4565_, lean_object* v_stop_4566_, lean_object* v_b_4567_){
_start:
{
size_t v_i_boxed_4568_; size_t v_stop_boxed_4569_; lean_object* v_res_4570_; 
v_i_boxed_4568_ = lean_unbox_usize(v_i_4565_);
lean_dec(v_i_4565_);
v_stop_boxed_4569_ = lean_unbox_usize(v_stop_4566_);
lean_dec(v_stop_4566_);
v_res_4570_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4564_, v_i_boxed_4568_, v_stop_boxed_4569_, v_b_4567_);
lean_dec_ref(v_as_4564_);
return v_res_4570_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip___redArg(lean_object* v_as_4571_){
_start:
{
lean_object* v___x_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; uint8_t v___x_4575_; 
v___x_4572_ = lean_unsigned_to_nat(0u);
v___x_4573_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v___x_4574_ = lean_array_get_size(v_as_4571_);
v___x_4575_ = lean_nat_dec_lt(v___x_4572_, v___x_4574_);
if (v___x_4575_ == 0)
{
return v___x_4573_;
}
else
{
size_t v___x_4576_; size_t v___x_4577_; lean_object* v___x_4578_; 
v___x_4576_ = ((size_t)0ULL);
v___x_4577_ = lean_usize_of_nat(v___x_4574_);
v___x_4578_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4571_, v___x_4576_, v___x_4577_, v___x_4573_);
return v___x_4578_;
}
}
}
LEAN_EXPORT lean_object* l_Array_unzip___redArg___boxed(lean_object* v_as_4579_){
_start:
{
lean_object* v_res_4580_; 
v_res_4580_ = l_Array_unzip___redArg(v_as_4579_);
lean_dec_ref(v_as_4579_);
return v_res_4580_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip(lean_object* v_00_u03b1_4581_, lean_object* v_00_u03b2_4582_, lean_object* v_as_4583_){
_start:
{
lean_object* v___x_4584_; 
v___x_4584_ = l_Array_unzip___redArg(v_as_4583_);
return v___x_4584_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip___boxed(lean_object* v_00_u03b1_4585_, lean_object* v_00_u03b2_4586_, lean_object* v_as_4587_){
_start:
{
lean_object* v_res_4588_; 
v_res_4588_ = l_Array_unzip(v_00_u03b1_4585_, v_00_u03b2_4586_, v_as_4587_);
lean_dec_ref(v_as_4587_);
return v_res_4588_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0(lean_object* v_00_u03b1_4589_, lean_object* v_00_u03b2_4590_, lean_object* v_as_4591_, size_t v_i_4592_, size_t v_stop_4593_, lean_object* v_b_4594_){
_start:
{
lean_object* v___x_4595_; 
v___x_4595_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4591_, v_i_4592_, v_stop_4593_, v_b_4594_);
return v___x_4595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___boxed(lean_object* v_00_u03b1_4596_, lean_object* v_00_u03b2_4597_, lean_object* v_as_4598_, lean_object* v_i_4599_, lean_object* v_stop_4600_, lean_object* v_b_4601_){
_start:
{
size_t v_i_boxed_4602_; size_t v_stop_boxed_4603_; lean_object* v_res_4604_; 
v_i_boxed_4602_ = lean_unbox_usize(v_i_4599_);
lean_dec(v_i_4599_);
v_stop_boxed_4603_ = lean_unbox_usize(v_stop_4600_);
lean_dec(v_stop_4600_);
v_res_4604_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0(v_00_u03b1_4596_, v_00_u03b2_4597_, v_as_4598_, v_i_boxed_4602_, v_stop_boxed_4603_, v_b_4601_);
lean_dec_ref(v_as_4598_);
return v_res_4604_;
}
}
LEAN_EXPORT lean_object* l_Array_replace___redArg(lean_object* v_inst_4605_, lean_object* v_xs_4606_, lean_object* v_a_4607_, lean_object* v_b_4608_){
_start:
{
lean_object* v___x_4609_; 
v___x_4609_ = l_Array_finIdxOf_x3f___redArg(v_inst_4605_, v_xs_4606_, v_a_4607_);
if (lean_obj_tag(v___x_4609_) == 0)
{
lean_dec(v_b_4608_);
return v_xs_4606_;
}
else
{
lean_object* v_val_4610_; lean_object* v___x_4611_; 
v_val_4610_ = lean_ctor_get(v___x_4609_, 0);
lean_inc(v_val_4610_);
lean_dec_ref_known(v___x_4609_, 1);
v___x_4611_ = lean_array_fset(v_xs_4606_, v_val_4610_, v_b_4608_);
lean_dec(v_val_4610_);
return v___x_4611_;
}
}
}
LEAN_EXPORT lean_object* l_Array_replace(lean_object* v_00_u03b1_4612_, lean_object* v_inst_4613_, lean_object* v_xs_4614_, lean_object* v_a_4615_, lean_object* v_b_4616_){
_start:
{
lean_object* v___x_4617_; 
v___x_4617_ = l_Array_replace___redArg(v_inst_4613_, v_xs_4614_, v_a_4615_, v_b_4616_);
return v___x_4617_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT___redArg(){
_start:
{
lean_object* v___x_4619_; 
v___x_4619_ = lean_box(0);
return v___x_4619_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT___redArg___boxed(lean_object* v___dummy_4620_){
_start:
{
lean_object* v_res_4621_; 
v_res_4621_ = l_Array_instLT___redArg();
return v_res_4621_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT(lean_object* v_00_u03b1_4622_, lean_object* v_inst_4623_){
_start:
{
lean_object* v___x_4624_; 
v___x_4624_ = lean_box(0);
return v___x_4624_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE___redArg(){
_start:
{
lean_object* v___x_4626_; 
v___x_4626_ = lean_box(0);
return v___x_4626_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE___redArg___boxed(lean_object* v___dummy_4627_){
_start:
{
lean_object* v_res_4628_; 
v_res_4628_ = l_Array_instLE___redArg();
return v_res_4628_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE(lean_object* v_00_u03b1_4629_, lean_object* v_inst_4630_){
_start:
{
lean_object* v___x_4631_; 
v___x_4631_ = lean_box(0);
return v___x_4631_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___redArg(lean_object* v_n_4632_, lean_object* v_a_4633_, lean_object* v_xs_4634_){
_start:
{
lean_object* v___x_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; lean_object* v___x_4638_; 
v___x_4635_ = lean_array_get_size(v_xs_4634_);
v___x_4636_ = lean_nat_sub(v_n_4632_, v___x_4635_);
v___x_4637_ = lean_mk_array(v___x_4636_, v_a_4633_);
v___x_4638_ = l_Array_append___redArg(v___x_4637_, v_xs_4634_);
return v___x_4638_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___redArg___boxed(lean_object* v_n_4639_, lean_object* v_a_4640_, lean_object* v_xs_4641_){
_start:
{
lean_object* v_res_4642_; 
v_res_4642_ = l_Array_leftpad___redArg(v_n_4639_, v_a_4640_, v_xs_4641_);
lean_dec_ref(v_xs_4641_);
lean_dec(v_n_4639_);
return v_res_4642_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad(lean_object* v_00_u03b1_4643_, lean_object* v_n_4644_, lean_object* v_a_4645_, lean_object* v_xs_4646_){
_start:
{
lean_object* v___x_4647_; 
v___x_4647_ = l_Array_leftpad___redArg(v_n_4644_, v_a_4645_, v_xs_4646_);
return v___x_4647_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___boxed(lean_object* v_00_u03b1_4648_, lean_object* v_n_4649_, lean_object* v_a_4650_, lean_object* v_xs_4651_){
_start:
{
lean_object* v_res_4652_; 
v_res_4652_ = l_Array_leftpad(v_00_u03b1_4648_, v_n_4649_, v_a_4650_, v_xs_4651_);
lean_dec_ref(v_xs_4651_);
lean_dec(v_n_4649_);
return v_res_4652_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___redArg(lean_object* v_n_4653_, lean_object* v_a_4654_, lean_object* v_xs_4655_){
_start:
{
lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; lean_object* v___x_4659_; 
v___x_4656_ = lean_array_get_size(v_xs_4655_);
v___x_4657_ = lean_nat_sub(v_n_4653_, v___x_4656_);
v___x_4658_ = lean_mk_array(v___x_4657_, v_a_4654_);
v___x_4659_ = l_Array_append___redArg(v_xs_4655_, v___x_4658_);
lean_dec_ref(v___x_4658_);
return v___x_4659_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___redArg___boxed(lean_object* v_n_4660_, lean_object* v_a_4661_, lean_object* v_xs_4662_){
_start:
{
lean_object* v_res_4663_; 
v_res_4663_ = l_Array_rightpad___redArg(v_n_4660_, v_a_4661_, v_xs_4662_);
lean_dec(v_n_4660_);
return v_res_4663_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad(lean_object* v_00_u03b1_4664_, lean_object* v_n_4665_, lean_object* v_a_4666_, lean_object* v_xs_4667_){
_start:
{
lean_object* v___x_4668_; 
v___x_4668_ = l_Array_rightpad___redArg(v_n_4665_, v_a_4666_, v_xs_4667_);
return v___x_4668_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___boxed(lean_object* v_00_u03b1_4669_, lean_object* v_n_4670_, lean_object* v_a_4671_, lean_object* v_xs_4672_){
_start:
{
lean_object* v_res_4673_; 
v_res_4673_ = l_Array_rightpad(v_00_u03b1_4669_, v_n_4670_, v_a_4671_, v_xs_4672_);
lean_dec(v_n_4670_);
return v_res_4673_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0(lean_object* v_x_4674_){
_start:
{
lean_inc(v_x_4674_);
return v_x_4674_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0___boxed(lean_object* v_x_4675_){
_start:
{
lean_object* v_res_4676_; 
v_res_4676_ = l_Array_reduceOption___redArg___lam__0(v_x_4675_);
lean_dec(v_x_4675_);
return v_res_4676_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg(lean_object* v_as_4678_){
_start:
{
lean_object* v___f_4679_; lean_object* v___x_4680_; lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___x_4683_; 
v___f_4679_ = ((lean_object*)(l_Array_reduceOption___redArg___closed__0));
v___x_4680_ = lean_unsigned_to_nat(0u);
v___x_4681_ = lean_array_get_size(v_as_4678_);
v___x_4682_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4683_ = l_Array_filterMapM___redArg(v___x_4682_, v___f_4679_, v_as_4678_, v___x_4680_, v___x_4681_);
return v___x_4683_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption(lean_object* v_00_u03b1_4684_, lean_object* v_as_4685_){
_start:
{
lean_object* v___f_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; 
v___f_4686_ = ((lean_object*)(l_Array_reduceOption___redArg___closed__0));
v___x_4687_ = lean_unsigned_to_nat(0u);
v___x_4688_ = lean_array_get_size(v_as_4685_);
v___x_4689_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4690_ = l_Array_filterMapM___redArg(v___x_4689_, v___f_4686_, v_as_4685_, v___x_4687_, v___x_4688_);
return v___x_4690_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg___lam__0(lean_object* v_inst_4691_, lean_object* v_x1_4692_, lean_object* v_x2_4693_){
_start:
{
lean_object* v_fst_4694_; lean_object* v_snd_4695_; lean_object* v___x_4696_; uint8_t v___x_4697_; 
v_fst_4694_ = lean_ctor_get(v_x1_4692_, 0);
v_snd_4695_ = lean_ctor_get(v_x1_4692_, 1);
lean_inc(v_fst_4694_);
lean_inc(v_x2_4693_);
v___x_4696_ = lean_apply_2(v_inst_4691_, v_x2_4693_, v_fst_4694_);
v___x_4697_ = lean_unbox(v___x_4696_);
if (v___x_4697_ == 0)
{
lean_object* v___x_4699_; uint8_t v_isShared_4700_; uint8_t v_isSharedCheck_4705_; 
lean_inc(v_snd_4695_);
lean_inc(v_fst_4694_);
v_isSharedCheck_4705_ = !lean_is_exclusive(v_x1_4692_);
if (v_isSharedCheck_4705_ == 0)
{
lean_object* v_unused_4706_; lean_object* v_unused_4707_; 
v_unused_4706_ = lean_ctor_get(v_x1_4692_, 1);
lean_dec(v_unused_4706_);
v_unused_4707_ = lean_ctor_get(v_x1_4692_, 0);
lean_dec(v_unused_4707_);
v___x_4699_ = v_x1_4692_;
v_isShared_4700_ = v_isSharedCheck_4705_;
goto v_resetjp_4698_;
}
else
{
lean_dec(v_x1_4692_);
v___x_4699_ = lean_box(0);
v_isShared_4700_ = v_isSharedCheck_4705_;
goto v_resetjp_4698_;
}
v_resetjp_4698_:
{
lean_object* v___x_4701_; lean_object* v___x_4703_; 
v___x_4701_ = lean_array_push(v_snd_4695_, v_fst_4694_);
if (v_isShared_4700_ == 0)
{
lean_ctor_set(v___x_4699_, 1, v___x_4701_);
lean_ctor_set(v___x_4699_, 0, v_x2_4693_);
v___x_4703_ = v___x_4699_;
goto v_reusejp_4702_;
}
else
{
lean_object* v_reuseFailAlloc_4704_; 
v_reuseFailAlloc_4704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4704_, 0, v_x2_4693_);
lean_ctor_set(v_reuseFailAlloc_4704_, 1, v___x_4701_);
v___x_4703_ = v_reuseFailAlloc_4704_;
goto v_reusejp_4702_;
}
v_reusejp_4702_:
{
return v___x_4703_;
}
}
}
else
{
lean_dec(v_x2_4693_);
return v_x1_4692_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg(lean_object* v_inst_4708_, lean_object* v_as_4709_){
_start:
{
lean_object* v___x_4710_; lean_object* v___x_4711_; uint8_t v___x_4712_; 
v___x_4710_ = lean_unsigned_to_nat(0u);
v___x_4711_ = lean_array_get_size(v_as_4709_);
v___x_4712_ = lean_nat_dec_lt(v___x_4710_, v___x_4711_);
if (v___x_4712_ == 0)
{
lean_object* v___x_4713_; 
lean_dec_ref(v_as_4709_);
lean_dec_ref(v_inst_4708_);
v___x_4713_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
return v___x_4713_;
}
else
{
lean_object* v___f_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; lean_object* v___x_4717_; lean_object* v___x_4718_; size_t v___x_4719_; size_t v___x_4720_; lean_object* v___x_4721_; lean_object* v_fst_4722_; lean_object* v_snd_4723_; lean_object* v___x_4724_; 
v___f_4714_ = lean_alloc_closure((void*)(l_Array_eraseReps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4714_, 0, v_inst_4708_);
v___x_4715_ = lean_array_fget_borrowed(v_as_4709_, v___x_4710_);
v___x_4716_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4717_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
lean_inc(v___x_4715_);
v___x_4718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4718_, 0, v___x_4715_);
lean_ctor_set(v___x_4718_, 1, v___x_4716_);
v___x_4719_ = ((size_t)0ULL);
v___x_4720_ = lean_usize_of_nat(v___x_4711_);
v___x_4721_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4717_, v___f_4714_, v_as_4709_, v___x_4719_, v___x_4720_, v___x_4718_);
v_fst_4722_ = lean_ctor_get(v___x_4721_, 0);
lean_inc(v_fst_4722_);
v_snd_4723_ = lean_ctor_get(v___x_4721_, 1);
lean_inc(v_snd_4723_);
lean_dec(v___x_4721_);
v___x_4724_ = lean_array_push(v_snd_4723_, v_fst_4722_);
return v___x_4724_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps(lean_object* v_00_u03b1_4725_, lean_object* v_inst_4726_, lean_object* v_as_4727_){
_start:
{
lean_object* v___x_4728_; 
v___x_4728_ = l_Array_eraseReps___redArg(v_inst_4726_, v_as_4727_);
return v___x_4728_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(lean_object* v_inst_4729_, lean_object* v_as_4730_, lean_object* v_a_4731_, lean_object* v_x_4732_){
_start:
{
lean_object* v_zero_4733_; uint8_t v_isZero_4734_; 
v_zero_4733_ = lean_unsigned_to_nat(0u);
v_isZero_4734_ = lean_nat_dec_eq(v_x_4732_, v_zero_4733_);
if (v_isZero_4734_ == 1)
{
lean_dec(v_x_4732_);
lean_dec(v_a_4731_);
lean_dec_ref(v_inst_4729_);
return v_isZero_4734_;
}
else
{
lean_object* v_one_4735_; lean_object* v_n_4736_; lean_object* v___x_4737_; lean_object* v___x_4738_; uint8_t v___x_4739_; 
v_one_4735_ = lean_unsigned_to_nat(1u);
v_n_4736_ = lean_nat_sub(v_x_4732_, v_one_4735_);
lean_dec(v_x_4732_);
v___x_4737_ = lean_array_fget_borrowed(v_as_4730_, v_n_4736_);
lean_inc_ref(v_inst_4729_);
lean_inc(v___x_4737_);
lean_inc(v_a_4731_);
v___x_4738_ = lean_apply_2(v_inst_4729_, v_a_4731_, v___x_4737_);
v___x_4739_ = lean_unbox(v___x_4738_);
if (v___x_4739_ == 0)
{
v_x_4732_ = v_n_4736_;
goto _start;
}
else
{
lean_dec(v_n_4736_);
lean_dec(v_a_4731_);
lean_dec_ref(v_inst_4729_);
return v_isZero_4734_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg___boxed(lean_object* v_inst_4741_, lean_object* v_as_4742_, lean_object* v_a_4743_, lean_object* v_x_4744_){
_start:
{
uint8_t v_res_4745_; lean_object* v_r_4746_; 
v_res_4745_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4741_, v_as_4742_, v_a_4743_, v_x_4744_);
lean_dec_ref(v_as_4742_);
v_r_4746_ = lean_box(v_res_4745_);
return v_r_4746_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux(lean_object* v_00_u03b1_4747_, lean_object* v_inst_4748_, lean_object* v_as_4749_, lean_object* v_a_4750_, lean_object* v_x_4751_, lean_object* v_x_4752_){
_start:
{
uint8_t v___x_4753_; 
v___x_4753_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4748_, v_as_4749_, v_a_4750_, v_x_4751_);
return v___x_4753_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___boxed(lean_object* v_00_u03b1_4754_, lean_object* v_inst_4755_, lean_object* v_as_4756_, lean_object* v_a_4757_, lean_object* v_x_4758_, lean_object* v_x_4759_){
_start:
{
uint8_t v_res_4760_; lean_object* v_r_4761_; 
v_res_4760_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux(v_00_u03b1_4754_, v_inst_4755_, v_as_4756_, v_a_4757_, v_x_4758_, v_x_4759_);
lean_dec_ref(v_as_4756_);
v_r_4761_ = lean_box(v_res_4760_);
return v_r_4761_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(lean_object* v_inst_4762_, lean_object* v_as_4763_, lean_object* v_i_4764_){
_start:
{
lean_object* v___x_4765_; uint8_t v___x_4766_; 
v___x_4765_ = lean_array_get_size(v_as_4763_);
v___x_4766_ = lean_nat_dec_lt(v_i_4764_, v___x_4765_);
if (v___x_4766_ == 0)
{
uint8_t v___x_4767_; 
lean_dec(v_i_4764_);
lean_dec_ref(v_inst_4762_);
v___x_4767_ = 1;
return v___x_4767_;
}
else
{
lean_object* v___x_4768_; uint8_t v___x_4769_; 
v___x_4768_ = lean_array_fget_borrowed(v_as_4763_, v_i_4764_);
lean_inc(v_i_4764_);
lean_inc(v___x_4768_);
lean_inc_ref(v_inst_4762_);
v___x_4769_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4762_, v_as_4763_, v___x_4768_, v_i_4764_);
if (v___x_4769_ == 0)
{
lean_dec(v_i_4764_);
lean_dec_ref(v_inst_4762_);
return v___x_4769_;
}
else
{
lean_object* v___x_4770_; lean_object* v___x_4771_; 
v___x_4770_ = lean_unsigned_to_nat(1u);
v___x_4771_ = lean_nat_add(v_i_4764_, v___x_4770_);
lean_dec(v_i_4764_);
v_i_4764_ = v___x_4771_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg___boxed(lean_object* v_inst_4773_, lean_object* v_as_4774_, lean_object* v_i_4775_){
_start:
{
uint8_t v_res_4776_; lean_object* v_r_4777_; 
v_res_4776_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4773_, v_as_4774_, v_i_4775_);
lean_dec_ref(v_as_4774_);
v_r_4777_ = lean_box(v_res_4776_);
return v_r_4777_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux(lean_object* v_00_u03b1_4778_, lean_object* v_inst_4779_, lean_object* v_as_4780_, lean_object* v_i_4781_){
_start:
{
uint8_t v___x_4782_; 
v___x_4782_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4779_, v_as_4780_, v_i_4781_);
return v___x_4782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___boxed(lean_object* v_00_u03b1_4783_, lean_object* v_inst_4784_, lean_object* v_as_4785_, lean_object* v_i_4786_){
_start:
{
uint8_t v_res_4787_; lean_object* v_r_4788_; 
v_res_4787_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux(v_00_u03b1_4783_, v_inst_4784_, v_as_4785_, v_i_4786_);
lean_dec_ref(v_as_4785_);
v_r_4788_ = lean_box(v_res_4787_);
return v_r_4788_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff___redArg(lean_object* v_inst_4789_, lean_object* v_as_4790_){
_start:
{
lean_object* v___x_4791_; uint8_t v___x_4792_; 
v___x_4791_ = lean_unsigned_to_nat(0u);
v___x_4792_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4789_, v_as_4790_, v___x_4791_);
return v___x_4792_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___redArg___boxed(lean_object* v_inst_4793_, lean_object* v_as_4794_){
_start:
{
uint8_t v_res_4795_; lean_object* v_r_4796_; 
v_res_4795_ = l_Array_allDiff___redArg(v_inst_4793_, v_as_4794_);
lean_dec_ref(v_as_4794_);
v_r_4796_ = lean_box(v_res_4795_);
return v_r_4796_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff(lean_object* v_00_u03b1_4797_, lean_object* v_inst_4798_, lean_object* v_as_4799_){
_start:
{
uint8_t v___x_4800_; 
v___x_4800_ = l_Array_allDiff___redArg(v_inst_4798_, v_as_4799_);
return v___x_4800_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___boxed(lean_object* v_00_u03b1_4801_, lean_object* v_inst_4802_, lean_object* v_as_4803_){
_start:
{
uint8_t v_res_4804_; lean_object* v_r_4805_; 
v_res_4804_ = l_Array_allDiff(v_00_u03b1_4801_, v_inst_4802_, v_as_4803_);
lean_dec_ref(v_as_4803_);
v_r_4805_ = lean_box(v_res_4804_);
return v_r_4805_;
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0(uint8_t v___x_4806_, lean_object* v_x1_4807_, lean_object* v_x2_4808_){
_start:
{
lean_object* v_fst_4809_; uint8_t v___x_4810_; 
v_fst_4809_ = lean_ctor_get(v_x1_4807_, 0);
v___x_4810_ = lean_unbox(v_fst_4809_);
if (v___x_4810_ == 0)
{
lean_object* v_snd_4811_; lean_object* v___x_4813_; uint8_t v_isShared_4814_; uint8_t v_isSharedCheck_4819_; 
lean_dec(v_x2_4808_);
v_snd_4811_ = lean_ctor_get(v_x1_4807_, 1);
v_isSharedCheck_4819_ = !lean_is_exclusive(v_x1_4807_);
if (v_isSharedCheck_4819_ == 0)
{
lean_object* v_unused_4820_; 
v_unused_4820_ = lean_ctor_get(v_x1_4807_, 0);
lean_dec(v_unused_4820_);
v___x_4813_ = v_x1_4807_;
v_isShared_4814_ = v_isSharedCheck_4819_;
goto v_resetjp_4812_;
}
else
{
lean_inc(v_snd_4811_);
lean_dec(v_x1_4807_);
v___x_4813_ = lean_box(0);
v_isShared_4814_ = v_isSharedCheck_4819_;
goto v_resetjp_4812_;
}
v_resetjp_4812_:
{
lean_object* v___x_4815_; lean_object* v___x_4817_; 
v___x_4815_ = lean_box(v___x_4806_);
if (v_isShared_4814_ == 0)
{
lean_ctor_set(v___x_4813_, 0, v___x_4815_);
v___x_4817_ = v___x_4813_;
goto v_reusejp_4816_;
}
else
{
lean_object* v_reuseFailAlloc_4818_; 
v_reuseFailAlloc_4818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4818_, 0, v___x_4815_);
lean_ctor_set(v_reuseFailAlloc_4818_, 1, v_snd_4811_);
v___x_4817_ = v_reuseFailAlloc_4818_;
goto v_reusejp_4816_;
}
v_reusejp_4816_:
{
return v___x_4817_;
}
}
}
else
{
lean_object* v_snd_4821_; lean_object* v___x_4823_; uint8_t v_isShared_4824_; uint8_t v_isSharedCheck_4831_; 
v_snd_4821_ = lean_ctor_get(v_x1_4807_, 1);
v_isSharedCheck_4831_ = !lean_is_exclusive(v_x1_4807_);
if (v_isSharedCheck_4831_ == 0)
{
lean_object* v_unused_4832_; 
v_unused_4832_ = lean_ctor_get(v_x1_4807_, 0);
lean_dec(v_unused_4832_);
v___x_4823_ = v_x1_4807_;
v_isShared_4824_ = v_isSharedCheck_4831_;
goto v_resetjp_4822_;
}
else
{
lean_inc(v_snd_4821_);
lean_dec(v_x1_4807_);
v___x_4823_ = lean_box(0);
v_isShared_4824_ = v_isSharedCheck_4831_;
goto v_resetjp_4822_;
}
v_resetjp_4822_:
{
uint8_t v___x_4825_; lean_object* v___x_4826_; lean_object* v___x_4827_; lean_object* v___x_4829_; 
v___x_4825_ = 0;
v___x_4826_ = lean_array_push(v_snd_4821_, v_x2_4808_);
v___x_4827_ = lean_box(v___x_4825_);
if (v_isShared_4824_ == 0)
{
lean_ctor_set(v___x_4823_, 1, v___x_4826_);
lean_ctor_set(v___x_4823_, 0, v___x_4827_);
v___x_4829_ = v___x_4823_;
goto v_reusejp_4828_;
}
else
{
lean_object* v_reuseFailAlloc_4830_; 
v_reuseFailAlloc_4830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4830_, 0, v___x_4827_);
lean_ctor_set(v_reuseFailAlloc_4830_, 1, v___x_4826_);
v___x_4829_ = v_reuseFailAlloc_4830_;
goto v_reusejp_4828_;
}
v_reusejp_4828_:
{
return v___x_4829_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0___boxed(lean_object* v___x_4833_, lean_object* v_x1_4834_, lean_object* v_x2_4835_){
_start:
{
uint8_t v___x_137__boxed_4836_; lean_object* v_res_4837_; 
v___x_137__boxed_4836_ = lean_unbox(v___x_4833_);
v_res_4837_ = l_Array_getEvenElems___redArg___lam__0(v___x_137__boxed_4836_, v_x1_4834_, v_x2_4835_);
return v_res_4837_;
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg(lean_object* v_as_4838_){
_start:
{
lean_object* v___x_4839_; lean_object* v___x_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; uint8_t v___x_4843_; 
v___x_4839_ = lean_unsigned_to_nat(0u);
v___x_4840_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_4841_ = lean_array_get_size(v_as_4838_);
v___x_4842_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4843_ = lean_nat_dec_lt(v___x_4839_, v___x_4841_);
if (v___x_4843_ == 0)
{
lean_dec_ref(v_as_4838_);
return v___x_4840_;
}
else
{
lean_object* v___x_4844_; lean_object* v___f_4845_; lean_object* v___x_4846_; lean_object* v___x_4847_; size_t v___x_4848_; size_t v___x_4849_; lean_object* v___x_4850_; lean_object* v_snd_4851_; 
v___x_4844_ = lean_box(v___x_4843_);
v___f_4845_ = lean_alloc_closure((void*)(l_Array_getEvenElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4845_, 0, v___x_4844_);
v___x_4846_ = lean_box(v___x_4843_);
v___x_4847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4847_, 0, v___x_4846_);
lean_ctor_set(v___x_4847_, 1, v___x_4840_);
v___x_4848_ = ((size_t)0ULL);
v___x_4849_ = lean_usize_of_nat(v___x_4841_);
v___x_4850_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4842_, v___f_4845_, v_as_4838_, v___x_4848_, v___x_4849_, v___x_4847_);
v_snd_4851_ = lean_ctor_get(v___x_4850_, 1);
lean_inc(v_snd_4851_);
lean_dec(v___x_4850_);
return v_snd_4851_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems(lean_object* v_00_u03b1_4852_, lean_object* v_as_4853_){
_start:
{
lean_object* v___x_4854_; lean_object* v___x_4855_; lean_object* v___x_4856_; lean_object* v___x_4857_; uint8_t v___x_4858_; 
v___x_4854_ = lean_unsigned_to_nat(0u);
v___x_4855_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_4856_ = lean_array_get_size(v_as_4853_);
v___x_4857_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4858_ = lean_nat_dec_lt(v___x_4854_, v___x_4856_);
if (v___x_4858_ == 0)
{
lean_dec_ref(v_as_4853_);
return v___x_4855_;
}
else
{
lean_object* v___x_4859_; lean_object* v___f_4860_; lean_object* v___x_4861_; lean_object* v___x_4862_; size_t v___x_4863_; size_t v___x_4864_; lean_object* v___x_4865_; lean_object* v_snd_4866_; 
v___x_4859_ = lean_box(v___x_4858_);
v___f_4860_ = lean_alloc_closure((void*)(l_Array_getEvenElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4860_, 0, v___x_4859_);
v___x_4861_ = lean_box(v___x_4858_);
v___x_4862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4862_, 0, v___x_4861_);
lean_ctor_set(v___x_4862_, 1, v___x_4855_);
v___x_4863_ = ((size_t)0ULL);
v___x_4864_ = lean_usize_of_nat(v___x_4856_);
v___x_4865_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4857_, v___f_4860_, v_as_4853_, v___x_4863_, v___x_4864_, v___x_4862_);
v_snd_4866_ = lean_ctor_get(v___x_4865_, 1);
lean_inc(v_snd_4866_);
lean_dec(v___x_4865_);
return v_snd_4866_;
}
}
}
static lean_object* _init_l_Array_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_4872_; lean_object* v___x_4873_; 
v___x_4872_ = ((lean_object*)(l_term_x23_x5b___x2c_x5d___closed__4));
v___x_4873_ = lean_string_length(v___x_4872_);
return v___x_4873_;
}
}
static lean_object* _init_l_Array_repr___redArg___closed__3(void){
_start:
{
lean_object* v___x_4874_; lean_object* v___x_4875_; 
v___x_4874_ = lean_obj_once(&l_Array_repr___redArg___closed__2, &l_Array_repr___redArg___closed__2_once, _init_l_Array_repr___redArg___closed__2);
v___x_4875_ = lean_nat_to_int(v___x_4874_);
return v___x_4875_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___redArg(lean_object* v_inst_4883_, lean_object* v_xs_4884_){
_start:
{
lean_object* v___x_4885_; lean_object* v___x_4886_; uint8_t v___x_4887_; 
v___x_4885_ = lean_array_get_size(v_xs_4884_);
v___x_4886_ = lean_unsigned_to_nat(0u);
v___x_4887_ = lean_nat_dec_eq(v___x_4885_, v___x_4886_);
if (v___x_4887_ == 0)
{
lean_object* v_x_4888_; lean_object* v___x_4889_; lean_object* v___x_4890_; lean_object* v___x_4891_; lean_object* v___x_4892_; lean_object* v___x_4893_; lean_object* v___x_4894_; lean_object* v___x_4895_; lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; 
v_x_4888_ = lean_alloc_closure((void*)(l_repr), 3, 2);
lean_closure_set(v_x_4888_, 0, lean_box(0));
lean_closure_set(v_x_4888_, 1, v_inst_4883_);
v___x_4889_ = lean_array_to_list(v_xs_4884_);
v___x_4890_ = ((lean_object*)(l_Array_repr___redArg___closed__1));
v___x_4891_ = l_Std_Format_joinSep___redArg(v_x_4888_, v___x_4889_, v___x_4890_);
v___x_4892_ = lean_obj_once(&l_Array_repr___redArg___closed__3, &l_Array_repr___redArg___closed__3_once, _init_l_Array_repr___redArg___closed__3);
v___x_4893_ = ((lean_object*)(l_Array_repr___redArg___closed__4));
v___x_4894_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4894_, 0, v___x_4893_);
lean_ctor_set(v___x_4894_, 1, v___x_4891_);
v___x_4895_ = ((lean_object*)(l_Array_repr___redArg___closed__5));
v___x_4896_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4896_, 0, v___x_4894_);
lean_ctor_set(v___x_4896_, 1, v___x_4895_);
v___x_4897_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4897_, 0, v___x_4892_);
lean_ctor_set(v___x_4897_, 1, v___x_4896_);
v___x_4898_ = l_Std_Format_fill(v___x_4897_);
return v___x_4898_;
}
else
{
lean_object* v___x_4899_; 
lean_dec_ref(v_xs_4884_);
lean_dec_ref(v_inst_4883_);
v___x_4899_ = ((lean_object*)(l_Array_repr___redArg___closed__7));
return v___x_4899_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr(lean_object* v_00_u03b1_4900_, lean_object* v_inst_4901_, lean_object* v_xs_4902_){
_start:
{
lean_object* v___x_4903_; 
v___x_4903_ = l_Array_repr___redArg(v_inst_4901_, v_xs_4902_);
return v___x_4903_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0(lean_object* v_inst_4904_, lean_object* v_xs_4905_, lean_object* v_x_4906_){
_start:
{
lean_object* v___x_4907_; 
v___x_4907_ = l_Array_repr___redArg(v_inst_4904_, v_xs_4905_);
return v___x_4907_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0___boxed(lean_object* v_inst_4908_, lean_object* v_xs_4909_, lean_object* v_x_4910_){
_start:
{
lean_object* v_res_4911_; 
v_res_4911_ = l_Array_instRepr___redArg___lam__0(v_inst_4908_, v_xs_4909_, v_x_4910_);
lean_dec(v_x_4910_);
return v_res_4911_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg(lean_object* v_inst_4912_){
_start:
{
lean_object* v___f_4913_; 
v___f_4913_ = lean_alloc_closure((void*)(l_Array_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4913_, 0, v_inst_4912_);
return v___f_4913_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr(lean_object* v_00_u03b1_4914_, lean_object* v_inst_4915_){
_start:
{
lean_object* v___f_4916_; 
v___f_4916_ = lean_alloc_closure((void*)(l_Array_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4916_, 0, v_inst_4915_);
return v___f_4916_;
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
