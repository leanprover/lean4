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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
lean_object* v_xs_534_; lean_object* v_e_535_; lean_object* v_xs_x27_536_; lean_object* v___x_537_; 
v_xs_534_ = lean_ensure_exclusive_array(v_xs_531_);
v_e_535_ = lean_array_fget_borrowed(v_xs_534_, v_i_532_);
v_xs_x27_536_ = lean_array_fset_exclusive_no_dec(v_xs_534_, v_i_532_, v_v_533_);
v___x_537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_537_, 0, v_e_535_);
lean_ctor_set(v___x_537_, 1, v_xs_x27_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___redArg___boxed(lean_object* v_xs_538_, lean_object* v_i_539_, lean_object* v_v_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_Array_swapAt___redArg(v_xs_538_, v_i_539_, v_v_540_);
lean_dec(v_i_539_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt(lean_object* v_00_u03b1_542_, lean_object* v_xs_543_, lean_object* v_i_544_, lean_object* v_v_545_, lean_object* v_hi_546_){
_start:
{
lean_object* v_xs_547_; lean_object* v_e_548_; lean_object* v_xs_x27_549_; lean_object* v___x_550_; 
v_xs_547_ = lean_ensure_exclusive_array(v_xs_543_);
v_e_548_ = lean_array_fget_borrowed(v_xs_547_, v_i_544_);
v_xs_x27_549_ = lean_array_fset_exclusive_no_dec(v_xs_547_, v_i_544_, v_v_545_);
v___x_550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_550_, 0, v_e_548_);
lean_ctor_set(v___x_550_, 1, v_xs_x27_549_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt___boxed(lean_object* v_00_u03b1_551_, lean_object* v_xs_552_, lean_object* v_i_553_, lean_object* v_v_554_, lean_object* v_hi_555_){
_start:
{
lean_object* v_res_556_; 
v_res_556_ = l_Array_swapAt(v_00_u03b1_551_, v_xs_552_, v_i_553_, v_v_554_, v_hi_555_);
lean_dec(v_i_553_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg(lean_object* v_xs_561_, lean_object* v_i_562_, lean_object* v_v_563_){
_start:
{
lean_object* v___x_564_; uint8_t v___x_565_; 
v___x_564_ = lean_array_get_size(v_xs_561_);
v___x_565_ = lean_nat_dec_lt(v_i_562_, v___x_564_);
if (v___x_565_ == 0)
{
lean_object* v_this_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; 
v_this_566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_566_, 0, v_v_563_);
lean_ctor_set(v_this_566_, 1, v_xs_561_);
v___x_567_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_568_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__1));
v___x_569_ = lean_unsigned_to_nat(468u);
v___x_570_ = lean_unsigned_to_nat(4u);
v___x_571_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__2));
v___x_572_ = l_Nat_reprFast(v_i_562_);
v___x_573_ = lean_string_append(v___x_571_, v___x_572_);
lean_dec_ref(v___x_572_);
v___x_574_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__3));
v___x_575_ = lean_string_append(v___x_573_, v___x_574_);
v___x_576_ = l_mkPanicMessageWithDecl(v___x_567_, v___x_568_, v___x_569_, v___x_570_, v___x_575_);
lean_dec_ref(v___x_575_);
v___x_577_ = l_panic___redArg(v_this_566_, v___x_576_);
lean_dec_ref_known(v_this_566_, 2);
return v___x_577_;
}
else
{
lean_object* v_xs_578_; lean_object* v_e_579_; lean_object* v_xs_x27_580_; lean_object* v___x_581_; 
v_xs_578_ = lean_ensure_exclusive_array(v_xs_561_);
v_e_579_ = lean_array_fget_borrowed(v_xs_578_, v_i_562_);
v_xs_x27_580_ = lean_array_fset_exclusive_no_dec(v_xs_578_, v_i_562_, v_v_563_);
v___x_581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_581_, 0, v_e_579_);
lean_ctor_set(v___x_581_, 1, v_xs_x27_580_);
return v___x_581_;
}
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___redArg___boxed(lean_object* v_xs_582_, lean_object* v_i_583_, lean_object* v_v_584_){
_start:
{
lean_object* v_res_585_; 
v_res_585_ = l_Array_swapAt_x21___redArg(v_xs_582_, v_i_583_, v_v_584_);
lean_dec(v_i_583_);
return v_res_585_;
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21(lean_object* v_00_u03b1_586_, lean_object* v_xs_587_, lean_object* v_i_588_, lean_object* v_v_589_){
_start:
{
lean_object* v___x_590_; uint8_t v___x_591_; 
v___x_590_ = lean_array_get_size(v_xs_587_);
v___x_591_ = lean_nat_dec_lt(v_i_588_, v___x_590_);
if (v___x_591_ == 0)
{
lean_object* v_this_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v_this_592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_this_592_, 0, v_v_589_);
lean_ctor_set(v_this_592_, 1, v_xs_587_);
v___x_593_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_594_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__1));
v___x_595_ = lean_unsigned_to_nat(468u);
v___x_596_ = lean_unsigned_to_nat(4u);
v___x_597_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__2));
v___x_598_ = l_Nat_reprFast(v_i_588_);
v___x_599_ = lean_string_append(v___x_597_, v___x_598_);
lean_dec_ref(v___x_598_);
v___x_600_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__3));
v___x_601_ = lean_string_append(v___x_599_, v___x_600_);
v___x_602_ = l_mkPanicMessageWithDecl(v___x_593_, v___x_594_, v___x_595_, v___x_596_, v___x_601_);
lean_dec_ref(v___x_601_);
v___x_603_ = l_panic___redArg(v_this_592_, v___x_602_);
lean_dec_ref_known(v_this_592_, 2);
return v___x_603_;
}
else
{
lean_object* v_xs_604_; lean_object* v_e_605_; lean_object* v_xs_x27_606_; lean_object* v___x_607_; 
v_xs_604_ = lean_ensure_exclusive_array(v_xs_587_);
v_e_605_ = lean_array_fget_borrowed(v_xs_604_, v_i_588_);
v_xs_x27_606_ = lean_array_fset_exclusive_no_dec(v_xs_604_, v_i_588_, v_v_589_);
v___x_607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_607_, 0, v_e_605_);
lean_ctor_set(v___x_607_, 1, v_xs_x27_606_);
return v___x_607_;
}
}
}
LEAN_EXPORT lean_object* l_Array_swapAt_x21___boxed(lean_object* v_00_u03b1_608_, lean_object* v_xs_609_, lean_object* v_i_610_, lean_object* v_v_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_Array_swapAt_x21(v_00_u03b1_608_, v_xs_609_, v_i_610_, v_v_611_);
lean_dec(v_i_610_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(lean_object* v_x_613_, lean_object* v_x_614_){
_start:
{
lean_object* v_zero_615_; uint8_t v_isZero_616_; 
v_zero_615_ = lean_unsigned_to_nat(0u);
v_isZero_616_ = lean_nat_dec_eq(v_x_613_, v_zero_615_);
if (v_isZero_616_ == 1)
{
lean_dec(v_x_613_);
return v_x_614_;
}
else
{
lean_object* v_one_617_; lean_object* v_n_618_; lean_object* v___x_619_; 
v_one_617_ = lean_unsigned_to_nat(1u);
v_n_618_ = lean_nat_sub(v_x_613_, v_one_617_);
lean_dec(v_x_613_);
v___x_619_ = lean_array_pop(v_x_614_);
v_x_613_ = v_n_618_;
v_x_614_ = v___x_619_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_shrink_loop(lean_object* v_00_u03b1_621_, lean_object* v_x_622_, lean_object* v_x_623_){
_start:
{
lean_object* v___x_624_; 
v___x_624_ = l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(v_x_622_, v_x_623_);
return v___x_624_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___redArg(lean_object* v_xs_625_, lean_object* v_n_626_){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_627_ = lean_array_get_size(v_xs_625_);
v___x_628_ = lean_nat_sub(v___x_627_, v_n_626_);
v___x_629_ = l___private_Init_Data_Array_Basic_0__Array_shrink_loop___redArg(v___x_628_, v_xs_625_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___redArg___boxed(lean_object* v_xs_630_, lean_object* v_n_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_Array_shrink___redArg(v_xs_630_, v_n_631_);
lean_dec(v_n_631_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink(lean_object* v_00_u03b1_633_, lean_object* v_xs_634_, lean_object* v_n_635_){
_start:
{
lean_object* v___x_636_; 
v___x_636_ = l_Array_shrink___redArg(v_xs_634_, v_n_635_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l_Array_shrink___boxed(lean_object* v_00_u03b1_637_, lean_object* v_xs_638_, lean_object* v_n_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l_Array_shrink(v_00_u03b1_637_, v_xs_638_, v_n_639_);
lean_dec(v_n_639_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_Array_take___redArg(lean_object* v_xs_641_, lean_object* v_i_642_){
_start:
{
lean_object* v___x_643_; lean_object* v___x_644_; 
v___x_643_ = lean_unsigned_to_nat(0u);
v___x_644_ = l_Array_extract___redArg(v_xs_641_, v___x_643_, v_i_642_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Array_take___redArg___boxed(lean_object* v_xs_645_, lean_object* v_i_646_){
_start:
{
lean_object* v_res_647_; 
v_res_647_ = l_Array_take___redArg(v_xs_645_, v_i_646_);
lean_dec_ref(v_xs_645_);
return v_res_647_;
}
}
LEAN_EXPORT lean_object* l_Array_take(lean_object* v_00_u03b1_648_, lean_object* v_xs_649_, lean_object* v_i_650_){
_start:
{
lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_651_ = lean_unsigned_to_nat(0u);
v___x_652_ = l_Array_extract___redArg(v_xs_649_, v___x_651_, v_i_650_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Array_take___boxed(lean_object* v_00_u03b1_653_, lean_object* v_xs_654_, lean_object* v_i_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_Array_take(v_00_u03b1_653_, v_xs_654_, v_i_655_);
lean_dec_ref(v_xs_654_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___redArg(lean_object* v_xs_657_, lean_object* v_i_658_){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_659_ = lean_array_get_size(v_xs_657_);
v___x_660_ = l_Array_extract___redArg(v_xs_657_, v_i_658_, v___x_659_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___redArg___boxed(lean_object* v_xs_661_, lean_object* v_i_662_){
_start:
{
lean_object* v_res_663_; 
v_res_663_ = l_Array_drop___redArg(v_xs_661_, v_i_662_);
lean_dec_ref(v_xs_661_);
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_Array_drop(lean_object* v_00_u03b1_664_, lean_object* v_xs_665_, lean_object* v_i_666_){
_start:
{
lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_667_ = lean_array_get_size(v_xs_665_);
v___x_668_ = l_Array_extract___redArg(v_xs_665_, v_i_666_, v___x_667_);
return v___x_668_;
}
}
LEAN_EXPORT lean_object* l_Array_drop___boxed(lean_object* v_00_u03b1_669_, lean_object* v_xs_670_, lean_object* v_i_671_){
_start:
{
lean_object* v_res_672_; 
v_res_672_ = l_Array_drop(v_00_u03b1_669_, v_xs_670_, v_i_671_);
lean_dec_ref(v_xs_670_);
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0(lean_object* v_xs_x27_673_, lean_object* v_i_674_, lean_object* v_toPure_675_, lean_object* v_v_676_){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_677_ = lean_array_fset(v_xs_x27_673_, v_i_674_, v_v_676_);
v___x_678_ = lean_apply_2(v_toPure_675_, lean_box(0), v___x_677_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg___lam__0___boxed(lean_object* v_xs_x27_679_, lean_object* v_i_680_, lean_object* v_toPure_681_, lean_object* v_v_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l_Array_modifyMUnsafe___redArg___lam__0(v_xs_x27_679_, v_i_680_, v_toPure_681_, v_v_682_);
lean_dec(v_i_680_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe___redArg(lean_object* v_inst_684_, lean_object* v_xs_685_, lean_object* v_i_686_, lean_object* v_f_687_){
_start:
{
lean_object* v_toApplicative_688_; lean_object* v_toBind_689_; lean_object* v_toPure_690_; lean_object* v___x_691_; uint8_t v___x_692_; 
v_toApplicative_688_ = lean_ctor_get(v_inst_684_, 0);
lean_inc_ref(v_toApplicative_688_);
v_toBind_689_ = lean_ctor_get(v_inst_684_, 1);
lean_inc(v_toBind_689_);
lean_dec_ref(v_inst_684_);
v_toPure_690_ = lean_ctor_get(v_toApplicative_688_, 1);
lean_inc(v_toPure_690_);
lean_dec_ref(v_toApplicative_688_);
v___x_691_ = lean_array_get_size(v_xs_685_);
v___x_692_ = lean_nat_dec_lt(v_i_686_, v___x_691_);
if (v___x_692_ == 0)
{
lean_object* v___x_693_; 
lean_dec(v_toBind_689_);
lean_dec(v_f_687_);
lean_dec(v_i_686_);
v___x_693_ = lean_apply_2(v_toPure_690_, lean_box(0), v_xs_685_);
return v___x_693_;
}
else
{
lean_object* v_xs_694_; lean_object* v_v_695_; lean_object* v___x_696_; lean_object* v_xs_x27_697_; lean_object* v___f_698_; lean_object* v___x_699_; lean_object* v___x_700_; 
v_xs_694_ = lean_ensure_exclusive_array(v_xs_685_);
v_v_695_ = lean_array_fget_borrowed(v_xs_694_, v_i_686_);
v___x_696_ = lean_box(0);
v_xs_x27_697_ = lean_array_fset_exclusive_no_dec(v_xs_694_, v_i_686_, v___x_696_);
v___f_698_ = lean_alloc_closure((void*)(l_Array_modifyMUnsafe___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_698_, 0, v_xs_x27_697_);
lean_closure_set(v___f_698_, 1, v_i_686_);
lean_closure_set(v___f_698_, 2, v_toPure_690_);
v___x_699_ = lean_apply_1(v_f_687_, v_v_695_);
v___x_700_ = lean_apply_4(v_toBind_689_, lean_box(0), lean_box(0), v___x_699_, v___f_698_);
return v___x_700_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyMUnsafe(lean_object* v_00_u03b1_701_, lean_object* v_m_702_, lean_object* v_inst_703_, lean_object* v_xs_704_, lean_object* v_i_705_, lean_object* v_f_706_){
_start:
{
lean_object* v_toApplicative_707_; lean_object* v_toBind_708_; lean_object* v_toPure_709_; lean_object* v___x_710_; uint8_t v___x_711_; 
v_toApplicative_707_ = lean_ctor_get(v_inst_703_, 0);
lean_inc_ref(v_toApplicative_707_);
v_toBind_708_ = lean_ctor_get(v_inst_703_, 1);
lean_inc(v_toBind_708_);
lean_dec_ref(v_inst_703_);
v_toPure_709_ = lean_ctor_get(v_toApplicative_707_, 1);
lean_inc(v_toPure_709_);
lean_dec_ref(v_toApplicative_707_);
v___x_710_ = lean_array_get_size(v_xs_704_);
v___x_711_ = lean_nat_dec_lt(v_i_705_, v___x_710_);
if (v___x_711_ == 0)
{
lean_object* v___x_712_; 
lean_dec(v_toBind_708_);
lean_dec(v_f_706_);
lean_dec(v_i_705_);
v___x_712_ = lean_apply_2(v_toPure_709_, lean_box(0), v_xs_704_);
return v___x_712_;
}
else
{
lean_object* v_xs_713_; lean_object* v_v_714_; lean_object* v___x_715_; lean_object* v_xs_x27_716_; lean_object* v___f_717_; lean_object* v___x_718_; lean_object* v___x_719_; 
v_xs_713_ = lean_ensure_exclusive_array(v_xs_704_);
v_v_714_ = lean_array_fget_borrowed(v_xs_713_, v_i_705_);
v___x_715_ = lean_box(0);
v_xs_x27_716_ = lean_array_fset_exclusive_no_dec(v_xs_713_, v_i_705_, v___x_715_);
v___f_717_ = lean_alloc_closure((void*)(l_Array_modifyMUnsafe___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_717_, 0, v_xs_x27_716_);
lean_closure_set(v___f_717_, 1, v_i_705_);
lean_closure_set(v___f_717_, 2, v_toPure_709_);
v___x_718_ = lean_apply_1(v_f_706_, v_v_714_);
v___x_719_ = lean_apply_4(v_toBind_708_, lean_box(0), lean_box(0), v___x_718_, v___f_717_);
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
lean_object* v_xs_725_; lean_object* v_v_726_; lean_object* v___x_727_; lean_object* v_xs_x27_728_; lean_object* v___x_729_; lean_object* v___x_730_; 
v_xs_725_ = lean_ensure_exclusive_array(v_xs_720_);
v_v_726_ = lean_array_fget_borrowed(v_xs_725_, v_i_721_);
v___x_727_ = lean_box(0);
v_xs_x27_728_ = lean_array_fset_exclusive_no_dec(v_xs_725_, v_i_721_, v___x_727_);
v___x_729_ = lean_apply_1(v_f_722_, v_v_726_);
v___x_730_ = lean_array_fset(v_xs_x27_728_, v_i_721_, v___x_729_);
return v___x_730_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___redArg___boxed(lean_object* v_xs_731_, lean_object* v_i_732_, lean_object* v_f_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_Array_modify___redArg(v_xs_731_, v_i_732_, v_f_733_);
lean_dec(v_i_732_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Array_modify(lean_object* v_00_u03b1_735_, lean_object* v_xs_736_, lean_object* v_i_737_, lean_object* v_f_738_){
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
lean_object* v_xs_741_; lean_object* v_v_742_; lean_object* v___x_743_; lean_object* v_xs_x27_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
v_xs_741_ = lean_ensure_exclusive_array(v_xs_736_);
v_v_742_ = lean_array_fget_borrowed(v_xs_741_, v_i_737_);
v___x_743_ = lean_box(0);
v_xs_x27_744_ = lean_array_fset_exclusive_no_dec(v_xs_741_, v_i_737_, v___x_743_);
v___x_745_ = lean_apply_1(v_f_738_, v_v_742_);
v___x_746_ = lean_array_fset(v_xs_x27_744_, v_i_737_, v___x_745_);
return v___x_746_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modify___boxed(lean_object* v_00_u03b1_747_, lean_object* v_xs_748_, lean_object* v_i_749_, lean_object* v_f_750_){
_start:
{
lean_object* v_res_751_; 
v_res_751_ = l_Array_modify(v_00_u03b1_747_, v_xs_748_, v_i_749_, v_f_750_);
lean_dec(v_i_749_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg(lean_object* v_xs_752_, lean_object* v_idx_753_, lean_object* v_f_754_){
_start:
{
lean_object* v___x_755_; uint8_t v___x_756_; 
v___x_755_ = lean_array_get_size(v_xs_752_);
v___x_756_ = lean_nat_dec_lt(v_idx_753_, v___x_755_);
if (v___x_756_ == 0)
{
lean_dec(v_f_754_);
return v_xs_752_;
}
else
{
lean_object* v_xs_757_; lean_object* v_v_758_; lean_object* v___x_759_; lean_object* v_xs_x27_760_; lean_object* v___x_761_; lean_object* v___x_762_; 
v_xs_757_ = lean_ensure_exclusive_array(v_xs_752_);
v_v_758_ = lean_array_fget_borrowed(v_xs_757_, v_idx_753_);
v___x_759_ = lean_box(0);
v_xs_x27_760_ = lean_array_fset_exclusive_no_dec(v_xs_757_, v_idx_753_, v___x_759_);
v___x_761_ = lean_apply_1(v_f_754_, v_v_758_);
v___x_762_ = lean_array_fset(v_xs_x27_760_, v_idx_753_, v___x_761_);
return v___x_762_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___redArg___boxed(lean_object* v_xs_763_, lean_object* v_idx_764_, lean_object* v_f_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_Array_modifyOp___redArg(v_xs_763_, v_idx_764_, v_f_765_);
lean_dec(v_idx_764_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp(lean_object* v_00_u03b1_767_, lean_object* v_xs_768_, lean_object* v_idx_769_, lean_object* v_f_770_){
_start:
{
lean_object* v___x_771_; uint8_t v___x_772_; 
v___x_771_ = lean_array_get_size(v_xs_768_);
v___x_772_ = lean_nat_dec_lt(v_idx_769_, v___x_771_);
if (v___x_772_ == 0)
{
lean_dec(v_f_770_);
return v_xs_768_;
}
else
{
lean_object* v_xs_773_; lean_object* v_v_774_; lean_object* v___x_775_; lean_object* v_xs_x27_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v_xs_773_ = lean_ensure_exclusive_array(v_xs_768_);
v_v_774_ = lean_array_fget_borrowed(v_xs_773_, v_idx_769_);
v___x_775_ = lean_box(0);
v_xs_x27_776_ = lean_array_fset_exclusive_no_dec(v_xs_773_, v_idx_769_, v___x_775_);
v___x_777_ = lean_apply_1(v_f_770_, v_v_774_);
v___x_778_ = lean_array_fset(v_xs_x27_776_, v_idx_769_, v___x_777_);
return v___x_778_;
}
}
}
LEAN_EXPORT lean_object* l_Array_modifyOp___boxed(lean_object* v_00_u03b1_779_, lean_object* v_xs_780_, lean_object* v_idx_781_, lean_object* v_f_782_){
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l_Array_modifyOp(v_00_u03b1_779_, v_xs_780_, v_idx_781_, v_f_782_);
lean_dec(v_idx_781_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0___boxed(lean_object* v_toPure_784_, lean_object* v_i_785_, lean_object* v_inst_786_, lean_object* v_as_787_, lean_object* v_f_788_, lean_object* v_sz_789_, lean_object* v_____do__lift_790_){
_start:
{
size_t v_i_boxed_791_; size_t v_sz_boxed_792_; lean_object* v_res_793_; 
v_i_boxed_791_ = lean_unbox_usize(v_i_785_);
lean_dec(v_i_785_);
v_sz_boxed_792_ = lean_unbox_usize(v_sz_789_);
lean_dec(v_sz_789_);
v_res_793_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0(v_toPure_784_, v_i_boxed_791_, v_inst_786_, v_as_787_, v_f_788_, v_sz_boxed_792_, v_____do__lift_790_);
return v_res_793_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(lean_object* v_inst_794_, lean_object* v_as_795_, lean_object* v_f_796_, size_t v_sz_797_, size_t v_i_798_, lean_object* v_b_799_){
_start:
{
lean_object* v_toApplicative_800_; lean_object* v_toBind_801_; lean_object* v_toPure_802_; uint8_t v___x_803_; 
v_toApplicative_800_ = lean_ctor_get(v_inst_794_, 0);
v_toBind_801_ = lean_ctor_get(v_inst_794_, 1);
lean_inc(v_toBind_801_);
v_toPure_802_ = lean_ctor_get(v_toApplicative_800_, 1);
lean_inc(v_toPure_802_);
v___x_803_ = lean_usize_dec_lt(v_i_798_, v_sz_797_);
if (v___x_803_ == 0)
{
lean_object* v___x_804_; 
lean_dec(v_toBind_801_);
lean_dec(v_f_796_);
lean_dec_ref(v_as_795_);
lean_dec_ref(v_inst_794_);
v___x_804_ = lean_apply_2(v_toPure_802_, lean_box(0), v_b_799_);
return v___x_804_;
}
else
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___f_807_; lean_object* v_a_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_805_ = lean_box_usize(v_i_798_);
v___x_806_ = lean_box_usize(v_sz_797_);
lean_inc(v_f_796_);
lean_inc_ref(v_as_795_);
v___f_807_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_807_, 0, v_toPure_802_);
lean_closure_set(v___f_807_, 1, v___x_805_);
lean_closure_set(v___f_807_, 2, v_inst_794_);
lean_closure_set(v___f_807_, 3, v_as_795_);
lean_closure_set(v___f_807_, 4, v_f_796_);
lean_closure_set(v___f_807_, 5, v___x_806_);
v_a_808_ = lean_array_uget(v_as_795_, v_i_798_);
lean_dec_ref(v_as_795_);
v___x_809_ = lean_apply_3(v_f_796_, v_a_808_, lean_box(0), v_b_799_);
v___x_810_ = lean_apply_4(v_toBind_801_, lean_box(0), lean_box(0), v___x_809_, v___f_807_);
return v___x_810_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___lam__0(lean_object* v_toPure_811_, size_t v_i_812_, lean_object* v_inst_813_, lean_object* v_as_814_, lean_object* v_f_815_, size_t v_sz_816_, lean_object* v_____do__lift_817_){
_start:
{
if (lean_ptr_tag(v_____do__lift_817_) == 0)
{
lean_object* v_a_818_; lean_object* v___x_819_; 
lean_dec(v_f_815_);
lean_dec_ref(v_as_814_);
lean_dec_ref(v_inst_813_);
v_a_818_ = lean_ctor_get(v_____do__lift_817_, 0);
lean_inc(v_a_818_);
lean_dec_ref_known(v_____do__lift_817_, 1);
v___x_819_ = lean_apply_2(v_toPure_811_, lean_box(0), v_a_818_);
return v___x_819_;
}
else
{
lean_object* v_a_820_; size_t v___x_821_; size_t v___x_822_; lean_object* v___x_823_; 
lean_dec(v_toPure_811_);
v_a_820_ = lean_ctor_get(v_____do__lift_817_, 0);
lean_inc(v_a_820_);
lean_dec_ref_known(v_____do__lift_817_, 1);
v___x_821_ = ((size_t)1ULL);
v___x_822_ = lean_usize_add(v_i_812_, v___x_821_);
v___x_823_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_813_, v_as_814_, v_f_815_, v_sz_816_, v___x_822_, v_a_820_);
return v___x_823_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg___boxed(lean_object* v_inst_824_, lean_object* v_as_825_, lean_object* v_f_826_, lean_object* v_sz_827_, lean_object* v_i_828_, lean_object* v_b_829_){
_start:
{
size_t v_sz_boxed_830_; size_t v_i_boxed_831_; lean_object* v_res_832_; 
v_sz_boxed_830_ = lean_unbox_usize(v_sz_827_);
lean_dec(v_sz_827_);
v_i_boxed_831_ = lean_unbox_usize(v_i_828_);
lean_dec(v_i_828_);
v_res_832_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_824_, v_as_825_, v_f_826_, v_sz_boxed_830_, v_i_boxed_831_, v_b_829_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object* v_00_u03b1_833_, lean_object* v_00_u03b2_834_, lean_object* v_m_835_, lean_object* v_inst_836_, lean_object* v_as_837_, lean_object* v_f_838_, size_t v_sz_839_, size_t v_i_840_, lean_object* v_b_841_){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_836_, v_as_837_, v_f_838_, v_sz_839_, v_i_840_, v_b_841_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___boxed(lean_object* v_00_u03b1_843_, lean_object* v_00_u03b2_844_, lean_object* v_m_845_, lean_object* v_inst_846_, lean_object* v_as_847_, lean_object* v_f_848_, lean_object* v_sz_849_, lean_object* v_i_850_, lean_object* v_b_851_){
_start:
{
size_t v_sz_boxed_852_; size_t v_i_boxed_853_; lean_object* v_res_854_; 
v_sz_boxed_852_ = lean_unbox_usize(v_sz_849_);
lean_dec(v_sz_849_);
v_i_boxed_853_ = lean_unbox_usize(v_i_850_);
lean_dec(v_i_850_);
v_res_854_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(v_00_u03b1_843_, v_00_u03b2_844_, v_m_845_, v_inst_846_, v_as_847_, v_f_848_, v_sz_boxed_852_, v_i_boxed_853_, v_b_851_);
return v_res_854_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe___redArg(lean_object* v_inst_855_, lean_object* v_as_856_, lean_object* v_b_857_, lean_object* v_f_858_){
_start:
{
size_t v_sz_859_; size_t v___x_860_; lean_object* v___x_861_; 
v_sz_859_ = lean_array_size(v_as_856_);
v___x_860_ = ((size_t)0ULL);
v___x_861_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_855_, v_as_856_, v_f_858_, v_sz_859_, v___x_860_, v_b_857_);
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27Unsafe(lean_object* v_00_u03b1_862_, lean_object* v_00_u03b2_863_, lean_object* v_m_864_, lean_object* v_inst_865_, lean_object* v_as_866_, lean_object* v_b_867_, lean_object* v_f_868_){
_start:
{
size_t v_sz_869_; size_t v___x_870_; lean_object* v___x_871_; 
v_sz_869_ = lean_array_size(v_as_866_);
v___x_870_ = ((size_t)0ULL);
v___x_871_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_865_, v_as_866_, v_f_868_, v_sz_869_, v___x_870_, v_b_867_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0___boxed(lean_object* v_toPure_872_, lean_object* v_inst_873_, lean_object* v_as_874_, lean_object* v_f_875_, lean_object* v_n_876_, lean_object* v_____do__lift_877_){
_start:
{
lean_object* v_res_878_; 
v_res_878_ = l_Array_forIn_x27_loop___redArg___lam__0(v_toPure_872_, v_inst_873_, v_as_874_, v_f_875_, v_n_876_, v_____do__lift_877_);
lean_dec(v_n_876_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg(lean_object* v_inst_879_, lean_object* v_as_880_, lean_object* v_f_881_, lean_object* v_i_882_, lean_object* v_b_883_){
_start:
{
lean_object* v_toApplicative_884_; lean_object* v_toBind_885_; lean_object* v_toPure_886_; lean_object* v_zero_887_; uint8_t v_isZero_888_; 
v_toApplicative_884_ = lean_ctor_get(v_inst_879_, 0);
v_toBind_885_ = lean_ctor_get(v_inst_879_, 1);
lean_inc(v_toBind_885_);
v_toPure_886_ = lean_ctor_get(v_toApplicative_884_, 1);
lean_inc(v_toPure_886_);
v_zero_887_ = lean_unsigned_to_nat(0u);
v_isZero_888_ = lean_nat_dec_eq(v_i_882_, v_zero_887_);
if (v_isZero_888_ == 1)
{
lean_object* v___x_889_; 
lean_dec(v_toBind_885_);
lean_dec(v_f_881_);
lean_dec_ref(v_as_880_);
lean_dec_ref(v_inst_879_);
v___x_889_ = lean_apply_2(v_toPure_886_, lean_box(0), v_b_883_);
return v___x_889_;
}
else
{
lean_object* v_one_890_; lean_object* v_n_891_; lean_object* v___f_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; 
v_one_890_ = lean_unsigned_to_nat(1u);
v_n_891_ = lean_nat_sub(v_i_882_, v_one_890_);
lean_inc(v_n_891_);
lean_inc(v_f_881_);
lean_inc_ref(v_as_880_);
v___f_892_ = lean_alloc_closure((void*)(l_Array_forIn_x27_loop___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_892_, 0, v_toPure_886_);
lean_closure_set(v___f_892_, 1, v_inst_879_);
lean_closure_set(v___f_892_, 2, v_as_880_);
lean_closure_set(v___f_892_, 3, v_f_881_);
lean_closure_set(v___f_892_, 4, v_n_891_);
v___x_893_ = lean_array_get_size(v_as_880_);
v___x_894_ = lean_nat_sub(v___x_893_, v_one_890_);
v___x_895_ = lean_nat_sub(v___x_894_, v_n_891_);
lean_dec(v_n_891_);
lean_dec(v___x_894_);
v___x_896_ = lean_array_fget(v_as_880_, v___x_895_);
lean_dec(v___x_895_);
lean_dec_ref(v_as_880_);
v___x_897_ = lean_apply_3(v_f_881_, v___x_896_, lean_box(0), v_b_883_);
v___x_898_ = lean_apply_4(v_toBind_885_, lean_box(0), lean_box(0), v___x_897_, v___f_892_);
return v___x_898_;
}
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___lam__0(lean_object* v_toPure_899_, lean_object* v_inst_900_, lean_object* v_as_901_, lean_object* v_f_902_, lean_object* v_n_903_, lean_object* v_____do__lift_904_){
_start:
{
if (lean_ptr_tag(v_____do__lift_904_) == 0)
{
lean_object* v_a_905_; lean_object* v___x_906_; 
lean_dec(v_f_902_);
lean_dec_ref(v_as_901_);
lean_dec_ref(v_inst_900_);
v_a_905_ = lean_ctor_get(v_____do__lift_904_, 0);
lean_inc(v_a_905_);
lean_dec_ref_known(v_____do__lift_904_, 1);
v___x_906_ = lean_apply_2(v_toPure_899_, lean_box(0), v_a_905_);
return v___x_906_;
}
else
{
lean_object* v_a_907_; lean_object* v___x_908_; 
lean_dec(v_toPure_899_);
v_a_907_ = lean_ctor_get(v_____do__lift_904_, 0);
lean_inc(v_a_907_);
lean_dec_ref_known(v_____do__lift_904_, 1);
v___x_908_ = l_Array_forIn_x27_loop___redArg(v_inst_900_, v_as_901_, v_f_902_, v_n_903_, v_a_907_);
return v___x_908_;
}
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___redArg___boxed(lean_object* v_inst_909_, lean_object* v_as_910_, lean_object* v_f_911_, lean_object* v_i_912_, lean_object* v_b_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_Array_forIn_x27_loop___redArg(v_inst_909_, v_as_910_, v_f_911_, v_i_912_, v_b_913_);
lean_dec(v_i_912_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop(lean_object* v_00_u03b1_915_, lean_object* v_00_u03b2_916_, lean_object* v_m_917_, lean_object* v_inst_918_, lean_object* v_as_919_, lean_object* v_f_920_, lean_object* v_i_921_, lean_object* v_h_922_, lean_object* v_b_923_){
_start:
{
lean_object* v___x_924_; 
v___x_924_ = l_Array_forIn_x27_loop___redArg(v_inst_918_, v_as_919_, v_f_920_, v_i_921_, v_b_923_);
return v___x_924_;
}
}
LEAN_EXPORT lean_object* l_Array_forIn_x27_loop___boxed(lean_object* v_00_u03b1_925_, lean_object* v_00_u03b2_926_, lean_object* v_m_927_, lean_object* v_inst_928_, lean_object* v_as_929_, lean_object* v_f_930_, lean_object* v_i_931_, lean_object* v_h_932_, lean_object* v_b_933_){
_start:
{
lean_object* v_res_934_; 
v_res_934_ = l_Array_forIn_x27_loop(v_00_u03b1_925_, v_00_u03b2_926_, v_m_927_, v_inst_928_, v_as_929_, v_f_930_, v_i_931_, v_h_932_, v_b_933_);
lean_dec(v_i_931_);
return v_res_934_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0(lean_object* v_inst_935_, lean_object* v_00_u03b2_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_){
_start:
{
size_t v_sz_940_; size_t v___x_941_; lean_object* v___x_942_; 
v_sz_940_ = lean_array_size(v___y_937_);
v___x_941_ = ((size_t)0ULL);
v___x_942_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_935_, v___y_937_, v___y_939_, v_sz_940_, v___x_941_, v___y_938_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg(lean_object* v_inst_943_){
_start:
{
lean_object* v___f_944_; 
v___f_944_ = lean_alloc_closure((void*)(l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 5, 1);
lean_closure_set(v___f_944_, 0, v_inst_943_);
return v___f_944_;
}
}
LEAN_EXPORT lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad(lean_object* v_00_u03b1_945_, lean_object* v_m_946_, lean_object* v_inst_947_){
_start:
{
lean_object* v___f_948_; 
v___f_948_ = lean_alloc_closure((void*)(l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0), 5, 1);
lean_closure_set(v___f_948_, 0, v_inst_947_);
return v___f_948_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0___boxed(lean_object* v_i_949_, lean_object* v_inst_950_, lean_object* v_f_951_, lean_object* v_as_952_, lean_object* v_stop_953_, lean_object* v_____do__lift_954_){
_start:
{
size_t v_i_boxed_955_; size_t v_stop_boxed_956_; lean_object* v_res_957_; 
v_i_boxed_955_ = lean_unbox_usize(v_i_949_);
lean_dec(v_i_949_);
v_stop_boxed_956_ = lean_unbox_usize(v_stop_953_);
lean_dec(v_stop_953_);
v_res_957_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0(v_i_boxed_955_, v_inst_950_, v_f_951_, v_as_952_, v_stop_boxed_956_, v_____do__lift_954_);
return v_res_957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(lean_object* v_inst_958_, lean_object* v_f_959_, lean_object* v_as_960_, size_t v_i_961_, size_t v_stop_962_, lean_object* v_b_963_){
_start:
{
lean_object* v_toApplicative_964_; lean_object* v_toBind_965_; lean_object* v_toPure_966_; uint8_t v___x_967_; 
v_toApplicative_964_ = lean_ctor_get(v_inst_958_, 0);
v_toBind_965_ = lean_ctor_get(v_inst_958_, 1);
lean_inc(v_toBind_965_);
v_toPure_966_ = lean_ctor_get(v_toApplicative_964_, 1);
v___x_967_ = lean_usize_dec_eq(v_i_961_, v_stop_962_);
if (v___x_967_ == 0)
{
lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___f_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_968_ = lean_box_usize(v_i_961_);
v___x_969_ = lean_box_usize(v_stop_962_);
lean_inc_ref(v_as_960_);
lean_inc(v_f_959_);
v___f_970_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_970_, 0, v___x_968_);
lean_closure_set(v___f_970_, 1, v_inst_958_);
lean_closure_set(v___f_970_, 2, v_f_959_);
lean_closure_set(v___f_970_, 3, v_as_960_);
lean_closure_set(v___f_970_, 4, v___x_969_);
v___x_971_ = lean_array_uget(v_as_960_, v_i_961_);
lean_dec_ref(v_as_960_);
v___x_972_ = lean_apply_2(v_f_959_, v_b_963_, v___x_971_);
v___x_973_ = lean_apply_4(v_toBind_965_, lean_box(0), lean_box(0), v___x_972_, v___f_970_);
return v___x_973_;
}
else
{
lean_object* v___x_974_; 
lean_inc(v_toPure_966_);
lean_dec(v_toBind_965_);
lean_dec_ref(v_as_960_);
lean_dec(v_f_959_);
lean_dec_ref(v_inst_958_);
v___x_974_ = lean_apply_2(v_toPure_966_, lean_box(0), v_b_963_);
return v___x_974_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___lam__0(size_t v_i_975_, lean_object* v_inst_976_, lean_object* v_f_977_, lean_object* v_as_978_, size_t v_stop_979_, lean_object* v_____do__lift_980_){
_start:
{
size_t v___x_981_; size_t v___x_982_; lean_object* v___x_983_; 
v___x_981_ = ((size_t)1ULL);
v___x_982_ = lean_usize_add(v_i_975_, v___x_981_);
v___x_983_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_976_, v_f_977_, v_as_978_, v___x_982_, v_stop_979_, v_____do__lift_980_);
return v___x_983_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg___boxed(lean_object* v_inst_984_, lean_object* v_f_985_, lean_object* v_as_986_, lean_object* v_i_987_, lean_object* v_stop_988_, lean_object* v_b_989_){
_start:
{
size_t v_i_boxed_990_; size_t v_stop_boxed_991_; lean_object* v_res_992_; 
v_i_boxed_990_ = lean_unbox_usize(v_i_987_);
lean_dec(v_i_987_);
v_stop_boxed_991_ = lean_unbox_usize(v_stop_988_);
lean_dec(v_stop_988_);
v_res_992_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_984_, v_f_985_, v_as_986_, v_i_boxed_990_, v_stop_boxed_991_, v_b_989_);
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object* v_00_u03b1_993_, lean_object* v_00_u03b2_994_, lean_object* v_m_995_, lean_object* v_inst_996_, lean_object* v_f_997_, lean_object* v_as_998_, size_t v_i_999_, size_t v_stop_1000_, lean_object* v_b_1001_){
_start:
{
lean_object* v___x_1002_; 
v___x_1002_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_996_, v_f_997_, v_as_998_, v_i_999_, v_stop_1000_, v_b_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___boxed(lean_object* v_00_u03b1_1003_, lean_object* v_00_u03b2_1004_, lean_object* v_m_1005_, lean_object* v_inst_1006_, lean_object* v_f_1007_, lean_object* v_as_1008_, lean_object* v_i_1009_, lean_object* v_stop_1010_, lean_object* v_b_1011_){
_start:
{
size_t v_i_boxed_1012_; size_t v_stop_boxed_1013_; lean_object* v_res_1014_; 
v_i_boxed_1012_ = lean_unbox_usize(v_i_1009_);
lean_dec(v_i_1009_);
v_stop_boxed_1013_ = lean_unbox_usize(v_stop_1010_);
lean_dec(v_stop_1010_);
v_res_1014_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(v_00_u03b1_1003_, v_00_u03b2_1004_, v_m_1005_, v_inst_1006_, v_f_1007_, v_as_1008_, v_i_boxed_1012_, v_stop_boxed_1013_, v_b_1011_);
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg(lean_object* v_inst_1015_, lean_object* v_f_1016_, lean_object* v_init_1017_, lean_object* v_as_1018_, lean_object* v_start_1019_, lean_object* v_stop_1020_){
_start:
{
lean_object* v_toApplicative_1021_; lean_object* v_toPure_1022_; uint8_t v___x_1023_; 
v_toApplicative_1021_ = lean_ctor_get(v_inst_1015_, 0);
v_toPure_1022_ = lean_ctor_get(v_toApplicative_1021_, 1);
v___x_1023_ = lean_nat_dec_lt(v_start_1019_, v_stop_1020_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; 
lean_inc(v_toPure_1022_);
lean_dec_ref(v_as_1018_);
lean_dec(v_f_1016_);
lean_dec_ref(v_inst_1015_);
v___x_1024_ = lean_apply_2(v_toPure_1022_, lean_box(0), v_init_1017_);
return v___x_1024_;
}
else
{
lean_object* v___x_1025_; uint8_t v___x_1026_; 
v___x_1025_ = lean_array_get_size(v_as_1018_);
v___x_1026_ = lean_nat_dec_le(v_stop_1020_, v___x_1025_);
if (v___x_1026_ == 0)
{
uint8_t v___x_1027_; 
v___x_1027_ = lean_nat_dec_lt(v_start_1019_, v___x_1025_);
if (v___x_1027_ == 0)
{
lean_object* v___x_1028_; 
lean_inc(v_toPure_1022_);
lean_dec_ref(v_as_1018_);
lean_dec(v_f_1016_);
lean_dec_ref(v_inst_1015_);
v___x_1028_ = lean_apply_2(v_toPure_1022_, lean_box(0), v_init_1017_);
return v___x_1028_;
}
else
{
size_t v___x_1029_; size_t v___x_1030_; lean_object* v___x_1031_; 
v___x_1029_ = lean_usize_of_nat(v_start_1019_);
v___x_1030_ = lean_usize_of_nat(v___x_1025_);
v___x_1031_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1015_, v_f_1016_, v_as_1018_, v___x_1029_, v___x_1030_, v_init_1017_);
return v___x_1031_;
}
}
else
{
size_t v___x_1032_; size_t v___x_1033_; lean_object* v___x_1034_; 
v___x_1032_ = lean_usize_of_nat(v_start_1019_);
v___x_1033_ = lean_usize_of_nat(v_stop_1020_);
v___x_1034_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1015_, v_f_1016_, v_as_1018_, v___x_1032_, v___x_1033_, v_init_1017_);
return v___x_1034_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___redArg___boxed(lean_object* v_inst_1035_, lean_object* v_f_1036_, lean_object* v_init_1037_, lean_object* v_as_1038_, lean_object* v_start_1039_, lean_object* v_stop_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l_Array_foldlMUnsafe___redArg(v_inst_1035_, v_f_1036_, v_init_1037_, v_as_1038_, v_start_1039_, v_stop_1040_);
lean_dec(v_stop_1040_);
lean_dec(v_start_1039_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe(lean_object* v_00_u03b1_1042_, lean_object* v_00_u03b2_1043_, lean_object* v_m_1044_, lean_object* v_inst_1045_, lean_object* v_f_1046_, lean_object* v_init_1047_, lean_object* v_as_1048_, lean_object* v_start_1049_, lean_object* v_stop_1050_){
_start:
{
lean_object* v_toApplicative_1051_; lean_object* v_toPure_1052_; uint8_t v___x_1053_; 
v_toApplicative_1051_ = lean_ctor_get(v_inst_1045_, 0);
v_toPure_1052_ = lean_ctor_get(v_toApplicative_1051_, 1);
v___x_1053_ = lean_nat_dec_lt(v_start_1049_, v_stop_1050_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; 
lean_inc(v_toPure_1052_);
lean_dec_ref(v_as_1048_);
lean_dec(v_f_1046_);
lean_dec_ref(v_inst_1045_);
v___x_1054_ = lean_apply_2(v_toPure_1052_, lean_box(0), v_init_1047_);
return v___x_1054_;
}
else
{
lean_object* v___x_1055_; uint8_t v___x_1056_; 
v___x_1055_ = lean_array_get_size(v_as_1048_);
v___x_1056_ = lean_nat_dec_le(v_stop_1050_, v___x_1055_);
if (v___x_1056_ == 0)
{
uint8_t v___x_1057_; 
v___x_1057_ = lean_nat_dec_lt(v_start_1049_, v___x_1055_);
if (v___x_1057_ == 0)
{
lean_object* v___x_1058_; 
lean_inc(v_toPure_1052_);
lean_dec_ref(v_as_1048_);
lean_dec(v_f_1046_);
lean_dec_ref(v_inst_1045_);
v___x_1058_ = lean_apply_2(v_toPure_1052_, lean_box(0), v_init_1047_);
return v___x_1058_;
}
else
{
size_t v___x_1059_; size_t v___x_1060_; lean_object* v___x_1061_; 
v___x_1059_ = lean_usize_of_nat(v_start_1049_);
v___x_1060_ = lean_usize_of_nat(v___x_1055_);
v___x_1061_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1045_, v_f_1046_, v_as_1048_, v___x_1059_, v___x_1060_, v_init_1047_);
return v___x_1061_;
}
}
else
{
size_t v___x_1062_; size_t v___x_1063_; lean_object* v___x_1064_; 
v___x_1062_ = lean_usize_of_nat(v_start_1049_);
v___x_1063_ = lean_usize_of_nat(v_stop_1050_);
v___x_1064_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_1045_, v_f_1046_, v_as_1048_, v___x_1062_, v___x_1063_, v_init_1047_);
return v___x_1064_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlMUnsafe___boxed(lean_object* v_00_u03b1_1065_, lean_object* v_00_u03b2_1066_, lean_object* v_m_1067_, lean_object* v_inst_1068_, lean_object* v_f_1069_, lean_object* v_init_1070_, lean_object* v_as_1071_, lean_object* v_start_1072_, lean_object* v_stop_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l_Array_foldlMUnsafe(v_00_u03b1_1065_, v_00_u03b2_1066_, v_m_1067_, v_inst_1068_, v_f_1069_, v_init_1070_, v_as_1071_, v_start_1072_, v_stop_1073_);
lean_dec(v_stop_1073_);
lean_dec(v_start_1072_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0___boxed(lean_object* v_j_1075_, lean_object* v_inst_1076_, lean_object* v_f_1077_, lean_object* v_as_1078_, lean_object* v_stop_1079_, lean_object* v_n_1080_, lean_object* v_____do__lift_1081_){
_start:
{
lean_object* v_res_1082_; 
v_res_1082_ = l_Array_foldlM_loop___redArg___lam__0(v_j_1075_, v_inst_1076_, v_f_1077_, v_as_1078_, v_stop_1079_, v_n_1080_, v_____do__lift_1081_);
lean_dec(v_n_1080_);
lean_dec(v_j_1075_);
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg(lean_object* v_inst_1083_, lean_object* v_f_1084_, lean_object* v_as_1085_, lean_object* v_stop_1086_, lean_object* v_i_1087_, lean_object* v_j_1088_, lean_object* v_b_1089_){
_start:
{
lean_object* v_toApplicative_1090_; lean_object* v_toBind_1091_; lean_object* v_toPure_1092_; uint8_t v___x_1093_; 
v_toApplicative_1090_ = lean_ctor_get(v_inst_1083_, 0);
v_toBind_1091_ = lean_ctor_get(v_inst_1083_, 1);
lean_inc(v_toBind_1091_);
v_toPure_1092_ = lean_ctor_get(v_toApplicative_1090_, 1);
v___x_1093_ = lean_nat_dec_lt(v_j_1088_, v_stop_1086_);
if (v___x_1093_ == 0)
{
lean_object* v___x_1094_; 
lean_inc(v_toPure_1092_);
lean_dec(v_toBind_1091_);
lean_dec(v_j_1088_);
lean_dec(v_stop_1086_);
lean_dec_ref(v_as_1085_);
lean_dec(v_f_1084_);
lean_dec_ref(v_inst_1083_);
v___x_1094_ = lean_apply_2(v_toPure_1092_, lean_box(0), v_b_1089_);
return v___x_1094_;
}
else
{
lean_object* v_zero_1095_; uint8_t v_isZero_1096_; 
v_zero_1095_ = lean_unsigned_to_nat(0u);
v_isZero_1096_ = lean_nat_dec_eq(v_i_1087_, v_zero_1095_);
if (v_isZero_1096_ == 1)
{
lean_object* v___x_1097_; 
lean_inc(v_toPure_1092_);
lean_dec(v_toBind_1091_);
lean_dec(v_j_1088_);
lean_dec(v_stop_1086_);
lean_dec_ref(v_as_1085_);
lean_dec(v_f_1084_);
lean_dec_ref(v_inst_1083_);
v___x_1097_ = lean_apply_2(v_toPure_1092_, lean_box(0), v_b_1089_);
return v___x_1097_;
}
else
{
lean_object* v_one_1098_; lean_object* v_n_1099_; lean_object* v___f_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; 
v_one_1098_ = lean_unsigned_to_nat(1u);
v_n_1099_ = lean_nat_sub(v_i_1087_, v_one_1098_);
lean_inc_ref(v_as_1085_);
lean_inc(v_f_1084_);
lean_inc(v_j_1088_);
v___f_1100_ = lean_alloc_closure((void*)(l_Array_foldlM_loop___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1100_, 0, v_j_1088_);
lean_closure_set(v___f_1100_, 1, v_inst_1083_);
lean_closure_set(v___f_1100_, 2, v_f_1084_);
lean_closure_set(v___f_1100_, 3, v_as_1085_);
lean_closure_set(v___f_1100_, 4, v_stop_1086_);
lean_closure_set(v___f_1100_, 5, v_n_1099_);
v___x_1101_ = lean_array_fget(v_as_1085_, v_j_1088_);
lean_dec(v_j_1088_);
lean_dec_ref(v_as_1085_);
v___x_1102_ = lean_apply_2(v_f_1084_, v_b_1089_, v___x_1101_);
v___x_1103_ = lean_apply_4(v_toBind_1091_, lean_box(0), lean_box(0), v___x_1102_, v___f_1100_);
return v___x_1103_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___lam__0(lean_object* v_j_1104_, lean_object* v_inst_1105_, lean_object* v_f_1106_, lean_object* v_as_1107_, lean_object* v_stop_1108_, lean_object* v_n_1109_, lean_object* v_____do__lift_1110_){
_start:
{
lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v___x_1111_ = lean_unsigned_to_nat(1u);
v___x_1112_ = lean_nat_add(v_j_1104_, v___x_1111_);
v___x_1113_ = l_Array_foldlM_loop___redArg(v_inst_1105_, v_f_1106_, v_as_1107_, v_stop_1108_, v_n_1109_, v___x_1112_, v_____do__lift_1110_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___redArg___boxed(lean_object* v_inst_1114_, lean_object* v_f_1115_, lean_object* v_as_1116_, lean_object* v_stop_1117_, lean_object* v_i_1118_, lean_object* v_j_1119_, lean_object* v_b_1120_){
_start:
{
lean_object* v_res_1121_; 
v_res_1121_ = l_Array_foldlM_loop___redArg(v_inst_1114_, v_f_1115_, v_as_1116_, v_stop_1117_, v_i_1118_, v_j_1119_, v_b_1120_);
lean_dec(v_i_1118_);
return v_res_1121_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop(lean_object* v_00_u03b1_1122_, lean_object* v_00_u03b2_1123_, lean_object* v_m_1124_, lean_object* v_inst_1125_, lean_object* v_f_1126_, lean_object* v_as_1127_, lean_object* v_stop_1128_, lean_object* v_h_1129_, lean_object* v_i_1130_, lean_object* v_j_1131_, lean_object* v_b_1132_){
_start:
{
lean_object* v___x_1133_; 
v___x_1133_ = l_Array_foldlM_loop___redArg(v_inst_1125_, v_f_1126_, v_as_1127_, v_stop_1128_, v_i_1130_, v_j_1131_, v_b_1132_);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l_Array_foldlM_loop___boxed(lean_object* v_00_u03b1_1134_, lean_object* v_00_u03b2_1135_, lean_object* v_m_1136_, lean_object* v_inst_1137_, lean_object* v_f_1138_, lean_object* v_as_1139_, lean_object* v_stop_1140_, lean_object* v_h_1141_, lean_object* v_i_1142_, lean_object* v_j_1143_, lean_object* v_b_1144_){
_start:
{
lean_object* v_res_1145_; 
v_res_1145_ = l_Array_foldlM_loop(v_00_u03b1_1134_, v_00_u03b2_1135_, v_m_1136_, v_inst_1137_, v_f_1138_, v_as_1139_, v_stop_1140_, v_h_1141_, v_i_1142_, v_j_1143_, v_b_1144_);
lean_dec(v_i_1142_);
return v_res_1145_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0___boxed(lean_object* v_inst_1146_, lean_object* v_f_1147_, lean_object* v_as_1148_, lean_object* v___x_1149_, lean_object* v_stop_1150_, lean_object* v_____do__lift_1151_){
_start:
{
size_t v___x_63__boxed_1152_; size_t v_stop_boxed_1153_; lean_object* v_res_1154_; 
v___x_63__boxed_1152_ = lean_unbox_usize(v___x_1149_);
lean_dec(v___x_1149_);
v_stop_boxed_1153_ = lean_unbox_usize(v_stop_1150_);
lean_dec(v_stop_1150_);
v_res_1154_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0(v_inst_1146_, v_f_1147_, v_as_1148_, v___x_63__boxed_1152_, v_stop_boxed_1153_, v_____do__lift_1151_);
return v_res_1154_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(lean_object* v_inst_1155_, lean_object* v_f_1156_, lean_object* v_as_1157_, size_t v_i_1158_, size_t v_stop_1159_, lean_object* v_b_1160_){
_start:
{
lean_object* v_toApplicative_1161_; lean_object* v_toBind_1162_; lean_object* v_toPure_1163_; uint8_t v___x_1164_; 
v_toApplicative_1161_ = lean_ctor_get(v_inst_1155_, 0);
v_toBind_1162_ = lean_ctor_get(v_inst_1155_, 1);
lean_inc(v_toBind_1162_);
v_toPure_1163_ = lean_ctor_get(v_toApplicative_1161_, 1);
v___x_1164_ = lean_usize_dec_eq(v_i_1158_, v_stop_1159_);
if (v___x_1164_ == 0)
{
size_t v___x_1165_; size_t v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___f_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1165_ = ((size_t)1ULL);
v___x_1166_ = lean_usize_sub(v_i_1158_, v___x_1165_);
v___x_1167_ = lean_box_usize(v___x_1166_);
v___x_1168_ = lean_box_usize(v_stop_1159_);
lean_inc_ref(v_as_1157_);
lean_inc(v_f_1156_);
v___f_1169_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1169_, 0, v_inst_1155_);
lean_closure_set(v___f_1169_, 1, v_f_1156_);
lean_closure_set(v___f_1169_, 2, v_as_1157_);
lean_closure_set(v___f_1169_, 3, v___x_1167_);
lean_closure_set(v___f_1169_, 4, v___x_1168_);
v___x_1170_ = lean_array_uget(v_as_1157_, v___x_1166_);
lean_dec_ref(v_as_1157_);
v___x_1171_ = lean_apply_2(v_f_1156_, v___x_1170_, v_b_1160_);
v___x_1172_ = lean_apply_4(v_toBind_1162_, lean_box(0), lean_box(0), v___x_1171_, v___f_1169_);
return v___x_1172_;
}
else
{
lean_object* v___x_1173_; 
lean_inc(v_toPure_1163_);
lean_dec(v_toBind_1162_);
lean_dec_ref(v_as_1157_);
lean_dec(v_f_1156_);
lean_dec_ref(v_inst_1155_);
v___x_1173_ = lean_apply_2(v_toPure_1163_, lean_box(0), v_b_1160_);
return v___x_1173_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___lam__0(lean_object* v_inst_1174_, lean_object* v_f_1175_, lean_object* v_as_1176_, size_t v___x_1177_, size_t v_stop_1178_, lean_object* v_____do__lift_1179_){
_start:
{
lean_object* v___x_1180_; 
v___x_1180_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1174_, v_f_1175_, v_as_1176_, v___x_1177_, v_stop_1178_, v_____do__lift_1179_);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg___boxed(lean_object* v_inst_1181_, lean_object* v_f_1182_, lean_object* v_as_1183_, lean_object* v_i_1184_, lean_object* v_stop_1185_, lean_object* v_b_1186_){
_start:
{
size_t v_i_boxed_1187_; size_t v_stop_boxed_1188_; lean_object* v_res_1189_; 
v_i_boxed_1187_ = lean_unbox_usize(v_i_1184_);
lean_dec(v_i_1184_);
v_stop_boxed_1188_ = lean_unbox_usize(v_stop_1185_);
lean_dec(v_stop_1185_);
v_res_1189_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1181_, v_f_1182_, v_as_1183_, v_i_boxed_1187_, v_stop_boxed_1188_, v_b_1186_);
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object* v_00_u03b1_1190_, lean_object* v_00_u03b2_1191_, lean_object* v_m_1192_, lean_object* v_inst_1193_, lean_object* v_f_1194_, lean_object* v_as_1195_, size_t v_i_1196_, size_t v_stop_1197_, lean_object* v_b_1198_){
_start:
{
lean_object* v___x_1199_; 
v___x_1199_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1193_, v_f_1194_, v_as_1195_, v_i_1196_, v_stop_1197_, v_b_1198_);
return v___x_1199_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___boxed(lean_object* v_00_u03b1_1200_, lean_object* v_00_u03b2_1201_, lean_object* v_m_1202_, lean_object* v_inst_1203_, lean_object* v_f_1204_, lean_object* v_as_1205_, lean_object* v_i_1206_, lean_object* v_stop_1207_, lean_object* v_b_1208_){
_start:
{
size_t v_i_boxed_1209_; size_t v_stop_boxed_1210_; lean_object* v_res_1211_; 
v_i_boxed_1209_ = lean_unbox_usize(v_i_1206_);
lean_dec(v_i_1206_);
v_stop_boxed_1210_ = lean_unbox_usize(v_stop_1207_);
lean_dec(v_stop_1207_);
v_res_1211_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(v_00_u03b1_1200_, v_00_u03b2_1201_, v_m_1202_, v_inst_1203_, v_f_1204_, v_as_1205_, v_i_boxed_1209_, v_stop_boxed_1210_, v_b_1208_);
return v_res_1211_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg(lean_object* v_inst_1212_, lean_object* v_f_1213_, lean_object* v_init_1214_, lean_object* v_as_1215_, lean_object* v_start_1216_, lean_object* v_stop_1217_){
_start:
{
lean_object* v_toApplicative_1218_; lean_object* v_toPure_1219_; lean_object* v___x_1220_; uint8_t v___x_1221_; 
v_toApplicative_1218_ = lean_ctor_get(v_inst_1212_, 0);
v_toPure_1219_ = lean_ctor_get(v_toApplicative_1218_, 1);
v___x_1220_ = lean_array_get_size(v_as_1215_);
v___x_1221_ = lean_nat_dec_le(v_start_1216_, v___x_1220_);
if (v___x_1221_ == 0)
{
uint8_t v___x_1222_; 
v___x_1222_ = lean_nat_dec_lt(v_stop_1217_, v___x_1220_);
if (v___x_1222_ == 0)
{
lean_object* v___x_1223_; 
lean_inc(v_toPure_1219_);
lean_dec_ref(v_as_1215_);
lean_dec(v_f_1213_);
lean_dec_ref(v_inst_1212_);
v___x_1223_ = lean_apply_2(v_toPure_1219_, lean_box(0), v_init_1214_);
return v___x_1223_;
}
else
{
size_t v___x_1224_; size_t v___x_1225_; lean_object* v___x_1226_; 
v___x_1224_ = lean_usize_of_nat(v___x_1220_);
v___x_1225_ = lean_usize_of_nat(v_stop_1217_);
v___x_1226_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1212_, v_f_1213_, v_as_1215_, v___x_1224_, v___x_1225_, v_init_1214_);
return v___x_1226_;
}
}
else
{
uint8_t v___x_1227_; 
v___x_1227_ = lean_nat_dec_lt(v_stop_1217_, v_start_1216_);
if (v___x_1227_ == 0)
{
lean_object* v___x_1228_; 
lean_inc(v_toPure_1219_);
lean_dec_ref(v_as_1215_);
lean_dec(v_f_1213_);
lean_dec_ref(v_inst_1212_);
v___x_1228_ = lean_apply_2(v_toPure_1219_, lean_box(0), v_init_1214_);
return v___x_1228_;
}
else
{
size_t v___x_1229_; size_t v___x_1230_; lean_object* v___x_1231_; 
v___x_1229_ = lean_usize_of_nat(v_start_1216_);
v___x_1230_ = lean_usize_of_nat(v_stop_1217_);
v___x_1231_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1212_, v_f_1213_, v_as_1215_, v___x_1229_, v___x_1230_, v_init_1214_);
return v___x_1231_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___redArg___boxed(lean_object* v_inst_1232_, lean_object* v_f_1233_, lean_object* v_init_1234_, lean_object* v_as_1235_, lean_object* v_start_1236_, lean_object* v_stop_1237_){
_start:
{
lean_object* v_res_1238_; 
v_res_1238_ = l_Array_foldrMUnsafe___redArg(v_inst_1232_, v_f_1233_, v_init_1234_, v_as_1235_, v_start_1236_, v_stop_1237_);
lean_dec(v_stop_1237_);
lean_dec(v_start_1236_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe(lean_object* v_00_u03b1_1239_, lean_object* v_00_u03b2_1240_, lean_object* v_m_1241_, lean_object* v_inst_1242_, lean_object* v_f_1243_, lean_object* v_init_1244_, lean_object* v_as_1245_, lean_object* v_start_1246_, lean_object* v_stop_1247_){
_start:
{
lean_object* v_toApplicative_1248_; lean_object* v_toPure_1249_; lean_object* v___x_1250_; uint8_t v___x_1251_; 
v_toApplicative_1248_ = lean_ctor_get(v_inst_1242_, 0);
v_toPure_1249_ = lean_ctor_get(v_toApplicative_1248_, 1);
v___x_1250_ = lean_array_get_size(v_as_1245_);
v___x_1251_ = lean_nat_dec_le(v_start_1246_, v___x_1250_);
if (v___x_1251_ == 0)
{
uint8_t v___x_1252_; 
v___x_1252_ = lean_nat_dec_lt(v_stop_1247_, v___x_1250_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1253_; 
lean_inc(v_toPure_1249_);
lean_dec_ref(v_as_1245_);
lean_dec(v_f_1243_);
lean_dec_ref(v_inst_1242_);
v___x_1253_ = lean_apply_2(v_toPure_1249_, lean_box(0), v_init_1244_);
return v___x_1253_;
}
else
{
size_t v___x_1254_; size_t v___x_1255_; lean_object* v___x_1256_; 
v___x_1254_ = lean_usize_of_nat(v___x_1250_);
v___x_1255_ = lean_usize_of_nat(v_stop_1247_);
v___x_1256_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1242_, v_f_1243_, v_as_1245_, v___x_1254_, v___x_1255_, v_init_1244_);
return v___x_1256_;
}
}
else
{
uint8_t v___x_1257_; 
v___x_1257_ = lean_nat_dec_lt(v_stop_1247_, v_start_1246_);
if (v___x_1257_ == 0)
{
lean_object* v___x_1258_; 
lean_inc(v_toPure_1249_);
lean_dec_ref(v_as_1245_);
lean_dec(v_f_1243_);
lean_dec_ref(v_inst_1242_);
v___x_1258_ = lean_apply_2(v_toPure_1249_, lean_box(0), v_init_1244_);
return v___x_1258_;
}
else
{
size_t v___x_1259_; size_t v___x_1260_; lean_object* v___x_1261_; 
v___x_1259_ = lean_usize_of_nat(v_start_1246_);
v___x_1260_ = lean_usize_of_nat(v_stop_1247_);
v___x_1261_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_1242_, v_f_1243_, v_as_1245_, v___x_1259_, v___x_1260_, v_init_1244_);
return v___x_1261_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrMUnsafe___boxed(lean_object* v_00_u03b1_1262_, lean_object* v_00_u03b2_1263_, lean_object* v_m_1264_, lean_object* v_inst_1265_, lean_object* v_f_1266_, lean_object* v_init_1267_, lean_object* v_as_1268_, lean_object* v_start_1269_, lean_object* v_stop_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l_Array_foldrMUnsafe(v_00_u03b1_1262_, v_00_u03b2_1263_, v_m_1264_, v_inst_1265_, v_f_1266_, v_init_1267_, v_as_1268_, v_start_1269_, v_stop_1270_);
lean_dec(v_stop_1270_);
lean_dec(v_start_1269_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0___boxed(lean_object* v_inst_1272_, lean_object* v_f_1273_, lean_object* v_as_1274_, lean_object* v_stop_1275_, lean_object* v_n_1276_, lean_object* v_____do__lift_1277_){
_start:
{
lean_object* v_res_1278_; 
v_res_1278_ = l_Array_foldrM_fold___redArg___lam__0(v_inst_1272_, v_f_1273_, v_as_1274_, v_stop_1275_, v_n_1276_, v_____do__lift_1277_);
lean_dec(v_n_1276_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg(lean_object* v_inst_1279_, lean_object* v_f_1280_, lean_object* v_as_1281_, lean_object* v_stop_1282_, lean_object* v_i_1283_, lean_object* v_b_1284_){
_start:
{
lean_object* v_toApplicative_1285_; lean_object* v_toBind_1286_; lean_object* v_toPure_1287_; uint8_t v___x_1288_; 
v_toApplicative_1285_ = lean_ctor_get(v_inst_1279_, 0);
v_toBind_1286_ = lean_ctor_get(v_inst_1279_, 1);
lean_inc(v_toBind_1286_);
v_toPure_1287_ = lean_ctor_get(v_toApplicative_1285_, 1);
v___x_1288_ = lean_nat_dec_eq(v_i_1283_, v_stop_1282_);
if (v___x_1288_ == 0)
{
lean_object* v_zero_1289_; uint8_t v_isZero_1290_; 
v_zero_1289_ = lean_unsigned_to_nat(0u);
v_isZero_1290_ = lean_nat_dec_eq(v_i_1283_, v_zero_1289_);
if (v_isZero_1290_ == 1)
{
lean_object* v___x_1291_; 
lean_inc(v_toPure_1287_);
lean_dec(v_toBind_1286_);
lean_dec(v_stop_1282_);
lean_dec_ref(v_as_1281_);
lean_dec(v_f_1280_);
lean_dec_ref(v_inst_1279_);
v___x_1291_ = lean_apply_2(v_toPure_1287_, lean_box(0), v_b_1284_);
return v___x_1291_;
}
else
{
lean_object* v_one_1292_; lean_object* v_n_1293_; lean_object* v___f_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v_one_1292_ = lean_unsigned_to_nat(1u);
v_n_1293_ = lean_nat_sub(v_i_1283_, v_one_1292_);
lean_inc(v_n_1293_);
lean_inc_ref(v_as_1281_);
lean_inc(v_f_1280_);
v___f_1294_ = lean_alloc_closure((void*)(l_Array_foldrM_fold___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1294_, 0, v_inst_1279_);
lean_closure_set(v___f_1294_, 1, v_f_1280_);
lean_closure_set(v___f_1294_, 2, v_as_1281_);
lean_closure_set(v___f_1294_, 3, v_stop_1282_);
lean_closure_set(v___f_1294_, 4, v_n_1293_);
v___x_1295_ = lean_array_fget(v_as_1281_, v_n_1293_);
lean_dec(v_n_1293_);
lean_dec_ref(v_as_1281_);
v___x_1296_ = lean_apply_2(v_f_1280_, v___x_1295_, v_b_1284_);
v___x_1297_ = lean_apply_4(v_toBind_1286_, lean_box(0), lean_box(0), v___x_1296_, v___f_1294_);
return v___x_1297_;
}
}
else
{
lean_object* v___x_1298_; 
lean_inc(v_toPure_1287_);
lean_dec(v_toBind_1286_);
lean_dec(v_stop_1282_);
lean_dec_ref(v_as_1281_);
lean_dec(v_f_1280_);
lean_dec_ref(v_inst_1279_);
v___x_1298_ = lean_apply_2(v_toPure_1287_, lean_box(0), v_b_1284_);
return v___x_1298_;
}
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___lam__0(lean_object* v_inst_1299_, lean_object* v_f_1300_, lean_object* v_as_1301_, lean_object* v_stop_1302_, lean_object* v_n_1303_, lean_object* v_____do__lift_1304_){
_start:
{
lean_object* v___x_1305_; 
v___x_1305_ = l_Array_foldrM_fold___redArg(v_inst_1299_, v_f_1300_, v_as_1301_, v_stop_1302_, v_n_1303_, v_____do__lift_1304_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___redArg___boxed(lean_object* v_inst_1306_, lean_object* v_f_1307_, lean_object* v_as_1308_, lean_object* v_stop_1309_, lean_object* v_i_1310_, lean_object* v_b_1311_){
_start:
{
lean_object* v_res_1312_; 
v_res_1312_ = l_Array_foldrM_fold___redArg(v_inst_1306_, v_f_1307_, v_as_1308_, v_stop_1309_, v_i_1310_, v_b_1311_);
lean_dec(v_i_1310_);
return v_res_1312_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold(lean_object* v_00_u03b1_1313_, lean_object* v_00_u03b2_1314_, lean_object* v_m_1315_, lean_object* v_inst_1316_, lean_object* v_f_1317_, lean_object* v_as_1318_, lean_object* v_stop_1319_, lean_object* v_i_1320_, lean_object* v_h_1321_, lean_object* v_b_1322_){
_start:
{
lean_object* v___x_1323_; 
v___x_1323_ = l_Array_foldrM_fold___redArg(v_inst_1316_, v_f_1317_, v_as_1318_, v_stop_1319_, v_i_1320_, v_b_1322_);
return v___x_1323_;
}
}
LEAN_EXPORT lean_object* l_Array_foldrM_fold___boxed(lean_object* v_00_u03b1_1324_, lean_object* v_00_u03b2_1325_, lean_object* v_m_1326_, lean_object* v_inst_1327_, lean_object* v_f_1328_, lean_object* v_as_1329_, lean_object* v_stop_1330_, lean_object* v_i_1331_, lean_object* v_h_1332_, lean_object* v_b_1333_){
_start:
{
lean_object* v_res_1334_; 
v_res_1334_ = l_Array_foldrM_fold(v_00_u03b1_1324_, v_00_u03b2_1325_, v_m_1326_, v_inst_1327_, v_f_1328_, v_as_1329_, v_stop_1330_, v_i_1331_, v_h_1332_, v_b_1333_);
lean_dec(v_i_1331_);
return v_res_1334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0___boxed(lean_object* v_i_1335_, lean_object* v_bs_x27_1336_, lean_object* v_inst_1337_, lean_object* v_f_1338_, lean_object* v_sz_1339_, lean_object* v_vNew_1340_){
_start:
{
size_t v_i_boxed_1341_; size_t v_sz_boxed_1342_; lean_object* v_res_1343_; 
v_i_boxed_1341_ = lean_unbox_usize(v_i_1335_);
lean_dec(v_i_1335_);
v_sz_boxed_1342_ = lean_unbox_usize(v_sz_1339_);
lean_dec(v_sz_1339_);
v_res_1343_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0(v_i_boxed_1341_, v_bs_x27_1336_, v_inst_1337_, v_f_1338_, v_sz_boxed_1342_, v_vNew_1340_);
return v_res_1343_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(lean_object* v_inst_1344_, lean_object* v_f_1345_, size_t v_sz_1346_, size_t v_i_1347_, lean_object* v_bs_1348_){
_start:
{
lean_object* v_toApplicative_1349_; lean_object* v_toBind_1350_; lean_object* v_toPure_1351_; uint8_t v___x_1352_; 
v_toApplicative_1349_ = lean_ctor_get(v_inst_1344_, 0);
v_toBind_1350_ = lean_ctor_get(v_inst_1344_, 1);
lean_inc(v_toBind_1350_);
v_toPure_1351_ = lean_ctor_get(v_toApplicative_1349_, 1);
v___x_1352_ = lean_usize_dec_lt(v_i_1347_, v_sz_1346_);
if (v___x_1352_ == 0)
{
lean_object* v___x_1353_; 
lean_inc(v_toPure_1351_);
lean_dec(v_toBind_1350_);
lean_dec(v_f_1345_);
lean_dec_ref(v_inst_1344_);
v___x_1353_ = lean_apply_2(v_toPure_1351_, lean_box(0), v_bs_1348_);
return v___x_1353_;
}
else
{
lean_object* v_v_1354_; lean_object* v___x_1355_; lean_object* v_bs_x27_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___f_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
v_v_1354_ = lean_array_uget(v_bs_1348_, v_i_1347_);
v___x_1355_ = lean_unsigned_to_nat(0u);
v_bs_x27_1356_ = lean_array_uset(v_bs_1348_, v_i_1347_, v___x_1355_);
v___x_1357_ = lean_box_usize(v_i_1347_);
v___x_1358_ = lean_box_usize(v_sz_1346_);
lean_inc(v_f_1345_);
v___f_1359_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1359_, 0, v___x_1357_);
lean_closure_set(v___f_1359_, 1, v_bs_x27_1356_);
lean_closure_set(v___f_1359_, 2, v_inst_1344_);
lean_closure_set(v___f_1359_, 3, v_f_1345_);
lean_closure_set(v___f_1359_, 4, v___x_1358_);
v___x_1360_ = lean_apply_1(v_f_1345_, v_v_1354_);
v___x_1361_ = lean_apply_4(v_toBind_1350_, lean_box(0), lean_box(0), v___x_1360_, v___f_1359_);
return v___x_1361_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___lam__0(size_t v_i_1362_, lean_object* v_bs_x27_1363_, lean_object* v_inst_1364_, lean_object* v_f_1365_, size_t v_sz_1366_, lean_object* v_vNew_1367_){
_start:
{
size_t v___x_1368_; size_t v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; 
v___x_1368_ = ((size_t)1ULL);
v___x_1369_ = lean_usize_add(v_i_1362_, v___x_1368_);
v___x_1370_ = lean_array_uset(v_bs_x27_1363_, v_i_1362_, v_vNew_1367_);
v___x_1371_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1364_, v_f_1365_, v_sz_1366_, v___x_1369_, v___x_1370_);
return v___x_1371_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg___boxed(lean_object* v_inst_1372_, lean_object* v_f_1373_, lean_object* v_sz_1374_, lean_object* v_i_1375_, lean_object* v_bs_1376_){
_start:
{
size_t v_sz_boxed_1377_; size_t v_i_boxed_1378_; lean_object* v_res_1379_; 
v_sz_boxed_1377_ = lean_unbox_usize(v_sz_1374_);
lean_dec(v_sz_1374_);
v_i_boxed_1378_ = lean_unbox_usize(v_i_1375_);
lean_dec(v_i_1375_);
v_res_1379_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1372_, v_f_1373_, v_sz_boxed_1377_, v_i_boxed_1378_, v_bs_1376_);
return v_res_1379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object* v_00_u03b1_1380_, lean_object* v_00_u03b2_1381_, lean_object* v_m_1382_, lean_object* v_inst_1383_, lean_object* v_f_1384_, size_t v_sz_1385_, size_t v_i_1386_, lean_object* v_bs_1387_){
_start:
{
lean_object* v___x_1388_; 
v___x_1388_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1383_, v_f_1384_, v_sz_1385_, v_i_1386_, v_bs_1387_);
return v___x_1388_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___boxed(lean_object* v_00_u03b1_1389_, lean_object* v_00_u03b2_1390_, lean_object* v_m_1391_, lean_object* v_inst_1392_, lean_object* v_f_1393_, lean_object* v_sz_1394_, lean_object* v_i_1395_, lean_object* v_bs_1396_){
_start:
{
size_t v_sz_boxed_1397_; size_t v_i_boxed_1398_; lean_object* v_res_1399_; 
v_sz_boxed_1397_ = lean_unbox_usize(v_sz_1394_);
lean_dec(v_sz_1394_);
v_i_boxed_1398_ = lean_unbox_usize(v_i_1395_);
lean_dec(v_i_1395_);
v_res_1399_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(v_00_u03b1_1389_, v_00_u03b2_1390_, v_m_1391_, v_inst_1392_, v_f_1393_, v_sz_boxed_1397_, v_i_boxed_1398_, v_bs_1396_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l_Array_mapMUnsafe___redArg(lean_object* v_inst_1400_, lean_object* v_f_1401_, lean_object* v_as_1402_){
_start:
{
size_t v_sz_1403_; size_t v___x_1404_; lean_object* v___x_1405_; 
v_sz_1403_ = lean_array_size(v_as_1402_);
v___x_1404_ = ((size_t)0ULL);
v___x_1405_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1400_, v_f_1401_, v_sz_1403_, v___x_1404_, v_as_1402_);
return v___x_1405_;
}
}
LEAN_EXPORT lean_object* l_Array_mapMUnsafe(lean_object* v_00_u03b1_1406_, lean_object* v_00_u03b2_1407_, lean_object* v_m_1408_, lean_object* v_inst_1409_, lean_object* v_f_1410_, lean_object* v_as_1411_){
_start:
{
size_t v_sz_1412_; size_t v___x_1413_; lean_object* v___x_1414_; 
v_sz_1412_ = lean_array_size(v_as_1411_);
v___x_1413_ = ((size_t)0ULL);
v___x_1414_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v_inst_1409_, v_f_1410_, v_sz_1412_, v___x_1413_, v_as_1411_);
return v___x_1414_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0___boxed(lean_object* v_i_1415_, lean_object* v_bs_1416_, lean_object* v_inst_1417_, lean_object* v_f_1418_, lean_object* v_as_1419_, lean_object* v_____do__lift_1420_){
_start:
{
lean_object* v_res_1421_; 
v_res_1421_ = l_Array_mapM_map___redArg___lam__0(v_i_1415_, v_bs_1416_, v_inst_1417_, v_f_1418_, v_as_1419_, v_____do__lift_1420_);
lean_dec(v_i_1415_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg(lean_object* v_inst_1422_, lean_object* v_f_1423_, lean_object* v_as_1424_, lean_object* v_i_1425_, lean_object* v_bs_1426_){
_start:
{
lean_object* v_toApplicative_1427_; lean_object* v_toBind_1428_; lean_object* v_toPure_1429_; lean_object* v___x_1430_; uint8_t v___x_1431_; 
v_toApplicative_1427_ = lean_ctor_get(v_inst_1422_, 0);
v_toBind_1428_ = lean_ctor_get(v_inst_1422_, 1);
lean_inc(v_toBind_1428_);
v_toPure_1429_ = lean_ctor_get(v_toApplicative_1427_, 1);
v___x_1430_ = lean_array_get_size(v_as_1424_);
v___x_1431_ = lean_nat_dec_lt(v_i_1425_, v___x_1430_);
if (v___x_1431_ == 0)
{
lean_object* v___x_1432_; 
lean_inc(v_toPure_1429_);
lean_dec(v_toBind_1428_);
lean_dec(v_i_1425_);
lean_dec_ref(v_as_1424_);
lean_dec(v_f_1423_);
lean_dec_ref(v_inst_1422_);
v___x_1432_ = lean_apply_2(v_toPure_1429_, lean_box(0), v_bs_1426_);
return v___x_1432_;
}
else
{
lean_object* v___f_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; 
lean_inc_ref(v_as_1424_);
lean_inc(v_f_1423_);
lean_inc(v_i_1425_);
v___f_1433_ = lean_alloc_closure((void*)(l_Array_mapM_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1433_, 0, v_i_1425_);
lean_closure_set(v___f_1433_, 1, v_bs_1426_);
lean_closure_set(v___f_1433_, 2, v_inst_1422_);
lean_closure_set(v___f_1433_, 3, v_f_1423_);
lean_closure_set(v___f_1433_, 4, v_as_1424_);
v___x_1434_ = lean_array_fget(v_as_1424_, v_i_1425_);
lean_dec(v_i_1425_);
lean_dec_ref(v_as_1424_);
v___x_1435_ = lean_apply_1(v_f_1423_, v___x_1434_);
v___x_1436_ = lean_apply_4(v_toBind_1428_, lean_box(0), lean_box(0), v___x_1435_, v___f_1433_);
return v___x_1436_;
}
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map___redArg___lam__0(lean_object* v_i_1437_, lean_object* v_bs_1438_, lean_object* v_inst_1439_, lean_object* v_f_1440_, lean_object* v_as_1441_, lean_object* v_____do__lift_1442_){
_start:
{
lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; 
v___x_1443_ = lean_unsigned_to_nat(1u);
v___x_1444_ = lean_nat_add(v_i_1437_, v___x_1443_);
v___x_1445_ = lean_array_push(v_bs_1438_, v_____do__lift_1442_);
v___x_1446_ = l_Array_mapM_map___redArg(v_inst_1439_, v_f_1440_, v_as_1441_, v___x_1444_, v___x_1445_);
return v___x_1446_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_map(lean_object* v_00_u03b1_1447_, lean_object* v_00_u03b2_1448_, lean_object* v_m_1449_, lean_object* v_inst_1450_, lean_object* v_f_1451_, lean_object* v_as_1452_, lean_object* v_i_1453_, lean_object* v_bs_1454_){
_start:
{
lean_object* v___x_1455_; 
v___x_1455_ = l_Array_mapM_map___redArg(v_inst_1450_, v_f_1451_, v_as_1452_, v_i_1453_, v_bs_1454_);
return v___x_1455_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0___boxed(lean_object* v_i_1456_, lean_object* v_bs_x27_1457_, lean_object* v_inst_1458_, lean_object* v_f_1459_, lean_object* v_sz_1460_, lean_object* v_vNew_1461_){
_start:
{
size_t v_i_boxed_1462_; size_t v_sz_boxed_1463_; lean_object* v_res_1464_; 
v_i_boxed_1462_ = lean_unbox_usize(v_i_1456_);
lean_dec(v_i_1456_);
v_sz_boxed_1463_ = lean_unbox_usize(v_sz_1460_);
lean_dec(v_sz_1460_);
v_res_1464_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0(v_i_boxed_1462_, v_bs_x27_1457_, v_inst_1458_, v_f_1459_, v_sz_boxed_1463_, v_vNew_1461_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(lean_object* v_inst_1465_, lean_object* v_f_1466_, size_t v_sz_1467_, size_t v_i_1468_, lean_object* v_bs_1469_){
_start:
{
lean_object* v_toApplicative_1470_; lean_object* v_toBind_1471_; lean_object* v_toPure_1472_; uint8_t v___x_1473_; 
v_toApplicative_1470_ = lean_ctor_get(v_inst_1465_, 0);
v_toBind_1471_ = lean_ctor_get(v_inst_1465_, 1);
lean_inc(v_toBind_1471_);
v_toPure_1472_ = lean_ctor_get(v_toApplicative_1470_, 1);
v___x_1473_ = lean_usize_dec_lt(v_i_1468_, v_sz_1467_);
if (v___x_1473_ == 0)
{
lean_object* v___x_1474_; 
lean_inc(v_toPure_1472_);
lean_dec(v_toBind_1471_);
lean_dec(v_f_1466_);
lean_dec_ref(v_inst_1465_);
v___x_1474_ = lean_apply_2(v_toPure_1472_, lean_box(0), v_bs_1469_);
return v___x_1474_;
}
else
{
lean_object* v_v_1475_; lean_object* v___x_1476_; lean_object* v_bs_x27_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___f_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
v_v_1475_ = lean_array_uget(v_bs_1469_, v_i_1468_);
v___x_1476_ = lean_unsigned_to_nat(0u);
v_bs_x27_1477_ = lean_array_uset(v_bs_1469_, v_i_1468_, v___x_1476_);
v___x_1478_ = lean_box_usize(v_i_1468_);
v___x_1479_ = lean_box_usize(v_sz_1467_);
lean_inc(v_f_1466_);
v___f_1480_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1480_, 0, v___x_1478_);
lean_closure_set(v___f_1480_, 1, v_bs_x27_1477_);
lean_closure_set(v___f_1480_, 2, v_inst_1465_);
lean_closure_set(v___f_1480_, 3, v_f_1466_);
lean_closure_set(v___f_1480_, 4, v___x_1479_);
v___x_1481_ = lean_usize_to_nat(v_i_1468_);
v___x_1482_ = lean_apply_3(v_f_1466_, v___x_1481_, v_v_1475_, lean_box(0));
v___x_1483_ = lean_apply_4(v_toBind_1471_, lean_box(0), lean_box(0), v___x_1482_, v___f_1480_);
return v___x_1483_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___lam__0(size_t v_i_1484_, lean_object* v_bs_x27_1485_, lean_object* v_inst_1486_, lean_object* v_f_1487_, size_t v_sz_1488_, lean_object* v_vNew_1489_){
_start:
{
size_t v___x_1490_; size_t v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1490_ = ((size_t)1ULL);
v___x_1491_ = lean_usize_add(v_i_1484_, v___x_1490_);
v___x_1492_ = lean_array_uset(v_bs_x27_1485_, v_i_1484_, v_vNew_1489_);
v___x_1493_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1486_, v_f_1487_, v_sz_1488_, v___x_1491_, v___x_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg___boxed(lean_object* v_inst_1494_, lean_object* v_f_1495_, lean_object* v_sz_1496_, lean_object* v_i_1497_, lean_object* v_bs_1498_){
_start:
{
size_t v_sz_boxed_1499_; size_t v_i_boxed_1500_; lean_object* v_res_1501_; 
v_sz_boxed_1499_ = lean_unbox_usize(v_sz_1496_);
lean_dec(v_sz_1496_);
v_i_boxed_1500_ = lean_unbox_usize(v_i_1497_);
lean_dec(v_i_1497_);
v_res_1501_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1494_, v_f_1495_, v_sz_boxed_1499_, v_i_boxed_1500_, v_bs_1498_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_object* v_00_u03b1_1502_, lean_object* v_00_u03b2_1503_, lean_object* v_m_1504_, lean_object* v_inst_1505_, lean_object* v_as_1506_, lean_object* v_f_1507_, size_t v_sz_1508_, size_t v_i_1509_, lean_object* v_bs_1510_){
_start:
{
lean_object* v___x_1511_; 
v___x_1511_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1505_, v_f_1507_, v_sz_1508_, v_i_1509_, v_bs_1510_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___boxed(lean_object* v_00_u03b1_1512_, lean_object* v_00_u03b2_1513_, lean_object* v_m_1514_, lean_object* v_inst_1515_, lean_object* v_as_1516_, lean_object* v_f_1517_, lean_object* v_sz_1518_, lean_object* v_i_1519_, lean_object* v_bs_1520_){
_start:
{
size_t v_sz_boxed_1521_; size_t v_i_boxed_1522_; lean_object* v_res_1523_; 
v_sz_boxed_1521_ = lean_unbox_usize(v_sz_1518_);
lean_dec(v_sz_1518_);
v_i_boxed_1522_ = lean_unbox_usize(v_i_1519_);
lean_dec(v_i_1519_);
v_res_1523_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(v_00_u03b1_1512_, v_00_u03b2_1513_, v_m_1514_, v_inst_1515_, v_as_1516_, v_f_1517_, v_sz_boxed_1521_, v_i_boxed_1522_, v_bs_1520_);
lean_dec_ref(v_as_1516_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe___redArg(lean_object* v_inst_1524_, lean_object* v_as_1525_, lean_object* v_f_1526_){
_start:
{
size_t v_sz_1527_; size_t v___x_1528_; lean_object* v___x_1529_; 
v_sz_1527_ = lean_array_size(v_as_1525_);
v___x_1528_ = ((size_t)0ULL);
v___x_1529_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1524_, v_f_1526_, v_sz_1527_, v___x_1528_, v_as_1525_);
return v___x_1529_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxMUnsafe(lean_object* v_00_u03b1_1530_, lean_object* v_00_u03b2_1531_, lean_object* v_m_1532_, lean_object* v_inst_1533_, lean_object* v_as_1534_, lean_object* v_f_1535_){
_start:
{
size_t v_sz_1536_; size_t v___x_1537_; lean_object* v___x_1538_; 
v_sz_1536_ = lean_array_size(v_as_1534_);
v___x_1537_ = ((size_t)0ULL);
v___x_1538_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1533_, v_f_1535_, v_sz_1536_, v___x_1537_, v_as_1534_);
return v___x_1538_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0___boxed(lean_object* v_j_1539_, lean_object* v_bs_1540_, lean_object* v_inst_1541_, lean_object* v_as_1542_, lean_object* v_f_1543_, lean_object* v_n_1544_, lean_object* v_____do__lift_1545_){
_start:
{
lean_object* v_res_1546_; 
v_res_1546_ = l_Array_mapFinIdxM_map___redArg___lam__0(v_j_1539_, v_bs_1540_, v_inst_1541_, v_as_1542_, v_f_1543_, v_n_1544_, v_____do__lift_1545_);
lean_dec(v_n_1544_);
lean_dec(v_j_1539_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg(lean_object* v_inst_1547_, lean_object* v_as_1548_, lean_object* v_f_1549_, lean_object* v_i_1550_, lean_object* v_j_1551_, lean_object* v_bs_1552_){
_start:
{
lean_object* v_toApplicative_1553_; lean_object* v_toBind_1554_; lean_object* v_toPure_1555_; lean_object* v_zero_1556_; uint8_t v_isZero_1557_; 
v_toApplicative_1553_ = lean_ctor_get(v_inst_1547_, 0);
v_toBind_1554_ = lean_ctor_get(v_inst_1547_, 1);
lean_inc(v_toBind_1554_);
v_toPure_1555_ = lean_ctor_get(v_toApplicative_1553_, 1);
v_zero_1556_ = lean_unsigned_to_nat(0u);
v_isZero_1557_ = lean_nat_dec_eq(v_i_1550_, v_zero_1556_);
if (v_isZero_1557_ == 1)
{
lean_object* v___x_1558_; 
lean_inc(v_toPure_1555_);
lean_dec(v_toBind_1554_);
lean_dec(v_j_1551_);
lean_dec(v_f_1549_);
lean_dec_ref(v_as_1548_);
lean_dec_ref(v_inst_1547_);
v___x_1558_ = lean_apply_2(v_toPure_1555_, lean_box(0), v_bs_1552_);
return v___x_1558_;
}
else
{
lean_object* v_one_1559_; lean_object* v_n_1560_; lean_object* v___f_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; 
v_one_1559_ = lean_unsigned_to_nat(1u);
v_n_1560_ = lean_nat_sub(v_i_1550_, v_one_1559_);
lean_inc(v_f_1549_);
lean_inc_ref(v_as_1548_);
lean_inc(v_j_1551_);
v___f_1561_ = lean_alloc_closure((void*)(l_Array_mapFinIdxM_map___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1561_, 0, v_j_1551_);
lean_closure_set(v___f_1561_, 1, v_bs_1552_);
lean_closure_set(v___f_1561_, 2, v_inst_1547_);
lean_closure_set(v___f_1561_, 3, v_as_1548_);
lean_closure_set(v___f_1561_, 4, v_f_1549_);
lean_closure_set(v___f_1561_, 5, v_n_1560_);
v___x_1562_ = lean_array_fget(v_as_1548_, v_j_1551_);
lean_dec_ref(v_as_1548_);
v___x_1563_ = lean_apply_3(v_f_1549_, v_j_1551_, v___x_1562_, lean_box(0));
v___x_1564_ = lean_apply_4(v_toBind_1554_, lean_box(0), lean_box(0), v___x_1563_, v___f_1561_);
return v___x_1564_;
}
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___lam__0(lean_object* v_j_1565_, lean_object* v_bs_1566_, lean_object* v_inst_1567_, lean_object* v_as_1568_, lean_object* v_f_1569_, lean_object* v_n_1570_, lean_object* v_____do__lift_1571_){
_start:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1572_ = lean_unsigned_to_nat(1u);
v___x_1573_ = lean_nat_add(v_j_1565_, v___x_1572_);
v___x_1574_ = lean_array_push(v_bs_1566_, v_____do__lift_1571_);
v___x_1575_ = l_Array_mapFinIdxM_map___redArg(v_inst_1567_, v_as_1568_, v_f_1569_, v_n_1570_, v___x_1573_, v___x_1574_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___redArg___boxed(lean_object* v_inst_1576_, lean_object* v_as_1577_, lean_object* v_f_1578_, lean_object* v_i_1579_, lean_object* v_j_1580_, lean_object* v_bs_1581_){
_start:
{
lean_object* v_res_1582_; 
v_res_1582_ = l_Array_mapFinIdxM_map___redArg(v_inst_1576_, v_as_1577_, v_f_1578_, v_i_1579_, v_j_1580_, v_bs_1581_);
lean_dec(v_i_1579_);
return v_res_1582_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map(lean_object* v_00_u03b1_1583_, lean_object* v_00_u03b2_1584_, lean_object* v_m_1585_, lean_object* v_inst_1586_, lean_object* v_as_1587_, lean_object* v_f_1588_, lean_object* v_i_1589_, lean_object* v_j_1590_, lean_object* v_inv_1591_, lean_object* v_bs_1592_){
_start:
{
lean_object* v___x_1593_; 
v___x_1593_ = l_Array_mapFinIdxM_map___redArg(v_inst_1586_, v_as_1587_, v_f_1588_, v_i_1589_, v_j_1590_, v_bs_1592_);
return v___x_1593_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdxM_map___boxed(lean_object* v_00_u03b1_1594_, lean_object* v_00_u03b2_1595_, lean_object* v_m_1596_, lean_object* v_inst_1597_, lean_object* v_as_1598_, lean_object* v_f_1599_, lean_object* v_i_1600_, lean_object* v_j_1601_, lean_object* v_inv_1602_, lean_object* v_bs_1603_){
_start:
{
lean_object* v_res_1604_; 
v_res_1604_ = l_Array_mapFinIdxM_map(v_00_u03b1_1594_, v_00_u03b2_1595_, v_m_1596_, v_inst_1597_, v_as_1598_, v_f_1599_, v_i_1600_, v_j_1601_, v_inv_1602_, v_bs_1603_);
lean_dec(v_i_1600_);
return v_res_1604_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg___lam__0(lean_object* v_f_1605_, lean_object* v_i_1606_, lean_object* v_a_1607_, lean_object* v_x_1608_){
_start:
{
lean_object* v___x_1609_; 
v___x_1609_ = lean_apply_2(v_f_1605_, v_i_1606_, v_a_1607_);
return v___x_1609_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdxM___redArg(lean_object* v_inst_1610_, lean_object* v_f_1611_, lean_object* v_as_1612_){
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
LEAN_EXPORT lean_object* l_Array_mapIdxM(lean_object* v_00_u03b1_1617_, lean_object* v_00_u03b2_1618_, lean_object* v_m_1619_, lean_object* v_inst_1620_, lean_object* v_f_1621_, lean_object* v_as_1622_){
_start:
{
lean_object* v___f_1623_; size_t v_sz_1624_; size_t v___x_1625_; lean_object* v___x_1626_; 
v___f_1623_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1623_, 0, v_f_1621_);
v_sz_1624_ = lean_array_size(v_as_1622_);
v___x_1625_ = ((size_t)0ULL);
v___x_1626_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v_inst_1620_, v___f_1623_, v_sz_1624_, v___x_1625_, v_as_1622_);
return v___x_1626_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0___boxed(lean_object* v_i_1627_, lean_object* v_inst_1628_, lean_object* v_f_1629_, lean_object* v_as_1630_, lean_object* v_x_1631_){
_start:
{
lean_object* v_res_1632_; 
v_res_1632_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0(v_i_1627_, v_inst_1628_, v_f_1629_, v_as_1630_, v_x_1631_);
lean_dec(v_i_1627_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(lean_object* v_inst_1633_, lean_object* v_f_1634_, lean_object* v_as_1635_, lean_object* v_i_1636_){
_start:
{
lean_object* v___x_1637_; uint8_t v___x_1638_; 
v___x_1637_ = lean_array_get_size(v_as_1635_);
v___x_1638_ = lean_nat_dec_lt(v_i_1636_, v___x_1637_);
if (v___x_1638_ == 0)
{
lean_object* v_failure_1639_; lean_object* v___x_1640_; 
lean_dec(v_i_1636_);
lean_dec_ref(v_as_1635_);
lean_dec(v_f_1634_);
v_failure_1639_ = lean_ctor_get(v_inst_1633_, 1);
lean_inc(v_failure_1639_);
lean_dec_ref(v_inst_1633_);
v___x_1640_ = lean_apply_1(v_failure_1639_, lean_box(0));
return v___x_1640_;
}
else
{
lean_object* v_orElse_1641_; lean_object* v___f_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
v_orElse_1641_ = lean_ctor_get(v_inst_1633_, 2);
lean_inc(v_orElse_1641_);
lean_inc_ref(v_as_1635_);
lean_inc(v_f_1634_);
lean_inc(v_i_1636_);
v___f_1642_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1642_, 0, v_i_1636_);
lean_closure_set(v___f_1642_, 1, v_inst_1633_);
lean_closure_set(v___f_1642_, 2, v_f_1634_);
lean_closure_set(v___f_1642_, 3, v_as_1635_);
v___x_1643_ = lean_array_fget(v_as_1635_, v_i_1636_);
lean_dec(v_i_1636_);
lean_dec_ref(v_as_1635_);
v___x_1644_ = lean_apply_1(v_f_1634_, v___x_1643_);
v___x_1645_ = lean_apply_3(v_orElse_1641_, lean_box(0), v___x_1644_, v___f_1642_);
return v___x_1645_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg___lam__0(lean_object* v_i_1646_, lean_object* v_inst_1647_, lean_object* v_f_1648_, lean_object* v_as_1649_, lean_object* v_x_1650_){
_start:
{
lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; 
v___x_1651_ = lean_unsigned_to_nat(1u);
v___x_1652_ = lean_nat_add(v_i_1646_, v___x_1651_);
v___x_1653_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1647_, v_f_1648_, v_as_1649_, v___x_1652_);
return v___x_1653_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_object* v_00_u03b2_1654_, lean_object* v_00_u03b1_1655_, lean_object* v_m_1656_, lean_object* v_inst_1657_, lean_object* v_f_1658_, lean_object* v_as_1659_, lean_object* v_i_1660_){
_start:
{
lean_object* v___x_1661_; 
v___x_1661_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1657_, v_f_1658_, v_as_1659_, v_i_1660_);
return v___x_1661_;
}
}
LEAN_EXPORT lean_object* l_Array_firstM___redArg(lean_object* v_inst_1662_, lean_object* v_f_1663_, lean_object* v_as_1664_){
_start:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1665_ = lean_unsigned_to_nat(0u);
v___x_1666_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1662_, v_f_1663_, v_as_1664_, v___x_1665_);
return v___x_1666_;
}
}
LEAN_EXPORT lean_object* l_Array_firstM(lean_object* v_00_u03b2_1667_, lean_object* v_00_u03b1_1668_, lean_object* v_m_1669_, lean_object* v_inst_1670_, lean_object* v_f_1671_, lean_object* v_as_1672_){
_start:
{
lean_object* v___x_1673_; lean_object* v___x_1674_; 
v___x_1673_ = lean_unsigned_to_nat(0u);
v___x_1674_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___redArg(v_inst_1670_, v_f_1671_, v_as_1672_, v___x_1673_);
return v___x_1674_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__0(lean_object* v___x_1675_, lean_object* v_toPure_1676_, lean_object* v___x_1677_, lean_object* v_____do__lift_1678_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1678_))
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; 
lean_dec_ref(v___x_1675_);
v___x_1681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1681_, 0, v_____do__lift_1678_);
v___x_1682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1682_, 0, v___x_1681_);
lean_ctor_set(v___x_1682_, 1, v___x_1677_);
v___x_1683_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1683_, 0, v___x_1682_);
v___x_1684_ = lean_apply_2(v_toPure_1676_, lean_box(0), v___x_1683_);
return v___x_1684_;
}
else
{
lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1679_, 0, v___x_1675_);
v___x_1680_ = lean_apply_2(v_toPure_1676_, lean_box(0), v___x_1679_);
return v___x_1680_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1(lean_object* v_f_1685_, lean_object* v_toBind_1686_, lean_object* v___f_1687_, lean_object* v_a_1688_, lean_object* v_x_1689_, lean_object* v___y_1690_){
_start:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1691_ = lean_apply_1(v_f_1685_, v_a_1688_);
v___x_1692_ = lean_apply_4(v_toBind_1686_, lean_box(0), lean_box(0), v___x_1691_, v___f_1687_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__1___boxed(lean_object* v_f_1693_, lean_object* v_toBind_1694_, lean_object* v___f_1695_, lean_object* v_a_1696_, lean_object* v_x_1697_, lean_object* v___y_1698_){
_start:
{
lean_object* v_res_1699_; 
v_res_1699_ = l_Array_findSomeM_x3f___redArg___lam__1(v_f_1693_, v_toBind_1694_, v___f_1695_, v_a_1696_, v_x_1697_, v___y_1698_);
lean_dec_ref(v___y_1698_);
return v_res_1699_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg___lam__2(lean_object* v_toPure_1700_, lean_object* v_____s_1701_){
_start:
{
lean_object* v_fst_1702_; 
v_fst_1702_ = lean_ctor_get(v_____s_1701_, 0);
lean_inc(v_fst_1702_);
lean_dec_ref(v_____s_1701_);
if (!lean_is_scalar(v_fst_1702_))
{
lean_object* v_val_1705_; lean_object* v___x_1706_; 
v_val_1705_ = lean_ctor_get(v_fst_1702_, 0);
lean_inc(v_val_1705_);
lean_dec_ref_known(v_fst_1702_, 1);
v___x_1706_ = lean_apply_2(v_toPure_1700_, lean_box(0), v_val_1705_);
return v___x_1706_;
}
else
{
lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1703_ = lean_box(0);
v___x_1704_ = lean_apply_2(v_toPure_1700_, lean_box(0), v___x_1703_);
return v___x_1704_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f___redArg(lean_object* v_inst_1710_, lean_object* v_f_1711_, lean_object* v_as_1712_){
_start:
{
lean_object* v_toApplicative_1713_; lean_object* v_toBind_1714_; lean_object* v_toPure_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___f_1718_; lean_object* v___f_1719_; lean_object* v___f_1720_; size_t v_sz_1721_; size_t v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
v_toApplicative_1713_ = lean_ctor_get(v_inst_1710_, 0);
v_toBind_1714_ = lean_ctor_get(v_inst_1710_, 1);
lean_inc_n(v_toBind_1714_, 2);
v_toPure_1715_ = lean_ctor_get(v_toApplicative_1713_, 1);
v___x_1716_ = lean_box(0);
v___x_1717_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1715_, 2);
v___f_1718_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1718_, 0, v___x_1717_);
lean_closure_set(v___f_1718_, 1, v_toPure_1715_);
lean_closure_set(v___f_1718_, 2, v___x_1716_);
v___f_1719_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1719_, 0, v_f_1711_);
lean_closure_set(v___f_1719_, 1, v_toBind_1714_);
lean_closure_set(v___f_1719_, 2, v___f_1718_);
v___f_1720_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1720_, 0, v_toPure_1715_);
v_sz_1721_ = lean_array_size(v_as_1712_);
v___x_1722_ = ((size_t)0ULL);
v___x_1723_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1710_, v_as_1712_, v___f_1719_, v_sz_1721_, v___x_1722_, v___x_1717_);
v___x_1724_ = lean_apply_4(v_toBind_1714_, lean_box(0), lean_box(0), v___x_1723_, v___f_1720_);
return v___x_1724_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeM_x3f(lean_object* v_00_u03b1_1725_, lean_object* v_00_u03b2_1726_, lean_object* v_m_1727_, lean_object* v_inst_1728_, lean_object* v_f_1729_, lean_object* v_as_1730_){
_start:
{
lean_object* v_toApplicative_1731_; lean_object* v_toBind_1732_; lean_object* v_toPure_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___f_1736_; lean_object* v___f_1737_; lean_object* v___f_1738_; size_t v_sz_1739_; size_t v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
v_toApplicative_1731_ = lean_ctor_get(v_inst_1728_, 0);
v_toBind_1732_ = lean_ctor_get(v_inst_1728_, 1);
lean_inc_n(v_toBind_1732_, 2);
v_toPure_1733_ = lean_ctor_get(v_toApplicative_1731_, 1);
v___x_1734_ = lean_box(0);
v___x_1735_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1733_, 2);
v___f_1736_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1736_, 0, v___x_1735_);
lean_closure_set(v___f_1736_, 1, v_toPure_1733_);
lean_closure_set(v___f_1736_, 2, v___x_1734_);
v___f_1737_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1737_, 0, v_f_1729_);
lean_closure_set(v___f_1737_, 1, v_toBind_1732_);
lean_closure_set(v___f_1737_, 2, v___f_1736_);
v___f_1738_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1738_, 0, v_toPure_1733_);
v_sz_1739_ = lean_array_size(v_as_1730_);
v___x_1740_ = ((size_t)0ULL);
v___x_1741_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1728_, v_as_1730_, v___f_1737_, v_sz_1739_, v___x_1740_, v___x_1735_);
v___x_1742_ = lean_apply_4(v_toBind_1732_, lean_box(0), lean_box(0), v___x_1741_, v___f_1738_);
return v___x_1742_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0(lean_object* v___x_1743_, lean_object* v_toPure_1744_, lean_object* v_a_1745_, lean_object* v___x_1746_, uint8_t v_____do__lift_1747_){
_start:
{
if (v_____do__lift_1747_ == 0)
{
lean_object* v___x_1748_; lean_object* v___x_1749_; 
lean_dec(v_a_1745_);
v___x_1748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1743_);
v___x_1749_ = lean_apply_2(v_toPure_1744_, lean_box(0), v___x_1748_);
return v___x_1749_;
}
else
{
lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
lean_dec_ref(v___x_1743_);
v___x_1750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1750_, 0, v_a_1745_);
v___x_1751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1751_, 0, v___x_1750_);
v___x_1752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1752_, 0, v___x_1751_);
lean_ctor_set(v___x_1752_, 1, v___x_1746_);
v___x_1753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1753_, 0, v___x_1752_);
v___x_1754_ = lean_apply_2(v_toPure_1744_, lean_box(0), v___x_1753_);
return v___x_1754_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__0___boxed(lean_object* v___x_1755_, lean_object* v_toPure_1756_, lean_object* v_a_1757_, lean_object* v___x_1758_, lean_object* v_____do__lift_1759_){
_start:
{
uint8_t v_____do__lift_183__boxed_1760_; lean_object* v_res_1761_; 
v_____do__lift_183__boxed_1760_ = lean_unbox(v_____do__lift_1759_);
v_res_1761_ = l_Array_findM_x3f___redArg___lam__0(v___x_1755_, v_toPure_1756_, v_a_1757_, v___x_1758_, v_____do__lift_183__boxed_1760_);
return v_res_1761_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1(lean_object* v___x_1762_, lean_object* v_toPure_1763_, lean_object* v___x_1764_, lean_object* v_p_1765_, lean_object* v_toBind_1766_, lean_object* v_a_1767_, lean_object* v_x_1768_, lean_object* v___y_1769_){
_start:
{
lean_object* v___f_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; 
lean_inc(v_a_1767_);
v___f_1770_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1770_, 0, v___x_1762_);
lean_closure_set(v___f_1770_, 1, v_toPure_1763_);
lean_closure_set(v___f_1770_, 2, v_a_1767_);
lean_closure_set(v___f_1770_, 3, v___x_1764_);
v___x_1771_ = lean_apply_1(v_p_1765_, v_a_1767_);
v___x_1772_ = lean_apply_4(v_toBind_1766_, lean_box(0), lean_box(0), v___x_1771_, v___f_1770_);
return v___x_1772_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg___lam__1___boxed(lean_object* v___x_1773_, lean_object* v_toPure_1774_, lean_object* v___x_1775_, lean_object* v_p_1776_, lean_object* v_toBind_1777_, lean_object* v_a_1778_, lean_object* v_x_1779_, lean_object* v___y_1780_){
_start:
{
lean_object* v_res_1781_; 
v_res_1781_ = l_Array_findM_x3f___redArg___lam__1(v___x_1773_, v_toPure_1774_, v___x_1775_, v_p_1776_, v_toBind_1777_, v_a_1778_, v_x_1779_, v___y_1780_);
lean_dec_ref(v___y_1780_);
return v_res_1781_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f___redArg(lean_object* v_inst_1782_, lean_object* v_p_1783_, lean_object* v_as_1784_){
_start:
{
lean_object* v_toApplicative_1785_; lean_object* v_toBind_1786_; lean_object* v_toPure_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___f_1790_; lean_object* v___f_1791_; size_t v_sz_1792_; size_t v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
v_toApplicative_1785_ = lean_ctor_get(v_inst_1782_, 0);
v_toBind_1786_ = lean_ctor_get(v_inst_1782_, 1);
lean_inc_n(v_toBind_1786_, 2);
v_toPure_1787_ = lean_ctor_get(v_toApplicative_1785_, 1);
v___x_1788_ = lean_box(0);
v___x_1789_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1787_, 2);
v___f_1790_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1790_, 0, v___x_1789_);
lean_closure_set(v___f_1790_, 1, v_toPure_1787_);
lean_closure_set(v___f_1790_, 2, v___x_1788_);
lean_closure_set(v___f_1790_, 3, v_p_1783_);
lean_closure_set(v___f_1790_, 4, v_toBind_1786_);
v___f_1791_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1791_, 0, v_toPure_1787_);
v_sz_1792_ = lean_array_size(v_as_1784_);
v___x_1793_ = ((size_t)0ULL);
v___x_1794_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1782_, v_as_1784_, v___f_1790_, v_sz_1792_, v___x_1793_, v___x_1789_);
v___x_1795_ = lean_apply_4(v_toBind_1786_, lean_box(0), lean_box(0), v___x_1794_, v___f_1791_);
return v___x_1795_;
}
}
LEAN_EXPORT lean_object* l_Array_findM_x3f(lean_object* v_m_1796_, lean_object* v_00_u03b1_1797_, lean_object* v_inst_1798_, lean_object* v_p_1799_, lean_object* v_as_1800_){
_start:
{
lean_object* v_toApplicative_1801_; lean_object* v_toBind_1802_; lean_object* v_toPure_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___f_1806_; lean_object* v___f_1807_; size_t v_sz_1808_; size_t v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; 
v_toApplicative_1801_ = lean_ctor_get(v_inst_1798_, 0);
v_toBind_1802_ = lean_ctor_get(v_inst_1798_, 1);
lean_inc_n(v_toBind_1802_, 2);
v_toPure_1803_ = lean_ctor_get(v_toApplicative_1801_, 1);
v___x_1804_ = lean_box(0);
v___x_1805_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1803_, 2);
v___f_1806_ = lean_alloc_closure((void*)(l_Array_findM_x3f___redArg___lam__1___boxed), 8, 5);
lean_closure_set(v___f_1806_, 0, v___x_1805_);
lean_closure_set(v___f_1806_, 1, v_toPure_1803_);
lean_closure_set(v___f_1806_, 2, v___x_1804_);
lean_closure_set(v___f_1806_, 3, v_p_1799_);
lean_closure_set(v___f_1806_, 4, v_toBind_1802_);
v___f_1807_ = lean_alloc_closure((void*)(l_Array_findSomeM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1807_, 0, v_toPure_1803_);
v_sz_1808_ = lean_array_size(v_as_1800_);
v___x_1809_ = ((size_t)0ULL);
v___x_1810_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1798_, v_as_1800_, v___f_1806_, v_sz_1808_, v___x_1809_, v___x_1805_);
v___x_1811_ = lean_apply_4(v_toBind_1802_, lean_box(0), lean_box(0), v___x_1810_, v___f_1807_);
return v___x_1811_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0(lean_object* v_snd_1812_, lean_object* v___x_1813_, lean_object* v_toPure_1814_, uint8_t v_____do__lift_1815_){
_start:
{
if (v_____do__lift_1815_ == 0)
{
lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; 
v___x_1816_ = lean_unsigned_to_nat(1u);
v___x_1817_ = lean_nat_add(v_snd_1812_, v___x_1816_);
lean_dec(v_snd_1812_);
v___x_1818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1818_, 0, v___x_1813_);
lean_ctor_set(v___x_1818_, 1, v___x_1817_);
v___x_1819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1818_);
v___x_1820_ = lean_apply_2(v_toPure_1814_, lean_box(0), v___x_1819_);
return v___x_1820_;
}
else
{
lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; 
lean_dec(v___x_1813_);
lean_inc(v_snd_1812_);
v___x_1821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1821_, 0, v_snd_1812_);
v___x_1822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1822_, 0, v___x_1821_);
v___x_1823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1822_);
lean_ctor_set(v___x_1823_, 1, v_snd_1812_);
v___x_1824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1824_, 0, v___x_1823_);
v___x_1825_ = lean_apply_2(v_toPure_1814_, lean_box(0), v___x_1824_);
return v___x_1825_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__0___boxed(lean_object* v_snd_1826_, lean_object* v___x_1827_, lean_object* v_toPure_1828_, lean_object* v_____do__lift_1829_){
_start:
{
uint8_t v_____do__lift_214__boxed_1830_; lean_object* v_res_1831_; 
v_____do__lift_214__boxed_1830_ = lean_unbox(v_____do__lift_1829_);
v_res_1831_ = l_Array_findIdxM_x3f___redArg___lam__0(v_snd_1826_, v___x_1827_, v_toPure_1828_, v_____do__lift_214__boxed_1830_);
return v_res_1831_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__1(lean_object* v___x_1832_, lean_object* v_toPure_1833_, lean_object* v_p_1834_, lean_object* v_toBind_1835_, lean_object* v_a_1836_, lean_object* v_x_1837_, lean_object* v___y_1838_){
_start:
{
lean_object* v_snd_1839_; lean_object* v___f_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; 
v_snd_1839_ = lean_ctor_get(v___y_1838_, 1);
lean_inc(v_snd_1839_);
lean_dec_ref(v___y_1838_);
v___f_1840_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1840_, 0, v_snd_1839_);
lean_closure_set(v___f_1840_, 1, v___x_1832_);
lean_closure_set(v___f_1840_, 2, v_toPure_1833_);
v___x_1841_ = lean_apply_1(v_p_1834_, v_a_1836_);
v___x_1842_ = lean_apply_4(v_toBind_1835_, lean_box(0), lean_box(0), v___x_1841_, v___f_1840_);
return v___x_1842_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg___lam__2(lean_object* v_toPure_1843_, lean_object* v_____s_1844_){
_start:
{
lean_object* v_fst_1845_; 
v_fst_1845_ = lean_ctor_get(v_____s_1844_, 0);
lean_inc(v_fst_1845_);
lean_dec_ref(v_____s_1844_);
if (!lean_is_scalar(v_fst_1845_))
{
lean_object* v_val_1848_; lean_object* v___x_1849_; 
v_val_1848_ = lean_ctor_get(v_fst_1845_, 0);
lean_inc(v_val_1848_);
lean_dec_ref_known(v_fst_1845_, 1);
v___x_1849_ = lean_apply_2(v_toPure_1843_, lean_box(0), v_val_1848_);
return v___x_1849_;
}
else
{
lean_object* v___x_1846_; lean_object* v___x_1847_; 
v___x_1846_ = lean_box(0);
v___x_1847_ = lean_apply_2(v_toPure_1843_, lean_box(0), v___x_1846_);
return v___x_1847_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f___redArg(lean_object* v_inst_1853_, lean_object* v_p_1854_, lean_object* v_as_1855_){
_start:
{
lean_object* v_toApplicative_1856_; lean_object* v_toBind_1857_; lean_object* v_toPure_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___f_1861_; lean_object* v___f_1862_; size_t v_sz_1863_; size_t v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; 
v_toApplicative_1856_ = lean_ctor_get(v_inst_1853_, 0);
v_toBind_1857_ = lean_ctor_get(v_inst_1853_, 1);
lean_inc_n(v_toBind_1857_, 2);
v_toPure_1858_ = lean_ctor_get(v_toApplicative_1856_, 1);
v___x_1859_ = lean_box(0);
v___x_1860_ = ((lean_object*)(l_Array_findIdxM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1858_, 2);
v___f_1861_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__1), 7, 4);
lean_closure_set(v___f_1861_, 0, v___x_1859_);
lean_closure_set(v___f_1861_, 1, v_toPure_1858_);
lean_closure_set(v___f_1861_, 2, v_p_1854_);
lean_closure_set(v___f_1861_, 3, v_toBind_1857_);
v___f_1862_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1862_, 0, v_toPure_1858_);
v_sz_1863_ = lean_array_size(v_as_1855_);
v___x_1864_ = ((size_t)0ULL);
v___x_1865_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1853_, v_as_1855_, v___f_1861_, v_sz_1863_, v___x_1864_, v___x_1860_);
v___x_1866_ = lean_apply_4(v_toBind_1857_, lean_box(0), lean_box(0), v___x_1865_, v___f_1862_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdxM_x3f(lean_object* v_00_u03b1_1867_, lean_object* v_m_1868_, lean_object* v_inst_1869_, lean_object* v_p_1870_, lean_object* v_as_1871_){
_start:
{
lean_object* v_toApplicative_1872_; lean_object* v_toBind_1873_; lean_object* v_toPure_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___f_1877_; lean_object* v___f_1878_; size_t v_sz_1879_; size_t v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; 
v_toApplicative_1872_ = lean_ctor_get(v_inst_1869_, 0);
v_toBind_1873_ = lean_ctor_get(v_inst_1869_, 1);
lean_inc_n(v_toBind_1873_, 2);
v_toPure_1874_ = lean_ctor_get(v_toApplicative_1872_, 1);
v___x_1875_ = lean_box(0);
v___x_1876_ = ((lean_object*)(l_Array_findIdxM_x3f___redArg___closed__0));
lean_inc_n(v_toPure_1874_, 2);
v___f_1877_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__1), 7, 4);
lean_closure_set(v___f_1877_, 0, v___x_1875_);
lean_closure_set(v___f_1877_, 1, v_toPure_1874_);
lean_closure_set(v___f_1877_, 2, v_p_1870_);
lean_closure_set(v___f_1877_, 3, v_toBind_1873_);
v___f_1878_ = lean_alloc_closure((void*)(l_Array_findIdxM_x3f___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1878_, 0, v_toPure_1874_);
v_sz_1879_ = lean_array_size(v_as_1871_);
v___x_1880_ = ((size_t)0ULL);
v___x_1881_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v_inst_1869_, v_as_1871_, v___f_1877_, v_sz_1879_, v___x_1880_, v___x_1876_);
v___x_1882_ = lean_apply_4(v_toBind_1873_, lean_box(0), lean_box(0), v___x_1881_, v___f_1878_);
return v___x_1882_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0___boxed(lean_object* v_i_1883_, lean_object* v_inst_1884_, lean_object* v_p_1885_, lean_object* v_as_1886_, lean_object* v_stop_1887_, lean_object* v_toPure_1888_, lean_object* v___x_1889_, lean_object* v_____do__lift_1890_){
_start:
{
size_t v_i_boxed_1891_; size_t v_stop_boxed_1892_; uint8_t v___x_78__boxed_1893_; uint8_t v_____do__lift_79__boxed_1894_; lean_object* v_res_1895_; 
v_i_boxed_1891_ = lean_unbox_usize(v_i_1883_);
lean_dec(v_i_1883_);
v_stop_boxed_1892_ = lean_unbox_usize(v_stop_1887_);
lean_dec(v_stop_1887_);
v___x_78__boxed_1893_ = lean_unbox(v___x_1889_);
v_____do__lift_79__boxed_1894_ = lean_unbox(v_____do__lift_1890_);
v_res_1895_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0(v_i_boxed_1891_, v_inst_1884_, v_p_1885_, v_as_1886_, v_stop_boxed_1892_, v_toPure_1888_, v___x_78__boxed_1893_, v_____do__lift_79__boxed_1894_);
return v_res_1895_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(lean_object* v_inst_1896_, lean_object* v_p_1897_, lean_object* v_as_1898_, size_t v_i_1899_, size_t v_stop_1900_){
_start:
{
lean_object* v_toApplicative_1901_; lean_object* v_toBind_1902_; lean_object* v_toPure_1903_; uint8_t v___x_1904_; 
v_toApplicative_1901_ = lean_ctor_get(v_inst_1896_, 0);
v_toBind_1902_ = lean_ctor_get(v_inst_1896_, 1);
lean_inc(v_toBind_1902_);
v_toPure_1903_ = lean_ctor_get(v_toApplicative_1901_, 1);
lean_inc(v_toPure_1903_);
v___x_1904_ = lean_usize_dec_eq(v_i_1899_, v_stop_1900_);
if (v___x_1904_ == 0)
{
uint8_t v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___f_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; 
v___x_1905_ = 1;
v___x_1906_ = lean_box_usize(v_i_1899_);
v___x_1907_ = lean_box_usize(v_stop_1900_);
v___x_1908_ = lean_box(v___x_1905_);
lean_inc_ref(v_as_1898_);
lean_inc(v_p_1897_);
v___f_1909_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_1909_, 0, v___x_1906_);
lean_closure_set(v___f_1909_, 1, v_inst_1896_);
lean_closure_set(v___f_1909_, 2, v_p_1897_);
lean_closure_set(v___f_1909_, 3, v_as_1898_);
lean_closure_set(v___f_1909_, 4, v___x_1907_);
lean_closure_set(v___f_1909_, 5, v_toPure_1903_);
lean_closure_set(v___f_1909_, 6, v___x_1908_);
v___x_1910_ = lean_array_uget(v_as_1898_, v_i_1899_);
lean_dec_ref(v_as_1898_);
v___x_1911_ = lean_apply_1(v_p_1897_, v___x_1910_);
v___x_1912_ = lean_apply_4(v_toBind_1902_, lean_box(0), lean_box(0), v___x_1911_, v___f_1909_);
return v___x_1912_;
}
else
{
uint8_t v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; 
lean_dec(v_toBind_1902_);
lean_dec_ref(v_as_1898_);
lean_dec(v_p_1897_);
lean_dec_ref(v_inst_1896_);
v___x_1913_ = 0;
v___x_1914_ = lean_box(v___x_1913_);
v___x_1915_ = lean_apply_2(v_toPure_1903_, lean_box(0), v___x_1914_);
return v___x_1915_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___lam__0(size_t v_i_1916_, lean_object* v_inst_1917_, lean_object* v_p_1918_, lean_object* v_as_1919_, size_t v_stop_1920_, lean_object* v_toPure_1921_, uint8_t v___x_1922_, uint8_t v_____do__lift_1923_){
_start:
{
if (v_____do__lift_1923_ == 0)
{
size_t v___x_1924_; size_t v___x_1925_; lean_object* v___x_1926_; 
lean_dec(v_toPure_1921_);
v___x_1924_ = ((size_t)1ULL);
v___x_1925_ = lean_usize_add(v_i_1916_, v___x_1924_);
v___x_1926_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1917_, v_p_1918_, v_as_1919_, v___x_1925_, v_stop_1920_);
return v___x_1926_;
}
else
{
lean_object* v___x_1927_; lean_object* v___x_1928_; 
lean_dec_ref(v_as_1919_);
lean_dec(v_p_1918_);
lean_dec_ref(v_inst_1917_);
v___x_1927_ = lean_box(v___x_1922_);
v___x_1928_ = lean_apply_2(v_toPure_1921_, lean_box(0), v___x_1927_);
return v___x_1928_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg___boxed(lean_object* v_inst_1929_, lean_object* v_p_1930_, lean_object* v_as_1931_, lean_object* v_i_1932_, lean_object* v_stop_1933_){
_start:
{
size_t v_i_boxed_1934_; size_t v_stop_boxed_1935_; lean_object* v_res_1936_; 
v_i_boxed_1934_ = lean_unbox_usize(v_i_1932_);
lean_dec(v_i_1932_);
v_stop_boxed_1935_ = lean_unbox_usize(v_stop_1933_);
lean_dec(v_stop_1933_);
v_res_1936_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1929_, v_p_1930_, v_as_1931_, v_i_boxed_1934_, v_stop_boxed_1935_);
return v_res_1936_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object* v_00_u03b1_1937_, lean_object* v_m_1938_, lean_object* v_inst_1939_, lean_object* v_p_1940_, lean_object* v_as_1941_, size_t v_i_1942_, size_t v_stop_1943_){
_start:
{
lean_object* v___x_1944_; 
v___x_1944_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1939_, v_p_1940_, v_as_1941_, v_i_1942_, v_stop_1943_);
return v___x_1944_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___boxed(lean_object* v_00_u03b1_1945_, lean_object* v_m_1946_, lean_object* v_inst_1947_, lean_object* v_p_1948_, lean_object* v_as_1949_, lean_object* v_i_1950_, lean_object* v_stop_1951_){
_start:
{
size_t v_i_boxed_1952_; size_t v_stop_boxed_1953_; lean_object* v_res_1954_; 
v_i_boxed_1952_ = lean_unbox_usize(v_i_1950_);
lean_dec(v_i_1950_);
v_stop_boxed_1953_ = lean_unbox_usize(v_stop_1951_);
lean_dec(v_stop_1951_);
v_res_1954_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(v_00_u03b1_1945_, v_m_1946_, v_inst_1947_, v_p_1948_, v_as_1949_, v_i_boxed_1952_, v_stop_boxed_1953_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg(lean_object* v_inst_1955_, lean_object* v_p_1956_, lean_object* v_as_1957_, lean_object* v_start_1958_, lean_object* v_stop_1959_){
_start:
{
lean_object* v_toApplicative_1960_; lean_object* v_toPure_1961_; lean_object* v___y_1963_; uint8_t v___x_1970_; 
v_toApplicative_1960_ = lean_ctor_get(v_inst_1955_, 0);
v_toPure_1961_ = lean_ctor_get(v_toApplicative_1960_, 1);
v___x_1970_ = lean_nat_dec_lt(v_start_1958_, v_stop_1959_);
if (v___x_1970_ == 0)
{
lean_object* v___x_1971_; lean_object* v___x_1972_; 
lean_inc(v_toPure_1961_);
lean_dec(v_stop_1959_);
lean_dec_ref(v_as_1957_);
lean_dec(v_p_1956_);
lean_dec_ref(v_inst_1955_);
v___x_1971_ = lean_box(v___x_1970_);
v___x_1972_ = lean_apply_2(v_toPure_1961_, lean_box(0), v___x_1971_);
return v___x_1972_;
}
else
{
lean_object* v___x_1973_; uint8_t v___x_1974_; 
v___x_1973_ = lean_array_get_size(v_as_1957_);
v___x_1974_ = lean_nat_dec_le(v_stop_1959_, v___x_1973_);
if (v___x_1974_ == 0)
{
lean_dec(v_stop_1959_);
v___y_1963_ = v___x_1973_;
goto v___jp_1962_;
}
else
{
v___y_1963_ = v_stop_1959_;
goto v___jp_1962_;
}
}
v___jp_1962_:
{
uint8_t v___x_1964_; 
v___x_1964_ = lean_nat_dec_lt(v_start_1958_, v___y_1963_);
if (v___x_1964_ == 0)
{
lean_object* v___x_1965_; lean_object* v___x_1966_; 
lean_inc(v_toPure_1961_);
lean_dec(v___y_1963_);
lean_dec_ref(v_as_1957_);
lean_dec(v_p_1956_);
lean_dec_ref(v_inst_1955_);
v___x_1965_ = lean_box(v___x_1964_);
v___x_1966_ = lean_apply_2(v_toPure_1961_, lean_box(0), v___x_1965_);
return v___x_1966_;
}
else
{
size_t v___x_1967_; size_t v___x_1968_; lean_object* v___x_1969_; 
v___x_1967_ = lean_usize_of_nat(v_start_1958_);
v___x_1968_ = lean_usize_of_nat(v___y_1963_);
lean_dec(v___y_1963_);
v___x_1969_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1955_, v_p_1956_, v_as_1957_, v___x_1967_, v___x_1968_);
return v___x_1969_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___redArg___boxed(lean_object* v_inst_1975_, lean_object* v_p_1976_, lean_object* v_as_1977_, lean_object* v_start_1978_, lean_object* v_stop_1979_){
_start:
{
lean_object* v_res_1980_; 
v_res_1980_ = l_Array_anyMUnsafe___redArg(v_inst_1975_, v_p_1976_, v_as_1977_, v_start_1978_, v_stop_1979_);
lean_dec(v_start_1978_);
return v_res_1980_;
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe(lean_object* v_00_u03b1_1981_, lean_object* v_m_1982_, lean_object* v_inst_1983_, lean_object* v_p_1984_, lean_object* v_as_1985_, lean_object* v_start_1986_, lean_object* v_stop_1987_){
_start:
{
lean_object* v_toApplicative_1988_; lean_object* v_toPure_1989_; lean_object* v___y_1991_; uint8_t v___x_1998_; 
v_toApplicative_1988_ = lean_ctor_get(v_inst_1983_, 0);
v_toPure_1989_ = lean_ctor_get(v_toApplicative_1988_, 1);
v___x_1998_ = lean_nat_dec_lt(v_start_1986_, v_stop_1987_);
if (v___x_1998_ == 0)
{
lean_object* v___x_1999_; lean_object* v___x_2000_; 
lean_inc(v_toPure_1989_);
lean_dec(v_stop_1987_);
lean_dec_ref(v_as_1985_);
lean_dec(v_p_1984_);
lean_dec_ref(v_inst_1983_);
v___x_1999_ = lean_box(v___x_1998_);
v___x_2000_ = lean_apply_2(v_toPure_1989_, lean_box(0), v___x_1999_);
return v___x_2000_;
}
else
{
lean_object* v___x_2001_; uint8_t v___x_2002_; 
v___x_2001_ = lean_array_get_size(v_as_1985_);
v___x_2002_ = lean_nat_dec_le(v_stop_1987_, v___x_2001_);
if (v___x_2002_ == 0)
{
lean_dec(v_stop_1987_);
v___y_1991_ = v___x_2001_;
goto v___jp_1990_;
}
else
{
v___y_1991_ = v_stop_1987_;
goto v___jp_1990_;
}
}
v___jp_1990_:
{
uint8_t v___x_1992_; 
v___x_1992_ = lean_nat_dec_lt(v_start_1986_, v___y_1991_);
if (v___x_1992_ == 0)
{
lean_object* v___x_1993_; lean_object* v___x_1994_; 
lean_inc(v_toPure_1989_);
lean_dec(v___y_1991_);
lean_dec_ref(v_as_1985_);
lean_dec(v_p_1984_);
lean_dec_ref(v_inst_1983_);
v___x_1993_ = lean_box(v___x_1992_);
v___x_1994_ = lean_apply_2(v_toPure_1989_, lean_box(0), v___x_1993_);
return v___x_1994_;
}
else
{
size_t v___x_1995_; size_t v___x_1996_; lean_object* v___x_1997_; 
v___x_1995_ = lean_usize_of_nat(v_start_1986_);
v___x_1996_ = lean_usize_of_nat(v___y_1991_);
lean_dec(v___y_1991_);
v___x_1997_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_1983_, v_p_1984_, v_as_1985_, v___x_1995_, v___x_1996_);
return v___x_1997_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_anyMUnsafe___boxed(lean_object* v_00_u03b1_2003_, lean_object* v_m_2004_, lean_object* v_inst_2005_, lean_object* v_p_2006_, lean_object* v_as_2007_, lean_object* v_start_2008_, lean_object* v_stop_2009_){
_start:
{
lean_object* v_res_2010_; 
v_res_2010_ = l_Array_anyMUnsafe(v_00_u03b1_2003_, v_m_2004_, v_inst_2005_, v_p_2006_, v_as_2007_, v_start_2008_, v_stop_2009_);
lean_dec(v_start_2008_);
return v_res_2010_;
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0___boxed(lean_object* v_j_2011_, lean_object* v_inst_2012_, lean_object* v_p_2013_, lean_object* v_as_2014_, lean_object* v_stop_2015_, lean_object* v_toPure_2016_, lean_object* v___x_2017_, lean_object* v_____do__lift_2018_){
_start:
{
uint8_t v___x_63__boxed_2019_; uint8_t v_____do__lift_64__boxed_2020_; lean_object* v_res_2021_; 
v___x_63__boxed_2019_ = lean_unbox(v___x_2017_);
v_____do__lift_64__boxed_2020_ = lean_unbox(v_____do__lift_2018_);
v_res_2021_ = l_Array_anyM_loop___redArg___lam__0(v_j_2011_, v_inst_2012_, v_p_2013_, v_as_2014_, v_stop_2015_, v_toPure_2016_, v___x_63__boxed_2019_, v_____do__lift_64__boxed_2020_);
lean_dec(v_j_2011_);
return v_res_2021_;
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg(lean_object* v_inst_2022_, lean_object* v_p_2023_, lean_object* v_as_2024_, lean_object* v_stop_2025_, lean_object* v_j_2026_){
_start:
{
lean_object* v_toApplicative_2027_; lean_object* v_toBind_2028_; lean_object* v_toPure_2029_; uint8_t v___x_2030_; 
v_toApplicative_2027_ = lean_ctor_get(v_inst_2022_, 0);
v_toBind_2028_ = lean_ctor_get(v_inst_2022_, 1);
lean_inc(v_toBind_2028_);
v_toPure_2029_ = lean_ctor_get(v_toApplicative_2027_, 1);
lean_inc(v_toPure_2029_);
v___x_2030_ = lean_nat_dec_lt(v_j_2026_, v_stop_2025_);
if (v___x_2030_ == 0)
{
lean_object* v___x_2031_; lean_object* v___x_2032_; 
lean_dec(v_toBind_2028_);
lean_dec(v_j_2026_);
lean_dec(v_stop_2025_);
lean_dec_ref(v_as_2024_);
lean_dec(v_p_2023_);
lean_dec_ref(v_inst_2022_);
v___x_2031_ = lean_box(v___x_2030_);
v___x_2032_ = lean_apply_2(v_toPure_2029_, lean_box(0), v___x_2031_);
return v___x_2032_;
}
else
{
lean_object* v___x_2033_; lean_object* v___f_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2033_ = lean_box(v___x_2030_);
lean_inc_ref(v_as_2024_);
lean_inc(v_p_2023_);
lean_inc(v_j_2026_);
v___f_2034_ = lean_alloc_closure((void*)(l_Array_anyM_loop___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_2034_, 0, v_j_2026_);
lean_closure_set(v___f_2034_, 1, v_inst_2022_);
lean_closure_set(v___f_2034_, 2, v_p_2023_);
lean_closure_set(v___f_2034_, 3, v_as_2024_);
lean_closure_set(v___f_2034_, 4, v_stop_2025_);
lean_closure_set(v___f_2034_, 5, v_toPure_2029_);
lean_closure_set(v___f_2034_, 6, v___x_2033_);
v___x_2035_ = lean_array_fget(v_as_2024_, v_j_2026_);
lean_dec(v_j_2026_);
lean_dec_ref(v_as_2024_);
v___x_2036_ = lean_apply_1(v_p_2023_, v___x_2035_);
v___x_2037_ = lean_apply_4(v_toBind_2028_, lean_box(0), lean_box(0), v___x_2036_, v___f_2034_);
return v___x_2037_;
}
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop___redArg___lam__0(lean_object* v_j_2038_, lean_object* v_inst_2039_, lean_object* v_p_2040_, lean_object* v_as_2041_, lean_object* v_stop_2042_, lean_object* v_toPure_2043_, uint8_t v___x_2044_, uint8_t v_____do__lift_2045_){
_start:
{
if (v_____do__lift_2045_ == 0)
{
lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; 
lean_dec(v_toPure_2043_);
v___x_2046_ = lean_unsigned_to_nat(1u);
v___x_2047_ = lean_nat_add(v_j_2038_, v___x_2046_);
v___x_2048_ = l_Array_anyM_loop___redArg(v_inst_2039_, v_p_2040_, v_as_2041_, v_stop_2042_, v___x_2047_);
return v___x_2048_;
}
else
{
lean_object* v___x_2049_; lean_object* v___x_2050_; 
lean_dec(v_stop_2042_);
lean_dec_ref(v_as_2041_);
lean_dec(v_p_2040_);
lean_dec_ref(v_inst_2039_);
v___x_2049_ = lean_box(v___x_2044_);
v___x_2050_ = lean_apply_2(v_toPure_2043_, lean_box(0), v___x_2049_);
return v___x_2050_;
}
}
}
LEAN_EXPORT lean_object* l_Array_anyM_loop(lean_object* v_00_u03b1_2051_, lean_object* v_m_2052_, lean_object* v_inst_2053_, lean_object* v_p_2054_, lean_object* v_as_2055_, lean_object* v_stop_2056_, lean_object* v_h_2057_, lean_object* v_j_2058_){
_start:
{
lean_object* v___x_2059_; 
v___x_2059_ = l_Array_anyM_loop___redArg(v_inst_2053_, v_p_2054_, v_as_2055_, v_stop_2056_, v_j_2058_);
return v___x_2059_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0(lean_object* v_toPure_2060_, uint8_t v_____do__lift_2061_){
_start:
{
if (v_____do__lift_2061_ == 0)
{
uint8_t v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2062_ = 1;
v___x_2063_ = lean_box(v___x_2062_);
v___x_2064_ = lean_apply_2(v_toPure_2060_, lean_box(0), v___x_2063_);
return v___x_2064_;
}
else
{
uint8_t v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; 
v___x_2065_ = 0;
v___x_2066_ = lean_box(v___x_2065_);
v___x_2067_ = lean_apply_2(v_toPure_2060_, lean_box(0), v___x_2066_);
return v___x_2067_;
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__0___boxed(lean_object* v_toPure_2068_, lean_object* v_____do__lift_2069_){
_start:
{
uint8_t v_____do__lift_117__boxed_2070_; lean_object* v_res_2071_; 
v_____do__lift_117__boxed_2070_ = lean_unbox(v_____do__lift_2069_);
v_res_2071_ = l_Array_allM___redArg___lam__0(v_toPure_2068_, v_____do__lift_117__boxed_2070_);
return v_res_2071_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1(lean_object* v_toPure_2072_, uint8_t v___x_2073_, uint8_t v_____do__lift_2074_){
_start:
{
if (v_____do__lift_2074_ == 0)
{
lean_object* v___x_2075_; lean_object* v___x_2076_; 
v___x_2075_ = lean_box(v___x_2073_);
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
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__1___boxed(lean_object* v_toPure_2080_, lean_object* v___x_2081_, lean_object* v_____do__lift_2082_){
_start:
{
uint8_t v___x_132__boxed_2083_; uint8_t v_____do__lift_133__boxed_2084_; lean_object* v_res_2085_; 
v___x_132__boxed_2083_ = lean_unbox(v___x_2081_);
v_____do__lift_133__boxed_2084_ = lean_unbox(v_____do__lift_2082_);
v_res_2085_ = l_Array_allM___redArg___lam__1(v_toPure_2080_, v___x_132__boxed_2083_, v_____do__lift_133__boxed_2084_);
return v_res_2085_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___lam__2(lean_object* v_p_2086_, lean_object* v_toBind_2087_, lean_object* v___f_2088_, lean_object* v_v_2089_){
_start:
{
lean_object* v___x_2090_; lean_object* v___x_2091_; 
v___x_2090_ = lean_apply_1(v_p_2086_, v_v_2089_);
v___x_2091_ = lean_apply_4(v_toBind_2087_, lean_box(0), lean_box(0), v___x_2090_, v___f_2088_);
return v___x_2091_;
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg(lean_object* v_inst_2092_, lean_object* v_p_2093_, lean_object* v_as_2094_, lean_object* v_start_2095_, lean_object* v_stop_2096_){
_start:
{
lean_object* v_toApplicative_2097_; lean_object* v_toBind_2098_; lean_object* v_toPure_2099_; lean_object* v___f_2100_; uint8_t v___x_2101_; 
v_toApplicative_2097_ = lean_ctor_get(v_inst_2092_, 0);
v_toBind_2098_ = lean_ctor_get(v_inst_2092_, 1);
lean_inc(v_toBind_2098_);
v_toPure_2099_ = lean_ctor_get(v_toApplicative_2097_, 1);
lean_inc(v_toPure_2099_);
v___f_2100_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2100_, 0, v_toPure_2099_);
v___x_2101_ = lean_nat_dec_lt(v_start_2095_, v_stop_2096_);
if (v___x_2101_ == 0)
{
lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; 
lean_inc(v_toPure_2099_);
lean_dec(v_stop_2096_);
lean_dec_ref(v_as_2094_);
lean_dec(v_p_2093_);
lean_dec_ref(v_inst_2092_);
v___x_2102_ = lean_box(v___x_2101_);
v___x_2103_ = lean_apply_2(v_toPure_2099_, lean_box(0), v___x_2102_);
v___x_2104_ = lean_apply_4(v_toBind_2098_, lean_box(0), lean_box(0), v___x_2103_, v___f_2100_);
return v___x_2104_;
}
else
{
lean_object* v___x_2105_; lean_object* v___f_2106_; lean_object* v___f_2107_; lean_object* v___y_2109_; lean_object* v___x_2118_; uint8_t v___x_2119_; 
v___x_2105_ = lean_box(v___x_2101_);
lean_inc(v_toPure_2099_);
v___f_2106_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2106_, 0, v_toPure_2099_);
lean_closure_set(v___f_2106_, 1, v___x_2105_);
lean_inc(v_toBind_2098_);
v___f_2107_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2107_, 0, v_p_2093_);
lean_closure_set(v___f_2107_, 1, v_toBind_2098_);
lean_closure_set(v___f_2107_, 2, v___f_2106_);
v___x_2118_ = lean_array_get_size(v_as_2094_);
v___x_2119_ = lean_nat_dec_le(v_stop_2096_, v___x_2118_);
if (v___x_2119_ == 0)
{
lean_dec(v_stop_2096_);
v___y_2109_ = v___x_2118_;
goto v___jp_2108_;
}
else
{
v___y_2109_ = v_stop_2096_;
goto v___jp_2108_;
}
v___jp_2108_:
{
uint8_t v___x_2110_; 
v___x_2110_ = lean_nat_dec_lt(v_start_2095_, v___y_2109_);
if (v___x_2110_ == 0)
{
lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; 
lean_inc(v_toPure_2099_);
lean_dec(v___y_2109_);
lean_dec_ref(v___f_2107_);
lean_dec_ref(v_as_2094_);
lean_dec_ref(v_inst_2092_);
v___x_2111_ = lean_box(v___x_2110_);
v___x_2112_ = lean_apply_2(v_toPure_2099_, lean_box(0), v___x_2111_);
v___x_2113_ = lean_apply_4(v_toBind_2098_, lean_box(0), lean_box(0), v___x_2112_, v___f_2100_);
return v___x_2113_;
}
else
{
size_t v___x_2114_; size_t v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; 
v___x_2114_ = lean_usize_of_nat(v_start_2095_);
v___x_2115_ = lean_usize_of_nat(v___y_2109_);
lean_dec(v___y_2109_);
v___x_2116_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_2092_, v___f_2107_, v_as_2094_, v___x_2114_, v___x_2115_);
v___x_2117_ = lean_apply_4(v_toBind_2098_, lean_box(0), lean_box(0), v___x_2116_, v___f_2100_);
return v___x_2117_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___redArg___boxed(lean_object* v_inst_2120_, lean_object* v_p_2121_, lean_object* v_as_2122_, lean_object* v_start_2123_, lean_object* v_stop_2124_){
_start:
{
lean_object* v_res_2125_; 
v_res_2125_ = l_Array_allM___redArg(v_inst_2120_, v_p_2121_, v_as_2122_, v_start_2123_, v_stop_2124_);
lean_dec(v_start_2123_);
return v_res_2125_;
}
}
LEAN_EXPORT lean_object* l_Array_allM(lean_object* v_00_u03b1_2126_, lean_object* v_m_2127_, lean_object* v_inst_2128_, lean_object* v_p_2129_, lean_object* v_as_2130_, lean_object* v_start_2131_, lean_object* v_stop_2132_){
_start:
{
lean_object* v_toApplicative_2133_; lean_object* v_toBind_2134_; lean_object* v_toPure_2135_; lean_object* v___f_2136_; uint8_t v___x_2137_; 
v_toApplicative_2133_ = lean_ctor_get(v_inst_2128_, 0);
v_toBind_2134_ = lean_ctor_get(v_inst_2128_, 1);
lean_inc(v_toBind_2134_);
v_toPure_2135_ = lean_ctor_get(v_toApplicative_2133_, 1);
lean_inc(v_toPure_2135_);
v___f_2136_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2136_, 0, v_toPure_2135_);
v___x_2137_ = lean_nat_dec_lt(v_start_2131_, v_stop_2132_);
if (v___x_2137_ == 0)
{
lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; 
lean_inc(v_toPure_2135_);
lean_dec(v_stop_2132_);
lean_dec_ref(v_as_2130_);
lean_dec(v_p_2129_);
lean_dec_ref(v_inst_2128_);
v___x_2138_ = lean_box(v___x_2137_);
v___x_2139_ = lean_apply_2(v_toPure_2135_, lean_box(0), v___x_2138_);
v___x_2140_ = lean_apply_4(v_toBind_2134_, lean_box(0), lean_box(0), v___x_2139_, v___f_2136_);
return v___x_2140_;
}
else
{
lean_object* v___x_2141_; lean_object* v___f_2142_; lean_object* v___f_2143_; lean_object* v___y_2145_; lean_object* v___x_2154_; uint8_t v___x_2155_; 
v___x_2141_ = lean_box(v___x_2137_);
lean_inc(v_toPure_2135_);
v___f_2142_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2142_, 0, v_toPure_2135_);
lean_closure_set(v___f_2142_, 1, v___x_2141_);
lean_inc(v_toBind_2134_);
v___f_2143_ = lean_alloc_closure((void*)(l_Array_allM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2143_, 0, v_p_2129_);
lean_closure_set(v___f_2143_, 1, v_toBind_2134_);
lean_closure_set(v___f_2143_, 2, v___f_2142_);
v___x_2154_ = lean_array_get_size(v_as_2130_);
v___x_2155_ = lean_nat_dec_le(v_stop_2132_, v___x_2154_);
if (v___x_2155_ == 0)
{
lean_dec(v_stop_2132_);
v___y_2145_ = v___x_2154_;
goto v___jp_2144_;
}
else
{
v___y_2145_ = v_stop_2132_;
goto v___jp_2144_;
}
v___jp_2144_:
{
uint8_t v___x_2146_; 
v___x_2146_ = lean_nat_dec_lt(v_start_2131_, v___y_2145_);
if (v___x_2146_ == 0)
{
lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; 
lean_inc(v_toPure_2135_);
lean_dec(v___y_2145_);
lean_dec_ref(v___f_2143_);
lean_dec_ref(v_as_2130_);
lean_dec_ref(v_inst_2128_);
v___x_2147_ = lean_box(v___x_2146_);
v___x_2148_ = lean_apply_2(v_toPure_2135_, lean_box(0), v___x_2147_);
v___x_2149_ = lean_apply_4(v_toBind_2134_, lean_box(0), lean_box(0), v___x_2148_, v___f_2136_);
return v___x_2149_;
}
else
{
size_t v___x_2150_; size_t v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
v___x_2150_ = lean_usize_of_nat(v_start_2131_);
v___x_2151_ = lean_usize_of_nat(v___y_2145_);
lean_dec(v___y_2145_);
v___x_2152_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v_inst_2128_, v___f_2143_, v_as_2130_, v___x_2150_, v___x_2151_);
v___x_2153_ = lean_apply_4(v_toBind_2134_, lean_box(0), lean_box(0), v___x_2152_, v___f_2136_);
return v___x_2153_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_allM___boxed(lean_object* v_00_u03b1_2156_, lean_object* v_m_2157_, lean_object* v_inst_2158_, lean_object* v_p_2159_, lean_object* v_as_2160_, lean_object* v_start_2161_, lean_object* v_stop_2162_){
_start:
{
lean_object* v_res_2163_; 
v_res_2163_ = l_Array_allM(v_00_u03b1_2156_, v_m_2157_, v_inst_2158_, v_p_2159_, v_as_2160_, v_start_2161_, v_stop_2162_);
lean_dec(v_start_2161_);
return v_res_2163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0___boxed(lean_object* v_inst_2164_, lean_object* v_f_2165_, lean_object* v_as_2166_, lean_object* v_n_2167_, lean_object* v_toPure_2168_, lean_object* v_r_2169_){
_start:
{
lean_object* v_res_2170_; 
v_res_2170_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0(v_inst_2164_, v_f_2165_, v_as_2166_, v_n_2167_, v_toPure_2168_, v_r_2169_);
lean_dec(v_n_2167_);
return v_res_2170_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(lean_object* v_inst_2171_, lean_object* v_f_2172_, lean_object* v_as_2173_, lean_object* v_i_2174_){
_start:
{
lean_object* v_toApplicative_2175_; lean_object* v_toBind_2176_; lean_object* v_toPure_2177_; lean_object* v_zero_2178_; uint8_t v_isZero_2179_; 
v_toApplicative_2175_ = lean_ctor_get(v_inst_2171_, 0);
v_toBind_2176_ = lean_ctor_get(v_inst_2171_, 1);
lean_inc(v_toBind_2176_);
v_toPure_2177_ = lean_ctor_get(v_toApplicative_2175_, 1);
lean_inc(v_toPure_2177_);
v_zero_2178_ = lean_unsigned_to_nat(0u);
v_isZero_2179_ = lean_nat_dec_eq(v_i_2174_, v_zero_2178_);
if (v_isZero_2179_ == 1)
{
lean_object* v___x_2180_; lean_object* v___x_2181_; 
lean_dec(v_toBind_2176_);
lean_dec_ref(v_as_2173_);
lean_dec(v_f_2172_);
lean_dec_ref(v_inst_2171_);
v___x_2180_ = lean_box(0);
v___x_2181_ = lean_apply_2(v_toPure_2177_, lean_box(0), v___x_2180_);
return v___x_2181_;
}
else
{
lean_object* v_one_2182_; lean_object* v_n_2183_; lean_object* v___f_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; 
v_one_2182_ = lean_unsigned_to_nat(1u);
v_n_2183_ = lean_nat_sub(v_i_2174_, v_one_2182_);
lean_inc(v_n_2183_);
lean_inc_ref(v_as_2173_);
lean_inc(v_f_2172_);
v___f_2184_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2184_, 0, v_inst_2171_);
lean_closure_set(v___f_2184_, 1, v_f_2172_);
lean_closure_set(v___f_2184_, 2, v_as_2173_);
lean_closure_set(v___f_2184_, 3, v_n_2183_);
lean_closure_set(v___f_2184_, 4, v_toPure_2177_);
v___x_2185_ = lean_array_fget(v_as_2173_, v_n_2183_);
lean_dec(v_n_2183_);
lean_dec_ref(v_as_2173_);
v___x_2186_ = lean_apply_1(v_f_2172_, v___x_2185_);
v___x_2187_ = lean_apply_4(v_toBind_2176_, lean_box(0), lean_box(0), v___x_2186_, v___f_2184_);
return v___x_2187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___lam__0(lean_object* v_inst_2188_, lean_object* v_f_2189_, lean_object* v_as_2190_, lean_object* v_n_2191_, lean_object* v_toPure_2192_, lean_object* v_r_2193_){
_start:
{
if (!lean_is_scalar(v_r_2193_))
{
lean_object* v___x_2195_; 
lean_dec_ref(v_as_2190_);
lean_dec(v_f_2189_);
lean_dec_ref(v_inst_2188_);
v___x_2195_ = lean_apply_2(v_toPure_2192_, lean_box(0), v_r_2193_);
return v___x_2195_;
}
else
{
lean_object* v___x_2194_; 
lean_dec(v_toPure_2192_);
v___x_2194_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2188_, v_f_2189_, v_as_2190_, v_n_2191_);
return v___x_2194_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg___boxed(lean_object* v_inst_2196_, lean_object* v_f_2197_, lean_object* v_as_2198_, lean_object* v_i_2199_){
_start:
{
lean_object* v_res_2200_; 
v_res_2200_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2196_, v_f_2197_, v_as_2198_, v_i_2199_);
lean_dec(v_i_2199_);
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(lean_object* v_00_u03b1_2201_, lean_object* v_00_u03b2_2202_, lean_object* v_m_2203_, lean_object* v_inst_2204_, lean_object* v_f_2205_, lean_object* v_as_2206_, lean_object* v_i_2207_, lean_object* v_a_2208_){
_start:
{
lean_object* v___x_2209_; 
v___x_2209_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2204_, v_f_2205_, v_as_2206_, v_i_2207_);
return v___x_2209_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___boxed(lean_object* v_00_u03b1_2210_, lean_object* v_00_u03b2_2211_, lean_object* v_m_2212_, lean_object* v_inst_2213_, lean_object* v_f_2214_, lean_object* v_as_2215_, lean_object* v_i_2216_, lean_object* v_a_2217_){
_start:
{
lean_object* v_res_2218_; 
v_res_2218_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find(v_00_u03b1_2210_, v_00_u03b2_2211_, v_m_2212_, v_inst_2213_, v_f_2214_, v_as_2215_, v_i_2216_, v_a_2217_);
lean_dec(v_i_2216_);
return v_res_2218_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f___redArg(lean_object* v_inst_2219_, lean_object* v_f_2220_, lean_object* v_as_2221_){
_start:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; 
v___x_2222_ = lean_array_get_size(v_as_2221_);
v___x_2223_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2219_, v_f_2220_, v_as_2221_, v___x_2222_);
return v___x_2223_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRevM_x3f(lean_object* v_00_u03b1_2224_, lean_object* v_00_u03b2_2225_, lean_object* v_m_2226_, lean_object* v_inst_2227_, lean_object* v_f_2228_, lean_object* v_as_2229_){
_start:
{
lean_object* v___x_2230_; lean_object* v___x_2231_; 
v___x_2230_ = lean_array_get_size(v_as_2229_);
v___x_2231_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2227_, v_f_2228_, v_as_2229_, v___x_2230_);
return v___x_2231_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0(lean_object* v_toPure_2232_, lean_object* v_a_2233_, uint8_t v_____do__lift_2234_){
_start:
{
if (v_____do__lift_2234_ == 0)
{
lean_object* v___x_2235_; lean_object* v___x_2236_; 
lean_dec(v_a_2233_);
v___x_2235_ = lean_box(0);
v___x_2236_ = lean_apply_2(v_toPure_2232_, lean_box(0), v___x_2235_);
return v___x_2236_;
}
else
{
lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2237_, 0, v_a_2233_);
v___x_2238_ = lean_apply_2(v_toPure_2232_, lean_box(0), v___x_2237_);
return v___x_2238_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__0___boxed(lean_object* v_toPure_2239_, lean_object* v_a_2240_, lean_object* v_____do__lift_2241_){
_start:
{
uint8_t v_____do__lift_60__boxed_2242_; lean_object* v_res_2243_; 
v_____do__lift_60__boxed_2242_ = lean_unbox(v_____do__lift_2241_);
v_res_2243_ = l_Array_findRevM_x3f___redArg___lam__0(v_toPure_2239_, v_a_2240_, v_____do__lift_60__boxed_2242_);
return v_res_2243_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg___lam__1(lean_object* v_toPure_2244_, lean_object* v_p_2245_, lean_object* v_toBind_2246_, lean_object* v_a_2247_){
_start:
{
lean_object* v___f_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; 
lean_inc(v_a_2247_);
v___f_2248_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2248_, 0, v_toPure_2244_);
lean_closure_set(v___f_2248_, 1, v_a_2247_);
v___x_2249_ = lean_apply_1(v_p_2245_, v_a_2247_);
v___x_2250_ = lean_apply_4(v_toBind_2246_, lean_box(0), lean_box(0), v___x_2249_, v___f_2248_);
return v___x_2250_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f___redArg(lean_object* v_inst_2251_, lean_object* v_p_2252_, lean_object* v_as_2253_){
_start:
{
lean_object* v_toApplicative_2254_; lean_object* v_toBind_2255_; lean_object* v_toPure_2256_; lean_object* v___f_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
v_toApplicative_2254_ = lean_ctor_get(v_inst_2251_, 0);
v_toBind_2255_ = lean_ctor_get(v_inst_2251_, 1);
v_toPure_2256_ = lean_ctor_get(v_toApplicative_2254_, 1);
lean_inc(v_toBind_2255_);
lean_inc(v_toPure_2256_);
v___f_2257_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2257_, 0, v_toPure_2256_);
lean_closure_set(v___f_2257_, 1, v_p_2252_);
lean_closure_set(v___f_2257_, 2, v_toBind_2255_);
v___x_2258_ = lean_array_get_size(v_as_2253_);
v___x_2259_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2251_, v___f_2257_, v_as_2253_, v___x_2258_);
return v___x_2259_;
}
}
LEAN_EXPORT lean_object* l_Array_findRevM_x3f(lean_object* v_00_u03b1_2260_, lean_object* v_m_2261_, lean_object* v_inst_2262_, lean_object* v_p_2263_, lean_object* v_as_2264_){
_start:
{
lean_object* v_toApplicative_2265_; lean_object* v_toBind_2266_; lean_object* v_toPure_2267_; lean_object* v___f_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; 
v_toApplicative_2265_ = lean_ctor_get(v_inst_2262_, 0);
v_toBind_2266_ = lean_ctor_get(v_inst_2262_, 1);
v_toPure_2267_ = lean_ctor_get(v_toApplicative_2265_, 1);
lean_inc(v_toBind_2266_);
lean_inc(v_toPure_2267_);
v___f_2268_ = lean_alloc_closure((void*)(l_Array_findRevM_x3f___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2268_, 0, v_toPure_2267_);
lean_closure_set(v___f_2268_, 1, v_p_2263_);
lean_closure_set(v___f_2268_, 2, v_toBind_2266_);
v___x_2269_ = lean_array_get_size(v_as_2264_);
v___x_2270_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v_inst_2262_, v___f_2268_, v_as_2264_, v___x_2269_);
return v___x_2270_;
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg___lam__0(lean_object* v_f_2271_, lean_object* v_x_2272_, lean_object* v___y_2273_){
_start:
{
lean_object* v___x_2274_; 
v___x_2274_ = lean_apply_1(v_f_2271_, v___y_2273_);
return v___x_2274_;
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg(lean_object* v_inst_2275_, lean_object* v_f_2276_, lean_object* v_as_2277_, lean_object* v_start_2278_, lean_object* v_stop_2279_){
_start:
{
lean_object* v_toApplicative_2280_; lean_object* v_toPure_2281_; lean_object* v___x_2282_; uint8_t v___x_2283_; 
v_toApplicative_2280_ = lean_ctor_get(v_inst_2275_, 0);
v_toPure_2281_ = lean_ctor_get(v_toApplicative_2280_, 1);
v___x_2282_ = lean_box(0);
v___x_2283_ = lean_nat_dec_lt(v_start_2278_, v_stop_2279_);
if (v___x_2283_ == 0)
{
lean_object* v___x_2284_; 
lean_inc(v_toPure_2281_);
lean_dec_ref(v_as_2277_);
lean_dec(v_f_2276_);
lean_dec_ref(v_inst_2275_);
v___x_2284_ = lean_apply_2(v_toPure_2281_, lean_box(0), v___x_2282_);
return v___x_2284_;
}
else
{
lean_object* v___f_2285_; lean_object* v___x_2286_; uint8_t v___x_2287_; 
v___f_2285_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2285_, 0, v_f_2276_);
v___x_2286_ = lean_array_get_size(v_as_2277_);
v___x_2287_ = lean_nat_dec_le(v_stop_2279_, v___x_2286_);
if (v___x_2287_ == 0)
{
uint8_t v___x_2288_; 
v___x_2288_ = lean_nat_dec_lt(v_start_2278_, v___x_2286_);
if (v___x_2288_ == 0)
{
lean_object* v___x_2289_; 
lean_inc(v_toPure_2281_);
lean_dec_ref(v___f_2285_);
lean_dec_ref(v_as_2277_);
lean_dec_ref(v_inst_2275_);
v___x_2289_ = lean_apply_2(v_toPure_2281_, lean_box(0), v___x_2282_);
return v___x_2289_;
}
else
{
size_t v___x_2290_; size_t v___x_2291_; lean_object* v___x_2292_; 
v___x_2290_ = lean_usize_of_nat(v_start_2278_);
v___x_2291_ = lean_usize_of_nat(v___x_2286_);
v___x_2292_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2275_, v___f_2285_, v_as_2277_, v___x_2290_, v___x_2291_, v___x_2282_);
return v___x_2292_;
}
}
else
{
size_t v___x_2293_; size_t v___x_2294_; lean_object* v___x_2295_; 
v___x_2293_ = lean_usize_of_nat(v_start_2278_);
v___x_2294_ = lean_usize_of_nat(v_stop_2279_);
v___x_2295_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2275_, v___f_2285_, v_as_2277_, v___x_2293_, v___x_2294_, v___x_2282_);
return v___x_2295_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forM___redArg___boxed(lean_object* v_inst_2296_, lean_object* v_f_2297_, lean_object* v_as_2298_, lean_object* v_start_2299_, lean_object* v_stop_2300_){
_start:
{
lean_object* v_res_2301_; 
v_res_2301_ = l_Array_forM___redArg(v_inst_2296_, v_f_2297_, v_as_2298_, v_start_2299_, v_stop_2300_);
lean_dec(v_stop_2300_);
lean_dec(v_start_2299_);
return v_res_2301_;
}
}
LEAN_EXPORT lean_object* l_Array_forM(lean_object* v_00_u03b1_2302_, lean_object* v_m_2303_, lean_object* v_inst_2304_, lean_object* v_f_2305_, lean_object* v_as_2306_, lean_object* v_start_2307_, lean_object* v_stop_2308_){
_start:
{
lean_object* v_toApplicative_2309_; lean_object* v_toPure_2310_; lean_object* v___x_2311_; uint8_t v___x_2312_; 
v_toApplicative_2309_ = lean_ctor_get(v_inst_2304_, 0);
v_toPure_2310_ = lean_ctor_get(v_toApplicative_2309_, 1);
v___x_2311_ = lean_box(0);
v___x_2312_ = lean_nat_dec_lt(v_start_2307_, v_stop_2308_);
if (v___x_2312_ == 0)
{
lean_object* v___x_2313_; 
lean_inc(v_toPure_2310_);
lean_dec_ref(v_as_2306_);
lean_dec(v_f_2305_);
lean_dec_ref(v_inst_2304_);
v___x_2313_ = lean_apply_2(v_toPure_2310_, lean_box(0), v___x_2311_);
return v___x_2313_;
}
else
{
lean_object* v___f_2314_; lean_object* v___x_2315_; uint8_t v___x_2316_; 
v___f_2314_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2314_, 0, v_f_2305_);
v___x_2315_ = lean_array_get_size(v_as_2306_);
v___x_2316_ = lean_nat_dec_le(v_stop_2308_, v___x_2315_);
if (v___x_2316_ == 0)
{
uint8_t v___x_2317_; 
v___x_2317_ = lean_nat_dec_lt(v_start_2307_, v___x_2315_);
if (v___x_2317_ == 0)
{
lean_object* v___x_2318_; 
lean_inc(v_toPure_2310_);
lean_dec_ref(v___f_2314_);
lean_dec_ref(v_as_2306_);
lean_dec_ref(v_inst_2304_);
v___x_2318_ = lean_apply_2(v_toPure_2310_, lean_box(0), v___x_2311_);
return v___x_2318_;
}
else
{
size_t v___x_2319_; size_t v___x_2320_; lean_object* v___x_2321_; 
v___x_2319_ = lean_usize_of_nat(v_start_2307_);
v___x_2320_ = lean_usize_of_nat(v___x_2315_);
v___x_2321_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2304_, v___f_2314_, v_as_2306_, v___x_2319_, v___x_2320_, v___x_2311_);
return v___x_2321_;
}
}
else
{
size_t v___x_2322_; size_t v___x_2323_; lean_object* v___x_2324_; 
v___x_2322_ = lean_usize_of_nat(v_start_2307_);
v___x_2323_ = lean_usize_of_nat(v_stop_2308_);
v___x_2324_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2304_, v___f_2314_, v_as_2306_, v___x_2322_, v___x_2323_, v___x_2311_);
return v___x_2324_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forM___boxed(lean_object* v_00_u03b1_2325_, lean_object* v_m_2326_, lean_object* v_inst_2327_, lean_object* v_f_2328_, lean_object* v_as_2329_, lean_object* v_start_2330_, lean_object* v_stop_2331_){
_start:
{
lean_object* v_res_2332_; 
v_res_2332_ = l_Array_forM(v_00_u03b1_2325_, v_m_2326_, v_inst_2327_, v_f_2328_, v_as_2329_, v_start_2330_, v_stop_2331_);
lean_dec(v_stop_2331_);
lean_dec(v_start_2330_);
return v_res_2332_;
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg___lam__1(lean_object* v_inst_2333_, lean_object* v_xs_2334_, lean_object* v_f_2335_){
_start:
{
lean_object* v_toApplicative_2336_; lean_object* v_toPure_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; uint8_t v___x_2341_; 
v_toApplicative_2336_ = lean_ctor_get(v_inst_2333_, 0);
v_toPure_2337_ = lean_ctor_get(v_toApplicative_2336_, 1);
v___x_2338_ = lean_unsigned_to_nat(0u);
v___x_2339_ = lean_array_get_size(v_xs_2334_);
v___x_2340_ = lean_box(0);
v___x_2341_ = lean_nat_dec_lt(v___x_2338_, v___x_2339_);
if (v___x_2341_ == 0)
{
lean_object* v___x_2342_; 
lean_inc(v_toPure_2337_);
lean_dec(v_f_2335_);
lean_dec_ref(v_xs_2334_);
lean_dec_ref(v_inst_2333_);
v___x_2342_ = lean_apply_2(v_toPure_2337_, lean_box(0), v___x_2340_);
return v___x_2342_;
}
else
{
lean_object* v___f_2343_; size_t v___x_2344_; size_t v___x_2345_; lean_object* v___x_2346_; 
v___f_2343_ = lean_alloc_closure((void*)(l_Array_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2343_, 0, v_f_2335_);
v___x_2344_ = ((size_t)0ULL);
v___x_2345_ = lean_usize_of_nat(v___x_2339_);
v___x_2346_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_2333_, v___f_2343_, v_xs_2334_, v___x_2344_, v___x_2345_, v___x_2340_);
return v___x_2346_;
}
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad___redArg(lean_object* v_inst_2347_){
_start:
{
lean_object* v___f_2348_; 
v___f_2348_ = lean_alloc_closure((void*)(l_Array_instForMOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2348_, 0, v_inst_2347_);
return v___f_2348_;
}
}
LEAN_EXPORT lean_object* l_Array_instForMOfMonad(lean_object* v_00_u03b1_2349_, lean_object* v_m_2350_, lean_object* v_inst_2351_){
_start:
{
lean_object* v___f_2352_; 
v___f_2352_ = lean_alloc_closure((void*)(l_Array_instForMOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_2352_, 0, v_inst_2351_);
return v___f_2352_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___lam__0(lean_object* v_f_2353_, lean_object* v_a_2354_, lean_object* v_x_2355_){
_start:
{
lean_object* v___x_2356_; 
v___x_2356_ = lean_apply_1(v_f_2353_, v_a_2354_);
return v___x_2356_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg(lean_object* v_inst_2357_, lean_object* v_f_2358_, lean_object* v_as_2359_, lean_object* v_start_2360_, lean_object* v_stop_2361_){
_start:
{
lean_object* v_toApplicative_2362_; lean_object* v_toPure_2363_; lean_object* v___f_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; uint8_t v___x_2367_; 
v_toApplicative_2362_ = lean_ctor_get(v_inst_2357_, 0);
v_toPure_2363_ = lean_ctor_get(v_toApplicative_2362_, 1);
v___f_2364_ = lean_alloc_closure((void*)(l_Array_forRevM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2364_, 0, v_f_2358_);
v___x_2365_ = lean_box(0);
v___x_2366_ = lean_array_get_size(v_as_2359_);
v___x_2367_ = lean_nat_dec_le(v_start_2360_, v___x_2366_);
if (v___x_2367_ == 0)
{
uint8_t v___x_2368_; 
v___x_2368_ = lean_nat_dec_lt(v_stop_2361_, v___x_2366_);
if (v___x_2368_ == 0)
{
lean_object* v___x_2369_; 
lean_inc(v_toPure_2363_);
lean_dec_ref(v___f_2364_);
lean_dec_ref(v_as_2359_);
lean_dec_ref(v_inst_2357_);
v___x_2369_ = lean_apply_2(v_toPure_2363_, lean_box(0), v___x_2365_);
return v___x_2369_;
}
else
{
size_t v___x_2370_; size_t v___x_2371_; lean_object* v___x_2372_; 
v___x_2370_ = lean_usize_of_nat(v___x_2366_);
v___x_2371_ = lean_usize_of_nat(v_stop_2361_);
v___x_2372_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2357_, v___f_2364_, v_as_2359_, v___x_2370_, v___x_2371_, v___x_2365_);
return v___x_2372_;
}
}
else
{
uint8_t v___x_2373_; 
v___x_2373_ = lean_nat_dec_lt(v_stop_2361_, v_start_2360_);
if (v___x_2373_ == 0)
{
lean_object* v___x_2374_; 
lean_inc(v_toPure_2363_);
lean_dec_ref(v___f_2364_);
lean_dec_ref(v_as_2359_);
lean_dec_ref(v_inst_2357_);
v___x_2374_ = lean_apply_2(v_toPure_2363_, lean_box(0), v___x_2365_);
return v___x_2374_;
}
else
{
size_t v___x_2375_; size_t v___x_2376_; lean_object* v___x_2377_; 
v___x_2375_ = lean_usize_of_nat(v_start_2360_);
v___x_2376_ = lean_usize_of_nat(v_stop_2361_);
v___x_2377_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2357_, v___f_2364_, v_as_2359_, v___x_2375_, v___x_2376_, v___x_2365_);
return v___x_2377_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___redArg___boxed(lean_object* v_inst_2378_, lean_object* v_f_2379_, lean_object* v_as_2380_, lean_object* v_start_2381_, lean_object* v_stop_2382_){
_start:
{
lean_object* v_res_2383_; 
v_res_2383_ = l_Array_forRevM___redArg(v_inst_2378_, v_f_2379_, v_as_2380_, v_start_2381_, v_stop_2382_);
lean_dec(v_stop_2382_);
lean_dec(v_start_2381_);
return v_res_2383_;
}
}
LEAN_EXPORT lean_object* l_Array_forRevM(lean_object* v_00_u03b1_2384_, lean_object* v_m_2385_, lean_object* v_inst_2386_, lean_object* v_f_2387_, lean_object* v_as_2388_, lean_object* v_start_2389_, lean_object* v_stop_2390_){
_start:
{
lean_object* v_toApplicative_2391_; lean_object* v_toPure_2392_; lean_object* v___f_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; uint8_t v___x_2396_; 
v_toApplicative_2391_ = lean_ctor_get(v_inst_2386_, 0);
v_toPure_2392_ = lean_ctor_get(v_toApplicative_2391_, 1);
v___f_2393_ = lean_alloc_closure((void*)(l_Array_forRevM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2393_, 0, v_f_2387_);
v___x_2394_ = lean_box(0);
v___x_2395_ = lean_array_get_size(v_as_2388_);
v___x_2396_ = lean_nat_dec_le(v_start_2389_, v___x_2395_);
if (v___x_2396_ == 0)
{
uint8_t v___x_2397_; 
v___x_2397_ = lean_nat_dec_lt(v_stop_2390_, v___x_2395_);
if (v___x_2397_ == 0)
{
lean_object* v___x_2398_; 
lean_inc(v_toPure_2392_);
lean_dec_ref(v___f_2393_);
lean_dec_ref(v_as_2388_);
lean_dec_ref(v_inst_2386_);
v___x_2398_ = lean_apply_2(v_toPure_2392_, lean_box(0), v___x_2394_);
return v___x_2398_;
}
else
{
size_t v___x_2399_; size_t v___x_2400_; lean_object* v___x_2401_; 
v___x_2399_ = lean_usize_of_nat(v___x_2395_);
v___x_2400_ = lean_usize_of_nat(v_stop_2390_);
v___x_2401_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2386_, v___f_2393_, v_as_2388_, v___x_2399_, v___x_2400_, v___x_2394_);
return v___x_2401_;
}
}
else
{
uint8_t v___x_2402_; 
v___x_2402_ = lean_nat_dec_lt(v_stop_2390_, v_start_2389_);
if (v___x_2402_ == 0)
{
lean_object* v___x_2403_; 
lean_inc(v_toPure_2392_);
lean_dec_ref(v___f_2393_);
lean_dec_ref(v_as_2388_);
lean_dec_ref(v_inst_2386_);
v___x_2403_ = lean_apply_2(v_toPure_2392_, lean_box(0), v___x_2394_);
return v___x_2403_;
}
else
{
size_t v___x_2404_; size_t v___x_2405_; lean_object* v___x_2406_; 
v___x_2404_ = lean_usize_of_nat(v_start_2389_);
v___x_2405_ = lean_usize_of_nat(v_stop_2390_);
v___x_2406_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_2386_, v___f_2393_, v_as_2388_, v___x_2404_, v___x_2405_, v___x_2394_);
return v___x_2406_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_forRevM___boxed(lean_object* v_00_u03b1_2407_, lean_object* v_m_2408_, lean_object* v_inst_2409_, lean_object* v_f_2410_, lean_object* v_as_2411_, lean_object* v_start_2412_, lean_object* v_stop_2413_){
_start:
{
lean_object* v_res_2414_; 
v_res_2414_ = l_Array_forRevM(v_00_u03b1_2407_, v_m_2408_, v_inst_2409_, v_f_2410_, v_as_2411_, v_start_2412_, v_stop_2413_);
lean_dec(v_stop_2413_);
lean_dec(v_start_2412_);
return v_res_2414_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg___lam__0(lean_object* v_f_2415_, lean_object* v_x1_2416_, lean_object* v_x2_2417_){
_start:
{
lean_object* v___x_2418_; 
v___x_2418_ = lean_apply_2(v_f_2415_, v_x1_2416_, v_x2_2417_);
return v___x_2418_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg(lean_object* v_f_2438_, lean_object* v_init_2439_, lean_object* v_as_2440_, lean_object* v_start_2441_, lean_object* v_stop_2442_){
_start:
{
lean_object* v___x_2443_; uint8_t v___x_2444_; 
v___x_2443_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2444_ = lean_nat_dec_lt(v_start_2441_, v_stop_2442_);
if (v___x_2444_ == 0)
{
lean_dec_ref(v_as_2440_);
lean_dec(v_f_2438_);
return v_init_2439_;
}
else
{
lean_object* v___f_2445_; lean_object* v___x_2446_; uint8_t v___x_2447_; 
v___f_2445_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2445_, 0, v_f_2438_);
v___x_2446_ = lean_array_get_size(v_as_2440_);
v___x_2447_ = lean_nat_dec_le(v_stop_2442_, v___x_2446_);
if (v___x_2447_ == 0)
{
uint8_t v___x_2448_; 
v___x_2448_ = lean_nat_dec_lt(v_start_2441_, v___x_2446_);
if (v___x_2448_ == 0)
{
lean_dec_ref(v___f_2445_);
lean_dec_ref(v_as_2440_);
return v_init_2439_;
}
else
{
size_t v___x_2449_; size_t v___x_2450_; lean_object* v___x_2451_; 
v___x_2449_ = lean_usize_of_nat(v_start_2441_);
v___x_2450_ = lean_usize_of_nat(v___x_2446_);
v___x_2451_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2443_, v___f_2445_, v_as_2440_, v___x_2449_, v___x_2450_, v_init_2439_);
return v___x_2451_;
}
}
else
{
size_t v___x_2452_; size_t v___x_2453_; lean_object* v___x_2454_; 
v___x_2452_ = lean_usize_of_nat(v_start_2441_);
v___x_2453_ = lean_usize_of_nat(v_stop_2442_);
v___x_2454_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2443_, v___f_2445_, v_as_2440_, v___x_2452_, v___x_2453_, v_init_2439_);
return v___x_2454_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldl___redArg___boxed(lean_object* v_f_2455_, lean_object* v_init_2456_, lean_object* v_as_2457_, lean_object* v_start_2458_, lean_object* v_stop_2459_){
_start:
{
lean_object* v_res_2460_; 
v_res_2460_ = l_Array_foldl___redArg(v_f_2455_, v_init_2456_, v_as_2457_, v_start_2458_, v_stop_2459_);
lean_dec(v_stop_2459_);
lean_dec(v_start_2458_);
return v_res_2460_;
}
}
LEAN_EXPORT lean_object* l_Array_foldl(lean_object* v_00_u03b1_2461_, lean_object* v_00_u03b2_2462_, lean_object* v_f_2463_, lean_object* v_init_2464_, lean_object* v_as_2465_, lean_object* v_start_2466_, lean_object* v_stop_2467_){
_start:
{
lean_object* v___x_2468_; uint8_t v___x_2469_; 
v___x_2468_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2469_ = lean_nat_dec_lt(v_start_2466_, v_stop_2467_);
if (v___x_2469_ == 0)
{
lean_dec_ref(v_as_2465_);
lean_dec(v_f_2463_);
return v_init_2464_;
}
else
{
lean_object* v___f_2470_; lean_object* v___x_2471_; uint8_t v___x_2472_; 
v___f_2470_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2470_, 0, v_f_2463_);
v___x_2471_ = lean_array_get_size(v_as_2465_);
v___x_2472_ = lean_nat_dec_le(v_stop_2467_, v___x_2471_);
if (v___x_2472_ == 0)
{
uint8_t v___x_2473_; 
v___x_2473_ = lean_nat_dec_lt(v_start_2466_, v___x_2471_);
if (v___x_2473_ == 0)
{
lean_dec_ref(v___f_2470_);
lean_dec_ref(v_as_2465_);
return v_init_2464_;
}
else
{
size_t v___x_2474_; size_t v___x_2475_; lean_object* v___x_2476_; 
v___x_2474_ = lean_usize_of_nat(v_start_2466_);
v___x_2475_ = lean_usize_of_nat(v___x_2471_);
v___x_2476_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2468_, v___f_2470_, v_as_2465_, v___x_2474_, v___x_2475_, v_init_2464_);
return v___x_2476_;
}
}
else
{
size_t v___x_2477_; size_t v___x_2478_; lean_object* v___x_2479_; 
v___x_2477_ = lean_usize_of_nat(v_start_2466_);
v___x_2478_ = lean_usize_of_nat(v_stop_2467_);
v___x_2479_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_2468_, v___f_2470_, v_as_2465_, v___x_2477_, v___x_2478_, v_init_2464_);
return v___x_2479_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldl___boxed(lean_object* v_00_u03b1_2480_, lean_object* v_00_u03b2_2481_, lean_object* v_f_2482_, lean_object* v_init_2483_, lean_object* v_as_2484_, lean_object* v_start_2485_, lean_object* v_stop_2486_){
_start:
{
lean_object* v_res_2487_; 
v_res_2487_ = l_Array_foldl(v_00_u03b1_2480_, v_00_u03b2_2481_, v_f_2482_, v_init_2483_, v_as_2484_, v_start_2485_, v_stop_2486_);
lean_dec(v_stop_2486_);
lean_dec(v_start_2485_);
return v_res_2487_;
}
}
LEAN_EXPORT lean_object* l_Array_foldr___redArg(lean_object* v_f_2488_, lean_object* v_init_2489_, lean_object* v_as_2490_, lean_object* v_start_2491_, lean_object* v_stop_2492_){
_start:
{
lean_object* v___f_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; uint8_t v___x_2496_; 
v___f_2493_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2493_, 0, v_f_2488_);
v___x_2494_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2495_ = lean_array_get_size(v_as_2490_);
v___x_2496_ = lean_nat_dec_le(v_start_2491_, v___x_2495_);
if (v___x_2496_ == 0)
{
uint8_t v___x_2497_; 
v___x_2497_ = lean_nat_dec_lt(v_stop_2492_, v___x_2495_);
if (v___x_2497_ == 0)
{
lean_dec_ref(v___f_2493_);
lean_dec_ref(v_as_2490_);
return v_init_2489_;
}
else
{
size_t v___x_2498_; size_t v___x_2499_; lean_object* v___x_2500_; 
v___x_2498_ = lean_usize_of_nat(v___x_2495_);
v___x_2499_ = lean_usize_of_nat(v_stop_2492_);
v___x_2500_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2494_, v___f_2493_, v_as_2490_, v___x_2498_, v___x_2499_, v_init_2489_);
return v___x_2500_;
}
}
else
{
uint8_t v___x_2501_; 
v___x_2501_ = lean_nat_dec_lt(v_stop_2492_, v_start_2491_);
if (v___x_2501_ == 0)
{
lean_dec_ref(v___f_2493_);
lean_dec_ref(v_as_2490_);
return v_init_2489_;
}
else
{
size_t v___x_2502_; size_t v___x_2503_; lean_object* v___x_2504_; 
v___x_2502_ = lean_usize_of_nat(v_start_2491_);
v___x_2503_ = lean_usize_of_nat(v_stop_2492_);
v___x_2504_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2494_, v___f_2493_, v_as_2490_, v___x_2502_, v___x_2503_, v_init_2489_);
return v___x_2504_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldr___redArg___boxed(lean_object* v_f_2505_, lean_object* v_init_2506_, lean_object* v_as_2507_, lean_object* v_start_2508_, lean_object* v_stop_2509_){
_start:
{
lean_object* v_res_2510_; 
v_res_2510_ = l_Array_foldr___redArg(v_f_2505_, v_init_2506_, v_as_2507_, v_start_2508_, v_stop_2509_);
lean_dec(v_stop_2509_);
lean_dec(v_start_2508_);
return v_res_2510_;
}
}
LEAN_EXPORT lean_object* l_Array_foldr(lean_object* v_00_u03b1_2511_, lean_object* v_00_u03b2_2512_, lean_object* v_f_2513_, lean_object* v_init_2514_, lean_object* v_as_2515_, lean_object* v_start_2516_, lean_object* v_stop_2517_){
_start:
{
lean_object* v___f_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; uint8_t v___x_2521_; 
v___f_2518_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2518_, 0, v_f_2513_);
v___x_2519_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2520_ = lean_array_get_size(v_as_2515_);
v___x_2521_ = lean_nat_dec_le(v_start_2516_, v___x_2520_);
if (v___x_2521_ == 0)
{
uint8_t v___x_2522_; 
v___x_2522_ = lean_nat_dec_lt(v_stop_2517_, v___x_2520_);
if (v___x_2522_ == 0)
{
lean_dec_ref(v___f_2518_);
lean_dec_ref(v_as_2515_);
return v_init_2514_;
}
else
{
size_t v___x_2523_; size_t v___x_2524_; lean_object* v___x_2525_; 
v___x_2523_ = lean_usize_of_nat(v___x_2520_);
v___x_2524_ = lean_usize_of_nat(v_stop_2517_);
v___x_2525_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2519_, v___f_2518_, v_as_2515_, v___x_2523_, v___x_2524_, v_init_2514_);
return v___x_2525_;
}
}
else
{
uint8_t v___x_2526_; 
v___x_2526_ = lean_nat_dec_lt(v_stop_2517_, v_start_2516_);
if (v___x_2526_ == 0)
{
lean_dec_ref(v___f_2518_);
lean_dec_ref(v_as_2515_);
return v_init_2514_;
}
else
{
size_t v___x_2527_; size_t v___x_2528_; lean_object* v___x_2529_; 
v___x_2527_ = lean_usize_of_nat(v_start_2516_);
v___x_2528_ = lean_usize_of_nat(v_stop_2517_);
v___x_2529_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2519_, v___f_2518_, v_as_2515_, v___x_2527_, v___x_2528_, v_init_2514_);
return v___x_2529_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_foldr___boxed(lean_object* v_00_u03b1_2530_, lean_object* v_00_u03b2_2531_, lean_object* v_f_2532_, lean_object* v_init_2533_, lean_object* v_as_2534_, lean_object* v_start_2535_, lean_object* v_stop_2536_){
_start:
{
lean_object* v_res_2537_; 
v_res_2537_ = l_Array_foldr(v_00_u03b1_2530_, v_00_u03b2_2531_, v_f_2532_, v_init_2533_, v_as_2534_, v_start_2535_, v_stop_2536_);
lean_dec(v_stop_2536_);
lean_dec(v_start_2535_);
return v_res_2537_;
}
}
LEAN_EXPORT lean_object* l_Array_sum___redArg___lam__0(lean_object* v_inst_2538_, lean_object* v_x1_2539_, lean_object* v_x2_2540_){
_start:
{
lean_object* v___x_2541_; 
v___x_2541_ = lean_apply_2(v_inst_2538_, v_x1_2539_, v_x2_2540_);
return v___x_2541_;
}
}
LEAN_EXPORT lean_object* l_Array_sum___redArg(lean_object* v_inst_2542_, lean_object* v_inst_2543_, lean_object* v_as_2544_){
_start:
{
lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; uint8_t v___x_2548_; 
v___x_2545_ = lean_array_get_size(v_as_2544_);
v___x_2546_ = lean_unsigned_to_nat(0u);
v___x_2547_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2548_ = lean_nat_dec_lt(v___x_2546_, v___x_2545_);
if (v___x_2548_ == 0)
{
lean_dec_ref(v_as_2544_);
lean_dec(v_inst_2542_);
return v_inst_2543_;
}
else
{
lean_object* v___f_2549_; size_t v___x_2550_; size_t v___x_2551_; lean_object* v___x_2552_; 
v___f_2549_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2549_, 0, v_inst_2542_);
v___x_2550_ = lean_usize_of_nat(v___x_2545_);
v___x_2551_ = ((size_t)0ULL);
v___x_2552_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2547_, v___f_2549_, v_as_2544_, v___x_2550_, v___x_2551_, v_inst_2543_);
return v___x_2552_;
}
}
}
LEAN_EXPORT lean_object* l_Array_sum(lean_object* v_00_u03b1_2553_, lean_object* v_inst_2554_, lean_object* v_inst_2555_, lean_object* v_as_2556_){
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
LEAN_EXPORT lean_object* l_Array_prod___redArg(lean_object* v_inst_2565_, lean_object* v_inst_2566_, lean_object* v_as_2567_){
_start:
{
lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; uint8_t v___x_2571_; 
v___x_2568_ = lean_array_get_size(v_as_2567_);
v___x_2569_ = lean_unsigned_to_nat(0u);
v___x_2570_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2571_ = lean_nat_dec_lt(v___x_2569_, v___x_2568_);
if (v___x_2571_ == 0)
{
lean_dec_ref(v_as_2567_);
lean_dec(v_inst_2565_);
return v_inst_2566_;
}
else
{
lean_object* v___f_2572_; size_t v___x_2573_; size_t v___x_2574_; lean_object* v___x_2575_; 
v___f_2572_ = lean_alloc_closure((void*)(l_Array_sum___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2572_, 0, v_inst_2565_);
v___x_2573_ = lean_usize_of_nat(v___x_2568_);
v___x_2574_ = ((size_t)0ULL);
v___x_2575_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2570_, v___f_2572_, v_as_2567_, v___x_2573_, v___x_2574_, v_inst_2566_);
return v___x_2575_;
}
}
}
LEAN_EXPORT lean_object* l_Array_prod(lean_object* v_00_u03b1_2576_, lean_object* v_inst_2577_, lean_object* v_inst_2578_, lean_object* v_as_2579_){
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
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0(lean_object* v_p_2588_, lean_object* v_x1_2589_, lean_object* v_x2_2590_){
_start:
{
lean_object* v___x_2591_; uint8_t v___x_2592_; 
v___x_2591_ = lean_apply_1(v_p_2588_, v_x1_2589_);
v___x_2592_ = lean_unbox(v___x_2591_);
if (v___x_2592_ == 0)
{
lean_inc(v_x2_2590_);
return v_x2_2590_;
}
else
{
lean_object* v___x_2593_; lean_object* v___x_2594_; 
v___x_2593_ = lean_unsigned_to_nat(1u);
v___x_2594_ = lean_nat_add(v_x2_2590_, v___x_2593_);
return v___x_2594_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg___lam__0___boxed(lean_object* v_p_2595_, lean_object* v_x1_2596_, lean_object* v_x2_2597_){
_start:
{
lean_object* v_res_2598_; 
v_res_2598_ = l_Array_countP___redArg___lam__0(v_p_2595_, v_x1_2596_, v_x2_2597_);
lean_dec(v_x2_2597_);
return v_res_2598_;
}
}
LEAN_EXPORT lean_object* l_Array_countP___redArg(lean_object* v_p_2599_, lean_object* v_as_2600_){
_start:
{
lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; uint8_t v___x_2604_; 
v___x_2601_ = lean_unsigned_to_nat(0u);
v___x_2602_ = lean_array_get_size(v_as_2600_);
v___x_2603_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2604_ = lean_nat_dec_lt(v___x_2601_, v___x_2602_);
if (v___x_2604_ == 0)
{
lean_dec_ref(v_as_2600_);
lean_dec_ref(v_p_2599_);
return v___x_2601_;
}
else
{
lean_object* v___f_2605_; size_t v___x_2606_; size_t v___x_2607_; lean_object* v___x_2608_; 
v___f_2605_ = lean_alloc_closure((void*)(l_Array_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2605_, 0, v_p_2599_);
v___x_2606_ = lean_usize_of_nat(v___x_2602_);
v___x_2607_ = ((size_t)0ULL);
v___x_2608_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2603_, v___f_2605_, v_as_2600_, v___x_2606_, v___x_2607_, v___x_2601_);
return v___x_2608_;
}
}
}
LEAN_EXPORT lean_object* l_Array_countP(lean_object* v_00_u03b1_2609_, lean_object* v_p_2610_, lean_object* v_as_2611_){
_start:
{
lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; uint8_t v___x_2615_; 
v___x_2612_ = lean_unsigned_to_nat(0u);
v___x_2613_ = lean_array_get_size(v_as_2611_);
v___x_2614_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2615_ = lean_nat_dec_lt(v___x_2612_, v___x_2613_);
if (v___x_2615_ == 0)
{
lean_dec_ref(v_as_2611_);
lean_dec_ref(v_p_2610_);
return v___x_2612_;
}
else
{
lean_object* v___f_2616_; size_t v___x_2617_; size_t v___x_2618_; lean_object* v___x_2619_; 
v___f_2616_ = lean_alloc_closure((void*)(l_Array_countP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2616_, 0, v_p_2610_);
v___x_2617_ = lean_usize_of_nat(v___x_2613_);
v___x_2618_ = ((size_t)0ULL);
v___x_2619_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2614_, v___f_2616_, v_as_2611_, v___x_2617_, v___x_2618_, v___x_2612_);
return v___x_2619_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0(lean_object* v_inst_2620_, lean_object* v_a_2621_, lean_object* v_x1_2622_, lean_object* v_x2_2623_){
_start:
{
lean_object* v___x_2624_; uint8_t v___x_2625_; 
v___x_2624_ = lean_apply_2(v_inst_2620_, v_x1_2622_, v_a_2621_);
v___x_2625_ = lean_unbox(v___x_2624_);
if (v___x_2625_ == 0)
{
lean_inc(v_x2_2623_);
return v_x2_2623_;
}
else
{
lean_object* v___x_2626_; lean_object* v___x_2627_; 
v___x_2626_ = lean_unsigned_to_nat(1u);
v___x_2627_ = lean_nat_add(v_x2_2623_, v___x_2626_);
return v___x_2627_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg___lam__0___boxed(lean_object* v_inst_2628_, lean_object* v_a_2629_, lean_object* v_x1_2630_, lean_object* v_x2_2631_){
_start:
{
lean_object* v_res_2632_; 
v_res_2632_ = l_Array_count___redArg___lam__0(v_inst_2628_, v_a_2629_, v_x1_2630_, v_x2_2631_);
lean_dec(v_x2_2631_);
return v_res_2632_;
}
}
LEAN_EXPORT lean_object* l_Array_count___redArg(lean_object* v_inst_2633_, lean_object* v_a_2634_, lean_object* v_as_2635_){
_start:
{
lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; uint8_t v___x_2639_; 
v___x_2636_ = lean_unsigned_to_nat(0u);
v___x_2637_ = lean_array_get_size(v_as_2635_);
v___x_2638_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2639_ = lean_nat_dec_lt(v___x_2636_, v___x_2637_);
if (v___x_2639_ == 0)
{
lean_dec_ref(v_as_2635_);
lean_dec(v_a_2634_);
lean_dec_ref(v_inst_2633_);
return v___x_2636_;
}
else
{
lean_object* v___f_2640_; size_t v___x_2641_; size_t v___x_2642_; lean_object* v___x_2643_; 
v___f_2640_ = lean_alloc_closure((void*)(l_Array_count___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2640_, 0, v_inst_2633_);
lean_closure_set(v___f_2640_, 1, v_a_2634_);
v___x_2641_ = lean_usize_of_nat(v___x_2637_);
v___x_2642_ = ((size_t)0ULL);
v___x_2643_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_2638_, v___f_2640_, v_as_2635_, v___x_2641_, v___x_2642_, v___x_2636_);
return v___x_2643_;
}
}
}
LEAN_EXPORT lean_object* l_Array_count(lean_object* v_00_u03b1_2644_, lean_object* v_inst_2645_, lean_object* v_a_2646_, lean_object* v_as_2647_){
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
LEAN_EXPORT lean_object* l_Array_map___redArg___lam__0(lean_object* v_f_2656_, lean_object* v_x_2657_){
_start:
{
lean_object* v___x_2658_; 
v___x_2658_ = lean_apply_1(v_f_2656_, v_x_2657_);
return v___x_2658_;
}
}
LEAN_EXPORT lean_object* l_Array_map___redArg(lean_object* v_f_2659_, lean_object* v_as_2660_){
_start:
{
lean_object* v___f_2661_; lean_object* v___x_2662_; size_t v_sz_2663_; size_t v___x_2664_; lean_object* v___x_2665_; 
v___f_2661_ = lean_alloc_closure((void*)(l_Array_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2661_, 0, v_f_2659_);
v___x_2662_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2663_ = lean_array_size(v_as_2660_);
v___x_2664_ = ((size_t)0ULL);
v___x_2665_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2662_, v___f_2661_, v_sz_2663_, v___x_2664_, v_as_2660_);
return v___x_2665_;
}
}
LEAN_EXPORT lean_object* l_Array_map(lean_object* v_00_u03b1_2666_, lean_object* v_00_u03b2_2667_, lean_object* v_f_2668_, lean_object* v_as_2669_){
_start:
{
lean_object* v___f_2670_; lean_object* v___x_2671_; size_t v_sz_2672_; size_t v___x_2673_; lean_object* v___x_2674_; 
v___f_2670_ = lean_alloc_closure((void*)(l_Array_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2670_, 0, v_f_2668_);
v___x_2671_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2672_ = lean_array_size(v_as_2669_);
v___x_2673_ = ((size_t)0ULL);
v___x_2674_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2671_, v___f_2670_, v_sz_2672_, v___x_2673_, v_as_2669_);
return v___x_2674_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0(lean_object* v___y_2675_, lean_object* v_x_2676_){
_start:
{
lean_inc(v___y_2675_);
return v___y_2675_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__0___boxed(lean_object* v___y_2677_, lean_object* v_x_2678_){
_start:
{
lean_object* v_res_2679_; 
v_res_2679_ = l_Array_instFunctor___lam__0(v___y_2677_, v_x_2678_);
lean_dec(v_x_2678_);
lean_dec(v___y_2677_);
return v_res_2679_;
}
}
LEAN_EXPORT lean_object* l_Array_instFunctor___lam__1(lean_object* v_00_u03b1_2680_, lean_object* v_00_u03b2_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_){
_start:
{
lean_object* v___f_2684_; lean_object* v___x_2685_; size_t v_sz_2686_; size_t v___x_2687_; lean_object* v___x_2688_; 
v___f_2684_ = lean_alloc_closure((void*)(l_Array_instFunctor___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2684_, 0, v___y_2682_);
v___x_2685_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2686_ = lean_array_size(v___y_2683_);
v___x_2687_ = ((size_t)0ULL);
v___x_2688_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___redArg(v___x_2685_, v___f_2684_, v_sz_2686_, v___x_2687_, v___y_2683_);
return v___x_2688_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg___lam__0(lean_object* v_f_2695_, lean_object* v_x1_2696_, lean_object* v_x2_2697_, lean_object* v_x3_2698_){
_start:
{
lean_object* v___x_2699_; 
v___x_2699_ = lean_apply_3(v_f_2695_, v_x1_2696_, v_x2_2697_, lean_box(0));
return v___x_2699_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx___redArg(lean_object* v_as_2700_, lean_object* v_f_2701_){
_start:
{
lean_object* v___f_2702_; lean_object* v___x_2703_; size_t v_sz_2704_; size_t v___x_2705_; lean_object* v___x_2706_; 
v___f_2702_ = lean_alloc_closure((void*)(l_Array_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2702_, 0, v_f_2701_);
v___x_2703_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2704_ = lean_array_size(v_as_2700_);
v___x_2705_ = ((size_t)0ULL);
v___x_2706_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2703_, v___f_2702_, v_sz_2704_, v___x_2705_, v_as_2700_);
return v___x_2706_;
}
}
LEAN_EXPORT lean_object* l_Array_mapFinIdx(lean_object* v_00_u03b1_2707_, lean_object* v_00_u03b2_2708_, lean_object* v_as_2709_, lean_object* v_f_2710_){
_start:
{
lean_object* v___f_2711_; lean_object* v___x_2712_; size_t v_sz_2713_; size_t v___x_2714_; lean_object* v___x_2715_; 
v___f_2711_ = lean_alloc_closure((void*)(l_Array_mapFinIdx___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2711_, 0, v_f_2710_);
v___x_2712_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2713_ = lean_array_size(v_as_2709_);
v___x_2714_ = ((size_t)0ULL);
v___x_2715_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2712_, v___f_2711_, v_sz_2713_, v___x_2714_, v_as_2709_);
return v___x_2715_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdx___redArg(lean_object* v_f_2716_, lean_object* v_as_2717_){
_start:
{
lean_object* v___f_2718_; lean_object* v___x_2719_; size_t v_sz_2720_; size_t v___x_2721_; lean_object* v___x_2722_; 
v___f_2718_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2718_, 0, v_f_2716_);
v___x_2719_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2720_ = lean_array_size(v_as_2717_);
v___x_2721_ = ((size_t)0ULL);
v___x_2722_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2719_, v___f_2718_, v_sz_2720_, v___x_2721_, v_as_2717_);
return v___x_2722_;
}
}
LEAN_EXPORT lean_object* l_Array_mapIdx(lean_object* v_00_u03b1_2723_, lean_object* v_00_u03b2_2724_, lean_object* v_f_2725_, lean_object* v_as_2726_){
_start:
{
lean_object* v___f_2727_; lean_object* v___x_2728_; size_t v_sz_2729_; size_t v___x_2730_; lean_object* v___x_2731_; 
v___f_2727_ = lean_alloc_closure((void*)(l_Array_mapIdxM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2727_, 0, v_f_2725_);
v___x_2728_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v_sz_2729_ = lean_array_size(v_as_2726_);
v___x_2730_ = ((size_t)0ULL);
v___x_2731_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___redArg(v___x_2728_, v___f_2727_, v_sz_2729_, v___x_2730_, v_as_2726_);
return v___x_2731_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(lean_object* v_start_2732_, size_t v_sz_2733_, size_t v_i_2734_, lean_object* v_bs_2735_){
_start:
{
uint8_t v___x_2736_; 
v___x_2736_ = lean_usize_dec_lt(v_i_2734_, v_sz_2733_);
if (v___x_2736_ == 0)
{
return v_bs_2735_;
}
else
{
lean_object* v_v_2737_; lean_object* v___x_2738_; lean_object* v_bs_x27_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; size_t v___x_2743_; size_t v___x_2744_; lean_object* v___x_2745_; 
v_v_2737_ = lean_array_uget(v_bs_2735_, v_i_2734_);
v___x_2738_ = lean_unsigned_to_nat(0u);
v_bs_x27_2739_ = lean_array_uset(v_bs_2735_, v_i_2734_, v___x_2738_);
v___x_2740_ = lean_usize_to_nat(v_i_2734_);
v___x_2741_ = lean_nat_add(v_start_2732_, v___x_2740_);
lean_dec(v___x_2740_);
v___x_2742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2742_, 0, v_v_2737_);
lean_ctor_set(v___x_2742_, 1, v___x_2741_);
v___x_2743_ = ((size_t)1ULL);
v___x_2744_ = lean_usize_add(v_i_2734_, v___x_2743_);
v___x_2745_ = lean_array_uset(v_bs_x27_2739_, v_i_2734_, v___x_2742_);
v_i_2734_ = v___x_2744_;
v_bs_2735_ = v___x_2745_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg___boxed(lean_object* v_start_2747_, lean_object* v_sz_2748_, lean_object* v_i_2749_, lean_object* v_bs_2750_){
_start:
{
size_t v_sz_boxed_2751_; size_t v_i_boxed_2752_; lean_object* v_res_2753_; 
v_sz_boxed_2751_ = lean_unbox_usize(v_sz_2748_);
lean_dec(v_sz_2748_);
v_i_boxed_2752_ = lean_unbox_usize(v_i_2749_);
lean_dec(v_i_2749_);
v_res_2753_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2747_, v_sz_boxed_2751_, v_i_boxed_2752_, v_bs_2750_);
lean_dec(v_start_2747_);
return v_res_2753_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg(lean_object* v_xs_2754_, lean_object* v_start_2755_){
_start:
{
size_t v_sz_2756_; size_t v___x_2757_; lean_object* v___x_2758_; 
v_sz_2756_ = lean_array_size(v_xs_2754_);
v___x_2757_ = ((size_t)0ULL);
v___x_2758_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2755_, v_sz_2756_, v___x_2757_, v_xs_2754_);
return v___x_2758_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___redArg___boxed(lean_object* v_xs_2759_, lean_object* v_start_2760_){
_start:
{
lean_object* v_res_2761_; 
v_res_2761_ = l_Array_zipIdx___redArg(v_xs_2759_, v_start_2760_);
lean_dec(v_start_2760_);
return v_res_2761_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx(lean_object* v_00_u03b1_2762_, lean_object* v_xs_2763_, lean_object* v_start_2764_){
_start:
{
lean_object* v___x_2765_; 
v___x_2765_ = l_Array_zipIdx___redArg(v_xs_2763_, v_start_2764_);
return v___x_2765_;
}
}
LEAN_EXPORT lean_object* l_Array_zipIdx___boxed(lean_object* v_00_u03b1_2766_, lean_object* v_xs_2767_, lean_object* v_start_2768_){
_start:
{
lean_object* v_res_2769_; 
v_res_2769_ = l_Array_zipIdx(v_00_u03b1_2766_, v_xs_2767_, v_start_2768_);
lean_dec(v_start_2768_);
return v_res_2769_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0(lean_object* v_00_u03b1_2770_, lean_object* v_start_2771_, lean_object* v_as_2772_, size_t v_sz_2773_, size_t v_i_2774_, lean_object* v_bs_2775_){
_start:
{
lean_object* v___x_2776_; 
v___x_2776_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___redArg(v_start_2771_, v_sz_2773_, v_i_2774_, v_bs_2775_);
return v___x_2776_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0___boxed(lean_object* v_00_u03b1_2777_, lean_object* v_start_2778_, lean_object* v_as_2779_, lean_object* v_sz_2780_, lean_object* v_i_2781_, lean_object* v_bs_2782_){
_start:
{
size_t v_sz_boxed_2783_; size_t v_i_boxed_2784_; lean_object* v_res_2785_; 
v_sz_boxed_2783_ = lean_unbox_usize(v_sz_2780_);
lean_dec(v_sz_2780_);
v_i_boxed_2784_ = lean_unbox_usize(v_i_2781_);
lean_dec(v_i_2781_);
v_res_2785_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Array_zipIdx_spec__0(v_00_u03b1_2777_, v_start_2778_, v_as_2779_, v_sz_boxed_2783_, v_i_boxed_2784_, v_bs_2782_);
lean_dec_ref(v_as_2779_);
lean_dec(v_start_2778_);
return v_res_2785_;
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0(lean_object* v_p_2786_, lean_object* v___x_2787_, lean_object* v___x_2788_, lean_object* v_a_2789_, lean_object* v_x_2790_, lean_object* v___y_2791_){
_start:
{
lean_object* v___x_2792_; uint8_t v___x_2793_; 
lean_inc(v_a_2789_);
v___x_2792_ = lean_apply_1(v_p_2786_, v_a_2789_);
v___x_2793_ = lean_unbox(v___x_2792_);
if (v___x_2793_ == 0)
{
lean_object* v___x_2794_; 
lean_dec(v_a_2789_);
v___x_2794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2794_, 0, v___x_2787_);
return v___x_2794_;
}
else
{
lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; 
lean_dec_ref(v___x_2787_);
v___x_2795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2795_, 0, v_a_2789_);
v___x_2796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2795_);
v___x_2797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2797_, 0, v___x_2796_);
lean_ctor_set(v___x_2797_, 1, v___x_2788_);
v___x_2798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2798_, 0, v___x_2797_);
return v___x_2798_;
}
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg___lam__0___boxed(lean_object* v_p_2799_, lean_object* v___x_2800_, lean_object* v___x_2801_, lean_object* v_a_2802_, lean_object* v_x_2803_, lean_object* v___y_2804_){
_start:
{
lean_object* v_res_2805_; 
v_res_2805_ = l_Array_find_x3f___redArg___lam__0(v_p_2799_, v___x_2800_, v___x_2801_, v_a_2802_, v_x_2803_, v___y_2804_);
lean_dec_ref(v___y_2804_);
return v_res_2805_;
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f___redArg(lean_object* v_p_2806_, lean_object* v_as_2807_){
_start:
{
lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___f_2812_; size_t v_sz_2813_; size_t v___x_2814_; lean_object* v___x_2815_; lean_object* v_fst_2816_; 
v___x_2808_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2809_ = lean_box(0);
v___x_2810_ = lean_box(0);
v___x_2811_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2812_ = lean_alloc_closure((void*)(l_Array_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2812_, 0, v_p_2806_);
lean_closure_set(v___f_2812_, 1, v___x_2811_);
lean_closure_set(v___f_2812_, 2, v___x_2810_);
v_sz_2813_ = lean_array_size(v_as_2807_);
v___x_2814_ = ((size_t)0ULL);
v___x_2815_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2808_, v_as_2807_, v___f_2812_, v_sz_2813_, v___x_2814_, v___x_2811_);
v_fst_2816_ = lean_ctor_get(v___x_2815_, 0);
lean_inc(v_fst_2816_);
lean_dec(v___x_2815_);
if (!lean_is_scalar(v_fst_2816_))
{
lean_object* v_val_2817_; 
v_val_2817_ = lean_ctor_get(v_fst_2816_, 0);
lean_inc(v_val_2817_);
lean_dec_ref_known(v_fst_2816_, 1);
return v_val_2817_;
}
else
{
return v___x_2809_;
}
}
}
LEAN_EXPORT lean_object* l_Array_find_x3f(lean_object* v_00_u03b1_2818_, lean_object* v_p_2819_, lean_object* v_as_2820_){
_start:
{
lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___f_2825_; size_t v_sz_2826_; size_t v___x_2827_; lean_object* v___x_2828_; lean_object* v_fst_2829_; 
v___x_2821_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2822_ = lean_box(0);
v___x_2823_ = lean_box(0);
v___x_2824_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2825_ = lean_alloc_closure((void*)(l_Array_find_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2825_, 0, v_p_2819_);
lean_closure_set(v___f_2825_, 1, v___x_2824_);
lean_closure_set(v___f_2825_, 2, v___x_2823_);
v_sz_2826_ = lean_array_size(v_as_2820_);
v___x_2827_ = ((size_t)0ULL);
v___x_2828_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2821_, v_as_2820_, v___f_2825_, v_sz_2826_, v___x_2827_, v___x_2824_);
v_fst_2829_ = lean_ctor_get(v___x_2828_, 0);
lean_inc(v_fst_2829_);
lean_dec(v___x_2828_);
if (!lean_is_scalar(v_fst_2829_))
{
lean_object* v_val_2830_; 
v_val_2830_ = lean_ctor_get(v_fst_2829_, 0);
lean_inc(v_val_2830_);
lean_dec_ref_known(v_fst_2829_, 1);
return v_val_2830_;
}
else
{
return v___x_2822_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0(lean_object* v_f_2831_, lean_object* v___x_2832_, lean_object* v___x_2833_, lean_object* v_a_2834_, lean_object* v_x_2835_, lean_object* v___y_2836_){
_start:
{
lean_object* v___x_2837_; 
v___x_2837_ = lean_apply_1(v_f_2831_, v_a_2834_);
if (!lean_is_scalar(v___x_2837_))
{
lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; 
lean_dec_ref(v___x_2832_);
v___x_2839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2839_, 0, v___x_2837_);
v___x_2840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2840_, 0, v___x_2839_);
lean_ctor_set(v___x_2840_, 1, v___x_2833_);
v___x_2841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2841_, 0, v___x_2840_);
return v___x_2841_;
}
else
{
lean_object* v___x_2838_; 
v___x_2838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2838_, 0, v___x_2832_);
return v___x_2838_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg___lam__0___boxed(lean_object* v_f_2842_, lean_object* v___x_2843_, lean_object* v___x_2844_, lean_object* v_a_2845_, lean_object* v_x_2846_, lean_object* v___y_2847_){
_start:
{
lean_object* v_res_2848_; 
v_res_2848_ = l_Array_findSome_x3f___redArg___lam__0(v_f_2842_, v___x_2843_, v___x_2844_, v_a_2845_, v_x_2846_, v___y_2847_);
lean_dec_ref(v___y_2847_);
return v_res_2848_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f___redArg(lean_object* v_f_2849_, lean_object* v_as_2850_){
_start:
{
lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___f_2855_; size_t v_sz_2856_; size_t v___x_2857_; lean_object* v___x_2858_; lean_object* v_fst_2859_; 
v___x_2851_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2852_ = lean_box(0);
v___x_2853_ = lean_box(0);
v___x_2854_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2855_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2855_, 0, v_f_2849_);
lean_closure_set(v___f_2855_, 1, v___x_2854_);
lean_closure_set(v___f_2855_, 2, v___x_2853_);
v_sz_2856_ = lean_array_size(v_as_2850_);
v___x_2857_ = ((size_t)0ULL);
v___x_2858_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2851_, v_as_2850_, v___f_2855_, v_sz_2856_, v___x_2857_, v___x_2854_);
v_fst_2859_ = lean_ctor_get(v___x_2858_, 0);
lean_inc(v_fst_2859_);
lean_dec(v___x_2858_);
if (!lean_is_scalar(v_fst_2859_))
{
lean_object* v_val_2860_; 
v_val_2860_ = lean_ctor_get(v_fst_2859_, 0);
lean_inc(v_val_2860_);
lean_dec_ref_known(v_fst_2859_, 1);
return v_val_2860_;
}
else
{
return v___x_2852_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x3f(lean_object* v_00_u03b1_2861_, lean_object* v_00_u03b2_2862_, lean_object* v_f_2863_, lean_object* v_as_2864_){
_start:
{
lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___f_2869_; size_t v_sz_2870_; size_t v___x_2871_; lean_object* v___x_2872_; lean_object* v_fst_2873_; 
v___x_2865_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2866_ = lean_box(0);
v___x_2867_ = lean_box(0);
v___x_2868_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2869_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2869_, 0, v_f_2863_);
lean_closure_set(v___f_2869_, 1, v___x_2868_);
lean_closure_set(v___f_2869_, 2, v___x_2867_);
v_sz_2870_ = lean_array_size(v_as_2864_);
v___x_2871_ = ((size_t)0ULL);
v___x_2872_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2865_, v_as_2864_, v___f_2869_, v_sz_2870_, v___x_2871_, v___x_2868_);
v_fst_2873_ = lean_ctor_get(v___x_2872_, 0);
lean_inc(v_fst_2873_);
lean_dec(v___x_2872_);
if (!lean_is_scalar(v_fst_2873_))
{
lean_object* v_val_2874_; 
v_val_2874_ = lean_ctor_get(v_fst_2873_, 0);
lean_inc(v_val_2874_);
lean_dec_ref_known(v_fst_2873_, 1);
return v_val_2874_;
}
else
{
return v___x_2866_;
}
}
}
static lean_object* _init_l_Array_findSome_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; 
v___x_2877_ = ((lean_object*)(l_Array_findSome_x21___redArg___closed__1));
v___x_2878_ = lean_unsigned_to_nat(14u);
v___x_2879_ = lean_unsigned_to_nat(1291u);
v___x_2880_ = ((lean_object*)(l_Array_findSome_x21___redArg___closed__0));
v___x_2881_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_2882_ = l_mkPanicMessageWithDecl(v___x_2881_, v___x_2880_, v___x_2879_, v___x_2878_, v___x_2877_);
return v___x_2882_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg(lean_object* v_inst_2883_, lean_object* v_f_2884_, lean_object* v_xs_2885_){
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
if (!lean_is_scalar(v_fst_2896_))
{
lean_object* v_val_2897_; 
v_val_2897_ = lean_ctor_get(v_fst_2896_, 0);
lean_inc(v_val_2897_);
lean_dec_ref_known(v_fst_2896_, 1);
if (!lean_is_scalar(v_val_2897_))
{
lean_object* v_val_2898_; 
v_val_2898_ = lean_ctor_get(v_val_2897_, 0);
lean_inc(v_val_2898_);
lean_dec_ref_known(v_val_2897_, 1);
return v_val_2898_;
}
else
{
goto v___jp_2886_;
}
}
else
{
goto v___jp_2886_;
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
LEAN_EXPORT lean_object* l_Array_findSome_x21___redArg___boxed(lean_object* v_inst_2899_, lean_object* v_f_2900_, lean_object* v_xs_2901_){
_start:
{
lean_object* v_res_2902_; 
v_res_2902_ = l_Array_findSome_x21___redArg(v_inst_2899_, v_f_2900_, v_xs_2901_);
lean_dec(v_inst_2899_);
return v_res_2902_;
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21(lean_object* v_00_u03b1_2903_, lean_object* v_00_u03b2_2904_, lean_object* v_inst_2905_, lean_object* v_f_2906_, lean_object* v_xs_2907_){
_start:
{
lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___f_2914_; size_t v_sz_2915_; size_t v___x_2916_; lean_object* v___x_2917_; lean_object* v_fst_2918_; 
v___x_2911_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2912_ = lean_box(0);
v___x_2913_ = ((lean_object*)(l_Array_findSomeM_x3f___redArg___closed__0));
v___f_2914_ = lean_alloc_closure((void*)(l_Array_findSome_x3f___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2914_, 0, v_f_2906_);
lean_closure_set(v___f_2914_, 1, v___x_2913_);
lean_closure_set(v___f_2914_, 2, v___x_2912_);
v_sz_2915_ = lean_array_size(v_xs_2907_);
v___x_2916_ = ((size_t)0ULL);
v___x_2917_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_2911_, v_xs_2907_, v___f_2914_, v_sz_2915_, v___x_2916_, v___x_2913_);
v_fst_2918_ = lean_ctor_get(v___x_2917_, 0);
lean_inc(v_fst_2918_);
lean_dec(v___x_2917_);
if (!lean_is_scalar(v_fst_2918_))
{
lean_object* v_val_2919_; 
v_val_2919_ = lean_ctor_get(v_fst_2918_, 0);
lean_inc(v_val_2919_);
lean_dec_ref_known(v_fst_2918_, 1);
if (!lean_is_scalar(v_val_2919_))
{
lean_object* v_val_2920_; 
v_val_2920_ = lean_ctor_get(v_val_2919_, 0);
lean_inc(v_val_2920_);
lean_dec_ref_known(v_val_2919_, 1);
return v_val_2920_;
}
else
{
goto v___jp_2908_;
}
}
else
{
goto v___jp_2908_;
}
v___jp_2908_:
{
lean_object* v___x_2909_; lean_object* v___x_2910_; 
v___x_2909_ = lean_obj_once(&l_Array_findSome_x21___redArg___closed__2, &l_Array_findSome_x21___redArg___closed__2_once, _init_l_Array_findSome_x21___redArg___closed__2);
v___x_2910_ = l_panic___redArg(v_inst_2905_, v___x_2909_);
return v___x_2910_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findSome_x21___boxed(lean_object* v_00_u03b1_2921_, lean_object* v_00_u03b2_2922_, lean_object* v_inst_2923_, lean_object* v_f_2924_, lean_object* v_xs_2925_){
_start:
{
lean_object* v_res_2926_; 
v_res_2926_ = l_Array_findSome_x21(v_00_u03b1_2921_, v_00_u03b2_2922_, v_inst_2923_, v_f_2924_, v_xs_2925_);
lean_dec(v_inst_2923_);
return v_res_2926_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg___lam__0(lean_object* v_f_2927_, lean_object* v_x_2928_){
_start:
{
lean_object* v___x_2929_; 
v___x_2929_ = lean_apply_1(v_f_2927_, v_x_2928_);
return v___x_2929_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f___redArg(lean_object* v_f_2930_, lean_object* v_as_2931_){
_start:
{
lean_object* v___f_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; 
v___f_2932_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2932_, 0, v_f_2930_);
v___x_2933_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2934_ = lean_array_get_size(v_as_2931_);
v___x_2935_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2933_, v___f_2932_, v_as_2931_, v___x_2934_);
return v___x_2935_;
}
}
LEAN_EXPORT lean_object* l_Array_findSomeRev_x3f(lean_object* v_00_u03b1_2936_, lean_object* v_00_u03b2_2937_, lean_object* v_f_2938_, lean_object* v_as_2939_){
_start:
{
lean_object* v___f_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; 
v___f_2940_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2940_, 0, v_f_2938_);
v___x_2941_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2942_ = lean_array_get_size(v_as_2939_);
v___x_2943_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2941_, v___f_2940_, v_as_2939_, v___x_2942_);
return v___x_2943_;
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg___lam__0(lean_object* v_p_2944_, lean_object* v_a_2945_){
_start:
{
lean_object* v___x_2946_; uint8_t v___x_2947_; 
lean_inc(v_a_2945_);
v___x_2946_ = lean_apply_1(v_p_2944_, v_a_2945_);
v___x_2947_ = lean_unbox(v___x_2946_);
if (v___x_2947_ == 0)
{
lean_object* v___x_2948_; 
lean_dec(v_a_2945_);
v___x_2948_ = lean_box(0);
return v___x_2948_;
}
else
{
lean_object* v___x_2949_; 
v___x_2949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2949_, 0, v_a_2945_);
return v___x_2949_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f___redArg(lean_object* v_p_2950_, lean_object* v_as_2951_){
_start:
{
lean_object* v___f_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; 
v___f_2952_ = lean_alloc_closure((void*)(l_Array_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2952_, 0, v_p_2950_);
v___x_2953_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2954_ = lean_array_get_size(v_as_2951_);
v___x_2955_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2953_, v___f_2952_, v_as_2951_, v___x_2954_);
return v___x_2955_;
}
}
LEAN_EXPORT lean_object* l_Array_findRev_x3f(lean_object* v_00_u03b1_2956_, lean_object* v_p_2957_, lean_object* v_as_2958_){
_start:
{
lean_object* v___f_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; 
v___f_2959_ = lean_alloc_closure((void*)(l_Array_findRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2959_, 0, v_p_2957_);
v___x_2960_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_2961_ = lean_array_get_size(v_as_2958_);
v___x_2962_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___redArg(v___x_2960_, v___f_2959_, v_as_2958_, v___x_2961_);
return v___x_2962_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg(lean_object* v_p_2963_, lean_object* v_as_2964_, lean_object* v_j_2965_){
_start:
{
lean_object* v___x_2966_; uint8_t v___x_2967_; 
v___x_2966_ = lean_array_get_size(v_as_2964_);
v___x_2967_ = lean_nat_dec_lt(v_j_2965_, v___x_2966_);
if (v___x_2967_ == 0)
{
lean_object* v___x_2968_; 
lean_dec(v_j_2965_);
lean_dec_ref(v_p_2963_);
v___x_2968_ = lean_box(0);
return v___x_2968_;
}
else
{
lean_object* v___x_2969_; lean_object* v___x_2970_; uint8_t v___x_2971_; 
v___x_2969_ = lean_array_fget_borrowed(v_as_2964_, v_j_2965_);
lean_inc_ref(v_p_2963_);
lean_inc(v___x_2969_);
v___x_2970_ = lean_apply_1(v_p_2963_, v___x_2969_);
v___x_2971_ = lean_unbox(v___x_2970_);
if (v___x_2971_ == 0)
{
lean_object* v___x_2972_; lean_object* v___x_2973_; 
v___x_2972_ = lean_unsigned_to_nat(1u);
v___x_2973_ = lean_nat_add(v_j_2965_, v___x_2972_);
lean_dec(v_j_2965_);
v_j_2965_ = v___x_2973_;
goto _start;
}
else
{
lean_object* v___x_2975_; 
lean_dec_ref(v_p_2963_);
v___x_2975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2975_, 0, v_j_2965_);
return v___x_2975_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___redArg___boxed(lean_object* v_p_2976_, lean_object* v_as_2977_, lean_object* v_j_2978_){
_start:
{
lean_object* v_res_2979_; 
v_res_2979_ = l_Array_findIdx_x3f_loop___redArg(v_p_2976_, v_as_2977_, v_j_2978_);
lean_dec_ref(v_as_2977_);
return v_res_2979_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop(lean_object* v_00_u03b1_2980_, lean_object* v_p_2981_, lean_object* v_as_2982_, lean_object* v_j_2983_){
_start:
{
lean_object* v___x_2984_; 
v___x_2984_ = l_Array_findIdx_x3f_loop___redArg(v_p_2981_, v_as_2982_, v_j_2983_);
return v___x_2984_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___boxed(lean_object* v_00_u03b1_2985_, lean_object* v_p_2986_, lean_object* v_as_2987_, lean_object* v_j_2988_){
_start:
{
lean_object* v_res_2989_; 
v_res_2989_ = l_Array_findIdx_x3f_loop(v_00_u03b1_2985_, v_p_2986_, v_as_2987_, v_j_2988_);
lean_dec_ref(v_as_2987_);
return v_res_2989_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg(lean_object* v_p_2990_, lean_object* v_as_2991_){
_start:
{
lean_object* v___x_2992_; lean_object* v___x_2993_; 
v___x_2992_ = lean_unsigned_to_nat(0u);
v___x_2993_ = l_Array_findIdx_x3f_loop___redArg(v_p_2990_, v_as_2991_, v___x_2992_);
return v___x_2993_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___redArg___boxed(lean_object* v_p_2994_, lean_object* v_as_2995_){
_start:
{
lean_object* v_res_2996_; 
v_res_2996_ = l_Array_findIdx_x3f___redArg(v_p_2994_, v_as_2995_);
lean_dec_ref(v_as_2995_);
return v_res_2996_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f(lean_object* v_00_u03b1_2997_, lean_object* v_p_2998_, lean_object* v_as_2999_){
_start:
{
lean_object* v___x_3000_; lean_object* v___x_3001_; 
v___x_3000_ = lean_unsigned_to_nat(0u);
v___x_3001_ = l_Array_findIdx_x3f_loop___redArg(v_p_2998_, v_as_2999_, v___x_3000_);
return v___x_3001_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f___boxed(lean_object* v_00_u03b1_3002_, lean_object* v_p_3003_, lean_object* v_as_3004_){
_start:
{
lean_object* v_res_3005_; 
v_res_3005_ = l_Array_findIdx_x3f(v_00_u03b1_3002_, v_p_3003_, v_as_3004_);
lean_dec_ref(v_as_3004_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(lean_object* v_p_3006_, lean_object* v_as_3007_, lean_object* v_j_3008_){
_start:
{
lean_object* v___x_3009_; uint8_t v___x_3010_; 
v___x_3009_ = lean_array_get_size(v_as_3007_);
v___x_3010_ = lean_nat_dec_lt(v_j_3008_, v___x_3009_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; 
lean_dec(v_j_3008_);
lean_dec_ref(v_p_3006_);
v___x_3011_ = lean_box(0);
return v___x_3011_;
}
else
{
lean_object* v___x_3012_; lean_object* v___x_3013_; uint8_t v___x_3014_; 
v___x_3012_ = lean_array_fget_borrowed(v_as_3007_, v_j_3008_);
lean_inc_ref(v_p_3006_);
lean_inc(v___x_3012_);
v___x_3013_ = lean_apply_1(v_p_3006_, v___x_3012_);
v___x_3014_ = lean_unbox(v___x_3013_);
if (v___x_3014_ == 0)
{
lean_object* v___x_3015_; lean_object* v___x_3016_; 
v___x_3015_ = lean_unsigned_to_nat(1u);
v___x_3016_ = lean_nat_add(v_j_3008_, v___x_3015_);
lean_dec(v_j_3008_);
v_j_3008_ = v___x_3016_;
goto _start;
}
else
{
lean_object* v___x_3018_; 
lean_dec_ref(v_p_3006_);
v___x_3018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3018_, 0, v_j_3008_);
return v___x_3018_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg___boxed(lean_object* v_p_3019_, lean_object* v_as_3020_, lean_object* v_j_3021_){
_start:
{
lean_object* v_res_3022_; 
v_res_3022_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3019_, v_as_3020_, v_j_3021_);
lean_dec_ref(v_as_3020_);
return v_res_3022_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_object* v_00_u03b1_3023_, lean_object* v_p_3024_, lean_object* v_as_3025_, lean_object* v_j_3026_){
_start:
{
lean_object* v___x_3027_; 
v___x_3027_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3024_, v_as_3025_, v_j_3026_);
return v___x_3027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___boxed(lean_object* v_00_u03b1_3028_, lean_object* v_p_3029_, lean_object* v_as_3030_, lean_object* v_j_3031_){
_start:
{
lean_object* v_res_3032_; 
v_res_3032_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(v_00_u03b1_3028_, v_p_3029_, v_as_3030_, v_j_3031_);
lean_dec_ref(v_as_3030_);
return v_res_3032_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg(lean_object* v_p_3033_, lean_object* v_as_3034_){
_start:
{
lean_object* v___x_3035_; lean_object* v___x_3036_; 
v___x_3035_ = lean_unsigned_to_nat(0u);
v___x_3036_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3033_, v_as_3034_, v___x_3035_);
return v___x_3036_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___redArg___boxed(lean_object* v_p_3037_, lean_object* v_as_3038_){
_start:
{
lean_object* v_res_3039_; 
v_res_3039_ = l_Array_findFinIdx_x3f___redArg(v_p_3037_, v_as_3038_);
lean_dec_ref(v_as_3038_);
return v_res_3039_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f(lean_object* v_00_u03b1_3040_, lean_object* v_p_3041_, lean_object* v_as_3042_){
_start:
{
lean_object* v___x_3043_; lean_object* v___x_3044_; 
v___x_3043_ = lean_unsigned_to_nat(0u);
v___x_3044_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_3041_, v_as_3042_, v___x_3043_);
return v___x_3044_;
}
}
LEAN_EXPORT lean_object* l_Array_findFinIdx_x3f___boxed(lean_object* v_00_u03b1_3045_, lean_object* v_p_3046_, lean_object* v_as_3047_){
_start:
{
lean_object* v_res_3048_; 
v_res_3048_ = l_Array_findFinIdx_x3f(v_00_u03b1_3045_, v_p_3046_, v_as_3047_);
lean_dec_ref(v_as_3047_);
return v_res_3048_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___redArg(lean_object* v_p_3049_, lean_object* v_as_3050_){
_start:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; 
v___x_3051_ = lean_unsigned_to_nat(0u);
v___x_3052_ = l_Array_findIdx_x3f_loop___redArg(v_p_3049_, v_as_3050_, v___x_3051_);
if (!lean_is_scalar(v___x_3052_))
{
lean_object* v_val_3054_; 
v_val_3054_ = lean_ctor_get(v___x_3052_, 0);
lean_inc(v_val_3054_);
lean_dec_ref_known(v___x_3052_, 1);
return v_val_3054_;
}
else
{
lean_object* v___x_3053_; 
v___x_3053_ = lean_array_get_size(v_as_3050_);
return v___x_3053_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___redArg___boxed(lean_object* v_p_3055_, lean_object* v_as_3056_){
_start:
{
lean_object* v_res_3057_; 
v_res_3057_ = l_Array_findIdx___redArg(v_p_3055_, v_as_3056_);
lean_dec_ref(v_as_3056_);
return v_res_3057_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx(lean_object* v_00_u03b1_3058_, lean_object* v_p_3059_, lean_object* v_as_3060_){
_start:
{
lean_object* v___x_3061_; lean_object* v___x_3062_; 
v___x_3061_ = lean_unsigned_to_nat(0u);
v___x_3062_ = l_Array_findIdx_x3f_loop___redArg(v_p_3059_, v_as_3060_, v___x_3061_);
if (!lean_is_scalar(v___x_3062_))
{
lean_object* v_val_3064_; 
v_val_3064_ = lean_ctor_get(v___x_3062_, 0);
lean_inc(v_val_3064_);
lean_dec_ref_known(v___x_3062_, 1);
return v_val_3064_;
}
else
{
lean_object* v___x_3063_; 
v___x_3063_ = lean_array_get_size(v_as_3060_);
return v___x_3063_;
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx___boxed(lean_object* v_00_u03b1_3065_, lean_object* v_p_3066_, lean_object* v_as_3067_){
_start:
{
lean_object* v_res_3068_; 
v_res_3068_ = l_Array_findIdx(v_00_u03b1_3065_, v_p_3066_, v_as_3067_);
lean_dec_ref(v_as_3067_);
return v_res_3068_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg(lean_object* v_inst_3069_, lean_object* v_xs_3070_, lean_object* v_v_3071_, lean_object* v_i_3072_){
_start:
{
lean_object* v___x_3073_; uint8_t v___x_3074_; 
v___x_3073_ = lean_array_get_size(v_xs_3070_);
v___x_3074_ = lean_nat_dec_lt(v_i_3072_, v___x_3073_);
if (v___x_3074_ == 0)
{
lean_object* v___x_3075_; 
lean_dec(v_i_3072_);
lean_dec(v_v_3071_);
lean_dec_ref(v_inst_3069_);
v___x_3075_ = lean_box(0);
return v___x_3075_;
}
else
{
lean_object* v___x_3076_; lean_object* v___x_3077_; uint8_t v___x_3078_; 
v___x_3076_ = lean_array_fget_borrowed(v_xs_3070_, v_i_3072_);
lean_inc_ref(v_inst_3069_);
lean_inc(v_v_3071_);
lean_inc(v___x_3076_);
v___x_3077_ = lean_apply_2(v_inst_3069_, v___x_3076_, v_v_3071_);
v___x_3078_ = lean_unbox(v___x_3077_);
if (v___x_3078_ == 0)
{
lean_object* v___x_3079_; lean_object* v___x_3080_; 
v___x_3079_ = lean_unsigned_to_nat(1u);
v___x_3080_ = lean_nat_add(v_i_3072_, v___x_3079_);
lean_dec(v_i_3072_);
v_i_3072_ = v___x_3080_;
goto _start;
}
else
{
lean_object* v___x_3082_; 
lean_dec(v_v_3071_);
lean_dec_ref(v_inst_3069_);
v___x_3082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3082_, 0, v_i_3072_);
return v___x_3082_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___redArg___boxed(lean_object* v_inst_3083_, lean_object* v_xs_3084_, lean_object* v_v_3085_, lean_object* v_i_3086_){
_start:
{
lean_object* v_res_3087_; 
v_res_3087_ = l_Array_idxOfAux___redArg(v_inst_3083_, v_xs_3084_, v_v_3085_, v_i_3086_);
lean_dec_ref(v_xs_3084_);
return v_res_3087_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux(lean_object* v_00_u03b1_3088_, lean_object* v_inst_3089_, lean_object* v_xs_3090_, lean_object* v_v_3091_, lean_object* v_i_3092_){
_start:
{
lean_object* v___x_3093_; 
v___x_3093_ = l_Array_idxOfAux___redArg(v_inst_3089_, v_xs_3090_, v_v_3091_, v_i_3092_);
return v___x_3093_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___boxed(lean_object* v_00_u03b1_3094_, lean_object* v_inst_3095_, lean_object* v_xs_3096_, lean_object* v_v_3097_, lean_object* v_i_3098_){
_start:
{
lean_object* v_res_3099_; 
v_res_3099_ = l_Array_idxOfAux(v_00_u03b1_3094_, v_inst_3095_, v_xs_3096_, v_v_3097_, v_i_3098_);
lean_dec_ref(v_xs_3096_);
return v_res_3099_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg(lean_object* v_inst_3100_, lean_object* v_xs_3101_, lean_object* v_v_3102_){
_start:
{
lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___x_3103_ = lean_unsigned_to_nat(0u);
v___x_3104_ = l_Array_idxOfAux___redArg(v_inst_3100_, v_xs_3101_, v_v_3102_, v___x_3103_);
return v___x_3104_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___redArg___boxed(lean_object* v_inst_3105_, lean_object* v_xs_3106_, lean_object* v_v_3107_){
_start:
{
lean_object* v_res_3108_; 
v_res_3108_ = l_Array_finIdxOf_x3f___redArg(v_inst_3105_, v_xs_3106_, v_v_3107_);
lean_dec_ref(v_xs_3106_);
return v_res_3108_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f(lean_object* v_00_u03b1_3109_, lean_object* v_inst_3110_, lean_object* v_xs_3111_, lean_object* v_v_3112_){
_start:
{
lean_object* v___x_3113_; 
v___x_3113_ = l_Array_finIdxOf_x3f___redArg(v_inst_3110_, v_xs_3111_, v_v_3112_);
return v___x_3113_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___boxed(lean_object* v_00_u03b1_3114_, lean_object* v_inst_3115_, lean_object* v_xs_3116_, lean_object* v_v_3117_){
_start:
{
lean_object* v_res_3118_; 
v_res_3118_ = l_Array_finIdxOf_x3f(v_00_u03b1_3114_, v_inst_3115_, v_xs_3116_, v_v_3117_);
lean_dec_ref(v_xs_3116_);
return v_res_3118_;
}
}
LEAN_EXPORT uint8_t l_Array_idxOf___redArg___lam__0(lean_object* v_inst_3119_, lean_object* v_a_3120_, lean_object* v_x_3121_){
_start:
{
lean_object* v___x_3122_; uint8_t v___x_3123_; 
v___x_3122_ = lean_apply_2(v_inst_3119_, v_x_3121_, v_a_3120_);
v___x_3123_ = lean_unbox(v___x_3122_);
return v___x_3123_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___lam__0___boxed(lean_object* v_inst_3124_, lean_object* v_a_3125_, lean_object* v_x_3126_){
_start:
{
uint8_t v_res_3127_; lean_object* v_r_3128_; 
v_res_3127_ = l_Array_idxOf___redArg___lam__0(v_inst_3124_, v_a_3125_, v_x_3126_);
v_r_3128_ = lean_box(v_res_3127_);
return v_r_3128_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg(lean_object* v_inst_3129_, lean_object* v_a_3130_, lean_object* v_as_3131_){
_start:
{
lean_object* v___f_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; 
v___f_3132_ = lean_alloc_closure((void*)(l_Array_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3132_, 0, v_inst_3129_);
lean_closure_set(v___f_3132_, 1, v_a_3130_);
v___x_3133_ = lean_unsigned_to_nat(0u);
v___x_3134_ = l_Array_findIdx_x3f_loop___redArg(v___f_3132_, v_as_3131_, v___x_3133_);
if (!lean_is_scalar(v___x_3134_))
{
lean_object* v_val_3136_; 
v_val_3136_ = lean_ctor_get(v___x_3134_, 0);
lean_inc(v_val_3136_);
lean_dec_ref_known(v___x_3134_, 1);
return v_val_3136_;
}
else
{
lean_object* v___x_3135_; 
v___x_3135_ = lean_array_get_size(v_as_3131_);
return v___x_3135_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___redArg___boxed(lean_object* v_inst_3137_, lean_object* v_a_3138_, lean_object* v_as_3139_){
_start:
{
lean_object* v_res_3140_; 
v_res_3140_ = l_Array_idxOf___redArg(v_inst_3137_, v_a_3138_, v_as_3139_);
lean_dec_ref(v_as_3139_);
return v_res_3140_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf(lean_object* v_00_u03b1_3141_, lean_object* v_inst_3142_, lean_object* v_a_3143_, lean_object* v_as_3144_){
_start:
{
lean_object* v___x_3145_; 
v___x_3145_ = l_Array_idxOf___redArg(v_inst_3142_, v_a_3143_, v_as_3144_);
return v___x_3145_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf___boxed(lean_object* v_00_u03b1_3146_, lean_object* v_inst_3147_, lean_object* v_a_3148_, lean_object* v_as_3149_){
_start:
{
lean_object* v_res_3150_; 
v_res_3150_ = l_Array_idxOf(v_00_u03b1_3146_, v_inst_3147_, v_a_3148_, v_as_3149_);
lean_dec_ref(v_as_3149_);
return v_res_3150_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg(lean_object* v_inst_3151_, lean_object* v_xs_3152_, lean_object* v_v_3153_){
_start:
{
lean_object* v___x_3154_; 
v___x_3154_ = l_Array_finIdxOf_x3f___redArg(v_inst_3151_, v_xs_3152_, v_v_3153_);
if (!lean_is_scalar(v___x_3154_))
{
lean_object* v_val_3156_; lean_object* v___x_3158_; uint8_t v_isShared_3159_; uint8_t v_isSharedCheck_3163_; 
v_val_3156_ = lean_ctor_get(v___x_3154_, 0);
v_isSharedCheck_3163_ = !lean_is_exclusive(v___x_3154_);
if (v_isSharedCheck_3163_ == 0)
{
v___x_3158_ = v___x_3154_;
v_isShared_3159_ = v_isSharedCheck_3163_;
goto v_resetjp_3157_;
}
else
{
lean_inc(v_val_3156_);
lean_dec(v___x_3154_);
v___x_3158_ = lean_box(0);
v_isShared_3159_ = v_isSharedCheck_3163_;
goto v_resetjp_3157_;
}
v_resetjp_3157_:
{
lean_object* v___x_3161_; 
if (v_isShared_3159_ == 0)
{
v___x_3161_ = v___x_3158_;
goto v_reusejp_3160_;
}
else
{
lean_object* v_reuseFailAlloc_3162_; 
v_reuseFailAlloc_3162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3162_, 0, v_val_3156_);
v___x_3161_ = v_reuseFailAlloc_3162_;
goto v_reusejp_3160_;
}
v_reusejp_3160_:
{
return v___x_3161_;
}
}
}
else
{
lean_object* v___x_3155_; 
v___x_3155_ = lean_box(0);
return v___x_3155_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___redArg___boxed(lean_object* v_inst_3164_, lean_object* v_xs_3165_, lean_object* v_v_3166_){
_start:
{
lean_object* v_res_3167_; 
v_res_3167_ = l_Array_idxOf_x3f___redArg(v_inst_3164_, v_xs_3165_, v_v_3166_);
lean_dec_ref(v_xs_3165_);
return v_res_3167_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f(lean_object* v_00_u03b1_3168_, lean_object* v_inst_3169_, lean_object* v_xs_3170_, lean_object* v_v_3171_){
_start:
{
lean_object* v___x_3172_; 
v___x_3172_ = l_Array_idxOf_x3f___redArg(v_inst_3169_, v_xs_3170_, v_v_3171_);
return v___x_3172_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___boxed(lean_object* v_00_u03b1_3173_, lean_object* v_inst_3174_, lean_object* v_xs_3175_, lean_object* v_v_3176_){
_start:
{
lean_object* v_res_3177_; 
v_res_3177_ = l_Array_idxOf_x3f(v_00_u03b1_3173_, v_inst_3174_, v_xs_3175_, v_v_3176_);
lean_dec_ref(v_xs_3175_);
return v_res_3177_;
}
}
LEAN_EXPORT uint8_t l_Array_any___redArg___lam__0(lean_object* v_p_3178_, lean_object* v_x_3179_){
_start:
{
lean_object* v___x_3180_; uint8_t v___x_3181_; 
v___x_3180_ = lean_apply_1(v_p_3178_, v_x_3179_);
v___x_3181_ = lean_unbox(v___x_3180_);
return v___x_3181_;
}
}
LEAN_EXPORT lean_object* l_Array_any___redArg___lam__0___boxed(lean_object* v_p_3182_, lean_object* v_x_3183_){
_start:
{
uint8_t v_res_3184_; lean_object* v_r_3185_; 
v_res_3184_ = l_Array_any___redArg___lam__0(v_p_3182_, v_x_3183_);
v_r_3185_ = lean_box(v_res_3184_);
return v_r_3185_;
}
}
LEAN_EXPORT uint8_t l_Array_any___redArg(lean_object* v_as_3186_, lean_object* v_p_3187_, lean_object* v_start_3188_, lean_object* v_stop_3189_){
_start:
{
lean_object* v___x_3190_; uint8_t v___x_3191_; 
v___x_3190_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3191_ = lean_nat_dec_lt(v_start_3188_, v_stop_3189_);
if (v___x_3191_ == 0)
{
lean_dec(v_stop_3189_);
lean_dec_ref(v_p_3187_);
lean_dec_ref(v_as_3186_);
return v___x_3191_;
}
else
{
lean_object* v___f_3192_; lean_object* v___y_3194_; lean_object* v___x_3200_; uint8_t v___x_3201_; 
v___f_3192_ = lean_alloc_closure((void*)(l_Array_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3192_, 0, v_p_3187_);
v___x_3200_ = lean_array_get_size(v_as_3186_);
v___x_3201_ = lean_nat_dec_le(v_stop_3189_, v___x_3200_);
if (v___x_3201_ == 0)
{
lean_dec(v_stop_3189_);
v___y_3194_ = v___x_3200_;
goto v___jp_3193_;
}
else
{
v___y_3194_ = v_stop_3189_;
goto v___jp_3193_;
}
v___jp_3193_:
{
uint8_t v___x_3195_; 
v___x_3195_ = lean_nat_dec_lt(v_start_3188_, v___y_3194_);
if (v___x_3195_ == 0)
{
lean_dec(v___y_3194_);
lean_dec_ref(v___f_3192_);
lean_dec_ref(v_as_3186_);
return v___x_3195_;
}
else
{
size_t v___x_3196_; size_t v___x_3197_; lean_object* v___x_3198_; uint8_t v___x_3199_; 
v___x_3196_ = lean_usize_of_nat(v_start_3188_);
v___x_3197_ = lean_usize_of_nat(v___y_3194_);
lean_dec(v___y_3194_);
v___x_3198_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3190_, v___f_3192_, v_as_3186_, v___x_3196_, v___x_3197_);
v___x_3199_ = lean_unbox(v___x_3198_);
lean_dec(v___x_3198_);
return v___x_3199_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_any___redArg___boxed(lean_object* v_as_3202_, lean_object* v_p_3203_, lean_object* v_start_3204_, lean_object* v_stop_3205_){
_start:
{
uint8_t v_res_3206_; lean_object* v_r_3207_; 
v_res_3206_ = l_Array_any___redArg(v_as_3202_, v_p_3203_, v_start_3204_, v_stop_3205_);
lean_dec(v_start_3204_);
v_r_3207_ = lean_box(v_res_3206_);
return v_r_3207_;
}
}
LEAN_EXPORT uint8_t l_Array_any(lean_object* v_00_u03b1_3208_, lean_object* v_as_3209_, lean_object* v_p_3210_, lean_object* v_start_3211_, lean_object* v_stop_3212_){
_start:
{
lean_object* v___x_3213_; uint8_t v___x_3214_; 
v___x_3213_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3214_ = lean_nat_dec_lt(v_start_3211_, v_stop_3212_);
if (v___x_3214_ == 0)
{
lean_dec(v_stop_3212_);
lean_dec_ref(v_p_3210_);
lean_dec_ref(v_as_3209_);
return v___x_3214_;
}
else
{
lean_object* v___f_3215_; lean_object* v___y_3217_; lean_object* v___x_3223_; uint8_t v___x_3224_; 
v___f_3215_ = lean_alloc_closure((void*)(l_Array_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3215_, 0, v_p_3210_);
v___x_3223_ = lean_array_get_size(v_as_3209_);
v___x_3224_ = lean_nat_dec_le(v_stop_3212_, v___x_3223_);
if (v___x_3224_ == 0)
{
lean_dec(v_stop_3212_);
v___y_3217_ = v___x_3223_;
goto v___jp_3216_;
}
else
{
v___y_3217_ = v_stop_3212_;
goto v___jp_3216_;
}
v___jp_3216_:
{
uint8_t v___x_3218_; 
v___x_3218_ = lean_nat_dec_lt(v_start_3211_, v___y_3217_);
if (v___x_3218_ == 0)
{
lean_dec(v___y_3217_);
lean_dec_ref(v___f_3215_);
lean_dec_ref(v_as_3209_);
return v___x_3218_;
}
else
{
size_t v___x_3219_; size_t v___x_3220_; lean_object* v___x_3221_; uint8_t v___x_3222_; 
v___x_3219_ = lean_usize_of_nat(v_start_3211_);
v___x_3220_ = lean_usize_of_nat(v___y_3217_);
lean_dec(v___y_3217_);
v___x_3221_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3213_, v___f_3215_, v_as_3209_, v___x_3219_, v___x_3220_);
v___x_3222_ = lean_unbox(v___x_3221_);
lean_dec(v___x_3221_);
return v___x_3222_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_any___boxed(lean_object* v_00_u03b1_3225_, lean_object* v_as_3226_, lean_object* v_p_3227_, lean_object* v_start_3228_, lean_object* v_stop_3229_){
_start:
{
uint8_t v_res_3230_; lean_object* v_r_3231_; 
v_res_3230_ = l_Array_any(v_00_u03b1_3225_, v_as_3226_, v_p_3227_, v_start_3228_, v_stop_3229_);
lean_dec(v_start_3228_);
v_r_3231_ = lean_box(v_res_3230_);
return v_r_3231_;
}
}
LEAN_EXPORT uint8_t l_Array_all___redArg___lam__0(lean_object* v_p_3232_, uint8_t v___x_3233_, lean_object* v_v_3234_){
_start:
{
lean_object* v___x_3235_; uint8_t v___x_3236_; 
v___x_3235_ = lean_apply_1(v_p_3232_, v_v_3234_);
v___x_3236_ = lean_unbox(v___x_3235_);
if (v___x_3236_ == 0)
{
return v___x_3233_;
}
else
{
uint8_t v___x_3237_; 
v___x_3237_ = 0;
return v___x_3237_;
}
}
}
LEAN_EXPORT lean_object* l_Array_all___redArg___lam__0___boxed(lean_object* v_p_3238_, lean_object* v___x_3239_, lean_object* v_v_3240_){
_start:
{
uint8_t v___x_144__boxed_3241_; uint8_t v_res_3242_; lean_object* v_r_3243_; 
v___x_144__boxed_3241_ = lean_unbox(v___x_3239_);
v_res_3242_ = l_Array_all___redArg___lam__0(v_p_3238_, v___x_144__boxed_3241_, v_v_3240_);
v_r_3243_ = lean_box(v_res_3242_);
return v_r_3243_;
}
}
LEAN_EXPORT uint8_t l_Array_all___redArg(lean_object* v_as_3244_, lean_object* v_p_3245_, lean_object* v_start_3246_, lean_object* v_stop_3247_){
_start:
{
lean_object* v___x_3248_; uint8_t v___x_3249_; 
v___x_3248_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3249_ = lean_nat_dec_lt(v_start_3246_, v_stop_3247_);
if (v___x_3249_ == 0)
{
uint8_t v___x_3250_; 
lean_dec(v_stop_3247_);
lean_dec_ref(v_p_3245_);
lean_dec_ref(v_as_3244_);
v___x_3250_ = 1;
return v___x_3250_;
}
else
{
lean_object* v___x_3251_; lean_object* v___f_3252_; lean_object* v___y_3254_; lean_object* v___x_3261_; uint8_t v___x_3262_; 
v___x_3251_ = lean_box(v___x_3249_);
v___f_3252_ = lean_alloc_closure((void*)(l_Array_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3252_, 0, v_p_3245_);
lean_closure_set(v___f_3252_, 1, v___x_3251_);
v___x_3261_ = lean_array_get_size(v_as_3244_);
v___x_3262_ = lean_nat_dec_le(v_stop_3247_, v___x_3261_);
if (v___x_3262_ == 0)
{
lean_dec(v_stop_3247_);
v___y_3254_ = v___x_3261_;
goto v___jp_3253_;
}
else
{
v___y_3254_ = v_stop_3247_;
goto v___jp_3253_;
}
v___jp_3253_:
{
uint8_t v___x_3255_; 
v___x_3255_ = lean_nat_dec_lt(v_start_3246_, v___y_3254_);
if (v___x_3255_ == 0)
{
lean_dec(v___y_3254_);
lean_dec_ref(v___f_3252_);
lean_dec_ref(v_as_3244_);
return v___x_3249_;
}
else
{
size_t v___x_3256_; size_t v___x_3257_; lean_object* v___x_3258_; uint8_t v___x_3259_; 
v___x_3256_ = lean_usize_of_nat(v_start_3246_);
v___x_3257_ = lean_usize_of_nat(v___y_3254_);
lean_dec(v___y_3254_);
v___x_3258_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3248_, v___f_3252_, v_as_3244_, v___x_3256_, v___x_3257_);
v___x_3259_ = lean_unbox(v___x_3258_);
lean_dec(v___x_3258_);
if (v___x_3259_ == 0)
{
return v___x_3255_;
}
else
{
uint8_t v___x_3260_; 
v___x_3260_ = 0;
return v___x_3260_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_all___redArg___boxed(lean_object* v_as_3263_, lean_object* v_p_3264_, lean_object* v_start_3265_, lean_object* v_stop_3266_){
_start:
{
uint8_t v_res_3267_; lean_object* v_r_3268_; 
v_res_3267_ = l_Array_all___redArg(v_as_3263_, v_p_3264_, v_start_3265_, v_stop_3266_);
lean_dec(v_start_3265_);
v_r_3268_ = lean_box(v_res_3267_);
return v_r_3268_;
}
}
LEAN_EXPORT uint8_t l_Array_all(lean_object* v_00_u03b1_3269_, lean_object* v_as_3270_, lean_object* v_p_3271_, lean_object* v_start_3272_, lean_object* v_stop_3273_){
_start:
{
lean_object* v___x_3274_; uint8_t v___x_3275_; 
v___x_3274_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3275_ = lean_nat_dec_lt(v_start_3272_, v_stop_3273_);
if (v___x_3275_ == 0)
{
uint8_t v___x_3276_; 
lean_dec(v_stop_3273_);
lean_dec_ref(v_p_3271_);
lean_dec_ref(v_as_3270_);
v___x_3276_ = 1;
return v___x_3276_;
}
else
{
lean_object* v___x_3277_; lean_object* v___f_3278_; lean_object* v___y_3280_; lean_object* v___x_3287_; uint8_t v___x_3288_; 
v___x_3277_ = lean_box(v___x_3275_);
v___f_3278_ = lean_alloc_closure((void*)(l_Array_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3278_, 0, v_p_3271_);
lean_closure_set(v___f_3278_, 1, v___x_3277_);
v___x_3287_ = lean_array_get_size(v_as_3270_);
v___x_3288_ = lean_nat_dec_le(v_stop_3273_, v___x_3287_);
if (v___x_3288_ == 0)
{
lean_dec(v_stop_3273_);
v___y_3280_ = v___x_3287_;
goto v___jp_3279_;
}
else
{
v___y_3280_ = v_stop_3273_;
goto v___jp_3279_;
}
v___jp_3279_:
{
uint8_t v___x_3281_; 
v___x_3281_ = lean_nat_dec_lt(v_start_3272_, v___y_3280_);
if (v___x_3281_ == 0)
{
lean_dec(v___y_3280_);
lean_dec_ref(v___f_3278_);
lean_dec_ref(v_as_3270_);
return v___x_3275_;
}
else
{
size_t v___x_3282_; size_t v___x_3283_; lean_object* v___x_3284_; uint8_t v___x_3285_; 
v___x_3282_ = lean_usize_of_nat(v_start_3272_);
v___x_3283_ = lean_usize_of_nat(v___y_3280_);
lean_dec(v___y_3280_);
v___x_3284_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3274_, v___f_3278_, v_as_3270_, v___x_3282_, v___x_3283_);
v___x_3285_ = lean_unbox(v___x_3284_);
lean_dec(v___x_3284_);
if (v___x_3285_ == 0)
{
return v___x_3281_;
}
else
{
uint8_t v___x_3286_; 
v___x_3286_ = 0;
return v___x_3286_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_all___boxed(lean_object* v_00_u03b1_3289_, lean_object* v_as_3290_, lean_object* v_p_3291_, lean_object* v_start_3292_, lean_object* v_stop_3293_){
_start:
{
uint8_t v_res_3294_; lean_object* v_r_3295_; 
v_res_3294_ = l_Array_all(v_00_u03b1_3289_, v_as_3290_, v_p_3291_, v_start_3292_, v_stop_3293_);
lean_dec(v_start_3292_);
v_r_3295_ = lean_box(v_res_3294_);
return v_r_3295_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___redArg___lam__0(lean_object* v_inst_3296_, lean_object* v_a_3297_, lean_object* v_x_3298_){
_start:
{
lean_object* v___x_3299_; uint8_t v___x_3300_; 
v___x_3299_ = lean_apply_2(v_inst_3296_, v_a_3297_, v_x_3298_);
v___x_3300_ = lean_unbox(v___x_3299_);
return v___x_3300_;
}
}
LEAN_EXPORT lean_object* l_Array_contains___redArg___lam__0___boxed(lean_object* v_inst_3301_, lean_object* v_a_3302_, lean_object* v_x_3303_){
_start:
{
uint8_t v_res_3304_; lean_object* v_r_3305_; 
v_res_3304_ = l_Array_contains___redArg___lam__0(v_inst_3301_, v_a_3302_, v_x_3303_);
v_r_3305_ = lean_box(v_res_3304_);
return v_r_3305_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___redArg(lean_object* v_inst_3306_, lean_object* v_as_3307_, lean_object* v_a_3308_){
_start:
{
lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; uint8_t v___x_3312_; 
v___x_3309_ = lean_unsigned_to_nat(0u);
v___x_3310_ = lean_array_get_size(v_as_3307_);
v___x_3311_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3312_ = lean_nat_dec_lt(v___x_3309_, v___x_3310_);
if (v___x_3312_ == 0)
{
lean_dec(v_a_3308_);
lean_dec_ref(v_as_3307_);
lean_dec_ref(v_inst_3306_);
return v___x_3312_;
}
else
{
if (v___x_3312_ == 0)
{
lean_dec(v_a_3308_);
lean_dec_ref(v_as_3307_);
lean_dec_ref(v_inst_3306_);
return v___x_3312_;
}
else
{
lean_object* v___f_3313_; size_t v___x_3314_; size_t v___x_3315_; lean_object* v___x_3316_; uint8_t v___x_3317_; 
v___f_3313_ = lean_alloc_closure((void*)(l_Array_contains___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3313_, 0, v_inst_3306_);
lean_closure_set(v___f_3313_, 1, v_a_3308_);
v___x_3314_ = ((size_t)0ULL);
v___x_3315_ = lean_usize_of_nat(v___x_3310_);
v___x_3316_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___redArg(v___x_3311_, v___f_3313_, v_as_3307_, v___x_3314_, v___x_3315_);
v___x_3317_ = lean_unbox(v___x_3316_);
lean_dec(v___x_3316_);
return v___x_3317_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___redArg___boxed(lean_object* v_inst_3318_, lean_object* v_as_3319_, lean_object* v_a_3320_){
_start:
{
uint8_t v_res_3321_; lean_object* v_r_3322_; 
v_res_3321_ = l_Array_contains___redArg(v_inst_3318_, v_as_3319_, v_a_3320_);
v_r_3322_ = lean_box(v_res_3321_);
return v_r_3322_;
}
}
LEAN_EXPORT uint8_t l_Array_contains(lean_object* v_00_u03b1_3323_, lean_object* v_inst_3324_, lean_object* v_as_3325_, lean_object* v_a_3326_){
_start:
{
uint8_t v___x_3327_; 
v___x_3327_ = l_Array_contains___redArg(v_inst_3324_, v_as_3325_, v_a_3326_);
return v___x_3327_;
}
}
LEAN_EXPORT lean_object* l_Array_contains___boxed(lean_object* v_00_u03b1_3328_, lean_object* v_inst_3329_, lean_object* v_as_3330_, lean_object* v_a_3331_){
_start:
{
uint8_t v_res_3332_; lean_object* v_r_3333_; 
v_res_3332_ = l_Array_contains(v_00_u03b1_3328_, v_inst_3329_, v_as_3330_, v_a_3331_);
v_r_3333_ = lean_box(v_res_3332_);
return v_r_3333_;
}
}
LEAN_EXPORT uint8_t l_Array_elem___redArg(lean_object* v_inst_3334_, lean_object* v_a_3335_, lean_object* v_as_3336_){
_start:
{
uint8_t v___x_3337_; 
v___x_3337_ = l_Array_contains___redArg(v_inst_3334_, v_as_3336_, v_a_3335_);
return v___x_3337_;
}
}
LEAN_EXPORT lean_object* l_Array_elem___redArg___boxed(lean_object* v_inst_3338_, lean_object* v_a_3339_, lean_object* v_as_3340_){
_start:
{
uint8_t v_res_3341_; lean_object* v_r_3342_; 
v_res_3341_ = l_Array_elem___redArg(v_inst_3338_, v_a_3339_, v_as_3340_);
v_r_3342_ = lean_box(v_res_3341_);
return v_r_3342_;
}
}
LEAN_EXPORT uint8_t l_Array_elem(lean_object* v_00_u03b1_3343_, lean_object* v_inst_3344_, lean_object* v_a_3345_, lean_object* v_as_3346_){
_start:
{
uint8_t v___x_3347_; 
v___x_3347_ = l_Array_contains___redArg(v_inst_3344_, v_as_3346_, v_a_3345_);
return v___x_3347_;
}
}
LEAN_EXPORT lean_object* l_Array_elem___boxed(lean_object* v_00_u03b1_3348_, lean_object* v_inst_3349_, lean_object* v_a_3350_, lean_object* v_as_3351_){
_start:
{
uint8_t v_res_3352_; lean_object* v_r_3353_; 
v_res_3352_ = l_Array_elem(v_00_u03b1_3348_, v_inst_3349_, v_a_3350_, v_as_3351_);
v_r_3353_ = lean_box(v_res_3352_);
return v_r_3353_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(lean_object* v_as_3354_, size_t v_i_3355_, size_t v_stop_3356_, lean_object* v_b_3357_){
_start:
{
uint8_t v___x_3358_; 
v___x_3358_ = lean_usize_dec_eq(v_i_3355_, v_stop_3356_);
if (v___x_3358_ == 0)
{
size_t v___x_3359_; size_t v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; 
v___x_3359_ = ((size_t)1ULL);
v___x_3360_ = lean_usize_sub(v_i_3355_, v___x_3359_);
v___x_3361_ = lean_array_uget_borrowed(v_as_3354_, v___x_3360_);
lean_inc(v___x_3361_);
v___x_3362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3362_, 0, v___x_3361_);
lean_ctor_set(v___x_3362_, 1, v_b_3357_);
v_i_3355_ = v___x_3360_;
v_b_3357_ = v___x_3362_;
goto _start;
}
else
{
return v_b_3357_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg___boxed(lean_object* v_as_3364_, lean_object* v_i_3365_, lean_object* v_stop_3366_, lean_object* v_b_3367_){
_start:
{
size_t v_i_boxed_3368_; size_t v_stop_boxed_3369_; lean_object* v_res_3370_; 
v_i_boxed_3368_ = lean_unbox_usize(v_i_3365_);
lean_dec(v_i_3365_);
v_stop_boxed_3369_ = lean_unbox_usize(v_stop_3366_);
lean_dec(v_stop_3366_);
v_res_3370_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3364_, v_i_boxed_3368_, v_stop_boxed_3369_, v_b_3367_);
lean_dec_ref(v_as_3364_);
return v_res_3370_;
}
}
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg(lean_object* v_as_3371_){
_start:
{
lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; uint8_t v___x_3375_; 
v___x_3372_ = lean_box(0);
v___x_3373_ = lean_array_get_size(v_as_3371_);
v___x_3374_ = lean_unsigned_to_nat(0u);
v___x_3375_ = lean_nat_dec_lt(v___x_3374_, v___x_3373_);
if (v___x_3375_ == 0)
{
return v___x_3372_;
}
else
{
size_t v___x_3376_; size_t v___x_3377_; lean_object* v___x_3378_; 
v___x_3376_ = lean_usize_of_nat(v___x_3373_);
v___x_3377_ = ((size_t)0ULL);
v___x_3378_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3371_, v___x_3376_, v___x_3377_, v___x_3372_);
return v___x_3378_;
}
}
}
LEAN_EXPORT lean_object* l_Array_toListImpl___redArg___boxed(lean_object* v_as_3379_){
_start:
{
lean_object* v_res_3380_; 
v_res_3380_ = l_Array_toListImpl___redArg(v_as_3379_);
lean_dec_ref(v_as_3379_);
return v_res_3380_;
}
}
LEAN_EXPORT lean_object* lean_array_to_list_impl(lean_object* v_00_u03b1_3381_, lean_object* v_as_3382_){
_start:
{
lean_object* v___x_3383_; 
v___x_3383_ = l_Array_toListImpl___redArg(v_as_3382_);
lean_dec_ref(v_as_3382_);
return v___x_3383_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0(lean_object* v_00_u03b1_3384_, lean_object* v_as_3385_, size_t v_i_3386_, size_t v_stop_3387_, lean_object* v_b_3388_){
_start:
{
lean_object* v___x_3389_; 
v___x_3389_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___redArg(v_as_3385_, v_i_3386_, v_stop_3387_, v_b_3388_);
return v___x_3389_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0___boxed(lean_object* v_00_u03b1_3390_, lean_object* v_as_3391_, lean_object* v_i_3392_, lean_object* v_stop_3393_, lean_object* v_b_3394_){
_start:
{
size_t v_i_boxed_3395_; size_t v_stop_boxed_3396_; lean_object* v_res_3397_; 
v_i_boxed_3395_ = lean_unbox_usize(v_i_3392_);
lean_dec(v_i_3392_);
v_stop_boxed_3396_ = lean_unbox_usize(v_stop_3393_);
lean_dec(v_stop_3393_);
v_res_3397_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Array_toListImpl_spec__0(v_00_u03b1_3390_, v_as_3391_, v_i_boxed_3395_, v_stop_boxed_3396_, v_b_3394_);
lean_dec_ref(v_as_3391_);
return v_res_3397_;
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg___lam__0(lean_object* v_x1_3398_, lean_object* v_x2_3399_){
_start:
{
lean_object* v___x_3400_; 
v___x_3400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3400_, 0, v_x1_3398_);
lean_ctor_set(v___x_3400_, 1, v_x2_3399_);
return v___x_3400_;
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend___redArg(lean_object* v_as_3402_, lean_object* v_l_3403_){
_start:
{
lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; uint8_t v___x_3407_; 
v___x_3404_ = lean_array_get_size(v_as_3402_);
v___x_3405_ = lean_unsigned_to_nat(0u);
v___x_3406_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3407_ = lean_nat_dec_lt(v___x_3405_, v___x_3404_);
if (v___x_3407_ == 0)
{
lean_dec_ref(v_as_3402_);
return v_l_3403_;
}
else
{
lean_object* v___f_3408_; size_t v___x_3409_; size_t v___x_3410_; lean_object* v___x_3411_; 
v___f_3408_ = ((lean_object*)(l_Array_toListAppend___redArg___closed__0));
v___x_3409_ = lean_usize_of_nat(v___x_3404_);
v___x_3410_ = ((size_t)0ULL);
v___x_3411_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_3406_, v___f_3408_, v_as_3402_, v___x_3409_, v___x_3410_, v_l_3403_);
return v___x_3411_;
}
}
}
LEAN_EXPORT lean_object* l_Array_toListAppend(lean_object* v_00_u03b1_3412_, lean_object* v_as_3413_, lean_object* v_l_3414_){
_start:
{
lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; uint8_t v___x_3418_; 
v___x_3415_ = lean_array_get_size(v_as_3413_);
v___x_3416_ = lean_unsigned_to_nat(0u);
v___x_3417_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3418_ = lean_nat_dec_lt(v___x_3416_, v___x_3415_);
if (v___x_3418_ == 0)
{
lean_dec_ref(v_as_3413_);
return v_l_3414_;
}
else
{
lean_object* v___f_3419_; size_t v___x_3420_; size_t v___x_3421_; lean_object* v___x_3422_; 
v___f_3419_ = ((lean_object*)(l_Array_toListAppend___redArg___closed__0));
v___x_3420_ = lean_usize_of_nat(v___x_3415_);
v___x_3421_ = ((size_t)0ULL);
v___x_3422_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v___x_3417_, v___f_3419_, v_as_3413_, v___x_3420_, v___x_3421_, v_l_3414_);
return v___x_3422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(lean_object* v_as_3423_, size_t v_i_3424_, size_t v_stop_3425_, lean_object* v_b_3426_){
_start:
{
uint8_t v___x_3427_; 
v___x_3427_ = lean_usize_dec_eq(v_i_3424_, v_stop_3425_);
if (v___x_3427_ == 0)
{
lean_object* v___x_3428_; lean_object* v___x_3429_; size_t v___x_3430_; size_t v___x_3431_; 
v___x_3428_ = lean_array_uget_borrowed(v_as_3423_, v_i_3424_);
lean_inc(v___x_3428_);
v___x_3429_ = lean_array_push(v_b_3426_, v___x_3428_);
v___x_3430_ = ((size_t)1ULL);
v___x_3431_ = lean_usize_add(v_i_3424_, v___x_3430_);
v_i_3424_ = v___x_3431_;
v_b_3426_ = v___x_3429_;
goto _start;
}
else
{
return v_b_3426_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg___boxed(lean_object* v_as_3433_, lean_object* v_i_3434_, lean_object* v_stop_3435_, lean_object* v_b_3436_){
_start:
{
size_t v_i_boxed_3437_; size_t v_stop_boxed_3438_; lean_object* v_res_3439_; 
v_i_boxed_3437_ = lean_unbox_usize(v_i_3434_);
lean_dec(v_i_3434_);
v_stop_boxed_3438_ = lean_unbox_usize(v_stop_3435_);
lean_dec(v_stop_3435_);
v_res_3439_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_as_3433_, v_i_boxed_3437_, v_stop_boxed_3438_, v_b_3436_);
lean_dec_ref(v_as_3433_);
return v_res_3439_;
}
}
LEAN_EXPORT lean_object* l_Array_append___redArg(lean_object* v_as_3440_, lean_object* v_bs_3441_){
_start:
{
lean_object* v___x_3442_; lean_object* v___x_3443_; uint8_t v___x_3444_; 
v___x_3442_ = lean_unsigned_to_nat(0u);
v___x_3443_ = lean_array_get_size(v_bs_3441_);
v___x_3444_ = lean_nat_dec_lt(v___x_3442_, v___x_3443_);
if (v___x_3444_ == 0)
{
return v_as_3440_;
}
else
{
size_t v___x_3445_; size_t v___x_3446_; lean_object* v___x_3447_; 
v___x_3445_ = ((size_t)0ULL);
v___x_3446_ = lean_usize_of_nat(v___x_3443_);
v___x_3447_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_bs_3441_, v___x_3445_, v___x_3446_, v_as_3440_);
return v___x_3447_;
}
}
}
LEAN_EXPORT lean_object* l_Array_append___redArg___boxed(lean_object* v_as_3448_, lean_object* v_bs_3449_){
_start:
{
lean_object* v_res_3450_; 
v_res_3450_ = l_Array_append___redArg(v_as_3448_, v_bs_3449_);
lean_dec_ref(v_bs_3449_);
return v_res_3450_;
}
}
LEAN_EXPORT lean_object* l_Array_append(lean_object* v_00_u03b1_3451_, lean_object* v_as_3452_, lean_object* v_bs_3453_){
_start:
{
lean_object* v___x_3454_; 
v___x_3454_ = l_Array_append___redArg(v_as_3452_, v_bs_3453_);
return v___x_3454_;
}
}
LEAN_EXPORT lean_object* l_Array_append___boxed(lean_object* v_00_u03b1_3455_, lean_object* v_as_3456_, lean_object* v_bs_3457_){
_start:
{
lean_object* v_res_3458_; 
v_res_3458_ = l_Array_append(v_00_u03b1_3455_, v_as_3456_, v_bs_3457_);
lean_dec_ref(v_bs_3457_);
return v_res_3458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0(lean_object* v_00_u03b1_3459_, lean_object* v_as_3460_, size_t v_i_3461_, size_t v_stop_3462_, lean_object* v_b_3463_){
_start:
{
lean_object* v___x_3464_; 
v___x_3464_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___redArg(v_as_3460_, v_i_3461_, v_stop_3462_, v_b_3463_);
return v___x_3464_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0___boxed(lean_object* v_00_u03b1_3465_, lean_object* v_as_3466_, lean_object* v_i_3467_, lean_object* v_stop_3468_, lean_object* v_b_3469_){
_start:
{
size_t v_i_boxed_3470_; size_t v_stop_boxed_3471_; lean_object* v_res_3472_; 
v_i_boxed_3470_ = lean_unbox_usize(v_i_3467_);
lean_dec(v_i_3467_);
v_stop_boxed_3471_ = lean_unbox_usize(v_stop_3468_);
lean_dec(v_stop_3468_);
v_res_3472_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_append_spec__0(v_00_u03b1_3465_, v_as_3466_, v_i_boxed_3470_, v_stop_boxed_3471_, v_b_3469_);
lean_dec_ref(v_as_3466_);
return v_res_3472_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend___redArg(){
_start:
{
lean_object* v___x_3475_; 
v___x_3475_ = ((lean_object*)(l_Array_instAppend___redArg___closed__0));
return v___x_3475_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend___redArg___boxed(lean_object* v___dummy_3476_){
_start:
{
lean_object* v_res_3477_; 
v_res_3477_ = l_Array_instAppend___redArg();
return v_res_3477_;
}
}
LEAN_EXPORT lean_object* l_Array_instAppend(lean_object* v_00_u03b1_3478_){
_start:
{
lean_object* v___x_3479_; 
v___x_3479_ = ((lean_object*)(l_Array_instAppend___redArg___closed__0));
return v___x_3479_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object* v_x_3480_, lean_object* v_x_3481_){
_start:
{
if (!lean_is_scalar(v_x_3481_))
{
lean_object* v_head_3482_; lean_object* v_tail_3483_; lean_object* v___x_3484_; 
v_head_3482_ = lean_ctor_get(v_x_3481_, 0);
lean_inc(v_head_3482_);
v_tail_3483_ = lean_ctor_get(v_x_3481_, 1);
lean_inc(v_tail_3483_);
lean_dec_ref_known(v_x_3481_, 2);
v___x_3484_ = lean_array_push(v_x_3480_, v_head_3482_);
v_x_3480_ = v___x_3484_;
v_x_3481_ = v_tail_3483_;
goto _start;
}
else
{
return v_x_3480_;
}
}
}
LEAN_EXPORT lean_object* l_Array_appendList___redArg(lean_object* v_as_3486_, lean_object* v_bs_3487_){
_start:
{
lean_object* v___x_3488_; 
v___x_3488_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_as_3486_, v_bs_3487_);
return v___x_3488_;
}
}
LEAN_EXPORT lean_object* l_Array_appendList(lean_object* v_00_u03b1_3489_, lean_object* v_as_3490_, lean_object* v_bs_3491_){
_start:
{
lean_object* v___x_3492_; 
v___x_3492_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_as_3490_, v_bs_3491_);
return v___x_3492_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Array_appendList_spec__0(lean_object* v_00_u03b1_3493_, lean_object* v_x_3494_, lean_object* v_x_3495_){
_start:
{
lean_object* v___x_3496_; 
v___x_3496_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_x_3494_, v_x_3495_);
return v___x_3496_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg(){
_start:
{
lean_object* v___x_3499_; 
v___x_3499_ = ((lean_object*)(l_Array_instHAppendList___redArg___closed__0));
return v___x_3499_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList___redArg___boxed(lean_object* v___dummy_3500_){
_start:
{
lean_object* v_res_3501_; 
v_res_3501_ = l_Array_instHAppendList___redArg();
return v_res_3501_;
}
}
LEAN_EXPORT lean_object* l_Array_instHAppendList(lean_object* v_00_u03b1_3502_){
_start:
{
lean_object* v___x_3503_; 
v___x_3503_ = ((lean_object*)(l_Array_instHAppendList___redArg___closed__0));
return v___x_3503_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0(lean_object* v_bs_3504_, lean_object* v_toPure_3505_, lean_object* v_____do__lift_3506_){
_start:
{
lean_object* v___x_3507_; lean_object* v___x_3508_; 
v___x_3507_ = l_Array_append___redArg(v_bs_3504_, v_____do__lift_3506_);
v___x_3508_ = lean_apply_2(v_toPure_3505_, lean_box(0), v___x_3507_);
return v___x_3508_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__0___boxed(lean_object* v_bs_3509_, lean_object* v_toPure_3510_, lean_object* v_____do__lift_3511_){
_start:
{
lean_object* v_res_3512_; 
v_res_3512_ = l_Array_flatMapM___redArg___lam__0(v_bs_3509_, v_toPure_3510_, v_____do__lift_3511_);
lean_dec_ref(v_____do__lift_3511_);
return v_res_3512_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg___lam__1(lean_object* v_toPure_3513_, lean_object* v_f_3514_, lean_object* v_toBind_3515_, lean_object* v_bs_3516_, lean_object* v_a_3517_){
_start:
{
lean_object* v___f_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; 
v___f_3518_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3518_, 0, v_bs_3516_);
lean_closure_set(v___f_3518_, 1, v_toPure_3513_);
v___x_3519_ = lean_apply_1(v_f_3514_, v_a_3517_);
v___x_3520_ = lean_apply_4(v_toBind_3515_, lean_box(0), lean_box(0), v___x_3519_, v___f_3518_);
return v___x_3520_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM___redArg(lean_object* v_inst_3521_, lean_object* v_f_3522_, lean_object* v_as_3523_){
_start:
{
lean_object* v_toApplicative_3524_; lean_object* v_toBind_3525_; lean_object* v_toPure_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; uint8_t v___x_3530_; 
v_toApplicative_3524_ = lean_ctor_get(v_inst_3521_, 0);
v_toBind_3525_ = lean_ctor_get(v_inst_3521_, 1);
v_toPure_3526_ = lean_ctor_get(v_toApplicative_3524_, 1);
v___x_3527_ = lean_unsigned_to_nat(0u);
v___x_3528_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3529_ = lean_array_get_size(v_as_3523_);
v___x_3530_ = lean_nat_dec_lt(v___x_3527_, v___x_3529_);
if (v___x_3530_ == 0)
{
lean_object* v___x_3531_; 
lean_inc(v_toPure_3526_);
lean_dec_ref(v_as_3523_);
lean_dec(v_f_3522_);
lean_dec_ref(v_inst_3521_);
v___x_3531_ = lean_apply_2(v_toPure_3526_, lean_box(0), v___x_3528_);
return v___x_3531_;
}
else
{
lean_object* v___f_3532_; size_t v___x_3533_; size_t v___x_3534_; lean_object* v___x_3535_; 
lean_inc(v_toBind_3525_);
lean_inc(v_toPure_3526_);
v___f_3532_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3532_, 0, v_toPure_3526_);
lean_closure_set(v___f_3532_, 1, v_f_3522_);
lean_closure_set(v___f_3532_, 2, v_toBind_3525_);
v___x_3533_ = ((size_t)0ULL);
v___x_3534_ = lean_usize_of_nat(v___x_3529_);
v___x_3535_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3521_, v___f_3532_, v_as_3523_, v___x_3533_, v___x_3534_, v___x_3528_);
return v___x_3535_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMapM(lean_object* v_00_u03b1_3536_, lean_object* v_m_3537_, lean_object* v_00_u03b2_3538_, lean_object* v_inst_3539_, lean_object* v_f_3540_, lean_object* v_as_3541_){
_start:
{
lean_object* v_toApplicative_3542_; lean_object* v_toBind_3543_; lean_object* v_toPure_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; uint8_t v___x_3548_; 
v_toApplicative_3542_ = lean_ctor_get(v_inst_3539_, 0);
v_toBind_3543_ = lean_ctor_get(v_inst_3539_, 1);
v_toPure_3544_ = lean_ctor_get(v_toApplicative_3542_, 1);
v___x_3545_ = lean_unsigned_to_nat(0u);
v___x_3546_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3547_ = lean_array_get_size(v_as_3541_);
v___x_3548_ = lean_nat_dec_lt(v___x_3545_, v___x_3547_);
if (v___x_3548_ == 0)
{
lean_object* v___x_3549_; 
lean_inc(v_toPure_3544_);
lean_dec_ref(v_as_3541_);
lean_dec(v_f_3540_);
lean_dec_ref(v_inst_3539_);
v___x_3549_ = lean_apply_2(v_toPure_3544_, lean_box(0), v___x_3546_);
return v___x_3549_;
}
else
{
lean_object* v___f_3550_; size_t v___x_3551_; size_t v___x_3552_; lean_object* v___x_3553_; 
lean_inc(v_toBind_3543_);
lean_inc(v_toPure_3544_);
v___f_3550_ = lean_alloc_closure((void*)(l_Array_flatMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3550_, 0, v_toPure_3544_);
lean_closure_set(v___f_3550_, 1, v_f_3540_);
lean_closure_set(v___f_3550_, 2, v_toBind_3543_);
v___x_3551_ = ((size_t)0ULL);
v___x_3552_ = lean_usize_of_nat(v___x_3547_);
v___x_3553_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3539_, v___f_3550_, v_as_3541_, v___x_3551_, v___x_3552_, v___x_3546_);
return v___x_3553_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMap___redArg___lam__0(lean_object* v_f_3554_, lean_object* v_x1_3555_, lean_object* v_x2_3556_){
_start:
{
lean_object* v___x_3557_; lean_object* v___x_3558_; 
v___x_3557_ = lean_apply_1(v_f_3554_, v_x2_3556_);
v___x_3558_ = l_Array_append___redArg(v_x1_3555_, v___x_3557_);
lean_dec_ref(v___x_3557_);
return v___x_3558_;
}
}
LEAN_EXPORT lean_object* l_Array_flatMap___redArg(lean_object* v_f_3559_, lean_object* v_as_3560_){
_start:
{
lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; uint8_t v___x_3565_; 
v___x_3561_ = lean_unsigned_to_nat(0u);
v___x_3562_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3563_ = lean_array_get_size(v_as_3560_);
v___x_3564_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3565_ = lean_nat_dec_lt(v___x_3561_, v___x_3563_);
if (v___x_3565_ == 0)
{
lean_dec_ref(v_as_3560_);
lean_dec_ref(v_f_3559_);
return v___x_3562_;
}
else
{
lean_object* v___f_3566_; size_t v___x_3567_; size_t v___x_3568_; lean_object* v___x_3569_; 
v___f_3566_ = lean_alloc_closure((void*)(l_Array_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3566_, 0, v_f_3559_);
v___x_3567_ = ((size_t)0ULL);
v___x_3568_ = lean_usize_of_nat(v___x_3563_);
v___x_3569_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3564_, v___f_3566_, v_as_3560_, v___x_3567_, v___x_3568_, v___x_3562_);
return v___x_3569_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatMap(lean_object* v_00_u03b1_3570_, lean_object* v_00_u03b2_3571_, lean_object* v_f_3572_, lean_object* v_as_3573_){
_start:
{
lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; uint8_t v___x_3578_; 
v___x_3574_ = lean_unsigned_to_nat(0u);
v___x_3575_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3576_ = lean_array_get_size(v_as_3573_);
v___x_3577_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3578_ = lean_nat_dec_lt(v___x_3574_, v___x_3576_);
if (v___x_3578_ == 0)
{
lean_dec_ref(v_as_3573_);
lean_dec_ref(v_f_3572_);
return v___x_3575_;
}
else
{
lean_object* v___f_3579_; size_t v___x_3580_; size_t v___x_3581_; lean_object* v___x_3582_; 
v___f_3579_ = lean_alloc_closure((void*)(l_Array_flatMap___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3579_, 0, v_f_3572_);
v___x_3580_ = ((size_t)0ULL);
v___x_3581_ = lean_usize_of_nat(v___x_3576_);
v___x_3582_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3577_, v___f_3579_, v_as_3573_, v___x_3580_, v___x_3581_, v___x_3575_);
return v___x_3582_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatten___redArg(lean_object* v_xss_3584_){
_start:
{
lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; uint8_t v___x_3589_; 
v___x_3585_ = lean_unsigned_to_nat(0u);
v___x_3586_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3587_ = lean_array_get_size(v_xss_3584_);
v___x_3588_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3589_ = lean_nat_dec_lt(v___x_3585_, v___x_3587_);
if (v___x_3589_ == 0)
{
lean_dec_ref(v_xss_3584_);
return v___x_3586_;
}
else
{
lean_object* v___f_3590_; size_t v___x_3591_; size_t v___x_3592_; lean_object* v___x_3593_; 
v___f_3590_ = ((lean_object*)(l_Array_flatten___redArg___closed__0));
v___x_3591_ = ((size_t)0ULL);
v___x_3592_ = lean_usize_of_nat(v___x_3587_);
v___x_3593_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3588_, v___f_3590_, v_xss_3584_, v___x_3591_, v___x_3592_, v___x_3586_);
return v___x_3593_;
}
}
}
LEAN_EXPORT lean_object* l_Array_flatten(lean_object* v_00_u03b1_3594_, lean_object* v_xss_3595_){
_start:
{
lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; uint8_t v___x_3600_; 
v___x_3596_ = lean_unsigned_to_nat(0u);
v___x_3597_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_3598_ = lean_array_get_size(v_xss_3595_);
v___x_3599_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3600_ = lean_nat_dec_lt(v___x_3596_, v___x_3598_);
if (v___x_3600_ == 0)
{
lean_dec_ref(v_xss_3595_);
return v___x_3597_;
}
else
{
lean_object* v___f_3601_; size_t v___x_3602_; size_t v___x_3603_; lean_object* v___x_3604_; 
v___f_3601_ = ((lean_object*)(l_Array_flatten___redArg___closed__0));
v___x_3602_ = ((size_t)0ULL);
v___x_3603_ = lean_usize_of_nat(v___x_3598_);
v___x_3604_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3599_, v___f_3601_, v_xss_3595_, v___x_3602_, v___x_3603_, v___x_3597_);
return v___x_3604_;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse_loop___redArg(lean_object* v_as_3605_, lean_object* v_i_3606_, lean_object* v_j_3607_){
_start:
{
uint8_t v___x_3608_; 
v___x_3608_ = lean_nat_dec_lt(v_i_3606_, v_j_3607_);
if (v___x_3608_ == 0)
{
lean_dec(v_j_3607_);
lean_dec(v_i_3606_);
return v_as_3605_;
}
else
{
lean_object* v_as_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; 
v_as_3609_ = lean_array_fswap(v_as_3605_, v_i_3606_, v_j_3607_);
v___x_3610_ = lean_unsigned_to_nat(1u);
v___x_3611_ = lean_nat_add(v_i_3606_, v___x_3610_);
lean_dec(v_i_3606_);
v___x_3612_ = lean_nat_sub(v_j_3607_, v___x_3610_);
lean_dec(v_j_3607_);
v_as_3605_ = v_as_3609_;
v_i_3606_ = v___x_3611_;
v_j_3607_ = v___x_3612_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse_loop(lean_object* v_00_u03b1_3614_, lean_object* v_as_3615_, lean_object* v_i_3616_, lean_object* v_j_3617_){
_start:
{
lean_object* v___x_3618_; 
v___x_3618_ = l_Array_reverse_loop___redArg(v_as_3615_, v_i_3616_, v_j_3617_);
return v___x_3618_;
}
}
LEAN_EXPORT lean_object* l_Array_reverse___redArg(lean_object* v_as_3619_){
_start:
{
lean_object* v___x_3620_; lean_object* v___x_3621_; uint8_t v___x_3622_; 
v___x_3620_ = lean_array_get_size(v_as_3619_);
v___x_3621_ = lean_unsigned_to_nat(1u);
v___x_3622_ = lean_nat_dec_le(v___x_3620_, v___x_3621_);
if (v___x_3622_ == 0)
{
lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; 
v___x_3623_ = lean_unsigned_to_nat(0u);
v___x_3624_ = lean_nat_sub(v___x_3620_, v___x_3621_);
v___x_3625_ = l_Array_reverse_loop___redArg(v_as_3619_, v___x_3623_, v___x_3624_);
return v___x_3625_;
}
else
{
return v_as_3619_;
}
}
}
LEAN_EXPORT lean_object* l_Array_reverse(lean_object* v_00_u03b1_3626_, lean_object* v_as_3627_){
_start:
{
lean_object* v___x_3628_; 
v___x_3628_ = l_Array_reverse___redArg(v_as_3627_);
return v___x_3628_;
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg___lam__0(lean_object* v_p_3629_, lean_object* v_x1_3630_, lean_object* v_x2_3631_){
_start:
{
lean_object* v___x_3632_; uint8_t v___x_3633_; 
lean_inc(v_x2_3631_);
v___x_3632_ = lean_apply_1(v_p_3629_, v_x2_3631_);
v___x_3633_ = lean_unbox(v___x_3632_);
if (v___x_3633_ == 0)
{
lean_dec(v_x2_3631_);
return v_x1_3630_;
}
else
{
lean_object* v___x_3634_; 
v___x_3634_ = lean_array_push(v_x1_3630_, v_x2_3631_);
return v___x_3634_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg(lean_object* v_p_3637_, lean_object* v_as_3638_, lean_object* v_start_3639_, lean_object* v_stop_3640_){
_start:
{
lean_object* v___x_3641_; lean_object* v___x_3642_; uint8_t v___x_3643_; 
v___x_3641_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3642_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3643_ = lean_nat_dec_lt(v_start_3639_, v_stop_3640_);
if (v___x_3643_ == 0)
{
lean_dec_ref(v_as_3638_);
lean_dec_ref(v_p_3637_);
return v___x_3641_;
}
else
{
lean_object* v___f_3644_; lean_object* v___x_3645_; uint8_t v___x_3646_; 
v___f_3644_ = lean_alloc_closure((void*)(l_Array_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3644_, 0, v_p_3637_);
v___x_3645_ = lean_array_get_size(v_as_3638_);
v___x_3646_ = lean_nat_dec_le(v_stop_3640_, v___x_3645_);
if (v___x_3646_ == 0)
{
uint8_t v___x_3647_; 
v___x_3647_ = lean_nat_dec_lt(v_start_3639_, v___x_3645_);
if (v___x_3647_ == 0)
{
lean_dec_ref(v___f_3644_);
lean_dec_ref(v_as_3638_);
return v___x_3641_;
}
else
{
size_t v___x_3648_; size_t v___x_3649_; lean_object* v___x_3650_; 
v___x_3648_ = lean_usize_of_nat(v_start_3639_);
v___x_3649_ = lean_usize_of_nat(v___x_3645_);
v___x_3650_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3642_, v___f_3644_, v_as_3638_, v___x_3648_, v___x_3649_, v___x_3641_);
return v___x_3650_;
}
}
else
{
size_t v___x_3651_; size_t v___x_3652_; lean_object* v___x_3653_; 
v___x_3651_ = lean_usize_of_nat(v_start_3639_);
v___x_3652_ = lean_usize_of_nat(v_stop_3640_);
v___x_3653_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3642_, v___f_3644_, v_as_3638_, v___x_3651_, v___x_3652_, v___x_3641_);
return v___x_3653_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___redArg___boxed(lean_object* v_p_3654_, lean_object* v_as_3655_, lean_object* v_start_3656_, lean_object* v_stop_3657_){
_start:
{
lean_object* v_res_3658_; 
v_res_3658_ = l_Array_filter___redArg(v_p_3654_, v_as_3655_, v_start_3656_, v_stop_3657_);
lean_dec(v_stop_3657_);
lean_dec(v_start_3656_);
return v_res_3658_;
}
}
LEAN_EXPORT lean_object* l_Array_filter(lean_object* v_00_u03b1_3659_, lean_object* v_p_3660_, lean_object* v_as_3661_, lean_object* v_start_3662_, lean_object* v_stop_3663_){
_start:
{
lean_object* v___x_3664_; lean_object* v___x_3665_; uint8_t v___x_3666_; 
v___x_3664_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3665_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3666_ = lean_nat_dec_lt(v_start_3662_, v_stop_3663_);
if (v___x_3666_ == 0)
{
lean_dec_ref(v_as_3661_);
lean_dec_ref(v_p_3660_);
return v___x_3664_;
}
else
{
lean_object* v___f_3667_; lean_object* v___x_3668_; uint8_t v___x_3669_; 
v___f_3667_ = lean_alloc_closure((void*)(l_Array_filter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3667_, 0, v_p_3660_);
v___x_3668_ = lean_array_get_size(v_as_3661_);
v___x_3669_ = lean_nat_dec_le(v_stop_3663_, v___x_3668_);
if (v___x_3669_ == 0)
{
uint8_t v___x_3670_; 
v___x_3670_ = lean_nat_dec_lt(v_start_3662_, v___x_3668_);
if (v___x_3670_ == 0)
{
lean_dec_ref(v___f_3667_);
lean_dec_ref(v_as_3661_);
return v___x_3664_;
}
else
{
size_t v___x_3671_; size_t v___x_3672_; lean_object* v___x_3673_; 
v___x_3671_ = lean_usize_of_nat(v_start_3662_);
v___x_3672_ = lean_usize_of_nat(v___x_3668_);
v___x_3673_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3665_, v___f_3667_, v_as_3661_, v___x_3671_, v___x_3672_, v___x_3664_);
return v___x_3673_;
}
}
else
{
size_t v___x_3674_; size_t v___x_3675_; lean_object* v___x_3676_; 
v___x_3674_ = lean_usize_of_nat(v_start_3662_);
v___x_3675_ = lean_usize_of_nat(v_stop_3663_);
v___x_3676_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3665_, v___f_3667_, v_as_3661_, v___x_3674_, v___x_3675_, v___x_3664_);
return v___x_3676_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filter___boxed(lean_object* v_00_u03b1_3677_, lean_object* v_p_3678_, lean_object* v_as_3679_, lean_object* v_start_3680_, lean_object* v_stop_3681_){
_start:
{
lean_object* v_res_3682_; 
v_res_3682_ = l_Array_filter(v_00_u03b1_3677_, v_p_3678_, v_as_3679_, v_start_3680_, v_stop_3681_);
lean_dec(v_stop_3681_);
lean_dec(v_start_3680_);
return v_res_3682_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0(lean_object* v_toPure_3683_, lean_object* v_acc_3684_, lean_object* v_a_3685_, uint8_t v_____do__lift_3686_){
_start:
{
if (v_____do__lift_3686_ == 0)
{
lean_object* v___x_3687_; 
lean_dec(v_a_3685_);
v___x_3687_ = lean_apply_2(v_toPure_3683_, lean_box(0), v_acc_3684_);
return v___x_3687_;
}
else
{
lean_object* v___x_3688_; lean_object* v___x_3689_; 
v___x_3688_ = lean_array_push(v_acc_3684_, v_a_3685_);
v___x_3689_ = lean_apply_2(v_toPure_3683_, lean_box(0), v___x_3688_);
return v___x_3689_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__0___boxed(lean_object* v_toPure_3690_, lean_object* v_acc_3691_, lean_object* v_a_3692_, lean_object* v_____do__lift_3693_){
_start:
{
uint8_t v_____do__lift_91__boxed_3694_; lean_object* v_res_3695_; 
v_____do__lift_91__boxed_3694_ = lean_unbox(v_____do__lift_3693_);
v_res_3695_ = l_Array_filterM___redArg___lam__0(v_toPure_3690_, v_acc_3691_, v_a_3692_, v_____do__lift_91__boxed_3694_);
return v_res_3695_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___lam__1(lean_object* v_toPure_3696_, lean_object* v_p_3697_, lean_object* v_toBind_3698_, lean_object* v_acc_3699_, lean_object* v_a_3700_){
_start:
{
lean_object* v___f_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; 
lean_inc(v_a_3700_);
v___f_3701_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3701_, 0, v_toPure_3696_);
lean_closure_set(v___f_3701_, 1, v_acc_3699_);
lean_closure_set(v___f_3701_, 2, v_a_3700_);
v___x_3702_ = lean_apply_1(v_p_3697_, v_a_3700_);
v___x_3703_ = lean_apply_4(v_toBind_3698_, lean_box(0), lean_box(0), v___x_3702_, v___f_3701_);
return v___x_3703_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg(lean_object* v_inst_3704_, lean_object* v_p_3705_, lean_object* v_as_3706_, lean_object* v_start_3707_, lean_object* v_stop_3708_){
_start:
{
lean_object* v_toApplicative_3709_; lean_object* v_toBind_3710_; lean_object* v_toPure_3711_; lean_object* v___x_3712_; uint8_t v___x_3713_; 
v_toApplicative_3709_ = lean_ctor_get(v_inst_3704_, 0);
v_toBind_3710_ = lean_ctor_get(v_inst_3704_, 1);
v_toPure_3711_ = lean_ctor_get(v_toApplicative_3709_, 1);
v___x_3712_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3713_ = lean_nat_dec_lt(v_start_3707_, v_stop_3708_);
if (v___x_3713_ == 0)
{
lean_object* v___x_3714_; 
lean_inc(v_toPure_3711_);
lean_dec_ref(v_as_3706_);
lean_dec(v_p_3705_);
lean_dec_ref(v_inst_3704_);
v___x_3714_ = lean_apply_2(v_toPure_3711_, lean_box(0), v___x_3712_);
return v___x_3714_;
}
else
{
lean_object* v___f_3715_; lean_object* v___x_3716_; uint8_t v___x_3717_; 
lean_inc(v_toBind_3710_);
lean_inc(v_toPure_3711_);
v___f_3715_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3715_, 0, v_toPure_3711_);
lean_closure_set(v___f_3715_, 1, v_p_3705_);
lean_closure_set(v___f_3715_, 2, v_toBind_3710_);
v___x_3716_ = lean_array_get_size(v_as_3706_);
v___x_3717_ = lean_nat_dec_le(v_stop_3708_, v___x_3716_);
if (v___x_3717_ == 0)
{
uint8_t v___x_3718_; 
v___x_3718_ = lean_nat_dec_lt(v_start_3707_, v___x_3716_);
if (v___x_3718_ == 0)
{
lean_object* v___x_3719_; 
lean_inc(v_toPure_3711_);
lean_dec_ref(v___f_3715_);
lean_dec_ref(v_as_3706_);
lean_dec_ref(v_inst_3704_);
v___x_3719_ = lean_apply_2(v_toPure_3711_, lean_box(0), v___x_3712_);
return v___x_3719_;
}
else
{
size_t v___x_3720_; size_t v___x_3721_; lean_object* v___x_3722_; 
v___x_3720_ = lean_usize_of_nat(v_start_3707_);
v___x_3721_ = lean_usize_of_nat(v___x_3716_);
v___x_3722_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3704_, v___f_3715_, v_as_3706_, v___x_3720_, v___x_3721_, v___x_3712_);
return v___x_3722_;
}
}
else
{
size_t v___x_3723_; size_t v___x_3724_; lean_object* v___x_3725_; 
v___x_3723_ = lean_usize_of_nat(v_start_3707_);
v___x_3724_ = lean_usize_of_nat(v_stop_3708_);
v___x_3725_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3704_, v___f_3715_, v_as_3706_, v___x_3723_, v___x_3724_, v___x_3712_);
return v___x_3725_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___redArg___boxed(lean_object* v_inst_3726_, lean_object* v_p_3727_, lean_object* v_as_3728_, lean_object* v_start_3729_, lean_object* v_stop_3730_){
_start:
{
lean_object* v_res_3731_; 
v_res_3731_ = l_Array_filterM___redArg(v_inst_3726_, v_p_3727_, v_as_3728_, v_start_3729_, v_stop_3730_);
lean_dec(v_stop_3730_);
lean_dec(v_start_3729_);
return v_res_3731_;
}
}
LEAN_EXPORT lean_object* l_Array_filterM(lean_object* v_m_3732_, lean_object* v_00_u03b1_3733_, lean_object* v_inst_3734_, lean_object* v_p_3735_, lean_object* v_as_3736_, lean_object* v_start_3737_, lean_object* v_stop_3738_){
_start:
{
lean_object* v_toApplicative_3739_; lean_object* v_toBind_3740_; lean_object* v_toPure_3741_; lean_object* v___x_3742_; uint8_t v___x_3743_; 
v_toApplicative_3739_ = lean_ctor_get(v_inst_3734_, 0);
v_toBind_3740_ = lean_ctor_get(v_inst_3734_, 1);
v_toPure_3741_ = lean_ctor_get(v_toApplicative_3739_, 1);
v___x_3742_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3743_ = lean_nat_dec_lt(v_start_3737_, v_stop_3738_);
if (v___x_3743_ == 0)
{
lean_object* v___x_3744_; 
lean_inc(v_toPure_3741_);
lean_dec_ref(v_as_3736_);
lean_dec(v_p_3735_);
lean_dec_ref(v_inst_3734_);
v___x_3744_ = lean_apply_2(v_toPure_3741_, lean_box(0), v___x_3742_);
return v___x_3744_;
}
else
{
lean_object* v___f_3745_; lean_object* v___x_3746_; uint8_t v___x_3747_; 
lean_inc(v_toBind_3740_);
lean_inc(v_toPure_3741_);
v___f_3745_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3745_, 0, v_toPure_3741_);
lean_closure_set(v___f_3745_, 1, v_p_3735_);
lean_closure_set(v___f_3745_, 2, v_toBind_3740_);
v___x_3746_ = lean_array_get_size(v_as_3736_);
v___x_3747_ = lean_nat_dec_le(v_stop_3738_, v___x_3746_);
if (v___x_3747_ == 0)
{
uint8_t v___x_3748_; 
v___x_3748_ = lean_nat_dec_lt(v_start_3737_, v___x_3746_);
if (v___x_3748_ == 0)
{
lean_object* v___x_3749_; 
lean_inc(v_toPure_3741_);
lean_dec_ref(v___f_3745_);
lean_dec_ref(v_as_3736_);
lean_dec_ref(v_inst_3734_);
v___x_3749_ = lean_apply_2(v_toPure_3741_, lean_box(0), v___x_3742_);
return v___x_3749_;
}
else
{
size_t v___x_3750_; size_t v___x_3751_; lean_object* v___x_3752_; 
v___x_3750_ = lean_usize_of_nat(v_start_3737_);
v___x_3751_ = lean_usize_of_nat(v___x_3746_);
v___x_3752_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3734_, v___f_3745_, v_as_3736_, v___x_3750_, v___x_3751_, v___x_3742_);
return v___x_3752_;
}
}
else
{
size_t v___x_3753_; size_t v___x_3754_; lean_object* v___x_3755_; 
v___x_3753_ = lean_usize_of_nat(v_start_3737_);
v___x_3754_ = lean_usize_of_nat(v_stop_3738_);
v___x_3755_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3734_, v___f_3745_, v_as_3736_, v___x_3753_, v___x_3754_, v___x_3742_);
return v___x_3755_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterM___boxed(lean_object* v_m_3756_, lean_object* v_00_u03b1_3757_, lean_object* v_inst_3758_, lean_object* v_p_3759_, lean_object* v_as_3760_, lean_object* v_start_3761_, lean_object* v_stop_3762_){
_start:
{
lean_object* v_res_3763_; 
v_res_3763_ = l_Array_filterM(v_m_3756_, v_00_u03b1_3757_, v_inst_3758_, v_p_3759_, v_as_3760_, v_start_3761_, v_stop_3762_);
lean_dec(v_stop_3762_);
lean_dec(v_start_3761_);
return v_res_3763_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___lam__1(lean_object* v_toPure_3764_, lean_object* v_p_3765_, lean_object* v_toBind_3766_, lean_object* v_a_3767_, lean_object* v_acc_3768_){
_start:
{
lean_object* v___f_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; 
lean_inc(v_a_3767_);
v___f_3769_ = lean_alloc_closure((void*)(l_Array_filterM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3769_, 0, v_toPure_3764_);
lean_closure_set(v___f_3769_, 1, v_acc_3768_);
lean_closure_set(v___f_3769_, 2, v_a_3767_);
v___x_3770_ = lean_apply_1(v_p_3765_, v_a_3767_);
v___x_3771_ = lean_apply_4(v_toBind_3766_, lean_box(0), lean_box(0), v___x_3770_, v___f_3769_);
return v___x_3771_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg(lean_object* v_inst_3773_, lean_object* v_p_3774_, lean_object* v_as_3775_, lean_object* v_start_3776_, lean_object* v_stop_3777_){
_start:
{
lean_object* v_toApplicative_3778_; lean_object* v_toFunctor_3779_; lean_object* v_toBind_3780_; lean_object* v_toPure_3781_; lean_object* v_map_3782_; lean_object* v___f_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; uint8_t v___x_3787_; 
v_toApplicative_3778_ = lean_ctor_get(v_inst_3773_, 0);
v_toFunctor_3779_ = lean_ctor_get(v_toApplicative_3778_, 0);
v_toBind_3780_ = lean_ctor_get(v_inst_3773_, 1);
v_toPure_3781_ = lean_ctor_get(v_toApplicative_3778_, 1);
v_map_3782_ = lean_ctor_get(v_toFunctor_3779_, 0);
lean_inc(v_map_3782_);
lean_inc(v_toBind_3780_);
lean_inc(v_toPure_3781_);
v___f_3783_ = lean_alloc_closure((void*)(l_Array_filterRevM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3783_, 0, v_toPure_3781_);
lean_closure_set(v___f_3783_, 1, v_p_3774_);
lean_closure_set(v___f_3783_, 2, v_toBind_3780_);
v___x_3784_ = ((lean_object*)(l_Array_filterRevM___redArg___closed__0));
v___x_3785_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3786_ = lean_array_get_size(v_as_3775_);
v___x_3787_ = lean_nat_dec_le(v_start_3776_, v___x_3786_);
if (v___x_3787_ == 0)
{
uint8_t v___x_3788_; 
v___x_3788_ = lean_nat_dec_lt(v_stop_3777_, v___x_3786_);
if (v___x_3788_ == 0)
{
lean_object* v___x_3789_; lean_object* v___x_3790_; 
lean_inc(v_toPure_3781_);
lean_dec_ref(v___f_3783_);
lean_dec_ref(v_as_3775_);
lean_dec_ref(v_inst_3773_);
v___x_3789_ = lean_apply_2(v_toPure_3781_, lean_box(0), v___x_3785_);
v___x_3790_ = lean_apply_4(v_map_3782_, lean_box(0), lean_box(0), v___x_3784_, v___x_3789_);
return v___x_3790_;
}
else
{
size_t v___x_3791_; size_t v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; 
v___x_3791_ = lean_usize_of_nat(v___x_3786_);
v___x_3792_ = lean_usize_of_nat(v_stop_3777_);
v___x_3793_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3773_, v___f_3783_, v_as_3775_, v___x_3791_, v___x_3792_, v___x_3785_);
v___x_3794_ = lean_apply_4(v_map_3782_, lean_box(0), lean_box(0), v___x_3784_, v___x_3793_);
return v___x_3794_;
}
}
else
{
uint8_t v___x_3795_; 
v___x_3795_ = lean_nat_dec_lt(v_stop_3777_, v_start_3776_);
if (v___x_3795_ == 0)
{
lean_object* v___x_3796_; lean_object* v___x_3797_; 
lean_inc(v_toPure_3781_);
lean_dec_ref(v___f_3783_);
lean_dec_ref(v_as_3775_);
lean_dec_ref(v_inst_3773_);
v___x_3796_ = lean_apply_2(v_toPure_3781_, lean_box(0), v___x_3785_);
v___x_3797_ = lean_apply_4(v_map_3782_, lean_box(0), lean_box(0), v___x_3784_, v___x_3796_);
return v___x_3797_;
}
else
{
size_t v___x_3798_; size_t v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; 
v___x_3798_ = lean_usize_of_nat(v_start_3776_);
v___x_3799_ = lean_usize_of_nat(v_stop_3777_);
v___x_3800_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3773_, v___f_3783_, v_as_3775_, v___x_3798_, v___x_3799_, v___x_3785_);
v___x_3801_ = lean_apply_4(v_map_3782_, lean_box(0), lean_box(0), v___x_3784_, v___x_3800_);
return v___x_3801_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___redArg___boxed(lean_object* v_inst_3802_, lean_object* v_p_3803_, lean_object* v_as_3804_, lean_object* v_start_3805_, lean_object* v_stop_3806_){
_start:
{
lean_object* v_res_3807_; 
v_res_3807_ = l_Array_filterRevM___redArg(v_inst_3802_, v_p_3803_, v_as_3804_, v_start_3805_, v_stop_3806_);
lean_dec(v_stop_3806_);
lean_dec(v_start_3805_);
return v_res_3807_;
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM(lean_object* v_m_3808_, lean_object* v_00_u03b1_3809_, lean_object* v_inst_3810_, lean_object* v_p_3811_, lean_object* v_as_3812_, lean_object* v_start_3813_, lean_object* v_stop_3814_){
_start:
{
lean_object* v_toApplicative_3815_; lean_object* v_toFunctor_3816_; lean_object* v_toBind_3817_; lean_object* v_toPure_3818_; lean_object* v_map_3819_; lean_object* v___f_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; uint8_t v___x_3824_; 
v_toApplicative_3815_ = lean_ctor_get(v_inst_3810_, 0);
v_toFunctor_3816_ = lean_ctor_get(v_toApplicative_3815_, 0);
v_toBind_3817_ = lean_ctor_get(v_inst_3810_, 1);
v_toPure_3818_ = lean_ctor_get(v_toApplicative_3815_, 1);
v_map_3819_ = lean_ctor_get(v_toFunctor_3816_, 0);
lean_inc(v_map_3819_);
lean_inc(v_toBind_3817_);
lean_inc(v_toPure_3818_);
v___f_3820_ = lean_alloc_closure((void*)(l_Array_filterRevM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3820_, 0, v_toPure_3818_);
lean_closure_set(v___f_3820_, 1, v_p_3811_);
lean_closure_set(v___f_3820_, 2, v_toBind_3817_);
v___x_3821_ = ((lean_object*)(l_Array_filterRevM___redArg___closed__0));
v___x_3822_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3823_ = lean_array_get_size(v_as_3812_);
v___x_3824_ = lean_nat_dec_le(v_start_3813_, v___x_3823_);
if (v___x_3824_ == 0)
{
uint8_t v___x_3825_; 
v___x_3825_ = lean_nat_dec_lt(v_stop_3814_, v___x_3823_);
if (v___x_3825_ == 0)
{
lean_object* v___x_3826_; lean_object* v___x_3827_; 
lean_inc(v_toPure_3818_);
lean_dec_ref(v___f_3820_);
lean_dec_ref(v_as_3812_);
lean_dec_ref(v_inst_3810_);
v___x_3826_ = lean_apply_2(v_toPure_3818_, lean_box(0), v___x_3822_);
v___x_3827_ = lean_apply_4(v_map_3819_, lean_box(0), lean_box(0), v___x_3821_, v___x_3826_);
return v___x_3827_;
}
else
{
size_t v___x_3828_; size_t v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; 
v___x_3828_ = lean_usize_of_nat(v___x_3823_);
v___x_3829_ = lean_usize_of_nat(v_stop_3814_);
v___x_3830_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3810_, v___f_3820_, v_as_3812_, v___x_3828_, v___x_3829_, v___x_3822_);
v___x_3831_ = lean_apply_4(v_map_3819_, lean_box(0), lean_box(0), v___x_3821_, v___x_3830_);
return v___x_3831_;
}
}
else
{
uint8_t v___x_3832_; 
v___x_3832_ = lean_nat_dec_lt(v_stop_3814_, v_start_3813_);
if (v___x_3832_ == 0)
{
lean_object* v___x_3833_; lean_object* v___x_3834_; 
lean_inc(v_toPure_3818_);
lean_dec_ref(v___f_3820_);
lean_dec_ref(v_as_3812_);
lean_dec_ref(v_inst_3810_);
v___x_3833_ = lean_apply_2(v_toPure_3818_, lean_box(0), v___x_3822_);
v___x_3834_ = lean_apply_4(v_map_3819_, lean_box(0), lean_box(0), v___x_3821_, v___x_3833_);
return v___x_3834_;
}
else
{
size_t v___x_3835_; size_t v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; 
v___x_3835_ = lean_usize_of_nat(v_start_3813_);
v___x_3836_ = lean_usize_of_nat(v_stop_3814_);
v___x_3837_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___redArg(v_inst_3810_, v___f_3820_, v_as_3812_, v___x_3835_, v___x_3836_, v___x_3822_);
v___x_3838_ = lean_apply_4(v_map_3819_, lean_box(0), lean_box(0), v___x_3821_, v___x_3837_);
return v___x_3838_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterRevM___boxed(lean_object* v_m_3839_, lean_object* v_00_u03b1_3840_, lean_object* v_inst_3841_, lean_object* v_p_3842_, lean_object* v_as_3843_, lean_object* v_start_3844_, lean_object* v_stop_3845_){
_start:
{
lean_object* v_res_3846_; 
v_res_3846_ = l_Array_filterRevM(v_m_3839_, v_00_u03b1_3840_, v_inst_3841_, v_p_3842_, v_as_3843_, v_start_3844_, v_stop_3845_);
lean_dec(v_stop_3845_);
lean_dec(v_start_3844_);
return v_res_3846_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__0(lean_object* v_toPure_3847_, lean_object* v_bs_3848_, lean_object* v_____do__lift_3849_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3849_))
{
lean_object* v_val_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; 
v_val_3851_ = lean_ctor_get(v_____do__lift_3849_, 0);
lean_inc(v_val_3851_);
lean_dec_ref_known(v_____do__lift_3849_, 1);
v___x_3852_ = lean_array_push(v_bs_3848_, v_val_3851_);
v___x_3853_ = lean_apply_2(v_toPure_3847_, lean_box(0), v___x_3852_);
return v___x_3853_;
}
else
{
lean_object* v___x_3850_; 
v___x_3850_ = lean_apply_2(v_toPure_3847_, lean_box(0), v_bs_3848_);
return v___x_3850_;
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___lam__1(lean_object* v_toPure_3854_, lean_object* v_f_3855_, lean_object* v_toBind_3856_, lean_object* v_bs_3857_, lean_object* v_a_3858_){
_start:
{
lean_object* v___f_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; 
v___f_3859_ = lean_alloc_closure((void*)(l_Array_filterMapM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3859_, 0, v_toPure_3854_);
lean_closure_set(v___f_3859_, 1, v_bs_3857_);
v___x_3860_ = lean_apply_1(v_f_3855_, v_a_3858_);
v___x_3861_ = lean_apply_4(v_toBind_3856_, lean_box(0), lean_box(0), v___x_3860_, v___f_3859_);
return v___x_3861_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg(lean_object* v_inst_3862_, lean_object* v_f_3863_, lean_object* v_as_3864_, lean_object* v_start_3865_, lean_object* v_stop_3866_){
_start:
{
lean_object* v_toApplicative_3867_; lean_object* v_toBind_3868_; lean_object* v_toPure_3869_; lean_object* v___x_3870_; uint8_t v___x_3871_; 
v_toApplicative_3867_ = lean_ctor_get(v_inst_3862_, 0);
v_toBind_3868_ = lean_ctor_get(v_inst_3862_, 1);
v_toPure_3869_ = lean_ctor_get(v_toApplicative_3867_, 1);
v___x_3870_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_3871_ = lean_nat_dec_lt(v_start_3865_, v_stop_3866_);
if (v___x_3871_ == 0)
{
lean_object* v___x_3872_; 
lean_inc(v_toPure_3869_);
lean_dec_ref(v_as_3864_);
lean_dec(v_f_3863_);
lean_dec_ref(v_inst_3862_);
v___x_3872_ = lean_apply_2(v_toPure_3869_, lean_box(0), v___x_3870_);
return v___x_3872_;
}
else
{
lean_object* v___f_3873_; lean_object* v___x_3874_; uint8_t v___x_3875_; 
lean_inc(v_toBind_3868_);
lean_inc(v_toPure_3869_);
v___f_3873_ = lean_alloc_closure((void*)(l_Array_filterMapM___redArg___lam__1), 5, 3);
lean_closure_set(v___f_3873_, 0, v_toPure_3869_);
lean_closure_set(v___f_3873_, 1, v_f_3863_);
lean_closure_set(v___f_3873_, 2, v_toBind_3868_);
v___x_3874_ = lean_array_get_size(v_as_3864_);
v___x_3875_ = lean_nat_dec_le(v_stop_3866_, v___x_3874_);
if (v___x_3875_ == 0)
{
uint8_t v___x_3876_; 
v___x_3876_ = lean_nat_dec_lt(v_start_3865_, v___x_3874_);
if (v___x_3876_ == 0)
{
lean_object* v___x_3877_; 
lean_inc(v_toPure_3869_);
lean_dec_ref(v___f_3873_);
lean_dec_ref(v_as_3864_);
lean_dec_ref(v_inst_3862_);
v___x_3877_ = lean_apply_2(v_toPure_3869_, lean_box(0), v___x_3870_);
return v___x_3877_;
}
else
{
size_t v___x_3878_; size_t v___x_3879_; lean_object* v___x_3880_; 
v___x_3878_ = lean_usize_of_nat(v_start_3865_);
v___x_3879_ = lean_usize_of_nat(v___x_3874_);
v___x_3880_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3862_, v___f_3873_, v_as_3864_, v___x_3878_, v___x_3879_, v___x_3870_);
return v___x_3880_;
}
}
else
{
size_t v___x_3881_; size_t v___x_3882_; lean_object* v___x_3883_; 
v___x_3881_ = lean_usize_of_nat(v_start_3865_);
v___x_3882_ = lean_usize_of_nat(v_stop_3866_);
v___x_3883_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v_inst_3862_, v___f_3873_, v_as_3864_, v___x_3881_, v___x_3882_, v___x_3870_);
return v___x_3883_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___redArg___boxed(lean_object* v_inst_3884_, lean_object* v_f_3885_, lean_object* v_as_3886_, lean_object* v_start_3887_, lean_object* v_stop_3888_){
_start:
{
lean_object* v_res_3889_; 
v_res_3889_ = l_Array_filterMapM___redArg(v_inst_3884_, v_f_3885_, v_as_3886_, v_start_3887_, v_stop_3888_);
lean_dec(v_stop_3888_);
lean_dec(v_start_3887_);
return v_res_3889_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM(lean_object* v_00_u03b1_3890_, lean_object* v_m_3891_, lean_object* v_00_u03b2_3892_, lean_object* v_inst_3893_, lean_object* v_f_3894_, lean_object* v_as_3895_, lean_object* v_start_3896_, lean_object* v_stop_3897_){
_start:
{
lean_object* v___x_3898_; 
v___x_3898_ = l_Array_filterMapM___redArg(v_inst_3893_, v_f_3894_, v_as_3895_, v_start_3896_, v_stop_3897_);
return v___x_3898_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___boxed(lean_object* v_00_u03b1_3899_, lean_object* v_m_3900_, lean_object* v_00_u03b2_3901_, lean_object* v_inst_3902_, lean_object* v_f_3903_, lean_object* v_as_3904_, lean_object* v_start_3905_, lean_object* v_stop_3906_){
_start:
{
lean_object* v_res_3907_; 
v_res_3907_ = l_Array_filterMapM(v_00_u03b1_3899_, v_m_3900_, v_00_u03b2_3901_, v_inst_3902_, v_f_3903_, v_as_3904_, v_start_3905_, v_stop_3906_);
lean_dec(v_stop_3906_);
lean_dec(v_start_3905_);
return v_res_3907_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___redArg(lean_object* v_f_3908_, lean_object* v_as_3909_, lean_object* v_start_3910_, lean_object* v_stop_3911_){
_start:
{
lean_object* v___f_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; 
v___f_3912_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3912_, 0, v_f_3908_);
v___x_3913_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3914_ = l_Array_filterMapM___redArg(v___x_3913_, v___f_3912_, v_as_3909_, v_start_3910_, v_stop_3911_);
return v___x_3914_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___redArg___boxed(lean_object* v_f_3915_, lean_object* v_as_3916_, lean_object* v_start_3917_, lean_object* v_stop_3918_){
_start:
{
lean_object* v_res_3919_; 
v_res_3919_ = l_Array_filterMap___redArg(v_f_3915_, v_as_3916_, v_start_3917_, v_stop_3918_);
lean_dec(v_stop_3918_);
lean_dec(v_start_3917_);
return v_res_3919_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap(lean_object* v_00_u03b1_3920_, lean_object* v_00_u03b2_3921_, lean_object* v_f_3922_, lean_object* v_as_3923_, lean_object* v_start_3924_, lean_object* v_stop_3925_){
_start:
{
lean_object* v___f_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; 
v___f_3926_ = lean_alloc_closure((void*)(l_Array_findSomeRev_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3926_, 0, v_f_3922_);
v___x_3927_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3928_ = l_Array_filterMapM___redArg(v___x_3927_, v___f_3926_, v_as_3923_, v_start_3924_, v_stop_3925_);
return v___x_3928_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMap___boxed(lean_object* v_00_u03b1_3929_, lean_object* v_00_u03b2_3930_, lean_object* v_f_3931_, lean_object* v_as_3932_, lean_object* v_start_3933_, lean_object* v_stop_3934_){
_start:
{
lean_object* v_res_3935_; 
v_res_3935_ = l_Array_filterMap(v_00_u03b1_3929_, v_00_u03b2_3930_, v_f_3931_, v_as_3932_, v_start_3933_, v_stop_3934_);
lean_dec(v_stop_3934_);
lean_dec(v_start_3933_);
return v_res_3935_;
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg___lam__0(lean_object* v_lt_3936_, lean_object* v_x1_3937_, lean_object* v_x2_3938_){
_start:
{
lean_object* v___x_3939_; uint8_t v___x_3940_; 
lean_inc(v_x2_3938_);
lean_inc(v_x1_3937_);
v___x_3939_ = lean_apply_2(v_lt_3936_, v_x1_3937_, v_x2_3938_);
v___x_3940_ = lean_unbox(v___x_3939_);
if (v___x_3940_ == 0)
{
lean_dec(v_x2_3938_);
return v_x1_3937_;
}
else
{
lean_dec(v_x1_3937_);
return v_x2_3938_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f___redArg(lean_object* v_as_3941_, lean_object* v_lt_3942_){
_start:
{
lean_object* v___x_3943_; lean_object* v___x_3944_; uint8_t v___x_3945_; 
v___x_3943_ = lean_unsigned_to_nat(0u);
v___x_3944_ = lean_array_get_size(v_as_3941_);
v___x_3945_ = lean_nat_dec_lt(v___x_3943_, v___x_3944_);
if (v___x_3945_ == 0)
{
lean_object* v___x_3946_; 
lean_dec_ref(v_lt_3942_);
lean_dec_ref(v_as_3941_);
v___x_3946_ = lean_box(0);
return v___x_3946_;
}
else
{
lean_object* v_a0_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; uint8_t v___x_3950_; 
v_a0_3947_ = lean_array_fget(v_as_3941_, v___x_3943_);
v___x_3948_ = lean_unsigned_to_nat(1u);
v___x_3949_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3950_ = lean_nat_dec_lt(v___x_3948_, v___x_3944_);
if (v___x_3950_ == 0)
{
lean_object* v___x_3951_; 
lean_dec_ref(v_lt_3942_);
lean_dec_ref(v_as_3941_);
v___x_3951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3951_, 0, v_a0_3947_);
return v___x_3951_;
}
else
{
lean_object* v___f_3952_; size_t v___x_3953_; size_t v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; 
v___f_3952_ = lean_alloc_closure((void*)(l_Array_getMax_x3f___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3952_, 0, v_lt_3942_);
v___x_3953_ = ((size_t)1ULL);
v___x_3954_ = lean_usize_of_nat(v___x_3944_);
v___x_3955_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_3949_, v___f_3952_, v_as_3941_, v___x_3953_, v___x_3954_, v_a0_3947_);
v___x_3956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3956_, 0, v___x_3955_);
return v___x_3956_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getMax_x3f(lean_object* v_00_u03b1_3957_, lean_object* v_as_3958_, lean_object* v_lt_3959_){
_start:
{
lean_object* v___x_3960_; 
v___x_3960_ = l_Array_getMax_x3f___redArg(v_as_3958_, v_lt_3959_);
return v___x_3960_;
}
}
LEAN_EXPORT lean_object* l_Array_partition___redArg___lam__0(lean_object* v_p_3961_, lean_object* v_a_3962_, lean_object* v_x_3963_, lean_object* v___y_3964_){
_start:
{
lean_object* v_fst_3965_; lean_object* v_snd_3966_; lean_object* v___x_3968_; uint8_t v_isShared_3969_; uint8_t v_isSharedCheck_3982_; 
v_fst_3965_ = lean_ctor_get(v___y_3964_, 0);
v_snd_3966_ = lean_ctor_get(v___y_3964_, 1);
v_isSharedCheck_3982_ = !lean_is_exclusive(v___y_3964_);
if (v_isSharedCheck_3982_ == 0)
{
v___x_3968_ = v___y_3964_;
v_isShared_3969_ = v_isSharedCheck_3982_;
goto v_resetjp_3967_;
}
else
{
lean_inc(v_snd_3966_);
lean_inc(v_fst_3965_);
lean_dec(v___y_3964_);
v___x_3968_ = lean_box(0);
v_isShared_3969_ = v_isSharedCheck_3982_;
goto v_resetjp_3967_;
}
v_resetjp_3967_:
{
lean_object* v___x_3970_; uint8_t v___x_3971_; 
lean_inc(v_a_3962_);
v___x_3970_ = lean_apply_1(v_p_3961_, v_a_3962_);
v___x_3971_ = lean_unbox(v___x_3970_);
if (v___x_3971_ == 0)
{
lean_object* v___x_3972_; lean_object* v___x_3974_; 
v___x_3972_ = lean_array_push(v_snd_3966_, v_a_3962_);
if (v_isShared_3969_ == 0)
{
lean_ctor_set(v___x_3968_, 1, v___x_3972_);
v___x_3974_ = v___x_3968_;
goto v_reusejp_3973_;
}
else
{
lean_object* v_reuseFailAlloc_3976_; 
v_reuseFailAlloc_3976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3976_, 0, v_fst_3965_);
lean_ctor_set(v_reuseFailAlloc_3976_, 1, v___x_3972_);
v___x_3974_ = v_reuseFailAlloc_3976_;
goto v_reusejp_3973_;
}
v_reusejp_3973_:
{
lean_object* v___x_3975_; 
v___x_3975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3975_, 0, v___x_3974_);
return v___x_3975_;
}
}
else
{
lean_object* v___x_3977_; lean_object* v___x_3979_; 
v___x_3977_ = lean_array_push(v_fst_3965_, v_a_3962_);
if (v_isShared_3969_ == 0)
{
lean_ctor_set(v___x_3968_, 0, v___x_3977_);
v___x_3979_ = v___x_3968_;
goto v_reusejp_3978_;
}
else
{
lean_object* v_reuseFailAlloc_3981_; 
v_reuseFailAlloc_3981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3981_, 0, v___x_3977_);
lean_ctor_set(v_reuseFailAlloc_3981_, 1, v_snd_3966_);
v___x_3979_ = v_reuseFailAlloc_3981_;
goto v_reusejp_3978_;
}
v_reusejp_3978_:
{
lean_object* v___x_3980_; 
v___x_3980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3980_, 0, v___x_3979_);
return v___x_3980_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_partition___redArg(lean_object* v_p_3985_, lean_object* v_as_3986_){
_start:
{
lean_object* v___f_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; size_t v_sz_3990_; size_t v___x_3991_; lean_object* v___x_3992_; lean_object* v_fst_3993_; lean_object* v_snd_3994_; lean_object* v___x_3996_; uint8_t v_isShared_3997_; uint8_t v_isSharedCheck_4001_; 
v___f_3987_ = lean_alloc_closure((void*)(l_Array_partition___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3987_, 0, v_p_3985_);
v___x_3988_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_3989_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v_sz_3990_ = lean_array_size(v_as_3986_);
v___x_3991_ = ((size_t)0ULL);
v___x_3992_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_3988_, v_as_3986_, v___f_3987_, v_sz_3990_, v___x_3991_, v___x_3989_);
v_fst_3993_ = lean_ctor_get(v___x_3992_, 0);
v_snd_3994_ = lean_ctor_get(v___x_3992_, 1);
v_isSharedCheck_4001_ = !lean_is_exclusive(v___x_3992_);
if (v_isSharedCheck_4001_ == 0)
{
v___x_3996_ = v___x_3992_;
v_isShared_3997_ = v_isSharedCheck_4001_;
goto v_resetjp_3995_;
}
else
{
lean_inc(v_snd_3994_);
lean_inc(v_fst_3993_);
lean_dec(v___x_3992_);
v___x_3996_ = lean_box(0);
v_isShared_3997_ = v_isSharedCheck_4001_;
goto v_resetjp_3995_;
}
v_resetjp_3995_:
{
lean_object* v___x_3999_; 
if (v_isShared_3997_ == 0)
{
v___x_3999_ = v___x_3996_;
goto v_reusejp_3998_;
}
else
{
lean_object* v_reuseFailAlloc_4000_; 
v_reuseFailAlloc_4000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4000_, 0, v_fst_3993_);
lean_ctor_set(v_reuseFailAlloc_4000_, 1, v_snd_3994_);
v___x_3999_ = v_reuseFailAlloc_4000_;
goto v_reusejp_3998_;
}
v_reusejp_3998_:
{
return v___x_3999_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_partition(lean_object* v_00_u03b1_4002_, lean_object* v_p_4003_, lean_object* v_as_4004_){
_start:
{
lean_object* v___f_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; size_t v_sz_4008_; size_t v___x_4009_; lean_object* v___x_4010_; lean_object* v_fst_4011_; lean_object* v_snd_4012_; lean_object* v___x_4014_; uint8_t v_isShared_4015_; uint8_t v_isSharedCheck_4019_; 
v___f_4005_ = lean_alloc_closure((void*)(l_Array_partition___redArg___lam__0), 4, 1);
lean_closure_set(v___f_4005_, 0, v_p_4003_);
v___x_4006_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4007_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v_sz_4008_ = lean_array_size(v_as_4004_);
v___x_4009_ = ((size_t)0ULL);
v___x_4010_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___redArg(v___x_4006_, v_as_4004_, v___f_4005_, v_sz_4008_, v___x_4009_, v___x_4007_);
v_fst_4011_ = lean_ctor_get(v___x_4010_, 0);
v_snd_4012_ = lean_ctor_get(v___x_4010_, 1);
v_isSharedCheck_4019_ = !lean_is_exclusive(v___x_4010_);
if (v_isSharedCheck_4019_ == 0)
{
v___x_4014_ = v___x_4010_;
v_isShared_4015_ = v_isSharedCheck_4019_;
goto v_resetjp_4013_;
}
else
{
lean_inc(v_snd_4012_);
lean_inc(v_fst_4011_);
lean_dec(v___x_4010_);
v___x_4014_ = lean_box(0);
v_isShared_4015_ = v_isSharedCheck_4019_;
goto v_resetjp_4013_;
}
v_resetjp_4013_:
{
lean_object* v___x_4017_; 
if (v_isShared_4015_ == 0)
{
v___x_4017_ = v___x_4014_;
goto v_reusejp_4016_;
}
else
{
lean_object* v_reuseFailAlloc_4018_; 
v_reuseFailAlloc_4018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4018_, 0, v_fst_4011_);
lean_ctor_set(v_reuseFailAlloc_4018_, 1, v_snd_4012_);
v___x_4017_ = v_reuseFailAlloc_4018_;
goto v_reusejp_4016_;
}
v_reusejp_4016_:
{
return v___x_4017_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_popWhile___redArg(lean_object* v_p_4020_, lean_object* v_as_4021_){
_start:
{
lean_object* v___x_4022_; lean_object* v___x_4023_; uint8_t v___x_4024_; 
v___x_4022_ = lean_unsigned_to_nat(0u);
v___x_4023_ = lean_array_get_size(v_as_4021_);
v___x_4024_ = lean_nat_dec_lt(v___x_4022_, v___x_4023_);
if (v___x_4024_ == 0)
{
lean_dec_ref(v_p_4020_);
return v_as_4021_;
}
else
{
lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; uint8_t v___x_4029_; 
v___x_4025_ = lean_unsigned_to_nat(1u);
v___x_4026_ = lean_nat_sub(v___x_4023_, v___x_4025_);
v___x_4027_ = lean_array_fget_borrowed(v_as_4021_, v___x_4026_);
lean_dec(v___x_4026_);
lean_inc_ref(v_p_4020_);
lean_inc(v___x_4027_);
v___x_4028_ = lean_apply_1(v_p_4020_, v___x_4027_);
v___x_4029_ = lean_unbox(v___x_4028_);
if (v___x_4029_ == 0)
{
lean_dec_ref(v_p_4020_);
return v_as_4021_;
}
else
{
lean_object* v___x_4030_; 
v___x_4030_ = lean_array_pop(v_as_4021_);
v_as_4021_ = v___x_4030_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_popWhile(lean_object* v_00_u03b1_4032_, lean_object* v_p_4033_, lean_object* v_as_4034_){
_start:
{
lean_object* v___x_4035_; 
v___x_4035_ = l_Array_popWhile___redArg(v_p_4033_, v_as_4034_);
return v___x_4035_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(lean_object* v_p_4036_, lean_object* v_as_4037_, lean_object* v_i_4038_, lean_object* v_acc_4039_){
_start:
{
lean_object* v___x_4040_; uint8_t v___x_4041_; 
v___x_4040_ = lean_array_get_size(v_as_4037_);
v___x_4041_ = lean_nat_dec_lt(v_i_4038_, v___x_4040_);
if (v___x_4041_ == 0)
{
lean_dec(v_i_4038_);
lean_dec_ref(v_p_4036_);
return v_acc_4039_;
}
else
{
lean_object* v_a_4042_; lean_object* v___x_4043_; uint8_t v___x_4044_; 
v_a_4042_ = lean_array_fget_borrowed(v_as_4037_, v_i_4038_);
lean_inc_ref(v_p_4036_);
lean_inc(v_a_4042_);
v___x_4043_ = lean_apply_1(v_p_4036_, v_a_4042_);
v___x_4044_ = lean_unbox(v___x_4043_);
if (v___x_4044_ == 0)
{
lean_dec(v_i_4038_);
lean_dec_ref(v_p_4036_);
return v_acc_4039_;
}
else
{
lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; 
v___x_4045_ = lean_unsigned_to_nat(1u);
v___x_4046_ = lean_nat_add(v_i_4038_, v___x_4045_);
lean_dec(v_i_4038_);
lean_inc(v_a_4042_);
v___x_4047_ = lean_array_push(v_acc_4039_, v_a_4042_);
v_i_4038_ = v___x_4046_;
v_acc_4039_ = v___x_4047_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg___boxed(lean_object* v_p_4049_, lean_object* v_as_4050_, lean_object* v_i_4051_, lean_object* v_acc_4052_){
_start:
{
lean_object* v_res_4053_; 
v_res_4053_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4049_, v_as_4050_, v_i_4051_, v_acc_4052_);
lean_dec_ref(v_as_4050_);
return v_res_4053_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go(lean_object* v_00_u03b1_4054_, lean_object* v_p_4055_, lean_object* v_as_4056_, lean_object* v_i_4057_, lean_object* v_acc_4058_){
_start:
{
lean_object* v___x_4059_; 
v___x_4059_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4055_, v_as_4056_, v_i_4057_, v_acc_4058_);
return v___x_4059_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___boxed(lean_object* v_00_u03b1_4060_, lean_object* v_p_4061_, lean_object* v_as_4062_, lean_object* v_i_4063_, lean_object* v_acc_4064_){
_start:
{
lean_object* v_res_4065_; 
v_res_4065_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go(v_00_u03b1_4060_, v_p_4061_, v_as_4062_, v_i_4063_, v_acc_4064_);
lean_dec_ref(v_as_4062_);
return v_res_4065_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg(lean_object* v_p_4066_, lean_object* v_as_4067_){
_start:
{
lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; 
v___x_4068_ = lean_unsigned_to_nat(0u);
v___x_4069_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4070_ = l___private_Init_Data_Array_Basic_0__Array_takeWhile_go___redArg(v_p_4066_, v_as_4067_, v___x_4068_, v___x_4069_);
return v___x_4070_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___redArg___boxed(lean_object* v_p_4071_, lean_object* v_as_4072_){
_start:
{
lean_object* v_res_4073_; 
v_res_4073_ = l_Array_takeWhile___redArg(v_p_4071_, v_as_4072_);
lean_dec_ref(v_as_4072_);
return v_res_4073_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile(lean_object* v_00_u03b1_4074_, lean_object* v_p_4075_, lean_object* v_as_4076_){
_start:
{
lean_object* v___x_4077_; 
v___x_4077_ = l_Array_takeWhile___redArg(v_p_4075_, v_as_4076_);
return v___x_4077_;
}
}
LEAN_EXPORT lean_object* l_Array_takeWhile___boxed(lean_object* v_00_u03b1_4078_, lean_object* v_p_4079_, lean_object* v_as_4080_){
_start:
{
lean_object* v_res_4081_; 
v_res_4081_ = l_Array_takeWhile(v_00_u03b1_4078_, v_p_4079_, v_as_4080_);
lean_dec_ref(v_as_4080_);
return v_res_4081_;
}
}
static lean_object* _init_l_Array_eraseIdx___auto__1(void){
_start:
{
lean_object* v___x_4082_; 
v___x_4082_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_4082_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx___redArg(lean_object* v_xs_4083_, lean_object* v_i_4084_){
_start:
{
lean_object* v___x_4085_; lean_object* v___x_4086_; lean_object* v___x_4087_; uint8_t v___x_4088_; 
v___x_4085_ = lean_unsigned_to_nat(1u);
v___x_4086_ = lean_nat_add(v_i_4084_, v___x_4085_);
v___x_4087_ = lean_array_get_size(v_xs_4083_);
v___x_4088_ = lean_nat_dec_lt(v___x_4086_, v___x_4087_);
if (v___x_4088_ == 0)
{
lean_object* v___x_4089_; 
lean_dec(v___x_4086_);
lean_dec(v_i_4084_);
v___x_4089_ = lean_array_pop(v_xs_4083_);
return v___x_4089_;
}
else
{
lean_object* v_xs_x27_4090_; 
v_xs_x27_4090_ = lean_array_fswap(v_xs_4083_, v___x_4086_, v_i_4084_);
lean_dec(v_i_4084_);
v_xs_4083_ = v_xs_x27_4090_;
v_i_4084_ = v___x_4086_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx(lean_object* v_00_u03b1_4092_, lean_object* v_xs_4093_, lean_object* v_i_4094_, lean_object* v_h_4095_){
_start:
{
lean_object* v___x_4096_; 
v___x_4096_ = l_Array_eraseIdx___redArg(v_xs_4093_, v_i_4094_);
return v___x_4096_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds___redArg(lean_object* v_xs_4097_, lean_object* v_i_4098_){
_start:
{
lean_object* v___x_4099_; uint8_t v___x_4100_; 
v___x_4099_ = lean_array_get_size(v_xs_4097_);
v___x_4100_ = lean_nat_dec_lt(v_i_4098_, v___x_4099_);
if (v___x_4100_ == 0)
{
lean_dec(v_i_4098_);
return v_xs_4097_;
}
else
{
lean_object* v___x_4101_; 
v___x_4101_ = l_Array_eraseIdx___redArg(v_xs_4097_, v_i_4098_);
return v___x_4101_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdxIfInBounds(lean_object* v_00_u03b1_4102_, lean_object* v_xs_4103_, lean_object* v_i_4104_){
_start:
{
lean_object* v___x_4105_; 
v___x_4105_ = l_Array_eraseIdxIfInBounds___redArg(v_xs_4103_, v_i_4104_);
return v___x_4105_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(lean_object* v_msg_4106_){
_start:
{
lean_object* v___x_4107_; lean_object* v___x_4108_; 
v___x_4107_ = lean_obj_once(&l_Array_instInhabited___closed__0, &l_Array_instInhabited___closed__0_once, _init_l_Array_instInhabited___closed__0);
v___x_4108_ = lean_panic_fn_borrowed(v___x_4107_, v_msg_4106_);
return v___x_4108_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Array_eraseIdx_x21_spec__0(lean_object* v_00_u03b1_4109_, lean_object* v_msg_4110_){
_start:
{
lean_object* v___x_4111_; 
v___x_4111_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v_msg_4110_);
return v___x_4111_;
}
}
static lean_object* _init_l_Array_eraseIdx_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_4114_; lean_object* v___x_4115_; lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4119_; 
v___x_4114_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__1));
v___x_4115_ = lean_unsigned_to_nat(47u);
v___x_4116_ = lean_unsigned_to_nat(1879u);
v___x_4117_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__0));
v___x_4118_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_4119_ = l_mkPanicMessageWithDecl(v___x_4118_, v___x_4117_, v___x_4116_, v___x_4115_, v___x_4114_);
return v___x_4119_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21___redArg(lean_object* v_xs_4120_, lean_object* v_i_4121_){
_start:
{
lean_object* v___x_4122_; uint8_t v___x_4123_; 
v___x_4122_ = lean_array_get_size(v_xs_4120_);
v___x_4123_ = lean_nat_dec_lt(v_i_4121_, v___x_4122_);
if (v___x_4123_ == 0)
{
lean_object* v___x_4124_; lean_object* v___x_4125_; 
lean_dec(v_i_4121_);
lean_dec_ref(v_xs_4120_);
v___x_4124_ = lean_obj_once(&l_Array_eraseIdx_x21___redArg___closed__2, &l_Array_eraseIdx_x21___redArg___closed__2_once, _init_l_Array_eraseIdx_x21___redArg___closed__2);
v___x_4125_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v___x_4124_);
return v___x_4125_;
}
else
{
lean_object* v___x_4126_; 
v___x_4126_ = l_Array_eraseIdx___redArg(v_xs_4120_, v_i_4121_);
return v___x_4126_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseIdx_x21(lean_object* v_00_u03b1_4127_, lean_object* v_xs_4128_, lean_object* v_i_4129_){
_start:
{
lean_object* v___x_4130_; 
v___x_4130_ = l_Array_eraseIdx_x21___redArg(v_xs_4128_, v_i_4129_);
return v___x_4130_;
}
}
LEAN_EXPORT lean_object* l_Array_erase___redArg(lean_object* v_inst_4131_, lean_object* v_as_4132_, lean_object* v_a_4133_){
_start:
{
lean_object* v___x_4134_; 
v___x_4134_ = l_Array_finIdxOf_x3f___redArg(v_inst_4131_, v_as_4132_, v_a_4133_);
if (!lean_is_scalar(v___x_4134_))
{
lean_object* v_val_4135_; lean_object* v___x_4136_; 
v_val_4135_ = lean_ctor_get(v___x_4134_, 0);
lean_inc(v_val_4135_);
lean_dec_ref_known(v___x_4134_, 1);
v___x_4136_ = l_Array_eraseIdx___redArg(v_as_4132_, v_val_4135_);
return v___x_4136_;
}
else
{
return v_as_4132_;
}
}
}
LEAN_EXPORT lean_object* l_Array_erase(lean_object* v_00_u03b1_4137_, lean_object* v_inst_4138_, lean_object* v_as_4139_, lean_object* v_a_4140_){
_start:
{
lean_object* v___x_4141_; 
v___x_4141_ = l_Array_erase___redArg(v_inst_4138_, v_as_4139_, v_a_4140_);
return v___x_4141_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseP___redArg(lean_object* v_as_4142_, lean_object* v_p_4143_){
_start:
{
lean_object* v___x_4144_; lean_object* v___x_4145_; 
v___x_4144_ = lean_unsigned_to_nat(0u);
v___x_4145_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop___redArg(v_p_4143_, v_as_4142_, v___x_4144_);
if (!lean_is_scalar(v___x_4145_))
{
lean_object* v_val_4146_; lean_object* v___x_4147_; 
v_val_4146_ = lean_ctor_get(v___x_4145_, 0);
lean_inc(v_val_4146_);
lean_dec_ref_known(v___x_4145_, 1);
v___x_4147_ = l_Array_eraseIdx___redArg(v_as_4142_, v_val_4146_);
return v___x_4147_;
}
else
{
return v_as_4142_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseP(lean_object* v_00_u03b1_4148_, lean_object* v_as_4149_, lean_object* v_p_4150_){
_start:
{
lean_object* v___x_4151_; 
v___x_4151_ = l_Array_eraseP___redArg(v_as_4149_, v_p_4150_);
return v___x_4151_;
}
}
static lean_object* _init_l_Array_insertIdx___auto__1(void){
_start:
{
lean_object* v___x_4152_; 
v___x_4152_ = lean_obj_once(&l_Array_swap___auto__1___closed__17, &l_Array_swap___auto__1___closed__17_once, _init_l_Array_swap___auto__1___closed__17);
return v___x_4152_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(lean_object* v_i_4153_, lean_object* v_as_4154_, lean_object* v_j_4155_){
_start:
{
uint8_t v___x_4156_; 
v___x_4156_ = lean_nat_dec_lt(v_i_4153_, v_j_4155_);
if (v___x_4156_ == 0)
{
lean_dec(v_j_4155_);
return v_as_4154_;
}
else
{
lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v_as_4159_; 
v___x_4157_ = lean_unsigned_to_nat(1u);
v___x_4158_ = lean_nat_sub(v_j_4155_, v___x_4157_);
v_as_4159_ = lean_array_fswap(v_as_4154_, v___x_4158_, v_j_4155_);
lean_dec(v_j_4155_);
v_as_4154_ = v_as_4159_;
v_j_4155_ = v___x_4158_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg___boxed(lean_object* v_i_4161_, lean_object* v_as_4162_, lean_object* v_j_4163_){
_start:
{
lean_object* v_res_4164_; 
v_res_4164_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4161_, v_as_4162_, v_j_4163_);
lean_dec(v_i_4161_);
return v_res_4164_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_object* v_00_u03b1_4165_, lean_object* v_i_4166_, lean_object* v_as_4167_, lean_object* v_j_4168_){
_start:
{
lean_object* v___x_4169_; 
v___x_4169_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4166_, v_as_4167_, v_j_4168_);
return v___x_4169_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___boxed(lean_object* v_00_u03b1_4170_, lean_object* v_i_4171_, lean_object* v_as_4172_, lean_object* v_j_4173_){
_start:
{
lean_object* v_res_4174_; 
v_res_4174_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(v_00_u03b1_4170_, v_i_4171_, v_as_4172_, v_j_4173_);
lean_dec(v_i_4171_);
return v_res_4174_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg(lean_object* v_as_4175_, lean_object* v_i_4176_, lean_object* v_a_4177_){
_start:
{
lean_object* v_j_4178_; lean_object* v_as_4179_; lean_object* v___x_4180_; 
v_j_4178_ = lean_array_get_size(v_as_4175_);
v_as_4179_ = lean_array_push(v_as_4175_, v_a_4177_);
v___x_4180_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4176_, v_as_4179_, v_j_4178_);
return v___x_4180_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___redArg___boxed(lean_object* v_as_4181_, lean_object* v_i_4182_, lean_object* v_a_4183_){
_start:
{
lean_object* v_res_4184_; 
v_res_4184_ = l_Array_insertIdx___redArg(v_as_4181_, v_i_4182_, v_a_4183_);
lean_dec(v_i_4182_);
return v_res_4184_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx(lean_object* v_00_u03b1_4185_, lean_object* v_as_4186_, lean_object* v_i_4187_, lean_object* v_a_4188_, lean_object* v_x_4189_){
_start:
{
lean_object* v_j_4190_; lean_object* v_as_4191_; lean_object* v___x_4192_; 
v_j_4190_ = lean_array_get_size(v_as_4186_);
v_as_4191_ = lean_array_push(v_as_4186_, v_a_4188_);
v___x_4192_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4187_, v_as_4191_, v_j_4190_);
return v___x_4192_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx___boxed(lean_object* v_00_u03b1_4193_, lean_object* v_as_4194_, lean_object* v_i_4195_, lean_object* v_a_4196_, lean_object* v_x_4197_){
_start:
{
lean_object* v_res_4198_; 
v_res_4198_ = l_Array_insertIdx(v_00_u03b1_4193_, v_as_4194_, v_i_4195_, v_a_4196_, v_x_4197_);
lean_dec(v_i_4195_);
return v_res_4198_;
}
}
static lean_object* _init_l_Array_insertIdx_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; 
v___x_4200_ = ((lean_object*)(l_Array_eraseIdx_x21___redArg___closed__1));
v___x_4201_ = lean_unsigned_to_nat(7u);
v___x_4202_ = lean_unsigned_to_nat(1961u);
v___x_4203_ = ((lean_object*)(l_Array_insertIdx_x21___redArg___closed__0));
v___x_4204_ = ((lean_object*)(l_Array_swapAt_x21___redArg___closed__0));
v___x_4205_ = l_mkPanicMessageWithDecl(v___x_4204_, v___x_4203_, v___x_4202_, v___x_4201_, v___x_4200_);
return v___x_4205_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg(lean_object* v_as_4206_, lean_object* v_i_4207_, lean_object* v_a_4208_){
_start:
{
lean_object* v___x_4209_; uint8_t v___x_4210_; 
v___x_4209_ = lean_array_get_size(v_as_4206_);
v___x_4210_ = lean_nat_dec_le(v_i_4207_, v___x_4209_);
if (v___x_4210_ == 0)
{
lean_object* v___x_4211_; lean_object* v___x_4212_; 
lean_dec(v_a_4208_);
lean_dec_ref(v_as_4206_);
v___x_4211_ = lean_obj_once(&l_Array_insertIdx_x21___redArg___closed__1, &l_Array_insertIdx_x21___redArg___closed__1_once, _init_l_Array_insertIdx_x21___redArg___closed__1);
v___x_4212_ = l_panic___at___00Array_eraseIdx_x21_spec__0___redArg(v___x_4211_);
return v___x_4212_;
}
else
{
lean_object* v_as_4213_; lean_object* v___x_4214_; 
v_as_4213_ = lean_array_push(v_as_4206_, v_a_4208_);
v___x_4214_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4207_, v_as_4213_, v___x_4209_);
return v___x_4214_;
}
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___redArg___boxed(lean_object* v_as_4215_, lean_object* v_i_4216_, lean_object* v_a_4217_){
_start:
{
lean_object* v_res_4218_; 
v_res_4218_ = l_Array_insertIdx_x21___redArg(v_as_4215_, v_i_4216_, v_a_4217_);
lean_dec(v_i_4216_);
return v_res_4218_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21(lean_object* v_00_u03b1_4219_, lean_object* v_as_4220_, lean_object* v_i_4221_, lean_object* v_a_4222_){
_start:
{
lean_object* v___x_4223_; 
v___x_4223_ = l_Array_insertIdx_x21___redArg(v_as_4220_, v_i_4221_, v_a_4222_);
return v___x_4223_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdx_x21___boxed(lean_object* v_00_u03b1_4224_, lean_object* v_as_4225_, lean_object* v_i_4226_, lean_object* v_a_4227_){
_start:
{
lean_object* v_res_4228_; 
v_res_4228_ = l_Array_insertIdx_x21(v_00_u03b1_4224_, v_as_4225_, v_i_4226_, v_a_4227_);
lean_dec(v_i_4226_);
return v_res_4228_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg(lean_object* v_as_4229_, lean_object* v_i_4230_, lean_object* v_a_4231_){
_start:
{
lean_object* v___x_4232_; uint8_t v___x_4233_; 
v___x_4232_ = lean_array_get_size(v_as_4229_);
v___x_4233_ = lean_nat_dec_le(v_i_4230_, v___x_4232_);
if (v___x_4233_ == 0)
{
lean_dec(v_a_4231_);
return v_as_4229_;
}
else
{
lean_object* v_as_4234_; lean_object* v___x_4235_; 
v_as_4234_ = lean_array_push(v_as_4229_, v_a_4231_);
v___x_4235_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop___redArg(v_i_4230_, v_as_4234_, v___x_4232_);
return v___x_4235_;
}
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___redArg___boxed(lean_object* v_as_4236_, lean_object* v_i_4237_, lean_object* v_a_4238_){
_start:
{
lean_object* v_res_4239_; 
v_res_4239_ = l_Array_insertIdxIfInBounds___redArg(v_as_4236_, v_i_4237_, v_a_4238_);
lean_dec(v_i_4237_);
return v_res_4239_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds(lean_object* v_00_u03b1_4240_, lean_object* v_as_4241_, lean_object* v_i_4242_, lean_object* v_a_4243_){
_start:
{
lean_object* v___x_4244_; 
v___x_4244_ = l_Array_insertIdxIfInBounds___redArg(v_as_4241_, v_i_4242_, v_a_4243_);
return v___x_4244_;
}
}
LEAN_EXPORT lean_object* l_Array_insertIdxIfInBounds___boxed(lean_object* v_00_u03b1_4245_, lean_object* v_as_4246_, lean_object* v_i_4247_, lean_object* v_a_4248_){
_start:
{
lean_object* v_res_4249_; 
v_res_4249_ = l_Array_insertIdxIfInBounds(v_00_u03b1_4245_, v_as_4246_, v_i_4247_, v_a_4248_);
lean_dec(v_i_4247_);
return v_res_4249_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux___redArg(lean_object* v_inst_4250_, lean_object* v_as_4251_, lean_object* v_bs_4252_, lean_object* v_i_4253_){
_start:
{
lean_object* v___x_4254_; uint8_t v___x_4255_; 
v___x_4254_ = lean_array_get_size(v_as_4251_);
v___x_4255_ = lean_nat_dec_lt(v_i_4253_, v___x_4254_);
if (v___x_4255_ == 0)
{
uint8_t v___x_4256_; 
lean_dec(v_i_4253_);
lean_dec_ref(v_inst_4250_);
v___x_4256_ = 1;
return v___x_4256_;
}
else
{
lean_object* v_a_4257_; lean_object* v_b_4258_; lean_object* v___x_4259_; uint8_t v___x_4260_; 
v_a_4257_ = lean_array_fget_borrowed(v_as_4251_, v_i_4253_);
v_b_4258_ = lean_array_fget_borrowed(v_bs_4252_, v_i_4253_);
lean_inc_ref(v_inst_4250_);
lean_inc(v_b_4258_);
lean_inc(v_a_4257_);
v___x_4259_ = lean_apply_2(v_inst_4250_, v_a_4257_, v_b_4258_);
v___x_4260_ = lean_unbox(v___x_4259_);
if (v___x_4260_ == 0)
{
uint8_t v___x_4261_; 
lean_dec(v_i_4253_);
lean_dec_ref(v_inst_4250_);
v___x_4261_ = lean_unbox(v___x_4259_);
return v___x_4261_;
}
else
{
lean_object* v___x_4262_; lean_object* v___x_4263_; 
v___x_4262_ = lean_unsigned_to_nat(1u);
v___x_4263_ = lean_nat_add(v_i_4253_, v___x_4262_);
lean_dec(v_i_4253_);
v_i_4253_ = v___x_4263_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___redArg___boxed(lean_object* v_inst_4265_, lean_object* v_as_4266_, lean_object* v_bs_4267_, lean_object* v_i_4268_){
_start:
{
uint8_t v_res_4269_; lean_object* v_r_4270_; 
v_res_4269_ = l_Array_isPrefixOfAux___redArg(v_inst_4265_, v_as_4266_, v_bs_4267_, v_i_4268_);
lean_dec_ref(v_bs_4267_);
lean_dec_ref(v_as_4266_);
v_r_4270_ = lean_box(v_res_4269_);
return v_r_4270_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOfAux(lean_object* v_00_u03b1_4271_, lean_object* v_inst_4272_, lean_object* v_as_4273_, lean_object* v_bs_4274_, lean_object* v_hle_4275_, lean_object* v_i_4276_){
_start:
{
uint8_t v___x_4277_; 
v___x_4277_ = l_Array_isPrefixOfAux___redArg(v_inst_4272_, v_as_4273_, v_bs_4274_, v_i_4276_);
return v___x_4277_;
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOfAux___boxed(lean_object* v_00_u03b1_4278_, lean_object* v_inst_4279_, lean_object* v_as_4280_, lean_object* v_bs_4281_, lean_object* v_hle_4282_, lean_object* v_i_4283_){
_start:
{
uint8_t v_res_4284_; lean_object* v_r_4285_; 
v_res_4284_ = l_Array_isPrefixOfAux(v_00_u03b1_4278_, v_inst_4279_, v_as_4280_, v_bs_4281_, v_hle_4282_, v_i_4283_);
lean_dec_ref(v_bs_4281_);
lean_dec_ref(v_as_4280_);
v_r_4285_ = lean_box(v_res_4284_);
return v_r_4285_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOf___redArg(lean_object* v_inst_4286_, lean_object* v_as_4287_, lean_object* v_bs_4288_){
_start:
{
lean_object* v___x_4289_; lean_object* v___x_4290_; uint8_t v___x_4291_; 
v___x_4289_ = lean_array_get_size(v_as_4287_);
v___x_4290_ = lean_array_get_size(v_bs_4288_);
v___x_4291_ = lean_nat_dec_le(v___x_4289_, v___x_4290_);
if (v___x_4291_ == 0)
{
lean_dec_ref(v_inst_4286_);
return v___x_4291_;
}
else
{
lean_object* v___x_4292_; uint8_t v___x_4293_; 
v___x_4292_ = lean_unsigned_to_nat(0u);
v___x_4293_ = l_Array_isPrefixOfAux___redArg(v_inst_4286_, v_as_4287_, v_bs_4288_, v___x_4292_);
return v___x_4293_;
}
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOf___redArg___boxed(lean_object* v_inst_4294_, lean_object* v_as_4295_, lean_object* v_bs_4296_){
_start:
{
uint8_t v_res_4297_; lean_object* v_r_4298_; 
v_res_4297_ = l_Array_isPrefixOf___redArg(v_inst_4294_, v_as_4295_, v_bs_4296_);
lean_dec_ref(v_bs_4296_);
lean_dec_ref(v_as_4295_);
v_r_4298_ = lean_box(v_res_4297_);
return v_r_4298_;
}
}
LEAN_EXPORT uint8_t l_Array_isPrefixOf(lean_object* v_00_u03b1_4299_, lean_object* v_inst_4300_, lean_object* v_as_4301_, lean_object* v_bs_4302_){
_start:
{
uint8_t v___x_4303_; 
v___x_4303_ = l_Array_isPrefixOf___redArg(v_inst_4300_, v_as_4301_, v_bs_4302_);
return v___x_4303_;
}
}
LEAN_EXPORT lean_object* l_Array_isPrefixOf___boxed(lean_object* v_00_u03b1_4304_, lean_object* v_inst_4305_, lean_object* v_as_4306_, lean_object* v_bs_4307_){
_start:
{
uint8_t v_res_4308_; lean_object* v_r_4309_; 
v_res_4308_ = l_Array_isPrefixOf(v_00_u03b1_4304_, v_inst_4305_, v_as_4306_, v_bs_4307_);
lean_dec_ref(v_bs_4307_);
lean_dec_ref(v_as_4306_);
v_r_4309_ = lean_box(v_res_4308_);
return v_r_4309_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0___boxed(lean_object* v_i_4310_, lean_object* v_cs_4311_, lean_object* v_inst_4312_, lean_object* v_as_4313_, lean_object* v_bs_4314_, lean_object* v_f_4315_, lean_object* v_____do__lift_4316_){
_start:
{
lean_object* v_res_4317_; 
v_res_4317_ = l_Array_zipWithMAux___redArg___lam__0(v_i_4310_, v_cs_4311_, v_inst_4312_, v_as_4313_, v_bs_4314_, v_f_4315_, v_____do__lift_4316_);
lean_dec(v_i_4310_);
return v_res_4317_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg(lean_object* v_inst_4318_, lean_object* v_as_4319_, lean_object* v_bs_4320_, lean_object* v_f_4321_, lean_object* v_i_4322_, lean_object* v_cs_4323_){
_start:
{
lean_object* v_toApplicative_4324_; lean_object* v_toBind_4325_; lean_object* v_toPure_4326_; lean_object* v___x_4327_; uint8_t v___x_4328_; 
v_toApplicative_4324_ = lean_ctor_get(v_inst_4318_, 0);
v_toBind_4325_ = lean_ctor_get(v_inst_4318_, 1);
lean_inc(v_toBind_4325_);
v_toPure_4326_ = lean_ctor_get(v_toApplicative_4324_, 1);
v___x_4327_ = lean_array_get_size(v_as_4319_);
v___x_4328_ = lean_nat_dec_lt(v_i_4322_, v___x_4327_);
if (v___x_4328_ == 0)
{
lean_object* v___x_4329_; 
lean_inc(v_toPure_4326_);
lean_dec(v_toBind_4325_);
lean_dec(v_i_4322_);
lean_dec(v_f_4321_);
lean_dec_ref(v_bs_4320_);
lean_dec_ref(v_as_4319_);
lean_dec_ref(v_inst_4318_);
v___x_4329_ = lean_apply_2(v_toPure_4326_, lean_box(0), v_cs_4323_);
return v___x_4329_;
}
else
{
lean_object* v___x_4330_; uint8_t v___x_4331_; 
v___x_4330_ = lean_array_get_size(v_bs_4320_);
v___x_4331_ = lean_nat_dec_lt(v_i_4322_, v___x_4330_);
if (v___x_4331_ == 0)
{
lean_object* v___x_4332_; 
lean_inc(v_toPure_4326_);
lean_dec(v_toBind_4325_);
lean_dec(v_i_4322_);
lean_dec(v_f_4321_);
lean_dec_ref(v_bs_4320_);
lean_dec_ref(v_as_4319_);
lean_dec_ref(v_inst_4318_);
v___x_4332_ = lean_apply_2(v_toPure_4326_, lean_box(0), v_cs_4323_);
return v___x_4332_;
}
else
{
lean_object* v___f_4333_; lean_object* v_a_4334_; lean_object* v_b_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; 
lean_inc(v_f_4321_);
lean_inc_ref(v_bs_4320_);
lean_inc_ref(v_as_4319_);
lean_inc(v_i_4322_);
v___f_4333_ = lean_alloc_closure((void*)(l_Array_zipWithMAux___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_4333_, 0, v_i_4322_);
lean_closure_set(v___f_4333_, 1, v_cs_4323_);
lean_closure_set(v___f_4333_, 2, v_inst_4318_);
lean_closure_set(v___f_4333_, 3, v_as_4319_);
lean_closure_set(v___f_4333_, 4, v_bs_4320_);
lean_closure_set(v___f_4333_, 5, v_f_4321_);
v_a_4334_ = lean_array_fget(v_as_4319_, v_i_4322_);
lean_dec_ref(v_as_4319_);
v_b_4335_ = lean_array_fget(v_bs_4320_, v_i_4322_);
lean_dec(v_i_4322_);
lean_dec_ref(v_bs_4320_);
v___x_4336_ = lean_apply_2(v_f_4321_, v_a_4334_, v_b_4335_);
v___x_4337_ = lean_apply_4(v_toBind_4325_, lean_box(0), lean_box(0), v___x_4336_, v___f_4333_);
return v___x_4337_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___redArg___lam__0(lean_object* v_i_4338_, lean_object* v_cs_4339_, lean_object* v_inst_4340_, lean_object* v_as_4341_, lean_object* v_bs_4342_, lean_object* v_f_4343_, lean_object* v_____do__lift_4344_){
_start:
{
lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; 
v___x_4345_ = lean_unsigned_to_nat(1u);
v___x_4346_ = lean_nat_add(v_i_4338_, v___x_4345_);
v___x_4347_ = lean_array_push(v_cs_4339_, v_____do__lift_4344_);
v___x_4348_ = l_Array_zipWithMAux___redArg(v_inst_4340_, v_as_4341_, v_bs_4342_, v_f_4343_, v___x_4346_, v___x_4347_);
return v___x_4348_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux(lean_object* v_00_u03b1_4349_, lean_object* v_00_u03b2_4350_, lean_object* v_00_u03b3_4351_, lean_object* v_m_4352_, lean_object* v_inst_4353_, lean_object* v_as_4354_, lean_object* v_bs_4355_, lean_object* v_f_4356_, lean_object* v_i_4357_, lean_object* v_cs_4358_){
_start:
{
lean_object* v___x_4359_; 
v___x_4359_ = l_Array_zipWithMAux___redArg(v_inst_4353_, v_as_4354_, v_bs_4355_, v_f_4356_, v_i_4357_, v_cs_4358_);
return v___x_4359_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWith___redArg(lean_object* v_f_4360_, lean_object* v_as_4361_, lean_object* v_bs_4362_){
_start:
{
lean_object* v___f_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; 
v___f_4363_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4363_, 0, v_f_4360_);
v___x_4364_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4365_ = lean_unsigned_to_nat(0u);
v___x_4366_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4367_ = l_Array_zipWithMAux___redArg(v___x_4364_, v_as_4361_, v_bs_4362_, v___f_4363_, v___x_4365_, v___x_4366_);
return v___x_4367_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWith(lean_object* v_00_u03b1_4368_, lean_object* v_00_u03b2_4369_, lean_object* v_00_u03b3_4370_, lean_object* v_f_4371_, lean_object* v_as_4372_, lean_object* v_bs_4373_){
_start:
{
lean_object* v___f_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; lean_object* v___x_4377_; lean_object* v___x_4378_; 
v___f_4374_ = lean_alloc_closure((void*)(l_Array_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4374_, 0, v_f_4371_);
v___x_4375_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4376_ = lean_unsigned_to_nat(0u);
v___x_4377_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4378_ = l_Array_zipWithMAux___redArg(v___x_4375_, v_as_4372_, v_bs_4373_, v___f_4374_, v___x_4376_, v___x_4377_);
return v___x_4378_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(lean_object* v_as_4379_, lean_object* v_bs_4380_, lean_object* v_i_4381_, lean_object* v_cs_4382_){
_start:
{
lean_object* v___x_4383_; uint8_t v___x_4384_; 
v___x_4383_ = lean_array_get_size(v_as_4379_);
v___x_4384_ = lean_nat_dec_lt(v_i_4381_, v___x_4383_);
if (v___x_4384_ == 0)
{
lean_dec(v_i_4381_);
return v_cs_4382_;
}
else
{
lean_object* v___x_4385_; uint8_t v___x_4386_; 
v___x_4385_ = lean_array_get_size(v_bs_4380_);
v___x_4386_ = lean_nat_dec_lt(v_i_4381_, v___x_4385_);
if (v___x_4386_ == 0)
{
lean_dec(v_i_4381_);
return v_cs_4382_;
}
else
{
lean_object* v_a_4387_; lean_object* v_b_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4391_; lean_object* v___x_4392_; 
v_a_4387_ = lean_array_fget_borrowed(v_as_4379_, v_i_4381_);
v_b_4388_ = lean_array_fget_borrowed(v_bs_4380_, v_i_4381_);
lean_inc(v_b_4388_);
lean_inc(v_a_4387_);
v___x_4389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4389_, 0, v_a_4387_);
lean_ctor_set(v___x_4389_, 1, v_b_4388_);
v___x_4390_ = lean_unsigned_to_nat(1u);
v___x_4391_ = lean_nat_add(v_i_4381_, v___x_4390_);
lean_dec(v_i_4381_);
v___x_4392_ = lean_array_push(v_cs_4382_, v___x_4389_);
v_i_4381_ = v___x_4391_;
v_cs_4382_ = v___x_4392_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg___boxed(lean_object* v_as_4394_, lean_object* v_bs_4395_, lean_object* v_i_4396_, lean_object* v_cs_4397_){
_start:
{
lean_object* v_res_4398_; 
v_res_4398_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4394_, v_bs_4395_, v_i_4396_, v_cs_4397_);
lean_dec_ref(v_bs_4395_);
lean_dec_ref(v_as_4394_);
return v_res_4398_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___redArg(lean_object* v_as_4401_, lean_object* v_bs_4402_){
_start:
{
lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; 
v___x_4403_ = lean_unsigned_to_nat(0u);
v___x_4404_ = ((lean_object*)(l_Array_zip___redArg___closed__0));
v___x_4405_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4401_, v_bs_4402_, v___x_4403_, v___x_4404_);
return v___x_4405_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___redArg___boxed(lean_object* v_as_4406_, lean_object* v_bs_4407_){
_start:
{
lean_object* v_res_4408_; 
v_res_4408_ = l_Array_zip___redArg(v_as_4406_, v_bs_4407_);
lean_dec_ref(v_bs_4407_);
lean_dec_ref(v_as_4406_);
return v_res_4408_;
}
}
LEAN_EXPORT lean_object* l_Array_zip(lean_object* v_00_u03b1_4409_, lean_object* v_00_u03b2_4410_, lean_object* v_as_4411_, lean_object* v_bs_4412_){
_start:
{
lean_object* v___x_4413_; 
v___x_4413_ = l_Array_zip___redArg(v_as_4411_, v_bs_4412_);
return v___x_4413_;
}
}
LEAN_EXPORT lean_object* l_Array_zip___boxed(lean_object* v_00_u03b1_4414_, lean_object* v_00_u03b2_4415_, lean_object* v_as_4416_, lean_object* v_bs_4417_){
_start:
{
lean_object* v_res_4418_; 
v_res_4418_ = l_Array_zip(v_00_u03b1_4414_, v_00_u03b2_4415_, v_as_4416_, v_bs_4417_);
lean_dec_ref(v_bs_4417_);
lean_dec_ref(v_as_4416_);
return v_res_4418_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0(lean_object* v_00_u03b1_4419_, lean_object* v_00_u03b2_4420_, lean_object* v_as_4421_, lean_object* v_bs_4422_, lean_object* v_i_4423_, lean_object* v_cs_4424_){
_start:
{
lean_object* v___x_4425_; 
v___x_4425_ = l_Array_zipWithMAux___at___00Array_zip_spec__0___redArg(v_as_4421_, v_bs_4422_, v_i_4423_, v_cs_4424_);
return v___x_4425_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Array_zip_spec__0___boxed(lean_object* v_00_u03b1_4426_, lean_object* v_00_u03b2_4427_, lean_object* v_as_4428_, lean_object* v_bs_4429_, lean_object* v_i_4430_, lean_object* v_cs_4431_){
_start:
{
lean_object* v_res_4432_; 
v_res_4432_ = l_Array_zipWithMAux___at___00Array_zip_spec__0(v_00_u03b1_4426_, v_00_u03b2_4427_, v_as_4428_, v_bs_4429_, v_i_4430_, v_cs_4431_);
lean_dec_ref(v_bs_4429_);
lean_dec_ref(v_as_4428_);
return v_res_4432_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(lean_object* v_f_4433_, lean_object* v_as_4434_, lean_object* v_bs_4435_, lean_object* v_i_4436_, lean_object* v_cs_4437_){
_start:
{
lean_object* v___y_4439_; lean_object* v___y_4440_; lean_object* v___y_4447_; lean_object* v___y_4454_; lean_object* v___x_4461_; lean_object* v___x_4462_; uint8_t v___x_4463_; 
v___x_4461_ = lean_array_get_size(v_as_4434_);
v___x_4462_ = lean_array_get_size(v_bs_4435_);
v___x_4463_ = lean_nat_dec_le(v___x_4461_, v___x_4462_);
if (v___x_4463_ == 0)
{
v___y_4454_ = v___x_4461_;
goto v___jp_4453_;
}
else
{
v___y_4454_ = v___x_4462_;
goto v___jp_4453_;
}
v___jp_4438_:
{
lean_object* v___x_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; 
v___x_4441_ = lean_unsigned_to_nat(1u);
v___x_4442_ = lean_nat_add(v_i_4436_, v___x_4441_);
lean_dec(v_i_4436_);
lean_inc(v_f_4433_);
v___x_4443_ = lean_apply_2(v_f_4433_, v___y_4439_, v___y_4440_);
v___x_4444_ = lean_array_push(v_cs_4437_, v___x_4443_);
v_i_4436_ = v___x_4442_;
v_cs_4437_ = v___x_4444_;
goto _start;
}
v___jp_4446_:
{
lean_object* v___x_4448_; uint8_t v___x_4449_; 
v___x_4448_ = lean_array_get_size(v_bs_4435_);
v___x_4449_ = lean_nat_dec_lt(v_i_4436_, v___x_4448_);
if (v___x_4449_ == 0)
{
lean_object* v___x_4450_; 
v___x_4450_ = lean_box(0);
v___y_4439_ = v___y_4447_;
v___y_4440_ = v___x_4450_;
goto v___jp_4438_;
}
else
{
lean_object* v___x_4451_; lean_object* v___x_4452_; 
v___x_4451_ = lean_array_fget_borrowed(v_bs_4435_, v_i_4436_);
lean_inc(v___x_4451_);
v___x_4452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4452_, 0, v___x_4451_);
v___y_4439_ = v___y_4447_;
v___y_4440_ = v___x_4452_;
goto v___jp_4438_;
}
}
v___jp_4453_:
{
uint8_t v___x_4455_; 
v___x_4455_ = lean_nat_dec_lt(v_i_4436_, v___y_4454_);
lean_dec(v___y_4454_);
if (v___x_4455_ == 0)
{
lean_dec(v_i_4436_);
lean_dec(v_f_4433_);
return v_cs_4437_;
}
else
{
lean_object* v___x_4456_; uint8_t v___x_4457_; 
v___x_4456_ = lean_array_get_size(v_as_4434_);
v___x_4457_ = lean_nat_dec_lt(v_i_4436_, v___x_4456_);
if (v___x_4457_ == 0)
{
lean_object* v___x_4458_; 
v___x_4458_ = lean_box(0);
v___y_4447_ = v___x_4458_;
goto v___jp_4446_;
}
else
{
lean_object* v___x_4459_; lean_object* v___x_4460_; 
v___x_4459_ = lean_array_fget_borrowed(v_as_4434_, v_i_4436_);
lean_inc(v___x_4459_);
v___x_4460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4460_, 0, v___x_4459_);
v___y_4447_ = v___x_4460_;
goto v___jp_4446_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg___boxed(lean_object* v_f_4464_, lean_object* v_as_4465_, lean_object* v_bs_4466_, lean_object* v_i_4467_, lean_object* v_cs_4468_){
_start:
{
lean_object* v_res_4469_; 
v_res_4469_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4464_, v_as_4465_, v_bs_4466_, v_i_4467_, v_cs_4468_);
lean_dec_ref(v_bs_4466_);
lean_dec_ref(v_as_4465_);
return v_res_4469_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go(lean_object* v_00_u03b1_4470_, lean_object* v_00_u03b2_4471_, lean_object* v_00_u03b3_4472_, lean_object* v_f_4473_, lean_object* v_as_4474_, lean_object* v_bs_4475_, lean_object* v_i_4476_, lean_object* v_cs_4477_){
_start:
{
lean_object* v___x_4478_; 
v___x_4478_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4473_, v_as_4474_, v_bs_4475_, v_i_4476_, v_cs_4477_);
return v___x_4478_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___boxed(lean_object* v_00_u03b1_4479_, lean_object* v_00_u03b2_4480_, lean_object* v_00_u03b3_4481_, lean_object* v_f_4482_, lean_object* v_as_4483_, lean_object* v_bs_4484_, lean_object* v_i_4485_, lean_object* v_cs_4486_){
_start:
{
lean_object* v_res_4487_; 
v_res_4487_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go(v_00_u03b1_4479_, v_00_u03b2_4480_, v_00_u03b3_4481_, v_f_4482_, v_as_4483_, v_bs_4484_, v_i_4485_, v_cs_4486_);
lean_dec_ref(v_bs_4484_);
lean_dec_ref(v_as_4483_);
return v_res_4487_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg(lean_object* v_f_4488_, lean_object* v_as_4489_, lean_object* v_bs_4490_){
_start:
{
lean_object* v___x_4491_; lean_object* v___x_4492_; lean_object* v___x_4493_; 
v___x_4491_ = lean_unsigned_to_nat(0u);
v___x_4492_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4493_ = l___private_Init_Data_Array_Basic_0__Array_zipWithAll_go___redArg(v_f_4488_, v_as_4489_, v_bs_4490_, v___x_4491_, v___x_4492_);
return v___x_4493_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___redArg___boxed(lean_object* v_f_4494_, lean_object* v_as_4495_, lean_object* v_bs_4496_){
_start:
{
lean_object* v_res_4497_; 
v_res_4497_ = l_Array_zipWithAll___redArg(v_f_4494_, v_as_4495_, v_bs_4496_);
lean_dec_ref(v_bs_4496_);
lean_dec_ref(v_as_4495_);
return v_res_4497_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll(lean_object* v_00_u03b1_4498_, lean_object* v_00_u03b2_4499_, lean_object* v_00_u03b3_4500_, lean_object* v_f_4501_, lean_object* v_as_4502_, lean_object* v_bs_4503_){
_start:
{
lean_object* v___x_4504_; 
v___x_4504_ = l_Array_zipWithAll___redArg(v_f_4501_, v_as_4502_, v_bs_4503_);
return v___x_4504_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithAll___boxed(lean_object* v_00_u03b1_4505_, lean_object* v_00_u03b2_4506_, lean_object* v_00_u03b3_4507_, lean_object* v_f_4508_, lean_object* v_as_4509_, lean_object* v_bs_4510_){
_start:
{
lean_object* v_res_4511_; 
v_res_4511_ = l_Array_zipWithAll(v_00_u03b1_4505_, v_00_u03b2_4506_, v_00_u03b3_4507_, v_f_4508_, v_as_4509_, v_bs_4510_);
lean_dec_ref(v_bs_4510_);
lean_dec_ref(v_as_4509_);
return v_res_4511_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithM___redArg(lean_object* v_inst_4512_, lean_object* v_f_4513_, lean_object* v_as_4514_, lean_object* v_bs_4515_){
_start:
{
lean_object* v___x_4516_; lean_object* v___x_4517_; lean_object* v___x_4518_; 
v___x_4516_ = lean_unsigned_to_nat(0u);
v___x_4517_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4518_ = l_Array_zipWithMAux___redArg(v_inst_4512_, v_as_4514_, v_bs_4515_, v_f_4513_, v___x_4516_, v___x_4517_);
return v___x_4518_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithM(lean_object* v_00_u03b1_4519_, lean_object* v_00_u03b2_4520_, lean_object* v_00_u03b3_4521_, lean_object* v_m_4522_, lean_object* v_inst_4523_, lean_object* v_f_4524_, lean_object* v_as_4525_, lean_object* v_bs_4526_){
_start:
{
lean_object* v___x_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; 
v___x_4527_ = lean_unsigned_to_nat(0u);
v___x_4528_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4529_ = l_Array_zipWithMAux___redArg(v_inst_4523_, v_as_4525_, v_bs_4526_, v_f_4524_, v___x_4527_, v___x_4528_);
return v___x_4529_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(lean_object* v_as_4530_, size_t v_i_4531_, size_t v_stop_4532_, lean_object* v_b_4533_){
_start:
{
uint8_t v___x_4534_; 
v___x_4534_ = lean_usize_dec_eq(v_i_4531_, v_stop_4532_);
if (v___x_4534_ == 0)
{
lean_object* v_fst_4535_; lean_object* v_snd_4536_; lean_object* v___x_4537_; lean_object* v_fst_4538_; lean_object* v_snd_4539_; lean_object* v___x_4541_; uint8_t v_isShared_4542_; uint8_t v_isSharedCheck_4551_; 
v_fst_4535_ = lean_ctor_get(v_b_4533_, 0);
lean_inc(v_fst_4535_);
v_snd_4536_ = lean_ctor_get(v_b_4533_, 1);
lean_inc(v_snd_4536_);
lean_dec_ref(v_b_4533_);
v___x_4537_ = lean_array_uget(v_as_4530_, v_i_4531_);
v_fst_4538_ = lean_ctor_get(v___x_4537_, 0);
v_snd_4539_ = lean_ctor_get(v___x_4537_, 1);
v_isSharedCheck_4551_ = !lean_is_exclusive(v___x_4537_);
if (v_isSharedCheck_4551_ == 0)
{
v___x_4541_ = v___x_4537_;
v_isShared_4542_ = v_isSharedCheck_4551_;
goto v_resetjp_4540_;
}
else
{
lean_inc(v_snd_4539_);
lean_inc(v_fst_4538_);
lean_dec(v___x_4537_);
v___x_4541_ = lean_box(0);
v_isShared_4542_ = v_isSharedCheck_4551_;
goto v_resetjp_4540_;
}
v_resetjp_4540_:
{
lean_object* v___x_4543_; lean_object* v___x_4544_; lean_object* v___x_4546_; 
v___x_4543_ = lean_array_push(v_fst_4535_, v_fst_4538_);
v___x_4544_ = lean_array_push(v_snd_4536_, v_snd_4539_);
if (v_isShared_4542_ == 0)
{
lean_ctor_set(v___x_4541_, 1, v___x_4544_);
lean_ctor_set(v___x_4541_, 0, v___x_4543_);
v___x_4546_ = v___x_4541_;
goto v_reusejp_4545_;
}
else
{
lean_object* v_reuseFailAlloc_4550_; 
v_reuseFailAlloc_4550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4550_, 0, v___x_4543_);
lean_ctor_set(v_reuseFailAlloc_4550_, 1, v___x_4544_);
v___x_4546_ = v_reuseFailAlloc_4550_;
goto v_reusejp_4545_;
}
v_reusejp_4545_:
{
size_t v___x_4547_; size_t v___x_4548_; 
v___x_4547_ = ((size_t)1ULL);
v___x_4548_ = lean_usize_add(v_i_4531_, v___x_4547_);
v_i_4531_ = v___x_4548_;
v_b_4533_ = v___x_4546_;
goto _start;
}
}
}
else
{
return v_b_4533_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg___boxed(lean_object* v_as_4552_, lean_object* v_i_4553_, lean_object* v_stop_4554_, lean_object* v_b_4555_){
_start:
{
size_t v_i_boxed_4556_; size_t v_stop_boxed_4557_; lean_object* v_res_4558_; 
v_i_boxed_4556_ = lean_unbox_usize(v_i_4553_);
lean_dec(v_i_4553_);
v_stop_boxed_4557_ = lean_unbox_usize(v_stop_4554_);
lean_dec(v_stop_4554_);
v_res_4558_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4552_, v_i_boxed_4556_, v_stop_boxed_4557_, v_b_4555_);
lean_dec_ref(v_as_4552_);
return v_res_4558_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip___redArg(lean_object* v_as_4559_){
_start:
{
lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; uint8_t v___x_4563_; 
v___x_4560_ = lean_unsigned_to_nat(0u);
v___x_4561_ = ((lean_object*)(l_Array_partition___redArg___closed__0));
v___x_4562_ = lean_array_get_size(v_as_4559_);
v___x_4563_ = lean_nat_dec_lt(v___x_4560_, v___x_4562_);
if (v___x_4563_ == 0)
{
return v___x_4561_;
}
else
{
size_t v___x_4564_; size_t v___x_4565_; lean_object* v___x_4566_; 
v___x_4564_ = ((size_t)0ULL);
v___x_4565_ = lean_usize_of_nat(v___x_4562_);
v___x_4566_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4559_, v___x_4564_, v___x_4565_, v___x_4561_);
return v___x_4566_;
}
}
}
LEAN_EXPORT lean_object* l_Array_unzip___redArg___boxed(lean_object* v_as_4567_){
_start:
{
lean_object* v_res_4568_; 
v_res_4568_ = l_Array_unzip___redArg(v_as_4567_);
lean_dec_ref(v_as_4567_);
return v_res_4568_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip(lean_object* v_00_u03b1_4569_, lean_object* v_00_u03b2_4570_, lean_object* v_as_4571_){
_start:
{
lean_object* v___x_4572_; 
v___x_4572_ = l_Array_unzip___redArg(v_as_4571_);
return v___x_4572_;
}
}
LEAN_EXPORT lean_object* l_Array_unzip___boxed(lean_object* v_00_u03b1_4573_, lean_object* v_00_u03b2_4574_, lean_object* v_as_4575_){
_start:
{
lean_object* v_res_4576_; 
v_res_4576_ = l_Array_unzip(v_00_u03b1_4573_, v_00_u03b2_4574_, v_as_4575_);
lean_dec_ref(v_as_4575_);
return v_res_4576_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0(lean_object* v_00_u03b1_4577_, lean_object* v_00_u03b2_4578_, lean_object* v_as_4579_, size_t v_i_4580_, size_t v_stop_4581_, lean_object* v_b_4582_){
_start:
{
lean_object* v___x_4583_; 
v___x_4583_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___redArg(v_as_4579_, v_i_4580_, v_stop_4581_, v_b_4582_);
return v___x_4583_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0___boxed(lean_object* v_00_u03b1_4584_, lean_object* v_00_u03b2_4585_, lean_object* v_as_4586_, lean_object* v_i_4587_, lean_object* v_stop_4588_, lean_object* v_b_4589_){
_start:
{
size_t v_i_boxed_4590_; size_t v_stop_boxed_4591_; lean_object* v_res_4592_; 
v_i_boxed_4590_ = lean_unbox_usize(v_i_4587_);
lean_dec(v_i_4587_);
v_stop_boxed_4591_ = lean_unbox_usize(v_stop_4588_);
lean_dec(v_stop_4588_);
v_res_4592_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_unzip_spec__0(v_00_u03b1_4584_, v_00_u03b2_4585_, v_as_4586_, v_i_boxed_4590_, v_stop_boxed_4591_, v_b_4589_);
lean_dec_ref(v_as_4586_);
return v_res_4592_;
}
}
LEAN_EXPORT lean_object* l_Array_replace___redArg(lean_object* v_inst_4593_, lean_object* v_xs_4594_, lean_object* v_a_4595_, lean_object* v_b_4596_){
_start:
{
lean_object* v___x_4597_; 
v___x_4597_ = l_Array_finIdxOf_x3f___redArg(v_inst_4593_, v_xs_4594_, v_a_4595_);
if (!lean_is_scalar(v___x_4597_))
{
lean_object* v_val_4598_; lean_object* v___x_4599_; 
v_val_4598_ = lean_ctor_get(v___x_4597_, 0);
lean_inc(v_val_4598_);
lean_dec_ref_known(v___x_4597_, 1);
v___x_4599_ = lean_array_fset(v_xs_4594_, v_val_4598_, v_b_4596_);
lean_dec(v_val_4598_);
return v___x_4599_;
}
else
{
lean_dec(v_b_4596_);
return v_xs_4594_;
}
}
}
LEAN_EXPORT lean_object* l_Array_replace(lean_object* v_00_u03b1_4600_, lean_object* v_inst_4601_, lean_object* v_xs_4602_, lean_object* v_a_4603_, lean_object* v_b_4604_){
_start:
{
lean_object* v___x_4605_; 
v___x_4605_ = l_Array_replace___redArg(v_inst_4601_, v_xs_4602_, v_a_4603_, v_b_4604_);
return v___x_4605_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT___redArg(){
_start:
{
lean_object* v___x_4607_; 
v___x_4607_ = lean_box(0);
return v___x_4607_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT___redArg___boxed(lean_object* v___dummy_4608_){
_start:
{
lean_object* v_res_4609_; 
v_res_4609_ = l_Array_instLT___redArg();
return v_res_4609_;
}
}
LEAN_EXPORT lean_object* l_Array_instLT(lean_object* v_00_u03b1_4610_, lean_object* v_inst_4611_){
_start:
{
lean_object* v___x_4612_; 
v___x_4612_ = lean_box(0);
return v___x_4612_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE___redArg(){
_start:
{
lean_object* v___x_4614_; 
v___x_4614_ = lean_box(0);
return v___x_4614_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE___redArg___boxed(lean_object* v___dummy_4615_){
_start:
{
lean_object* v_res_4616_; 
v_res_4616_ = l_Array_instLE___redArg();
return v_res_4616_;
}
}
LEAN_EXPORT lean_object* l_Array_instLE(lean_object* v_00_u03b1_4617_, lean_object* v_inst_4618_){
_start:
{
lean_object* v___x_4619_; 
v___x_4619_ = lean_box(0);
return v___x_4619_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___redArg(lean_object* v_n_4620_, lean_object* v_a_4621_, lean_object* v_xs_4622_){
_start:
{
lean_object* v___x_4623_; lean_object* v___x_4624_; lean_object* v___x_4625_; lean_object* v___x_4626_; 
v___x_4623_ = lean_array_get_size(v_xs_4622_);
v___x_4624_ = lean_nat_sub(v_n_4620_, v___x_4623_);
v___x_4625_ = lean_mk_array(v___x_4624_, v_a_4621_);
v___x_4626_ = l_Array_append___redArg(v___x_4625_, v_xs_4622_);
return v___x_4626_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___redArg___boxed(lean_object* v_n_4627_, lean_object* v_a_4628_, lean_object* v_xs_4629_){
_start:
{
lean_object* v_res_4630_; 
v_res_4630_ = l_Array_leftpad___redArg(v_n_4627_, v_a_4628_, v_xs_4629_);
lean_dec_ref(v_xs_4629_);
lean_dec(v_n_4627_);
return v_res_4630_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad(lean_object* v_00_u03b1_4631_, lean_object* v_n_4632_, lean_object* v_a_4633_, lean_object* v_xs_4634_){
_start:
{
lean_object* v___x_4635_; 
v___x_4635_ = l_Array_leftpad___redArg(v_n_4632_, v_a_4633_, v_xs_4634_);
return v___x_4635_;
}
}
LEAN_EXPORT lean_object* l_Array_leftpad___boxed(lean_object* v_00_u03b1_4636_, lean_object* v_n_4637_, lean_object* v_a_4638_, lean_object* v_xs_4639_){
_start:
{
lean_object* v_res_4640_; 
v_res_4640_ = l_Array_leftpad(v_00_u03b1_4636_, v_n_4637_, v_a_4638_, v_xs_4639_);
lean_dec_ref(v_xs_4639_);
lean_dec(v_n_4637_);
return v_res_4640_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___redArg(lean_object* v_n_4641_, lean_object* v_a_4642_, lean_object* v_xs_4643_){
_start:
{
lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; 
v___x_4644_ = lean_array_get_size(v_xs_4643_);
v___x_4645_ = lean_nat_sub(v_n_4641_, v___x_4644_);
v___x_4646_ = lean_mk_array(v___x_4645_, v_a_4642_);
v___x_4647_ = l_Array_append___redArg(v_xs_4643_, v___x_4646_);
lean_dec_ref(v___x_4646_);
return v___x_4647_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___redArg___boxed(lean_object* v_n_4648_, lean_object* v_a_4649_, lean_object* v_xs_4650_){
_start:
{
lean_object* v_res_4651_; 
v_res_4651_ = l_Array_rightpad___redArg(v_n_4648_, v_a_4649_, v_xs_4650_);
lean_dec(v_n_4648_);
return v_res_4651_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad(lean_object* v_00_u03b1_4652_, lean_object* v_n_4653_, lean_object* v_a_4654_, lean_object* v_xs_4655_){
_start:
{
lean_object* v___x_4656_; 
v___x_4656_ = l_Array_rightpad___redArg(v_n_4653_, v_a_4654_, v_xs_4655_);
return v___x_4656_;
}
}
LEAN_EXPORT lean_object* l_Array_rightpad___boxed(lean_object* v_00_u03b1_4657_, lean_object* v_n_4658_, lean_object* v_a_4659_, lean_object* v_xs_4660_){
_start:
{
lean_object* v_res_4661_; 
v_res_4661_ = l_Array_rightpad(v_00_u03b1_4657_, v_n_4658_, v_a_4659_, v_xs_4660_);
lean_dec(v_n_4658_);
return v_res_4661_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0(lean_object* v_x_4662_){
_start:
{
lean_inc(v_x_4662_);
return v_x_4662_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg___lam__0___boxed(lean_object* v_x_4663_){
_start:
{
lean_object* v_res_4664_; 
v_res_4664_ = l_Array_reduceOption___redArg___lam__0(v_x_4663_);
lean_dec(v_x_4663_);
return v_res_4664_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption___redArg(lean_object* v_as_4666_){
_start:
{
lean_object* v___f_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; lean_object* v___x_4671_; 
v___f_4667_ = ((lean_object*)(l_Array_reduceOption___redArg___closed__0));
v___x_4668_ = lean_unsigned_to_nat(0u);
v___x_4669_ = lean_array_get_size(v_as_4666_);
v___x_4670_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4671_ = l_Array_filterMapM___redArg(v___x_4670_, v___f_4667_, v_as_4666_, v___x_4668_, v___x_4669_);
return v___x_4671_;
}
}
LEAN_EXPORT lean_object* l_Array_reduceOption(lean_object* v_00_u03b1_4672_, lean_object* v_as_4673_){
_start:
{
lean_object* v___f_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; lean_object* v___x_4678_; 
v___f_4674_ = ((lean_object*)(l_Array_reduceOption___redArg___closed__0));
v___x_4675_ = lean_unsigned_to_nat(0u);
v___x_4676_ = lean_array_get_size(v_as_4673_);
v___x_4677_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4678_ = l_Array_filterMapM___redArg(v___x_4677_, v___f_4674_, v_as_4673_, v___x_4675_, v___x_4676_);
return v___x_4678_;
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg___lam__0(lean_object* v_inst_4679_, lean_object* v_x1_4680_, lean_object* v_x2_4681_){
_start:
{
lean_object* v_fst_4682_; lean_object* v_snd_4683_; lean_object* v___x_4684_; uint8_t v___x_4685_; 
v_fst_4682_ = lean_ctor_get(v_x1_4680_, 0);
v_snd_4683_ = lean_ctor_get(v_x1_4680_, 1);
lean_inc(v_fst_4682_);
lean_inc(v_x2_4681_);
v___x_4684_ = lean_apply_2(v_inst_4679_, v_x2_4681_, v_fst_4682_);
v___x_4685_ = lean_unbox(v___x_4684_);
if (v___x_4685_ == 0)
{
lean_object* v___x_4687_; uint8_t v_isShared_4688_; uint8_t v_isSharedCheck_4693_; 
lean_inc(v_snd_4683_);
lean_inc(v_fst_4682_);
v_isSharedCheck_4693_ = !lean_is_exclusive(v_x1_4680_);
if (v_isSharedCheck_4693_ == 0)
{
lean_object* v_unused_4694_; lean_object* v_unused_4695_; 
v_unused_4694_ = lean_ctor_get(v_x1_4680_, 1);
lean_dec(v_unused_4694_);
v_unused_4695_ = lean_ctor_get(v_x1_4680_, 0);
lean_dec(v_unused_4695_);
v___x_4687_ = v_x1_4680_;
v_isShared_4688_ = v_isSharedCheck_4693_;
goto v_resetjp_4686_;
}
else
{
lean_dec(v_x1_4680_);
v___x_4687_ = lean_box(0);
v_isShared_4688_ = v_isSharedCheck_4693_;
goto v_resetjp_4686_;
}
v_resetjp_4686_:
{
lean_object* v___x_4689_; lean_object* v___x_4691_; 
v___x_4689_ = lean_array_push(v_snd_4683_, v_fst_4682_);
if (v_isShared_4688_ == 0)
{
lean_ctor_set(v___x_4687_, 1, v___x_4689_);
lean_ctor_set(v___x_4687_, 0, v_x2_4681_);
v___x_4691_ = v___x_4687_;
goto v_reusejp_4690_;
}
else
{
lean_object* v_reuseFailAlloc_4692_; 
v_reuseFailAlloc_4692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4692_, 0, v_x2_4681_);
lean_ctor_set(v_reuseFailAlloc_4692_, 1, v___x_4689_);
v___x_4691_ = v_reuseFailAlloc_4692_;
goto v_reusejp_4690_;
}
v_reusejp_4690_:
{
return v___x_4691_;
}
}
}
else
{
lean_dec(v_x2_4681_);
return v_x1_4680_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps___redArg(lean_object* v_inst_4696_, lean_object* v_as_4697_){
_start:
{
lean_object* v___x_4698_; lean_object* v___x_4699_; uint8_t v___x_4700_; 
v___x_4698_ = lean_unsigned_to_nat(0u);
v___x_4699_ = lean_array_get_size(v_as_4697_);
v___x_4700_ = lean_nat_dec_lt(v___x_4698_, v___x_4699_);
if (v___x_4700_ == 0)
{
lean_object* v___x_4701_; 
lean_dec_ref(v_as_4697_);
lean_dec_ref(v_inst_4696_);
v___x_4701_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
return v___x_4701_;
}
else
{
lean_object* v___f_4702_; lean_object* v___x_4703_; lean_object* v___x_4704_; lean_object* v___x_4705_; lean_object* v___x_4706_; size_t v___x_4707_; size_t v___x_4708_; lean_object* v___x_4709_; lean_object* v_fst_4710_; lean_object* v_snd_4711_; lean_object* v___x_4712_; 
v___f_4702_ = lean_alloc_closure((void*)(l_Array_eraseReps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4702_, 0, v_inst_4696_);
v___x_4703_ = lean_array_fget_borrowed(v_as_4697_, v___x_4698_);
v___x_4704_ = ((lean_object*)(l_Array_filter___redArg___closed__0));
v___x_4705_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
lean_inc(v___x_4703_);
v___x_4706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4706_, 0, v___x_4703_);
lean_ctor_set(v___x_4706_, 1, v___x_4704_);
v___x_4707_ = ((size_t)0ULL);
v___x_4708_ = lean_usize_of_nat(v___x_4699_);
v___x_4709_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4705_, v___f_4702_, v_as_4697_, v___x_4707_, v___x_4708_, v___x_4706_);
v_fst_4710_ = lean_ctor_get(v___x_4709_, 0);
lean_inc(v_fst_4710_);
v_snd_4711_ = lean_ctor_get(v___x_4709_, 1);
lean_inc(v_snd_4711_);
lean_dec(v___x_4709_);
v___x_4712_ = lean_array_push(v_snd_4711_, v_fst_4710_);
return v___x_4712_;
}
}
}
LEAN_EXPORT lean_object* l_Array_eraseReps(lean_object* v_00_u03b1_4713_, lean_object* v_inst_4714_, lean_object* v_as_4715_){
_start:
{
lean_object* v___x_4716_; 
v___x_4716_ = l_Array_eraseReps___redArg(v_inst_4714_, v_as_4715_);
return v___x_4716_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(lean_object* v_inst_4717_, lean_object* v_as_4718_, lean_object* v_a_4719_, lean_object* v_x_4720_){
_start:
{
lean_object* v_zero_4721_; uint8_t v_isZero_4722_; 
v_zero_4721_ = lean_unsigned_to_nat(0u);
v_isZero_4722_ = lean_nat_dec_eq(v_x_4720_, v_zero_4721_);
if (v_isZero_4722_ == 1)
{
lean_dec(v_x_4720_);
lean_dec(v_a_4719_);
lean_dec_ref(v_inst_4717_);
return v_isZero_4722_;
}
else
{
lean_object* v_one_4723_; lean_object* v_n_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; uint8_t v___x_4727_; 
v_one_4723_ = lean_unsigned_to_nat(1u);
v_n_4724_ = lean_nat_sub(v_x_4720_, v_one_4723_);
lean_dec(v_x_4720_);
v___x_4725_ = lean_array_fget_borrowed(v_as_4718_, v_n_4724_);
lean_inc_ref(v_inst_4717_);
lean_inc(v___x_4725_);
lean_inc(v_a_4719_);
v___x_4726_ = lean_apply_2(v_inst_4717_, v_a_4719_, v___x_4725_);
v___x_4727_ = lean_unbox(v___x_4726_);
if (v___x_4727_ == 0)
{
v_x_4720_ = v_n_4724_;
goto _start;
}
else
{
lean_dec(v_n_4724_);
lean_dec(v_a_4719_);
lean_dec_ref(v_inst_4717_);
return v_isZero_4722_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg___boxed(lean_object* v_inst_4729_, lean_object* v_as_4730_, lean_object* v_a_4731_, lean_object* v_x_4732_){
_start:
{
uint8_t v_res_4733_; lean_object* v_r_4734_; 
v_res_4733_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4729_, v_as_4730_, v_a_4731_, v_x_4732_);
lean_dec_ref(v_as_4730_);
v_r_4734_ = lean_box(v_res_4733_);
return v_r_4734_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux(lean_object* v_00_u03b1_4735_, lean_object* v_inst_4736_, lean_object* v_as_4737_, lean_object* v_a_4738_, lean_object* v_x_4739_, lean_object* v_x_4740_){
_start:
{
uint8_t v___x_4741_; 
v___x_4741_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4736_, v_as_4737_, v_a_4738_, v_x_4739_);
return v___x_4741_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___boxed(lean_object* v_00_u03b1_4742_, lean_object* v_inst_4743_, lean_object* v_as_4744_, lean_object* v_a_4745_, lean_object* v_x_4746_, lean_object* v_x_4747_){
_start:
{
uint8_t v_res_4748_; lean_object* v_r_4749_; 
v_res_4748_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux(v_00_u03b1_4742_, v_inst_4743_, v_as_4744_, v_a_4745_, v_x_4746_, v_x_4747_);
lean_dec_ref(v_as_4744_);
v_r_4749_ = lean_box(v_res_4748_);
return v_r_4749_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(lean_object* v_inst_4750_, lean_object* v_as_4751_, lean_object* v_i_4752_){
_start:
{
lean_object* v___x_4753_; uint8_t v___x_4754_; 
v___x_4753_ = lean_array_get_size(v_as_4751_);
v___x_4754_ = lean_nat_dec_lt(v_i_4752_, v___x_4753_);
if (v___x_4754_ == 0)
{
uint8_t v___x_4755_; 
lean_dec(v_i_4752_);
lean_dec_ref(v_inst_4750_);
v___x_4755_ = 1;
return v___x_4755_;
}
else
{
lean_object* v___x_4756_; uint8_t v___x_4757_; 
v___x_4756_ = lean_array_fget_borrowed(v_as_4751_, v_i_4752_);
lean_inc(v_i_4752_);
lean_inc(v___x_4756_);
lean_inc_ref(v_inst_4750_);
v___x_4757_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___redArg(v_inst_4750_, v_as_4751_, v___x_4756_, v_i_4752_);
if (v___x_4757_ == 0)
{
lean_dec(v_i_4752_);
lean_dec_ref(v_inst_4750_);
return v___x_4757_;
}
else
{
lean_object* v___x_4758_; lean_object* v___x_4759_; 
v___x_4758_ = lean_unsigned_to_nat(1u);
v___x_4759_ = lean_nat_add(v_i_4752_, v___x_4758_);
lean_dec(v_i_4752_);
v_i_4752_ = v___x_4759_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg___boxed(lean_object* v_inst_4761_, lean_object* v_as_4762_, lean_object* v_i_4763_){
_start:
{
uint8_t v_res_4764_; lean_object* v_r_4765_; 
v_res_4764_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4761_, v_as_4762_, v_i_4763_);
lean_dec_ref(v_as_4762_);
v_r_4765_ = lean_box(v_res_4764_);
return v_r_4765_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux(lean_object* v_00_u03b1_4766_, lean_object* v_inst_4767_, lean_object* v_as_4768_, lean_object* v_i_4769_){
_start:
{
uint8_t v___x_4770_; 
v___x_4770_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4767_, v_as_4768_, v_i_4769_);
return v___x_4770_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___boxed(lean_object* v_00_u03b1_4771_, lean_object* v_inst_4772_, lean_object* v_as_4773_, lean_object* v_i_4774_){
_start:
{
uint8_t v_res_4775_; lean_object* v_r_4776_; 
v_res_4775_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux(v_00_u03b1_4771_, v_inst_4772_, v_as_4773_, v_i_4774_);
lean_dec_ref(v_as_4773_);
v_r_4776_ = lean_box(v_res_4775_);
return v_r_4776_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff___redArg(lean_object* v_inst_4777_, lean_object* v_as_4778_){
_start:
{
lean_object* v___x_4779_; uint8_t v___x_4780_; 
v___x_4779_ = lean_unsigned_to_nat(0u);
v___x_4780_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___redArg(v_inst_4777_, v_as_4778_, v___x_4779_);
return v___x_4780_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___redArg___boxed(lean_object* v_inst_4781_, lean_object* v_as_4782_){
_start:
{
uint8_t v_res_4783_; lean_object* v_r_4784_; 
v_res_4783_ = l_Array_allDiff___redArg(v_inst_4781_, v_as_4782_);
lean_dec_ref(v_as_4782_);
v_r_4784_ = lean_box(v_res_4783_);
return v_r_4784_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff(lean_object* v_00_u03b1_4785_, lean_object* v_inst_4786_, lean_object* v_as_4787_){
_start:
{
uint8_t v___x_4788_; 
v___x_4788_ = l_Array_allDiff___redArg(v_inst_4786_, v_as_4787_);
return v___x_4788_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___boxed(lean_object* v_00_u03b1_4789_, lean_object* v_inst_4790_, lean_object* v_as_4791_){
_start:
{
uint8_t v_res_4792_; lean_object* v_r_4793_; 
v_res_4792_ = l_Array_allDiff(v_00_u03b1_4789_, v_inst_4790_, v_as_4791_);
lean_dec_ref(v_as_4791_);
v_r_4793_ = lean_box(v_res_4792_);
return v_r_4793_;
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0(uint8_t v___x_4794_, lean_object* v_x1_4795_, lean_object* v_x2_4796_){
_start:
{
lean_object* v_fst_4797_; uint8_t v___x_4798_; 
v_fst_4797_ = lean_ctor_get(v_x1_4795_, 0);
v___x_4798_ = lean_unbox(v_fst_4797_);
if (v___x_4798_ == 0)
{
lean_object* v_snd_4799_; lean_object* v___x_4801_; uint8_t v_isShared_4802_; uint8_t v_isSharedCheck_4807_; 
lean_dec(v_x2_4796_);
v_snd_4799_ = lean_ctor_get(v_x1_4795_, 1);
v_isSharedCheck_4807_ = !lean_is_exclusive(v_x1_4795_);
if (v_isSharedCheck_4807_ == 0)
{
lean_object* v_unused_4808_; 
v_unused_4808_ = lean_ctor_get(v_x1_4795_, 0);
lean_dec(v_unused_4808_);
v___x_4801_ = v_x1_4795_;
v_isShared_4802_ = v_isSharedCheck_4807_;
goto v_resetjp_4800_;
}
else
{
lean_inc(v_snd_4799_);
lean_dec(v_x1_4795_);
v___x_4801_ = lean_box(0);
v_isShared_4802_ = v_isSharedCheck_4807_;
goto v_resetjp_4800_;
}
v_resetjp_4800_:
{
lean_object* v___x_4803_; lean_object* v___x_4805_; 
v___x_4803_ = lean_box(v___x_4794_);
if (v_isShared_4802_ == 0)
{
lean_ctor_set(v___x_4801_, 0, v___x_4803_);
v___x_4805_ = v___x_4801_;
goto v_reusejp_4804_;
}
else
{
lean_object* v_reuseFailAlloc_4806_; 
v_reuseFailAlloc_4806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4806_, 0, v___x_4803_);
lean_ctor_set(v_reuseFailAlloc_4806_, 1, v_snd_4799_);
v___x_4805_ = v_reuseFailAlloc_4806_;
goto v_reusejp_4804_;
}
v_reusejp_4804_:
{
return v___x_4805_;
}
}
}
else
{
lean_object* v_snd_4809_; lean_object* v___x_4811_; uint8_t v_isShared_4812_; uint8_t v_isSharedCheck_4819_; 
v_snd_4809_ = lean_ctor_get(v_x1_4795_, 1);
v_isSharedCheck_4819_ = !lean_is_exclusive(v_x1_4795_);
if (v_isSharedCheck_4819_ == 0)
{
lean_object* v_unused_4820_; 
v_unused_4820_ = lean_ctor_get(v_x1_4795_, 0);
lean_dec(v_unused_4820_);
v___x_4811_ = v_x1_4795_;
v_isShared_4812_ = v_isSharedCheck_4819_;
goto v_resetjp_4810_;
}
else
{
lean_inc(v_snd_4809_);
lean_dec(v_x1_4795_);
v___x_4811_ = lean_box(0);
v_isShared_4812_ = v_isSharedCheck_4819_;
goto v_resetjp_4810_;
}
v_resetjp_4810_:
{
uint8_t v___x_4813_; lean_object* v___x_4814_; lean_object* v___x_4815_; lean_object* v___x_4817_; 
v___x_4813_ = 0;
v___x_4814_ = lean_array_push(v_snd_4809_, v_x2_4796_);
v___x_4815_ = lean_box(v___x_4813_);
if (v_isShared_4812_ == 0)
{
lean_ctor_set(v___x_4811_, 1, v___x_4814_);
lean_ctor_set(v___x_4811_, 0, v___x_4815_);
v___x_4817_ = v___x_4811_;
goto v_reusejp_4816_;
}
else
{
lean_object* v_reuseFailAlloc_4818_; 
v_reuseFailAlloc_4818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4818_, 0, v___x_4815_);
lean_ctor_set(v_reuseFailAlloc_4818_, 1, v___x_4814_);
v___x_4817_ = v_reuseFailAlloc_4818_;
goto v_reusejp_4816_;
}
v_reusejp_4816_:
{
return v___x_4817_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg___lam__0___boxed(lean_object* v___x_4821_, lean_object* v_x1_4822_, lean_object* v_x2_4823_){
_start:
{
uint8_t v___x_137__boxed_4824_; lean_object* v_res_4825_; 
v___x_137__boxed_4824_ = lean_unbox(v___x_4821_);
v_res_4825_ = l_Array_getEvenElems___redArg___lam__0(v___x_137__boxed_4824_, v_x1_4822_, v_x2_4823_);
return v_res_4825_;
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems___redArg(lean_object* v_as_4826_){
_start:
{
lean_object* v___x_4827_; lean_object* v___x_4828_; lean_object* v___x_4829_; lean_object* v___x_4830_; uint8_t v___x_4831_; 
v___x_4827_ = lean_unsigned_to_nat(0u);
v___x_4828_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_4829_ = lean_array_get_size(v_as_4826_);
v___x_4830_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4831_ = lean_nat_dec_lt(v___x_4827_, v___x_4829_);
if (v___x_4831_ == 0)
{
lean_dec_ref(v_as_4826_);
return v___x_4828_;
}
else
{
lean_object* v___x_4832_; lean_object* v___f_4833_; lean_object* v___x_4834_; lean_object* v___x_4835_; size_t v___x_4836_; size_t v___x_4837_; lean_object* v___x_4838_; lean_object* v_snd_4839_; 
v___x_4832_ = lean_box(v___x_4831_);
v___f_4833_ = lean_alloc_closure((void*)(l_Array_getEvenElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4833_, 0, v___x_4832_);
v___x_4834_ = lean_box(v___x_4831_);
v___x_4835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4835_, 0, v___x_4834_);
lean_ctor_set(v___x_4835_, 1, v___x_4828_);
v___x_4836_ = ((size_t)0ULL);
v___x_4837_ = lean_usize_of_nat(v___x_4829_);
v___x_4838_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4830_, v___f_4833_, v_as_4826_, v___x_4836_, v___x_4837_, v___x_4835_);
v_snd_4839_ = lean_ctor_get(v___x_4838_, 1);
lean_inc(v_snd_4839_);
lean_dec(v___x_4838_);
return v_snd_4839_;
}
}
}
LEAN_EXPORT lean_object* l_Array_getEvenElems(lean_object* v_00_u03b1_4840_, lean_object* v_as_4841_){
_start:
{
lean_object* v___x_4842_; lean_object* v___x_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; uint8_t v___x_4846_; 
v___x_4842_ = lean_unsigned_to_nat(0u);
v___x_4843_ = ((lean_object*)(l_Array_instEmptyCollection___redArg___closed__0));
v___x_4844_ = lean_array_get_size(v_as_4841_);
v___x_4845_ = ((lean_object*)(l_Array_foldl___redArg___closed__9));
v___x_4846_ = lean_nat_dec_lt(v___x_4842_, v___x_4844_);
if (v___x_4846_ == 0)
{
lean_dec_ref(v_as_4841_);
return v___x_4843_;
}
else
{
lean_object* v___x_4847_; lean_object* v___f_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; size_t v___x_4851_; size_t v___x_4852_; lean_object* v___x_4853_; lean_object* v_snd_4854_; 
v___x_4847_ = lean_box(v___x_4846_);
v___f_4848_ = lean_alloc_closure((void*)(l_Array_getEvenElems___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4848_, 0, v___x_4847_);
v___x_4849_ = lean_box(v___x_4846_);
v___x_4850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4850_, 0, v___x_4849_);
lean_ctor_set(v___x_4850_, 1, v___x_4843_);
v___x_4851_ = ((size_t)0ULL);
v___x_4852_ = lean_usize_of_nat(v___x_4844_);
v___x_4853_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___redArg(v___x_4845_, v___f_4848_, v_as_4841_, v___x_4851_, v___x_4852_, v___x_4850_);
v_snd_4854_ = lean_ctor_get(v___x_4853_, 1);
lean_inc(v_snd_4854_);
lean_dec(v___x_4853_);
return v_snd_4854_;
}
}
}
static lean_object* _init_l_Array_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_4860_; lean_object* v___x_4861_; 
v___x_4860_ = ((lean_object*)(l_term_x23_x5b___x2c_x5d___closed__4));
v___x_4861_ = lean_string_length(v___x_4860_);
return v___x_4861_;
}
}
static lean_object* _init_l_Array_repr___redArg___closed__3(void){
_start:
{
lean_object* v___x_4862_; lean_object* v___x_4863_; 
v___x_4862_ = lean_obj_once(&l_Array_repr___redArg___closed__2, &l_Array_repr___redArg___closed__2_once, _init_l_Array_repr___redArg___closed__2);
v___x_4863_ = lean_nat_to_int(v___x_4862_);
return v___x_4863_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___redArg(lean_object* v_inst_4871_, lean_object* v_xs_4872_){
_start:
{
lean_object* v___x_4873_; lean_object* v___x_4874_; uint8_t v___x_4875_; 
v___x_4873_ = lean_array_get_size(v_xs_4872_);
v___x_4874_ = lean_unsigned_to_nat(0u);
v___x_4875_ = lean_nat_dec_eq(v___x_4873_, v___x_4874_);
if (v___x_4875_ == 0)
{
lean_object* v_x_4876_; lean_object* v___x_4877_; lean_object* v___x_4878_; lean_object* v___x_4879_; lean_object* v___x_4880_; lean_object* v___x_4881_; lean_object* v___x_4882_; lean_object* v___x_4883_; lean_object* v___x_4884_; lean_object* v___x_4885_; lean_object* v___x_4886_; 
v_x_4876_ = lean_alloc_closure((void*)(l_repr), 3, 2);
lean_closure_set(v_x_4876_, 0, lean_box(0));
lean_closure_set(v_x_4876_, 1, v_inst_4871_);
v___x_4877_ = lean_array_to_list(v_xs_4872_);
v___x_4878_ = ((lean_object*)(l_Array_repr___redArg___closed__1));
v___x_4879_ = l_Std_Format_joinSep___redArg(v_x_4876_, v___x_4877_, v___x_4878_);
v___x_4880_ = lean_obj_once(&l_Array_repr___redArg___closed__3, &l_Array_repr___redArg___closed__3_once, _init_l_Array_repr___redArg___closed__3);
v___x_4881_ = ((lean_object*)(l_Array_repr___redArg___closed__4));
v___x_4882_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4882_, 0, v___x_4881_);
lean_ctor_set(v___x_4882_, 1, v___x_4879_);
v___x_4883_ = ((lean_object*)(l_Array_repr___redArg___closed__5));
v___x_4884_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4884_, 0, v___x_4882_);
lean_ctor_set(v___x_4884_, 1, v___x_4883_);
v___x_4885_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4885_, 0, v___x_4880_);
lean_ctor_set(v___x_4885_, 1, v___x_4884_);
v___x_4886_ = l_Std_Format_fill(v___x_4885_);
return v___x_4886_;
}
else
{
lean_object* v___x_4887_; 
lean_dec_ref(v_xs_4872_);
lean_dec_ref(v_inst_4871_);
v___x_4887_ = ((lean_object*)(l_Array_repr___redArg___closed__7));
return v___x_4887_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr(lean_object* v_00_u03b1_4888_, lean_object* v_inst_4889_, lean_object* v_xs_4890_){
_start:
{
lean_object* v___x_4891_; 
v___x_4891_ = l_Array_repr___redArg(v_inst_4889_, v_xs_4890_);
return v___x_4891_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0(lean_object* v_inst_4892_, lean_object* v_xs_4893_, lean_object* v_x_4894_){
_start:
{
lean_object* v___x_4895_; 
v___x_4895_ = l_Array_repr___redArg(v_inst_4892_, v_xs_4893_);
return v___x_4895_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg___lam__0___boxed(lean_object* v_inst_4896_, lean_object* v_xs_4897_, lean_object* v_x_4898_){
_start:
{
lean_object* v_res_4899_; 
v_res_4899_ = l_Array_instRepr___redArg___lam__0(v_inst_4896_, v_xs_4897_, v_x_4898_);
lean_dec(v_x_4898_);
return v_res_4899_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr___redArg(lean_object* v_inst_4900_){
_start:
{
lean_object* v___f_4901_; 
v___f_4901_ = lean_alloc_closure((void*)(l_Array_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4901_, 0, v_inst_4900_);
return v___f_4901_;
}
}
LEAN_EXPORT lean_object* l_Array_instRepr(lean_object* v_00_u03b1_4902_, lean_object* v_inst_4903_){
_start:
{
lean_object* v___f_4904_; 
v___f_4904_ = lean_alloc_closure((void*)(l_Array_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4904_, 0, v_inst_4903_);
return v___f_4904_;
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
