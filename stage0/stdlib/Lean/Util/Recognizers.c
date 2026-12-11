// Lean compiler output
// Module: Lean.Util.Recognizers
// Imports: public import Lean.Environment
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
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity_x27(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21_x27(lean_object*);
lean_object* l_Lean_Expr_appFn_x21_x27(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object*);
lean_object* l_Lean_Expr_nat_x3f(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_const_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_const_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app1_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app1_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app2_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app2_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app3_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app3_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app4_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_app4_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_eq_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Expr_eq_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_eq_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_eq_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_eq_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Expr_eq_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_eq_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_eq_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_eq_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_ne_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Ne"};
static const lean_object* l_Lean_Expr_ne_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_ne_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_ne_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_ne_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 247, 70, 70, 118, 145, 235, 92)}};
static const lean_object* l_Lean_Expr_ne_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_ne_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_ne_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ne_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_iff_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Iff"};
static const lean_object* l_Lean_Expr_iff_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_iff_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_iff_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_iff_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 54, 203, 28, 77, 25, 163, 137)}};
static const lean_object* l_Lean_Expr_iff_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_iff_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_iff_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_iff_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_eqOrIff_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_eqOrIff_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_not_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_Expr_not_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_not_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_not_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_not_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l_Lean_Expr_not_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_not_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_not_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_not_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_notNot_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_notNot_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_and_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_Expr_and_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_and_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_and_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_and_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_Expr_and_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_and_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_and_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_and_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_heq_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l_Lean_Expr_heq_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_heq_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_heq_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_heq_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l_Lean_Expr_heq_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_heq_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_heq_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_heq_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_natAdd_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Expr_natAdd_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_natAdd_x3f___closed__0_value;
static const lean_string_object l_Lean_Expr_natAdd_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "add"};
static const lean_object* l_Lean_Expr_natAdd_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_natAdd_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Expr_natAdd_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_natAdd_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Expr_natAdd_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_natAdd_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Expr_natAdd_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(210, 189, 86, 121, 130, 22, 242, 236)}};
static const lean_object* l_Lean_Expr_natAdd_x3f___closed__2 = (const lean_object*)&l_Lean_Expr_natAdd_x3f___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Expr_natAdd_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_natAdd_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_arrow_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_arrow_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isEq(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isEq___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isHEq(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isHEq___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isIte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l_Lean_Expr_isIte___closed__0 = (const lean_object*)&l_Lean_Expr_isIte___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isIte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isIte___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l_Lean_Expr_isIte___closed__1 = (const lean_object*)&l_Lean_Expr_isIte___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isIte(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isIte___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_isDIte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l_Lean_Expr_isDIte___closed__0 = (const lean_object*)&l_Lean_Expr_isDIte___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isDIte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isDIte___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l_Lean_Expr_isDIte___closed__1 = (const lean_object*)&l_Lean_Expr_isDIte___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isDIte(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isDIte___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__0 = (const lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__0_value;
static const lean_string_object l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__1 = (const lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__1_value;
static const lean_ctor_object l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__1_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__2 = (const lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__2_value;
static const lean_string_object l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__3 = (const lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__3_value;
static const lean_ctor_object l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__3_value),LEAN_SCALAR_PTR_LITERAL(98, 170, 59, 223, 79, 132, 139, 119)}};
static const lean_object* l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__4 = (const lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_listLit_x3f(lean_object*);
static const lean_string_object l_Lean_Expr_arrayLit_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "toArray"};
static const lean_object* l_Lean_Expr_arrayLit_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_arrayLit_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_arrayLit_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Expr_arrayLit_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_arrayLit_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_Expr_arrayLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 54, 189, 64, 249, 49, 198, 116)}};
static const lean_object* l_Lean_Expr_arrayLit_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_arrayLit_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_arrayLit_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_arrayLit_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_prod_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Prod"};
static const lean_object* l_Lean_Expr_prod_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_prod_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Expr_prod_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_prod_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_object* l_Lean_Expr_prod_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_prod_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Expr_prod_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_prod_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Expr_name_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Expr_name_x3f___closed__0 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__0_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Name"};
static const lean_object* l_Lean_Expr_name_x3f___closed__1 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__1_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "anonymous"};
static const lean_object* l_Lean_Expr_name_x3f___closed__2 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__2_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mkStr1"};
static const lean_object* l_Lean_Expr_name_x3f___closed__3 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__3_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Expr_name_x3f___closed__4 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__4_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Expr_name_x3f___closed__5 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__5_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mkStr2"};
static const lean_object* l_Lean_Expr_name_x3f___closed__6 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__6_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mkStr3"};
static const lean_object* l_Lean_Expr_name_x3f___closed__7 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__7_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mkStr4"};
static const lean_object* l_Lean_Expr_name_x3f___closed__8 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__8_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mkStr5"};
static const lean_object* l_Lean_Expr_name_x3f___closed__9 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__9_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mkStr6"};
static const lean_object* l_Lean_Expr_name_x3f___closed__10 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__10_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mkStr7"};
static const lean_object* l_Lean_Expr_name_x3f___closed__11 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__11_value;
static const lean_string_object l_Lean_Expr_name_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mkStr8"};
static const lean_object* l_Lean_Expr_name_x3f___closed__12 = (const lean_object*)&l_Lean_Expr_name_x3f___closed__12_value;
LEAN_EXPORT lean_object* l_Lean_Expr_name_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_const_x3f(lean_object* v_e_1_){
_start:
{
if (lean_obj_tag(v_e_1_) == 4)
{
lean_object* v_declName_2_; lean_object* v_us_3_; lean_object* v___x_4_; lean_object* v___x_5_; 
v_declName_2_ = lean_ctor_get(v_e_1_, 0);
v_us_3_ = lean_ctor_get(v_e_1_, 1);
lean_inc(v_us_3_);
lean_inc(v_declName_2_);
v___x_4_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4_, 0, v_declName_2_);
lean_ctor_set(v___x_4_, 1, v_us_3_);
v___x_5_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5_, 0, v___x_4_);
return v___x_5_;
}
else
{
lean_object* v___x_6_; 
v___x_6_ = lean_box(0);
return v___x_6_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_const_x3f___boxed(lean_object* v_e_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = l_Lean_Expr_const_x3f(v_e_7_);
lean_dec_ref(v_e_7_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app1_x3f(lean_object* v_e_9_, lean_object* v_fName_10_){
_start:
{
lean_object* v___x_11_; uint8_t v___x_12_; 
v___x_11_ = lean_unsigned_to_nat(1u);
v___x_12_ = l_Lean_Expr_isAppOfArity(v_e_9_, v_fName_10_, v___x_11_);
if (v___x_12_ == 0)
{
lean_object* v___x_13_; 
v___x_13_ = lean_box(0);
return v___x_13_;
}
else
{
lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_14_ = l_Lean_Expr_appArg_x21(v_e_9_);
v___x_15_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_15_, 0, v___x_14_);
return v___x_15_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app1_x3f___boxed(lean_object* v_e_16_, lean_object* v_fName_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Lean_Expr_app1_x3f(v_e_16_, v_fName_17_);
lean_dec(v_fName_17_);
lean_dec_ref(v_e_16_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app2_x3f(lean_object* v_e_19_, lean_object* v_fName_20_){
_start:
{
lean_object* v___x_21_; uint8_t v___x_22_; 
v___x_21_ = lean_unsigned_to_nat(2u);
v___x_22_ = l_Lean_Expr_isAppOfArity(v_e_19_, v_fName_20_, v___x_21_);
if (v___x_22_ == 0)
{
lean_object* v___x_23_; 
v___x_23_ = lean_box(0);
return v___x_23_;
}
else
{
lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_24_ = l_Lean_Expr_appFn_x21(v_e_19_);
v___x_25_ = l_Lean_Expr_appArg_x21(v___x_24_);
lean_dec_ref(v___x_24_);
v___x_26_ = l_Lean_Expr_appArg_x21(v_e_19_);
v___x_27_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_27_, 0, v___x_25_);
lean_ctor_set(v___x_27_, 1, v___x_26_);
v___x_28_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_28_, 0, v___x_27_);
return v___x_28_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app2_x3f___boxed(lean_object* v_e_29_, lean_object* v_fName_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l_Lean_Expr_app2_x3f(v_e_29_, v_fName_30_);
lean_dec(v_fName_30_);
lean_dec_ref(v_e_29_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app3_x3f(lean_object* v_e_32_, lean_object* v_fName_33_){
_start:
{
lean_object* v___x_34_; uint8_t v___x_35_; 
v___x_34_ = lean_unsigned_to_nat(3u);
v___x_35_ = l_Lean_Expr_isAppOfArity(v_e_32_, v_fName_33_, v___x_34_);
if (v___x_35_ == 0)
{
lean_object* v___x_36_; 
v___x_36_ = lean_box(0);
return v___x_36_;
}
else
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_37_ = l_Lean_Expr_appFn_x21(v_e_32_);
v___x_38_ = l_Lean_Expr_appFn_x21(v___x_37_);
v___x_39_ = l_Lean_Expr_appArg_x21(v___x_38_);
lean_dec_ref(v___x_38_);
v___x_40_ = l_Lean_Expr_appArg_x21(v___x_37_);
lean_dec_ref(v___x_37_);
v___x_41_ = l_Lean_Expr_appArg_x21(v_e_32_);
v___x_42_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_42_, 0, v___x_40_);
lean_ctor_set(v___x_42_, 1, v___x_41_);
v___x_43_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_43_, 0, v___x_39_);
lean_ctor_set(v___x_43_, 1, v___x_42_);
v___x_44_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_44_, 0, v___x_43_);
return v___x_44_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app3_x3f___boxed(lean_object* v_e_45_, lean_object* v_fName_46_){
_start:
{
lean_object* v_res_47_; 
v_res_47_ = l_Lean_Expr_app3_x3f(v_e_45_, v_fName_46_);
lean_dec(v_fName_46_);
lean_dec_ref(v_e_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app4_x3f(lean_object* v_e_48_, lean_object* v_fName_49_){
_start:
{
lean_object* v___x_50_; uint8_t v___x_51_; 
v___x_50_ = lean_unsigned_to_nat(4u);
v___x_51_ = l_Lean_Expr_isAppOfArity(v_e_48_, v_fName_49_, v___x_50_);
if (v___x_51_ == 0)
{
lean_object* v___x_52_; 
v___x_52_ = lean_box(0);
return v___x_52_;
}
else
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_53_ = l_Lean_Expr_appFn_x21(v_e_48_);
v___x_54_ = l_Lean_Expr_appFn_x21(v___x_53_);
v___x_55_ = l_Lean_Expr_appFn_x21(v___x_54_);
v___x_56_ = l_Lean_Expr_appArg_x21(v___x_55_);
lean_dec_ref(v___x_55_);
v___x_57_ = l_Lean_Expr_appArg_x21(v___x_54_);
lean_dec_ref(v___x_54_);
v___x_58_ = l_Lean_Expr_appArg_x21(v___x_53_);
lean_dec_ref(v___x_53_);
v___x_59_ = l_Lean_Expr_appArg_x21(v_e_48_);
v___x_60_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_60_, 0, v___x_58_);
lean_ctor_set(v___x_60_, 1, v___x_59_);
v___x_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_61_, 0, v___x_57_);
lean_ctor_set(v___x_61_, 1, v___x_60_);
v___x_62_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_62_, 0, v___x_56_);
lean_ctor_set(v___x_62_, 1, v___x_61_);
v___x_63_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_63_, 0, v___x_62_);
return v___x_63_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_app4_x3f___boxed(lean_object* v_e_64_, lean_object* v_fName_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_Lean_Expr_app4_x3f(v_e_64_, v_fName_65_);
lean_dec(v_fName_65_);
lean_dec_ref(v_e_64_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eq_x3f(lean_object* v_p_70_){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; uint8_t v___x_73_; 
v___x_71_ = ((lean_object*)(l_Lean_Expr_eq_x3f___closed__1));
v___x_72_ = lean_unsigned_to_nat(3u);
v___x_73_ = l_Lean_Expr_isAppOfArity(v_p_70_, v___x_71_, v___x_72_);
if (v___x_73_ == 0)
{
lean_object* v___x_74_; 
v___x_74_ = lean_box(0);
return v___x_74_;
}
else
{
lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_75_ = l_Lean_Expr_appFn_x21(v_p_70_);
v___x_76_ = l_Lean_Expr_appFn_x21(v___x_75_);
v___x_77_ = l_Lean_Expr_appArg_x21(v___x_76_);
lean_dec_ref(v___x_76_);
v___x_78_ = l_Lean_Expr_appArg_x21(v___x_75_);
lean_dec_ref(v___x_75_);
v___x_79_ = l_Lean_Expr_appArg_x21(v_p_70_);
v___x_80_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_78_);
lean_ctor_set(v___x_80_, 1, v___x_79_);
v___x_81_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_81_, 0, v___x_77_);
lean_ctor_set(v___x_81_, 1, v___x_80_);
v___x_82_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
return v___x_82_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eq_x3f___boxed(lean_object* v_p_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l_Lean_Expr_eq_x3f(v_p_83_);
lean_dec_ref(v_p_83_);
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ne_x3f(lean_object* v_p_88_){
_start:
{
lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; 
v___x_89_ = ((lean_object*)(l_Lean_Expr_ne_x3f___closed__1));
v___x_90_ = lean_unsigned_to_nat(3u);
v___x_91_ = l_Lean_Expr_isAppOfArity(v_p_88_, v___x_89_, v___x_90_);
if (v___x_91_ == 0)
{
lean_object* v___x_92_; 
v___x_92_ = lean_box(0);
return v___x_92_;
}
else
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_93_ = l_Lean_Expr_appFn_x21(v_p_88_);
v___x_94_ = l_Lean_Expr_appFn_x21(v___x_93_);
v___x_95_ = l_Lean_Expr_appArg_x21(v___x_94_);
lean_dec_ref(v___x_94_);
v___x_96_ = l_Lean_Expr_appArg_x21(v___x_93_);
lean_dec_ref(v___x_93_);
v___x_97_ = l_Lean_Expr_appArg_x21(v_p_88_);
v___x_98_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_98_, 0, v___x_96_);
lean_ctor_set(v___x_98_, 1, v___x_97_);
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_95_);
lean_ctor_set(v___x_99_, 1, v___x_98_);
v___x_100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_100_, 0, v___x_99_);
return v___x_100_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ne_x3f___boxed(lean_object* v_p_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l_Lean_Expr_ne_x3f(v_p_101_);
lean_dec_ref(v_p_101_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_iff_x3f(lean_object* v_p_106_){
_start:
{
lean_object* v___x_107_; lean_object* v___x_108_; uint8_t v___x_109_; 
v___x_107_ = ((lean_object*)(l_Lean_Expr_iff_x3f___closed__1));
v___x_108_ = lean_unsigned_to_nat(2u);
v___x_109_ = l_Lean_Expr_isAppOfArity(v_p_106_, v___x_107_, v___x_108_);
if (v___x_109_ == 0)
{
lean_object* v___x_110_; 
v___x_110_ = lean_box(0);
return v___x_110_;
}
else
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_111_ = l_Lean_Expr_appFn_x21(v_p_106_);
v___x_112_ = l_Lean_Expr_appArg_x21(v___x_111_);
lean_dec_ref(v___x_111_);
v___x_113_ = l_Lean_Expr_appArg_x21(v_p_106_);
v___x_114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_114_, 0, v___x_112_);
lean_ctor_set(v___x_114_, 1, v___x_113_);
v___x_115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
return v___x_115_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_iff_x3f___boxed(lean_object* v_p_116_){
_start:
{
lean_object* v_res_117_; 
v_res_117_ = l_Lean_Expr_iff_x3f(v_p_116_);
lean_dec_ref(v_p_116_);
return v_res_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eqOrIff_x3f(lean_object* v_p_118_){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_119_ = ((lean_object*)(l_Lean_Expr_eq_x3f___closed__1));
v___x_120_ = lean_unsigned_to_nat(3u);
v___x_121_ = l_Lean_Expr_isAppOfArity(v_p_118_, v___x_119_, v___x_120_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v___x_124_; 
v___x_122_ = ((lean_object*)(l_Lean_Expr_iff_x3f___closed__1));
v___x_123_ = lean_unsigned_to_nat(2u);
v___x_124_ = l_Lean_Expr_isAppOfArity(v_p_118_, v___x_122_, v___x_123_);
if (v___x_124_ == 0)
{
lean_object* v___x_125_; 
v___x_125_ = lean_box(0);
return v___x_125_;
}
else
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_126_ = l_Lean_Expr_appFn_x21(v_p_118_);
v___x_127_ = l_Lean_Expr_appArg_x21(v___x_126_);
lean_dec_ref(v___x_126_);
v___x_128_ = l_Lean_Expr_appArg_x21(v_p_118_);
v___x_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_129_, 0, v___x_127_);
lean_ctor_set(v___x_129_, 1, v___x_128_);
v___x_130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
return v___x_130_;
}
}
else
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_131_ = l_Lean_Expr_appFn_x21(v_p_118_);
v___x_132_ = l_Lean_Expr_appArg_x21(v___x_131_);
lean_dec_ref(v___x_131_);
v___x_133_ = l_Lean_Expr_appArg_x21(v_p_118_);
v___x_134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_134_, 0, v___x_132_);
lean_ctor_set(v___x_134_, 1, v___x_133_);
v___x_135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_135_, 0, v___x_134_);
return v___x_135_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_eqOrIff_x3f___boxed(lean_object* v_p_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_Lean_Expr_eqOrIff_x3f(v_p_136_);
lean_dec_ref(v_p_136_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_not_x3f(lean_object* v_p_141_){
_start:
{
lean_object* v___x_142_; lean_object* v___x_143_; uint8_t v___x_144_; 
v___x_142_ = ((lean_object*)(l_Lean_Expr_not_x3f___closed__1));
v___x_143_ = lean_unsigned_to_nat(1u);
v___x_144_ = l_Lean_Expr_isAppOfArity(v_p_141_, v___x_142_, v___x_143_);
if (v___x_144_ == 0)
{
lean_object* v___x_145_; 
v___x_145_ = lean_box(0);
return v___x_145_;
}
else
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = l_Lean_Expr_appArg_x21(v_p_141_);
v___x_147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
return v___x_147_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_not_x3f___boxed(lean_object* v_p_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l_Lean_Expr_not_x3f(v_p_148_);
lean_dec_ref(v_p_148_);
return v_res_149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_notNot_x3f(lean_object* v_p_150_){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_151_ = ((lean_object*)(l_Lean_Expr_not_x3f___closed__1));
v___x_152_ = lean_unsigned_to_nat(1u);
v___x_153_ = l_Lean_Expr_isAppOfArity(v_p_150_, v___x_151_, v___x_152_);
if (v___x_153_ == 0)
{
lean_object* v___x_154_; 
v___x_154_ = lean_box(0);
return v___x_154_;
}
else
{
lean_object* v___x_155_; uint8_t v___x_156_; 
v___x_155_ = l_Lean_Expr_appArg_x21(v_p_150_);
v___x_156_ = l_Lean_Expr_isAppOfArity(v___x_155_, v___x_151_, v___x_152_);
if (v___x_156_ == 0)
{
lean_object* v___x_157_; 
lean_dec_ref(v___x_155_);
v___x_157_ = lean_box(0);
return v___x_157_;
}
else
{
lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_158_ = l_Lean_Expr_appArg_x21(v___x_155_);
lean_dec_ref(v___x_155_);
v___x_159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_159_, 0, v___x_158_);
return v___x_159_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_notNot_x3f___boxed(lean_object* v_p_160_){
_start:
{
lean_object* v_res_161_; 
v_res_161_ = l_Lean_Expr_notNot_x3f(v_p_160_);
lean_dec_ref(v_p_160_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_and_x3f(lean_object* v_p_165_){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; uint8_t v___x_168_; 
v___x_166_ = ((lean_object*)(l_Lean_Expr_and_x3f___closed__1));
v___x_167_ = lean_unsigned_to_nat(2u);
v___x_168_ = l_Lean_Expr_isAppOfArity(v_p_165_, v___x_166_, v___x_167_);
if (v___x_168_ == 0)
{
lean_object* v___x_169_; 
v___x_169_ = lean_box(0);
return v___x_169_;
}
else
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_170_ = l_Lean_Expr_appFn_x21(v_p_165_);
v___x_171_ = l_Lean_Expr_appArg_x21(v___x_170_);
lean_dec_ref(v___x_170_);
v___x_172_ = l_Lean_Expr_appArg_x21(v_p_165_);
v___x_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_173_, 0, v___x_171_);
lean_ctor_set(v___x_173_, 1, v___x_172_);
v___x_174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_174_, 0, v___x_173_);
return v___x_174_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_and_x3f___boxed(lean_object* v_p_175_){
_start:
{
lean_object* v_res_176_; 
v_res_176_ = l_Lean_Expr_and_x3f(v_p_175_);
lean_dec_ref(v_p_175_);
return v_res_176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_heq_x3f(lean_object* v_p_180_){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; uint8_t v___x_183_; 
v___x_181_ = ((lean_object*)(l_Lean_Expr_heq_x3f___closed__1));
v___x_182_ = lean_unsigned_to_nat(4u);
v___x_183_ = l_Lean_Expr_isAppOfArity(v_p_180_, v___x_181_, v___x_182_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; 
v___x_184_ = lean_box(0);
return v___x_184_;
}
else
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
v___x_185_ = l_Lean_Expr_appFn_x21(v_p_180_);
v___x_186_ = l_Lean_Expr_appFn_x21(v___x_185_);
v___x_187_ = l_Lean_Expr_appFn_x21(v___x_186_);
v___x_188_ = l_Lean_Expr_appArg_x21(v___x_187_);
lean_dec_ref(v___x_187_);
v___x_189_ = l_Lean_Expr_appArg_x21(v___x_186_);
lean_dec_ref(v___x_186_);
v___x_190_ = l_Lean_Expr_appArg_x21(v___x_185_);
lean_dec_ref(v___x_185_);
v___x_191_ = l_Lean_Expr_appArg_x21(v_p_180_);
v___x_192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_192_, 0, v___x_190_);
lean_ctor_set(v___x_192_, 1, v___x_191_);
v___x_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_193_, 0, v___x_189_);
lean_ctor_set(v___x_193_, 1, v___x_192_);
v___x_194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_188_);
lean_ctor_set(v___x_194_, 1, v___x_193_);
v___x_195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_195_, 0, v___x_194_);
return v___x_195_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_heq_x3f___boxed(lean_object* v_p_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_Lean_Expr_heq_x3f(v_p_196_);
lean_dec_ref(v_p_196_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_natAdd_x3f(lean_object* v_e_203_){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; uint8_t v___x_206_; 
v___x_204_ = ((lean_object*)(l_Lean_Expr_natAdd_x3f___closed__2));
v___x_205_ = lean_unsigned_to_nat(2u);
v___x_206_ = l_Lean_Expr_isAppOfArity(v_e_203_, v___x_204_, v___x_205_);
if (v___x_206_ == 0)
{
lean_object* v___x_207_; 
v___x_207_ = lean_box(0);
return v___x_207_;
}
else
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_208_ = l_Lean_Expr_appFn_x21(v_e_203_);
v___x_209_ = l_Lean_Expr_appArg_x21(v___x_208_);
lean_dec_ref(v___x_208_);
v___x_210_ = l_Lean_Expr_appArg_x21(v_e_203_);
v___x_211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_211_, 0, v___x_209_);
lean_ctor_set(v___x_211_, 1, v___x_210_);
v___x_212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_212_, 0, v___x_211_);
return v___x_212_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_natAdd_x3f___boxed(lean_object* v_e_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l_Lean_Expr_natAdd_x3f(v_e_213_);
lean_dec_ref(v_e_213_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_arrow_x3f(lean_object* v_x_215_){
_start:
{
if (lean_obj_tag(v_x_215_) == 7)
{
lean_object* v_binderType_216_; lean_object* v_body_217_; uint8_t v___x_218_; 
v_binderType_216_ = lean_ctor_get(v_x_215_, 1);
v_body_217_ = lean_ctor_get(v_x_215_, 2);
v___x_218_ = l_Lean_Expr_hasLooseBVars(v_body_217_);
if (v___x_218_ == 0)
{
lean_object* v___x_219_; lean_object* v___x_220_; 
lean_inc_ref(v_body_217_);
lean_inc_ref(v_binderType_216_);
v___x_219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_219_, 0, v_binderType_216_);
lean_ctor_set(v___x_219_, 1, v_body_217_);
v___x_220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_220_, 0, v___x_219_);
return v___x_220_;
}
else
{
lean_object* v___x_221_; 
v___x_221_ = lean_box(0);
return v___x_221_;
}
}
else
{
lean_object* v___x_222_; 
v___x_222_ = lean_box(0);
return v___x_222_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_arrow_x3f___boxed(lean_object* v_x_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l_Lean_Expr_arrow_x3f(v_x_223_);
lean_dec_ref(v_x_223_);
return v_res_224_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isEq(lean_object* v_e_225_){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; uint8_t v___x_228_; 
v___x_226_ = ((lean_object*)(l_Lean_Expr_eq_x3f___closed__1));
v___x_227_ = lean_unsigned_to_nat(3u);
v___x_228_ = l_Lean_Expr_isAppOfArity(v_e_225_, v___x_226_, v___x_227_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isEq___boxed(lean_object* v_e_229_){
_start:
{
uint8_t v_res_230_; lean_object* v_r_231_; 
v_res_230_ = l_Lean_Expr_isEq(v_e_229_);
lean_dec_ref(v_e_229_);
v_r_231_ = lean_box(v_res_230_);
return v_r_231_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isHEq(lean_object* v_e_232_){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; 
v___x_233_ = ((lean_object*)(l_Lean_Expr_heq_x3f___closed__1));
v___x_234_ = lean_unsigned_to_nat(4u);
v___x_235_ = l_Lean_Expr_isAppOfArity(v_e_232_, v___x_233_, v___x_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isHEq___boxed(lean_object* v_e_236_){
_start:
{
uint8_t v_res_237_; lean_object* v_r_238_; 
v_res_237_ = l_Lean_Expr_isHEq(v_e_236_);
lean_dec_ref(v_e_236_);
v_r_238_ = lean_box(v_res_237_);
return v_r_238_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isIte(lean_object* v_e_242_){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_243_ = ((lean_object*)(l_Lean_Expr_isIte___closed__1));
v___x_244_ = lean_unsigned_to_nat(5u);
v___x_245_ = l_Lean_Expr_isAppOfArity(v_e_242_, v___x_243_, v___x_244_);
return v___x_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isIte___boxed(lean_object* v_e_246_){
_start:
{
uint8_t v_res_247_; lean_object* v_r_248_; 
v_res_247_ = l_Lean_Expr_isIte(v_e_246_);
lean_dec_ref(v_e_246_);
v_r_248_ = lean_box(v_res_247_);
return v_r_248_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isDIte(lean_object* v_e_252_){
_start:
{
lean_object* v___x_253_; lean_object* v___x_254_; uint8_t v___x_255_; 
v___x_253_ = ((lean_object*)(l_Lean_Expr_isDIte___closed__1));
v___x_254_ = lean_unsigned_to_nat(5u);
v___x_255_ = l_Lean_Expr_isAppOfArity(v_e_252_, v___x_253_, v___x_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isDIte___boxed(lean_object* v_e_256_){
_start:
{
uint8_t v_res_257_; lean_object* v_r_258_; 
v_res_257_ = l_Lean_Expr_isDIte(v_e_256_);
lean_dec_ref(v_e_256_);
v_r_258_ = lean_box(v_res_257_);
return v_r_258_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop(lean_object* v_e_268_, lean_object* v_acc_269_){
_start:
{
lean_object* v___x_270_; lean_object* v___x_271_; uint8_t v___x_272_; 
v___x_270_ = ((lean_object*)(l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__2));
v___x_271_ = lean_unsigned_to_nat(1u);
v___x_272_ = l_Lean_Expr_isAppOfArity_x27(v_e_268_, v___x_270_, v___x_271_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v___x_275_; 
v___x_273_ = ((lean_object*)(l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop___closed__4));
v___x_274_ = lean_unsigned_to_nat(3u);
v___x_275_ = l_Lean_Expr_isAppOfArity_x27(v_e_268_, v___x_273_, v___x_274_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; 
lean_dec(v_acc_269_);
lean_dec_ref(v_e_268_);
v___x_276_ = lean_box(0);
return v___x_276_;
}
else
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_277_ = l_Lean_Expr_appArg_x21_x27(v_e_268_);
v___x_278_ = l_Lean_Expr_appFn_x21_x27(v_e_268_);
lean_dec_ref(v_e_268_);
v___x_279_ = l_Lean_Expr_appArg_x21_x27(v___x_278_);
lean_dec_ref(v___x_278_);
v___x_280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_280_, 0, v___x_279_);
lean_ctor_set(v___x_280_, 1, v_acc_269_);
v_e_268_ = v___x_277_;
v_acc_269_ = v___x_280_;
goto _start;
}
}
else
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_282_ = l_Lean_Expr_appArg_x21_x27(v_e_268_);
lean_dec_ref(v_e_268_);
v___x_283_ = l_List_reverse___redArg(v_acc_269_);
v___x_284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_284_, 0, v___x_282_);
lean_ctor_set(v___x_284_, 1, v___x_283_);
v___x_285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_285_, 0, v___x_284_);
return v___x_285_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_listLit_x3f(lean_object* v_e_286_){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_287_ = lean_box(0);
v___x_288_ = l___private_Lean_Util_Recognizers_0__Lean_Expr_listLit_x3f_loop(v_e_286_, v___x_287_);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_arrayLit_x3f(lean_object* v_e_293_){
_start:
{
lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_294_ = ((lean_object*)(l_Lean_Expr_arrayLit_x3f___closed__1));
v___x_295_ = lean_unsigned_to_nat(2u);
v___x_296_ = l_Lean_Expr_isAppOfArity_x27(v_e_293_, v___x_294_, v___x_295_);
if (v___x_296_ == 0)
{
lean_object* v___x_297_; 
v___x_297_ = lean_box(0);
return v___x_297_;
}
else
{
lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_298_ = l_Lean_Expr_appArg_x21_x27(v_e_293_);
v___x_299_ = l_Lean_Expr_listLit_x3f(v___x_298_);
return v___x_299_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_arrayLit_x3f___boxed(lean_object* v_e_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l_Lean_Expr_arrayLit_x3f(v_e_300_);
lean_dec_ref(v_e_300_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_prod_x3f(lean_object* v_e_305_){
_start:
{
lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_306_ = ((lean_object*)(l_Lean_Expr_prod_x3f___closed__1));
v___x_307_ = lean_unsigned_to_nat(2u);
v___x_308_ = l_Lean_Expr_isAppOfArity(v_e_305_, v___x_306_, v___x_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; 
v___x_309_ = lean_box(0);
return v___x_309_;
}
else
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_310_ = l_Lean_Expr_appFn_x21(v_e_305_);
v___x_311_ = l_Lean_Expr_appArg_x21(v___x_310_);
lean_dec_ref(v___x_310_);
v___x_312_ = l_Lean_Expr_appArg_x21(v_e_305_);
v___x_313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_313_, 0, v___x_311_);
lean_ctor_set(v___x_313_, 1, v___x_312_);
v___x_314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_314_, 0, v___x_313_);
return v___x_314_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_prod_x3f___boxed(lean_object* v_e_315_){
_start:
{
lean_object* v_res_316_; 
v_res_316_ = l_Lean_Expr_prod_x3f(v_e_315_);
lean_dec_ref(v_e_315_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_name_x3f(lean_object* v_x_330_){
_start:
{
switch(lean_obj_tag(v_x_330_))
{
case 4:
{
lean_object* v_declName_331_; 
v_declName_331_ = lean_ctor_get(v_x_330_, 0);
lean_inc(v_declName_331_);
lean_dec_ref_known(v_x_330_, 2);
if (lean_obj_tag(v_declName_331_) == 1)
{
lean_object* v_pre_332_; 
v_pre_332_ = lean_ctor_get(v_declName_331_, 0);
lean_inc(v_pre_332_);
if (lean_obj_tag(v_pre_332_) == 1)
{
lean_object* v_pre_333_; 
v_pre_333_ = lean_ctor_get(v_pre_332_, 0);
lean_inc(v_pre_333_);
if (lean_obj_tag(v_pre_333_) == 1)
{
lean_object* v_pre_334_; 
v_pre_334_ = lean_ctor_get(v_pre_333_, 0);
lean_inc(v_pre_334_);
if (lean_obj_tag(v_pre_334_) == 0)
{
lean_object* v_str_335_; lean_object* v_str_336_; lean_object* v_str_337_; lean_object* v___x_338_; uint8_t v___x_339_; 
v_str_335_ = lean_ctor_get(v_declName_331_, 1);
lean_inc_ref(v_str_335_);
lean_dec_ref_known(v_declName_331_, 2);
v_str_336_ = lean_ctor_get(v_pre_332_, 1);
lean_inc_ref(v_str_336_);
lean_dec_ref_known(v_pre_332_, 2);
v_str_337_ = lean_ctor_get(v_pre_333_, 1);
lean_inc_ref(v_str_337_);
lean_dec_ref_known(v_pre_333_, 2);
v___x_338_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__0));
v___x_339_ = lean_string_dec_eq(v_str_337_, v___x_338_);
lean_dec_ref(v_str_337_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; 
lean_dec_ref(v_str_336_);
lean_dec_ref(v_str_335_);
v___x_340_ = lean_box(0);
return v___x_340_;
}
else
{
lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_341_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__1));
v___x_342_ = lean_string_dec_eq(v_str_336_, v___x_341_);
lean_dec_ref(v_str_336_);
if (v___x_342_ == 0)
{
lean_object* v___x_343_; 
lean_dec_ref(v_str_335_);
v___x_343_ = lean_box(0);
return v___x_343_;
}
else
{
lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_344_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__2));
v___x_345_ = lean_string_dec_eq(v_str_335_, v___x_344_);
lean_dec_ref(v_str_335_);
if (v___x_345_ == 0)
{
lean_object* v___x_346_; 
v___x_346_ = lean_box(0);
return v___x_346_;
}
else
{
lean_object* v___x_347_; 
v___x_347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_347_, 0, v_pre_334_);
return v___x_347_;
}
}
}
}
else
{
lean_object* v___x_348_; 
lean_dec_ref_known(v_pre_333_, 2);
lean_dec(v_pre_334_);
lean_dec_ref_known(v_pre_332_, 2);
lean_dec_ref_known(v_declName_331_, 2);
v___x_348_ = lean_box(0);
return v___x_348_;
}
}
else
{
lean_object* v___x_349_; 
lean_dec(v_pre_333_);
lean_dec_ref_known(v_pre_332_, 2);
lean_dec_ref_known(v_declName_331_, 2);
v___x_349_ = lean_box(0);
return v___x_349_;
}
}
else
{
lean_object* v___x_350_; 
lean_dec_ref_known(v_declName_331_, 2);
lean_dec(v_pre_332_);
v___x_350_ = lean_box(0);
return v___x_350_;
}
}
else
{
lean_object* v___x_351_; 
lean_dec(v_declName_331_);
v___x_351_ = lean_box(0);
return v___x_351_;
}
}
case 5:
{
lean_object* v_fn_352_; 
v_fn_352_ = lean_ctor_get(v_x_330_, 0);
switch(lean_obj_tag(v_fn_352_))
{
case 4:
{
lean_object* v_declName_353_; 
v_declName_353_ = lean_ctor_get(v_fn_352_, 0);
lean_inc(v_declName_353_);
if (lean_obj_tag(v_declName_353_) == 1)
{
lean_object* v_pre_354_; 
v_pre_354_ = lean_ctor_get(v_declName_353_, 0);
lean_inc(v_pre_354_);
if (lean_obj_tag(v_pre_354_) == 1)
{
lean_object* v_pre_355_; 
v_pre_355_ = lean_ctor_get(v_pre_354_, 0);
lean_inc(v_pre_355_);
if (lean_obj_tag(v_pre_355_) == 1)
{
lean_object* v_pre_356_; 
v_pre_356_ = lean_ctor_get(v_pre_355_, 0);
if (lean_obj_tag(v_pre_356_) == 0)
{
lean_object* v_arg_357_; lean_object* v_str_358_; lean_object* v_str_359_; lean_object* v_str_360_; lean_object* v___x_361_; uint8_t v___x_362_; 
v_arg_357_ = lean_ctor_get(v_x_330_, 1);
lean_inc_ref(v_arg_357_);
lean_dec_ref_known(v_x_330_, 2);
v_str_358_ = lean_ctor_get(v_declName_353_, 1);
lean_inc_ref(v_str_358_);
lean_dec_ref_known(v_declName_353_, 2);
v_str_359_ = lean_ctor_get(v_pre_354_, 1);
lean_inc_ref(v_str_359_);
lean_dec_ref_known(v_pre_354_, 2);
v_str_360_ = lean_ctor_get(v_pre_355_, 1);
lean_inc_ref(v_str_360_);
lean_dec_ref_known(v_pre_355_, 2);
v___x_361_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__0));
v___x_362_ = lean_string_dec_eq(v_str_360_, v___x_361_);
lean_dec_ref(v_str_360_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; 
lean_dec_ref(v_str_359_);
lean_dec_ref(v_str_358_);
lean_dec_ref(v_arg_357_);
v___x_363_ = lean_box(0);
return v___x_363_;
}
else
{
lean_object* v___x_364_; uint8_t v___x_365_; 
v___x_364_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__1));
v___x_365_ = lean_string_dec_eq(v_str_359_, v___x_364_);
lean_dec_ref(v_str_359_);
if (v___x_365_ == 0)
{
lean_object* v___x_366_; 
lean_dec_ref(v_str_358_);
lean_dec_ref(v_arg_357_);
v___x_366_ = lean_box(0);
return v___x_366_;
}
else
{
lean_object* v___x_367_; uint8_t v___x_368_; 
v___x_367_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__3));
v___x_368_ = lean_string_dec_eq(v_str_358_, v___x_367_);
lean_dec_ref(v_str_358_);
if (v___x_368_ == 0)
{
lean_object* v___x_369_; 
lean_dec_ref(v_arg_357_);
v___x_369_ = lean_box(0);
return v___x_369_;
}
else
{
if (lean_obj_tag(v_arg_357_) == 9)
{
lean_object* v_a_370_; 
v_a_370_ = lean_ctor_get(v_arg_357_, 0);
lean_inc_ref(v_a_370_);
lean_dec_ref_known(v_arg_357_, 1);
if (lean_obj_tag(v_a_370_) == 1)
{
lean_object* v_val_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_379_; 
v_val_371_ = lean_ctor_get(v_a_370_, 0);
v_isSharedCheck_379_ = !lean_is_exclusive(v_a_370_);
if (v_isSharedCheck_379_ == 0)
{
v___x_373_ = v_a_370_;
v_isShared_374_ = v_isSharedCheck_379_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_val_371_);
lean_dec(v_a_370_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_379_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
lean_object* v___x_375_; lean_object* v___x_377_; 
v___x_375_ = l_Lean_Name_mkStr1(v_val_371_);
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 0, v___x_375_);
v___x_377_ = v___x_373_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v___x_375_);
v___x_377_ = v_reuseFailAlloc_378_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
return v___x_377_;
}
}
}
else
{
lean_object* v___x_380_; 
lean_dec_ref(v_a_370_);
v___x_380_ = lean_box(0);
return v___x_380_;
}
}
else
{
lean_object* v___x_381_; 
lean_dec_ref(v_arg_357_);
v___x_381_ = lean_box(0);
return v___x_381_;
}
}
}
}
}
else
{
lean_object* v___x_382_; 
lean_dec_ref_known(v_pre_355_, 2);
lean_dec_ref_known(v_pre_354_, 2);
lean_dec_ref_known(v_declName_353_, 2);
lean_dec_ref_known(v_x_330_, 2);
v___x_382_ = lean_box(0);
return v___x_382_;
}
}
else
{
lean_object* v___x_383_; 
lean_dec_ref_known(v_pre_354_, 2);
lean_dec(v_pre_355_);
lean_dec_ref_known(v_declName_353_, 2);
lean_dec_ref_known(v_x_330_, 2);
v___x_383_ = lean_box(0);
return v___x_383_;
}
}
else
{
lean_object* v___x_384_; 
lean_dec_ref_known(v_declName_353_, 2);
lean_dec(v_pre_354_);
lean_dec_ref_known(v_x_330_, 2);
v___x_384_ = lean_box(0);
return v___x_384_;
}
}
else
{
lean_object* v___x_385_; 
lean_dec(v_declName_353_);
lean_dec_ref_known(v_x_330_, 2);
v___x_385_ = lean_box(0);
return v___x_385_;
}
}
case 5:
{
lean_object* v_arg_386_; lean_object* v_fn_387_; lean_object* v_arg_388_; lean_object* v_val_390_; 
lean_inc_ref(v_fn_352_);
v_arg_386_ = lean_ctor_get(v_x_330_, 1);
lean_inc_ref(v_arg_386_);
lean_dec_ref_known(v_x_330_, 2);
v_fn_387_ = lean_ctor_get(v_fn_352_, 0);
lean_inc_ref(v_fn_387_);
v_arg_388_ = lean_ctor_get(v_fn_352_, 1);
lean_inc_ref(v_arg_388_);
lean_dec_ref_known(v_fn_352_, 2);
switch(lean_obj_tag(v_fn_387_))
{
case 4:
{
lean_object* v_declName_401_; 
v_declName_401_ = lean_ctor_get(v_fn_387_, 0);
lean_inc(v_declName_401_);
lean_dec_ref_known(v_fn_387_, 2);
if (lean_obj_tag(v_declName_401_) == 1)
{
lean_object* v_pre_402_; 
v_pre_402_ = lean_ctor_get(v_declName_401_, 0);
lean_inc(v_pre_402_);
if (lean_obj_tag(v_pre_402_) == 1)
{
lean_object* v_pre_403_; 
v_pre_403_ = lean_ctor_get(v_pre_402_, 0);
lean_inc(v_pre_403_);
if (lean_obj_tag(v_pre_403_) == 1)
{
lean_object* v_pre_404_; 
v_pre_404_ = lean_ctor_get(v_pre_403_, 0);
if (lean_obj_tag(v_pre_404_) == 0)
{
lean_object* v_str_405_; lean_object* v_str_406_; lean_object* v_str_407_; lean_object* v___x_408_; uint8_t v___x_409_; 
v_str_405_ = lean_ctor_get(v_declName_401_, 1);
lean_inc_ref(v_str_405_);
lean_dec_ref_known(v_declName_401_, 2);
v_str_406_ = lean_ctor_get(v_pre_402_, 1);
lean_inc_ref(v_str_406_);
lean_dec_ref_known(v_pre_402_, 2);
v_str_407_ = lean_ctor_get(v_pre_403_, 1);
lean_inc_ref(v_str_407_);
lean_dec_ref_known(v_pre_403_, 2);
v___x_408_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__0));
v___x_409_ = lean_string_dec_eq(v_str_407_, v___x_408_);
lean_dec_ref(v_str_407_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; 
lean_dec_ref(v_str_406_);
lean_dec_ref(v_str_405_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_410_ = lean_box(0);
return v___x_410_;
}
else
{
lean_object* v___x_411_; uint8_t v___x_412_; 
v___x_411_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__1));
v___x_412_ = lean_string_dec_eq(v_str_406_, v___x_411_);
lean_dec_ref(v_str_406_);
if (v___x_412_ == 0)
{
lean_object* v___x_413_; 
lean_dec_ref(v_str_405_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_413_ = lean_box(0);
return v___x_413_;
}
else
{
lean_object* v___x_414_; uint8_t v___x_415_; 
v___x_414_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__4));
v___x_415_ = lean_string_dec_eq(v_str_405_, v___x_414_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; uint8_t v___x_417_; 
v___x_416_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__5));
v___x_417_ = lean_string_dec_eq(v_str_405_, v___x_416_);
if (v___x_417_ == 0)
{
lean_object* v___x_418_; uint8_t v___x_419_; 
v___x_418_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__6));
v___x_419_ = lean_string_dec_eq(v_str_405_, v___x_418_);
lean_dec_ref(v_str_405_);
if (v___x_419_ == 0)
{
lean_object* v___x_420_; 
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_420_ = lean_box(0);
return v___x_420_;
}
else
{
if (lean_obj_tag(v_arg_388_) == 9)
{
lean_object* v_a_421_; 
v_a_421_ = lean_ctor_get(v_arg_388_, 0);
lean_inc_ref(v_a_421_);
lean_dec_ref_known(v_arg_388_, 1);
if (lean_obj_tag(v_a_421_) == 1)
{
if (lean_obj_tag(v_arg_386_) == 9)
{
lean_object* v_a_422_; 
v_a_422_ = lean_ctor_get(v_arg_386_, 0);
lean_inc_ref(v_a_422_);
lean_dec_ref_known(v_arg_386_, 1);
if (lean_obj_tag(v_a_422_) == 1)
{
lean_object* v_val_423_; lean_object* v_val_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_432_; 
v_val_423_ = lean_ctor_get(v_a_421_, 0);
lean_inc_ref(v_val_423_);
lean_dec_ref_known(v_a_421_, 1);
v_val_424_ = lean_ctor_get(v_a_422_, 0);
v_isSharedCheck_432_ = !lean_is_exclusive(v_a_422_);
if (v_isSharedCheck_432_ == 0)
{
v___x_426_ = v_a_422_;
v_isShared_427_ = v_isSharedCheck_432_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_val_424_);
lean_dec(v_a_422_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_432_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___x_428_; lean_object* v___x_430_; 
v___x_428_ = l_Lean_Name_mkStr2(v_val_423_, v_val_424_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 0, v___x_428_);
v___x_430_ = v___x_426_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v___x_428_);
v___x_430_ = v_reuseFailAlloc_431_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
return v___x_430_;
}
}
}
else
{
lean_object* v___x_433_; 
lean_dec_ref(v_a_422_);
lean_dec_ref_known(v_a_421_, 1);
v___x_433_ = lean_box(0);
return v___x_433_;
}
}
else
{
lean_object* v___x_434_; 
lean_dec_ref_known(v_a_421_, 1);
lean_dec_ref(v_arg_386_);
v___x_434_ = lean_box(0);
return v___x_434_;
}
}
else
{
lean_object* v___x_435_; 
lean_dec_ref(v_a_421_);
lean_dec_ref(v_arg_386_);
v___x_435_ = lean_box(0);
return v___x_435_;
}
}
else
{
lean_object* v___x_436_; 
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_436_ = lean_box(0);
return v___x_436_;
}
}
}
else
{
lean_object* v___x_437_; 
lean_dec_ref(v_str_405_);
lean_inc_ref(v_arg_386_);
v___x_437_ = l_Lean_Expr_rawNatLit_x3f(v_arg_386_);
if (lean_obj_tag(v___x_437_) == 0)
{
lean_object* v___x_438_; 
v___x_438_ = l_Lean_Expr_nat_x3f(v_arg_386_);
lean_dec_ref(v_arg_386_);
if (lean_obj_tag(v___x_438_) == 0)
{
lean_object* v___x_439_; 
lean_dec_ref(v_arg_388_);
v___x_439_ = lean_box(0);
return v___x_439_;
}
else
{
lean_object* v_val_440_; 
v_val_440_ = lean_ctor_get(v___x_438_, 0);
lean_inc(v_val_440_);
lean_dec_ref_known(v___x_438_, 1);
v_val_390_ = v_val_440_;
goto v___jp_389_;
}
}
else
{
lean_object* v_val_441_; 
lean_dec_ref(v_arg_386_);
v_val_441_ = lean_ctor_get(v___x_437_, 0);
lean_inc(v_val_441_);
lean_dec_ref_known(v___x_437_, 1);
v_val_390_ = v_val_441_;
goto v___jp_389_;
}
}
}
else
{
lean_dec_ref(v_str_405_);
if (lean_obj_tag(v_arg_386_) == 9)
{
lean_object* v_a_442_; 
v_a_442_ = lean_ctor_get(v_arg_386_, 0);
lean_inc_ref(v_a_442_);
lean_dec_ref_known(v_arg_386_, 1);
if (lean_obj_tag(v_a_442_) == 1)
{
lean_object* v_val_443_; lean_object* v___x_444_; 
v_val_443_ = lean_ctor_get(v_a_442_, 0);
lean_inc_ref(v_val_443_);
lean_dec_ref_known(v_a_442_, 1);
v___x_444_ = l_Lean_Expr_name_x3f(v_arg_388_);
if (lean_obj_tag(v___x_444_) == 0)
{
lean_dec_ref(v_val_443_);
return v___x_444_;
}
else
{
lean_object* v_val_445_; lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_453_; 
v_val_445_ = lean_ctor_get(v___x_444_, 0);
v_isSharedCheck_453_ = !lean_is_exclusive(v___x_444_);
if (v_isSharedCheck_453_ == 0)
{
v___x_447_ = v___x_444_;
v_isShared_448_ = v_isSharedCheck_453_;
goto v_resetjp_446_;
}
else
{
lean_inc(v_val_445_);
lean_dec(v___x_444_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_453_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v___x_449_; lean_object* v___x_451_; 
v___x_449_ = l_Lean_Name_str___override(v_val_445_, v_val_443_);
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 0, v___x_449_);
v___x_451_ = v___x_447_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v___x_449_);
v___x_451_ = v_reuseFailAlloc_452_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
return v___x_451_;
}
}
}
}
else
{
lean_object* v___x_454_; 
lean_dec_ref(v_a_442_);
lean_dec_ref(v_arg_388_);
v___x_454_ = lean_box(0);
return v___x_454_;
}
}
else
{
lean_object* v___x_455_; 
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_455_ = lean_box(0);
return v___x_455_;
}
}
}
}
}
else
{
lean_object* v___x_456_; 
lean_dec_ref_known(v_pre_403_, 2);
lean_dec_ref_known(v_pre_402_, 2);
lean_dec_ref_known(v_declName_401_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_456_ = lean_box(0);
return v___x_456_;
}
}
else
{
lean_object* v___x_457_; 
lean_dec(v_pre_403_);
lean_dec_ref_known(v_pre_402_, 2);
lean_dec_ref_known(v_declName_401_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_457_ = lean_box(0);
return v___x_457_;
}
}
else
{
lean_object* v___x_458_; 
lean_dec(v_pre_402_);
lean_dec_ref_known(v_declName_401_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_458_ = lean_box(0);
return v___x_458_;
}
}
else
{
lean_object* v___x_459_; 
lean_dec(v_declName_401_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_459_ = lean_box(0);
return v___x_459_;
}
}
case 5:
{
lean_object* v_fn_460_; 
v_fn_460_ = lean_ctor_get(v_fn_387_, 0);
switch(lean_obj_tag(v_fn_460_))
{
case 4:
{
lean_object* v_declName_461_; 
v_declName_461_ = lean_ctor_get(v_fn_460_, 0);
lean_inc(v_declName_461_);
if (lean_obj_tag(v_declName_461_) == 1)
{
lean_object* v_pre_462_; 
v_pre_462_ = lean_ctor_get(v_declName_461_, 0);
lean_inc(v_pre_462_);
if (lean_obj_tag(v_pre_462_) == 1)
{
lean_object* v_pre_463_; 
v_pre_463_ = lean_ctor_get(v_pre_462_, 0);
lean_inc(v_pre_463_);
if (lean_obj_tag(v_pre_463_) == 1)
{
lean_object* v_pre_464_; 
v_pre_464_ = lean_ctor_get(v_pre_463_, 0);
if (lean_obj_tag(v_pre_464_) == 0)
{
lean_object* v_arg_465_; lean_object* v_str_466_; lean_object* v_str_467_; lean_object* v_str_468_; lean_object* v___x_469_; uint8_t v___x_470_; 
v_arg_465_ = lean_ctor_get(v_fn_387_, 1);
lean_inc_ref(v_arg_465_);
lean_dec_ref_known(v_fn_387_, 2);
v_str_466_ = lean_ctor_get(v_declName_461_, 1);
lean_inc_ref(v_str_466_);
lean_dec_ref_known(v_declName_461_, 2);
v_str_467_ = lean_ctor_get(v_pre_462_, 1);
lean_inc_ref(v_str_467_);
lean_dec_ref_known(v_pre_462_, 2);
v_str_468_ = lean_ctor_get(v_pre_463_, 1);
lean_inc_ref(v_str_468_);
lean_dec_ref_known(v_pre_463_, 2);
v___x_469_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__0));
v___x_470_ = lean_string_dec_eq(v_str_468_, v___x_469_);
lean_dec_ref(v_str_468_);
if (v___x_470_ == 0)
{
lean_object* v___x_471_; 
lean_dec_ref(v_str_467_);
lean_dec_ref(v_str_466_);
lean_dec_ref(v_arg_465_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_471_ = lean_box(0);
return v___x_471_;
}
else
{
lean_object* v___x_472_; uint8_t v___x_473_; 
v___x_472_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__1));
v___x_473_ = lean_string_dec_eq(v_str_467_, v___x_472_);
lean_dec_ref(v_str_467_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; 
lean_dec_ref(v_str_466_);
lean_dec_ref(v_arg_465_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_474_ = lean_box(0);
return v___x_474_;
}
else
{
lean_object* v___x_475_; uint8_t v___x_476_; 
v___x_475_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__7));
v___x_476_ = lean_string_dec_eq(v_str_466_, v___x_475_);
lean_dec_ref(v_str_466_);
if (v___x_476_ == 0)
{
lean_object* v___x_477_; 
lean_dec_ref(v_arg_465_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_477_ = lean_box(0);
return v___x_477_;
}
else
{
if (lean_obj_tag(v_arg_465_) == 9)
{
lean_object* v_a_478_; 
v_a_478_ = lean_ctor_get(v_arg_465_, 0);
lean_inc_ref(v_a_478_);
lean_dec_ref_known(v_arg_465_, 1);
if (lean_obj_tag(v_a_478_) == 1)
{
if (lean_obj_tag(v_arg_388_) == 9)
{
lean_object* v_a_479_; 
v_a_479_ = lean_ctor_get(v_arg_388_, 0);
lean_inc_ref(v_a_479_);
lean_dec_ref_known(v_arg_388_, 1);
if (lean_obj_tag(v_a_479_) == 1)
{
if (lean_obj_tag(v_arg_386_) == 9)
{
lean_object* v_a_480_; 
v_a_480_ = lean_ctor_get(v_arg_386_, 0);
lean_inc_ref(v_a_480_);
lean_dec_ref_known(v_arg_386_, 1);
if (lean_obj_tag(v_a_480_) == 1)
{
lean_object* v_val_481_; lean_object* v_val_482_; lean_object* v_val_483_; lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_491_; 
v_val_481_ = lean_ctor_get(v_a_478_, 0);
lean_inc_ref(v_val_481_);
lean_dec_ref_known(v_a_478_, 1);
v_val_482_ = lean_ctor_get(v_a_479_, 0);
lean_inc_ref(v_val_482_);
lean_dec_ref_known(v_a_479_, 1);
v_val_483_ = lean_ctor_get(v_a_480_, 0);
v_isSharedCheck_491_ = !lean_is_exclusive(v_a_480_);
if (v_isSharedCheck_491_ == 0)
{
v___x_485_ = v_a_480_;
v_isShared_486_ = v_isSharedCheck_491_;
goto v_resetjp_484_;
}
else
{
lean_inc(v_val_483_);
lean_dec(v_a_480_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_491_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
lean_object* v___x_487_; lean_object* v___x_489_; 
v___x_487_ = l_Lean_Name_mkStr3(v_val_481_, v_val_482_, v_val_483_);
if (v_isShared_486_ == 0)
{
lean_ctor_set(v___x_485_, 0, v___x_487_);
v___x_489_ = v___x_485_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v___x_487_);
v___x_489_ = v_reuseFailAlloc_490_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
return v___x_489_;
}
}
}
else
{
lean_object* v___x_492_; 
lean_dec_ref(v_a_480_);
lean_dec_ref_known(v_a_479_, 1);
lean_dec_ref_known(v_a_478_, 1);
v___x_492_ = lean_box(0);
return v___x_492_;
}
}
else
{
lean_object* v___x_493_; 
lean_dec_ref_known(v_a_479_, 1);
lean_dec_ref_known(v_a_478_, 1);
lean_dec_ref(v_arg_386_);
v___x_493_ = lean_box(0);
return v___x_493_;
}
}
else
{
lean_object* v___x_494_; 
lean_dec_ref(v_a_479_);
lean_dec_ref_known(v_a_478_, 1);
lean_dec_ref(v_arg_386_);
v___x_494_ = lean_box(0);
return v___x_494_;
}
}
else
{
lean_object* v___x_495_; 
lean_dec_ref_known(v_a_478_, 1);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_495_ = lean_box(0);
return v___x_495_;
}
}
else
{
lean_object* v___x_496_; 
lean_dec_ref(v_a_478_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_496_ = lean_box(0);
return v___x_496_;
}
}
else
{
lean_object* v___x_497_; 
lean_dec_ref(v_arg_465_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_497_ = lean_box(0);
return v___x_497_;
}
}
}
}
}
else
{
lean_object* v___x_498_; 
lean_dec_ref_known(v_pre_463_, 2);
lean_dec_ref_known(v_pre_462_, 2);
lean_dec_ref_known(v_declName_461_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_498_ = lean_box(0);
return v___x_498_;
}
}
else
{
lean_object* v___x_499_; 
lean_dec_ref_known(v_pre_462_, 2);
lean_dec(v_pre_463_);
lean_dec_ref_known(v_declName_461_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_499_ = lean_box(0);
return v___x_499_;
}
}
else
{
lean_object* v___x_500_; 
lean_dec_ref_known(v_declName_461_, 2);
lean_dec(v_pre_462_);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_500_ = lean_box(0);
return v___x_500_;
}
}
else
{
lean_object* v___x_501_; 
lean_dec(v_declName_461_);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_501_ = lean_box(0);
return v___x_501_;
}
}
case 5:
{
lean_object* v_fn_502_; 
lean_inc_ref(v_fn_460_);
v_fn_502_ = lean_ctor_get(v_fn_460_, 0);
switch(lean_obj_tag(v_fn_502_))
{
case 4:
{
lean_object* v_declName_503_; 
v_declName_503_ = lean_ctor_get(v_fn_502_, 0);
lean_inc(v_declName_503_);
if (lean_obj_tag(v_declName_503_) == 1)
{
lean_object* v_pre_504_; 
v_pre_504_ = lean_ctor_get(v_declName_503_, 0);
lean_inc(v_pre_504_);
if (lean_obj_tag(v_pre_504_) == 1)
{
lean_object* v_pre_505_; 
v_pre_505_ = lean_ctor_get(v_pre_504_, 0);
lean_inc(v_pre_505_);
if (lean_obj_tag(v_pre_505_) == 1)
{
lean_object* v_pre_506_; 
v_pre_506_ = lean_ctor_get(v_pre_505_, 0);
if (lean_obj_tag(v_pre_506_) == 0)
{
lean_object* v_arg_507_; lean_object* v_arg_508_; lean_object* v_str_509_; lean_object* v_str_510_; lean_object* v_str_511_; lean_object* v___x_512_; uint8_t v___x_513_; 
v_arg_507_ = lean_ctor_get(v_fn_387_, 1);
lean_inc_ref(v_arg_507_);
lean_dec_ref_known(v_fn_387_, 2);
v_arg_508_ = lean_ctor_get(v_fn_460_, 1);
lean_inc_ref(v_arg_508_);
lean_dec_ref_known(v_fn_460_, 2);
v_str_509_ = lean_ctor_get(v_declName_503_, 1);
lean_inc_ref(v_str_509_);
lean_dec_ref_known(v_declName_503_, 2);
v_str_510_ = lean_ctor_get(v_pre_504_, 1);
lean_inc_ref(v_str_510_);
lean_dec_ref_known(v_pre_504_, 2);
v_str_511_ = lean_ctor_get(v_pre_505_, 1);
lean_inc_ref(v_str_511_);
lean_dec_ref_known(v_pre_505_, 2);
v___x_512_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__0));
v___x_513_ = lean_string_dec_eq(v_str_511_, v___x_512_);
lean_dec_ref(v_str_511_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; 
lean_dec_ref(v_str_510_);
lean_dec_ref(v_str_509_);
lean_dec_ref(v_arg_508_);
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_514_ = lean_box(0);
return v___x_514_;
}
else
{
lean_object* v___x_515_; uint8_t v___x_516_; 
v___x_515_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__1));
v___x_516_ = lean_string_dec_eq(v_str_510_, v___x_515_);
lean_dec_ref(v_str_510_);
if (v___x_516_ == 0)
{
lean_object* v___x_517_; 
lean_dec_ref(v_str_509_);
lean_dec_ref(v_arg_508_);
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_517_ = lean_box(0);
return v___x_517_;
}
else
{
lean_object* v___x_518_; uint8_t v___x_519_; 
v___x_518_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__8));
v___x_519_ = lean_string_dec_eq(v_str_509_, v___x_518_);
lean_dec_ref(v_str_509_);
if (v___x_519_ == 0)
{
lean_object* v___x_520_; 
lean_dec_ref(v_arg_508_);
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_520_ = lean_box(0);
return v___x_520_;
}
else
{
if (lean_obj_tag(v_arg_508_) == 9)
{
lean_object* v_a_521_; 
v_a_521_ = lean_ctor_get(v_arg_508_, 0);
lean_inc_ref(v_a_521_);
lean_dec_ref_known(v_arg_508_, 1);
if (lean_obj_tag(v_a_521_) == 1)
{
if (lean_obj_tag(v_arg_507_) == 9)
{
lean_object* v_a_522_; 
v_a_522_ = lean_ctor_get(v_arg_507_, 0);
lean_inc_ref(v_a_522_);
lean_dec_ref_known(v_arg_507_, 1);
if (lean_obj_tag(v_a_522_) == 1)
{
if (lean_obj_tag(v_arg_388_) == 9)
{
lean_object* v_a_523_; 
v_a_523_ = lean_ctor_get(v_arg_388_, 0);
lean_inc_ref(v_a_523_);
lean_dec_ref_known(v_arg_388_, 1);
if (lean_obj_tag(v_a_523_) == 1)
{
if (lean_obj_tag(v_arg_386_) == 9)
{
lean_object* v_a_524_; 
v_a_524_ = lean_ctor_get(v_arg_386_, 0);
lean_inc_ref(v_a_524_);
lean_dec_ref_known(v_arg_386_, 1);
if (lean_obj_tag(v_a_524_) == 1)
{
lean_object* v_val_525_; lean_object* v_val_526_; lean_object* v_val_527_; lean_object* v_val_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_536_; 
v_val_525_ = lean_ctor_get(v_a_521_, 0);
lean_inc_ref(v_val_525_);
lean_dec_ref_known(v_a_521_, 1);
v_val_526_ = lean_ctor_get(v_a_522_, 0);
lean_inc_ref(v_val_526_);
lean_dec_ref_known(v_a_522_, 1);
v_val_527_ = lean_ctor_get(v_a_523_, 0);
lean_inc_ref(v_val_527_);
lean_dec_ref_known(v_a_523_, 1);
v_val_528_ = lean_ctor_get(v_a_524_, 0);
v_isSharedCheck_536_ = !lean_is_exclusive(v_a_524_);
if (v_isSharedCheck_536_ == 0)
{
v___x_530_ = v_a_524_;
v_isShared_531_ = v_isSharedCheck_536_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_val_528_);
lean_dec(v_a_524_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_536_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___x_532_; lean_object* v___x_534_; 
v___x_532_ = l_Lean_Name_mkStr4(v_val_525_, v_val_526_, v_val_527_, v_val_528_);
if (v_isShared_531_ == 0)
{
lean_ctor_set(v___x_530_, 0, v___x_532_);
v___x_534_ = v___x_530_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v___x_532_);
v___x_534_ = v_reuseFailAlloc_535_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
return v___x_534_;
}
}
}
else
{
lean_object* v___x_537_; 
lean_dec_ref(v_a_524_);
lean_dec_ref_known(v_a_523_, 1);
lean_dec_ref_known(v_a_522_, 1);
lean_dec_ref_known(v_a_521_, 1);
v___x_537_ = lean_box(0);
return v___x_537_;
}
}
else
{
lean_object* v___x_538_; 
lean_dec_ref_known(v_a_523_, 1);
lean_dec_ref_known(v_a_522_, 1);
lean_dec_ref_known(v_a_521_, 1);
lean_dec_ref(v_arg_386_);
v___x_538_ = lean_box(0);
return v___x_538_;
}
}
else
{
lean_object* v___x_539_; 
lean_dec_ref(v_a_523_);
lean_dec_ref_known(v_a_522_, 1);
lean_dec_ref_known(v_a_521_, 1);
lean_dec_ref(v_arg_386_);
v___x_539_ = lean_box(0);
return v___x_539_;
}
}
else
{
lean_object* v___x_540_; 
lean_dec_ref_known(v_a_522_, 1);
lean_dec_ref_known(v_a_521_, 1);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_540_ = lean_box(0);
return v___x_540_;
}
}
else
{
lean_object* v___x_541_; 
lean_dec_ref(v_a_522_);
lean_dec_ref_known(v_a_521_, 1);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_541_ = lean_box(0);
return v___x_541_;
}
}
else
{
lean_object* v___x_542_; 
lean_dec_ref_known(v_a_521_, 1);
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_542_ = lean_box(0);
return v___x_542_;
}
}
else
{
lean_object* v___x_543_; 
lean_dec_ref(v_a_521_);
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_543_ = lean_box(0);
return v___x_543_;
}
}
else
{
lean_object* v___x_544_; 
lean_dec_ref(v_arg_508_);
lean_dec_ref(v_arg_507_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_544_ = lean_box(0);
return v___x_544_;
}
}
}
}
}
else
{
lean_object* v___x_545_; 
lean_dec_ref_known(v_pre_505_, 2);
lean_dec_ref_known(v_pre_504_, 2);
lean_dec_ref_known(v_declName_503_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_545_ = lean_box(0);
return v___x_545_;
}
}
else
{
lean_object* v___x_546_; 
lean_dec_ref_known(v_pre_504_, 2);
lean_dec(v_pre_505_);
lean_dec_ref_known(v_declName_503_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_546_ = lean_box(0);
return v___x_546_;
}
}
else
{
lean_object* v___x_547_; 
lean_dec(v_pre_504_);
lean_dec_ref_known(v_declName_503_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_547_ = lean_box(0);
return v___x_547_;
}
}
else
{
lean_object* v___x_548_; 
lean_dec(v_declName_503_);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_548_ = lean_box(0);
return v___x_548_;
}
}
case 5:
{
lean_object* v_fn_549_; 
lean_inc_ref(v_fn_502_);
v_fn_549_ = lean_ctor_get(v_fn_502_, 0);
switch(lean_obj_tag(v_fn_549_))
{
case 4:
{
lean_object* v_declName_550_; 
v_declName_550_ = lean_ctor_get(v_fn_549_, 0);
lean_inc(v_declName_550_);
if (lean_obj_tag(v_declName_550_) == 1)
{
lean_object* v_pre_551_; 
v_pre_551_ = lean_ctor_get(v_declName_550_, 0);
lean_inc(v_pre_551_);
if (lean_obj_tag(v_pre_551_) == 1)
{
lean_object* v_pre_552_; 
v_pre_552_ = lean_ctor_get(v_pre_551_, 0);
lean_inc(v_pre_552_);
if (lean_obj_tag(v_pre_552_) == 1)
{
lean_object* v_pre_553_; 
v_pre_553_ = lean_ctor_get(v_pre_552_, 0);
if (lean_obj_tag(v_pre_553_) == 0)
{
lean_object* v_arg_554_; lean_object* v_arg_555_; lean_object* v_arg_556_; lean_object* v_str_557_; lean_object* v_str_558_; lean_object* v_str_559_; lean_object* v___x_560_; uint8_t v___x_561_; 
v_arg_554_ = lean_ctor_get(v_fn_387_, 1);
lean_inc_ref(v_arg_554_);
lean_dec_ref_known(v_fn_387_, 2);
v_arg_555_ = lean_ctor_get(v_fn_460_, 1);
lean_inc_ref(v_arg_555_);
lean_dec_ref_known(v_fn_460_, 2);
v_arg_556_ = lean_ctor_get(v_fn_502_, 1);
lean_inc_ref(v_arg_556_);
lean_dec_ref_known(v_fn_502_, 2);
v_str_557_ = lean_ctor_get(v_declName_550_, 1);
lean_inc_ref(v_str_557_);
lean_dec_ref_known(v_declName_550_, 2);
v_str_558_ = lean_ctor_get(v_pre_551_, 1);
lean_inc_ref(v_str_558_);
lean_dec_ref_known(v_pre_551_, 2);
v_str_559_ = lean_ctor_get(v_pre_552_, 1);
lean_inc_ref(v_str_559_);
lean_dec_ref_known(v_pre_552_, 2);
v___x_560_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__0));
v___x_561_ = lean_string_dec_eq(v_str_559_, v___x_560_);
lean_dec_ref(v_str_559_);
if (v___x_561_ == 0)
{
lean_object* v___x_562_; 
lean_dec_ref(v_str_558_);
lean_dec_ref(v_str_557_);
lean_dec_ref(v_arg_556_);
lean_dec_ref(v_arg_555_);
lean_dec_ref(v_arg_554_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_562_ = lean_box(0);
return v___x_562_;
}
else
{
lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_563_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__1));
v___x_564_ = lean_string_dec_eq(v_str_558_, v___x_563_);
lean_dec_ref(v_str_558_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; 
lean_dec_ref(v_str_557_);
lean_dec_ref(v_arg_556_);
lean_dec_ref(v_arg_555_);
lean_dec_ref(v_arg_554_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_565_ = lean_box(0);
return v___x_565_;
}
else
{
lean_object* v___x_566_; uint8_t v___x_567_; 
v___x_566_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__9));
v___x_567_ = lean_string_dec_eq(v_str_557_, v___x_566_);
lean_dec_ref(v_str_557_);
if (v___x_567_ == 0)
{
lean_object* v___x_568_; 
lean_dec_ref(v_arg_556_);
lean_dec_ref(v_arg_555_);
lean_dec_ref(v_arg_554_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_568_ = lean_box(0);
return v___x_568_;
}
else
{
if (lean_obj_tag(v_arg_556_) == 9)
{
lean_object* v_a_569_; 
v_a_569_ = lean_ctor_get(v_arg_556_, 0);
lean_inc_ref(v_a_569_);
lean_dec_ref_known(v_arg_556_, 1);
if (lean_obj_tag(v_a_569_) == 1)
{
if (lean_obj_tag(v_arg_555_) == 9)
{
lean_object* v_a_570_; 
v_a_570_ = lean_ctor_get(v_arg_555_, 0);
lean_inc_ref(v_a_570_);
lean_dec_ref_known(v_arg_555_, 1);
if (lean_obj_tag(v_a_570_) == 1)
{
if (lean_obj_tag(v_arg_554_) == 9)
{
lean_object* v_a_571_; 
v_a_571_ = lean_ctor_get(v_arg_554_, 0);
lean_inc_ref(v_a_571_);
lean_dec_ref_known(v_arg_554_, 1);
if (lean_obj_tag(v_a_571_) == 1)
{
if (lean_obj_tag(v_arg_388_) == 9)
{
lean_object* v_a_572_; 
v_a_572_ = lean_ctor_get(v_arg_388_, 0);
lean_inc_ref(v_a_572_);
lean_dec_ref_known(v_arg_388_, 1);
if (lean_obj_tag(v_a_572_) == 1)
{
if (lean_obj_tag(v_arg_386_) == 9)
{
lean_object* v_a_573_; 
v_a_573_ = lean_ctor_get(v_arg_386_, 0);
lean_inc_ref(v_a_573_);
lean_dec_ref_known(v_arg_386_, 1);
if (lean_obj_tag(v_a_573_) == 1)
{
lean_object* v_val_574_; lean_object* v_val_575_; lean_object* v_val_576_; lean_object* v_val_577_; lean_object* v_val_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_586_; 
v_val_574_ = lean_ctor_get(v_a_569_, 0);
lean_inc_ref(v_val_574_);
lean_dec_ref_known(v_a_569_, 1);
v_val_575_ = lean_ctor_get(v_a_570_, 0);
lean_inc_ref(v_val_575_);
lean_dec_ref_known(v_a_570_, 1);
v_val_576_ = lean_ctor_get(v_a_571_, 0);
lean_inc_ref(v_val_576_);
lean_dec_ref_known(v_a_571_, 1);
v_val_577_ = lean_ctor_get(v_a_572_, 0);
lean_inc_ref(v_val_577_);
lean_dec_ref_known(v_a_572_, 1);
v_val_578_ = lean_ctor_get(v_a_573_, 0);
v_isSharedCheck_586_ = !lean_is_exclusive(v_a_573_);
if (v_isSharedCheck_586_ == 0)
{
v___x_580_ = v_a_573_;
v_isShared_581_ = v_isSharedCheck_586_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_val_578_);
lean_dec(v_a_573_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_586_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_582_; lean_object* v___x_584_; 
v___x_582_ = l_Lean_Name_mkStr5(v_val_574_, v_val_575_, v_val_576_, v_val_577_, v_val_578_);
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 0, v___x_582_);
v___x_584_ = v___x_580_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___x_582_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
return v___x_584_;
}
}
}
else
{
lean_object* v___x_587_; 
lean_dec_ref(v_a_573_);
lean_dec_ref_known(v_a_572_, 1);
lean_dec_ref_known(v_a_571_, 1);
lean_dec_ref_known(v_a_570_, 1);
lean_dec_ref_known(v_a_569_, 1);
v___x_587_ = lean_box(0);
return v___x_587_;
}
}
else
{
lean_object* v___x_588_; 
lean_dec_ref_known(v_a_572_, 1);
lean_dec_ref_known(v_a_571_, 1);
lean_dec_ref_known(v_a_570_, 1);
lean_dec_ref_known(v_a_569_, 1);
lean_dec_ref(v_arg_386_);
v___x_588_ = lean_box(0);
return v___x_588_;
}
}
else
{
lean_object* v___x_589_; 
lean_dec_ref(v_a_572_);
lean_dec_ref_known(v_a_571_, 1);
lean_dec_ref_known(v_a_570_, 1);
lean_dec_ref_known(v_a_569_, 1);
lean_dec_ref(v_arg_386_);
v___x_589_ = lean_box(0);
return v___x_589_;
}
}
else
{
lean_object* v___x_590_; 
lean_dec_ref_known(v_a_571_, 1);
lean_dec_ref_known(v_a_570_, 1);
lean_dec_ref_known(v_a_569_, 1);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_590_ = lean_box(0);
return v___x_590_;
}
}
else
{
lean_object* v___x_591_; 
lean_dec_ref(v_a_571_);
lean_dec_ref_known(v_a_570_, 1);
lean_dec_ref_known(v_a_569_, 1);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_591_ = lean_box(0);
return v___x_591_;
}
}
else
{
lean_object* v___x_592_; 
lean_dec_ref_known(v_a_570_, 1);
lean_dec_ref_known(v_a_569_, 1);
lean_dec_ref(v_arg_554_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_592_ = lean_box(0);
return v___x_592_;
}
}
else
{
lean_object* v___x_593_; 
lean_dec_ref(v_a_570_);
lean_dec_ref_known(v_a_569_, 1);
lean_dec_ref(v_arg_554_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_593_ = lean_box(0);
return v___x_593_;
}
}
else
{
lean_object* v___x_594_; 
lean_dec_ref_known(v_a_569_, 1);
lean_dec_ref(v_arg_555_);
lean_dec_ref(v_arg_554_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_594_ = lean_box(0);
return v___x_594_;
}
}
else
{
lean_object* v___x_595_; 
lean_dec_ref(v_a_569_);
lean_dec_ref(v_arg_555_);
lean_dec_ref(v_arg_554_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_595_ = lean_box(0);
return v___x_595_;
}
}
else
{
lean_object* v___x_596_; 
lean_dec_ref(v_arg_556_);
lean_dec_ref(v_arg_555_);
lean_dec_ref(v_arg_554_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_596_ = lean_box(0);
return v___x_596_;
}
}
}
}
}
else
{
lean_object* v___x_597_; 
lean_dec_ref_known(v_pre_552_, 2);
lean_dec_ref_known(v_pre_551_, 2);
lean_dec_ref_known(v_declName_550_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_597_ = lean_box(0);
return v___x_597_;
}
}
else
{
lean_object* v___x_598_; 
lean_dec(v_pre_552_);
lean_dec_ref_known(v_pre_551_, 2);
lean_dec_ref_known(v_declName_550_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_598_ = lean_box(0);
return v___x_598_;
}
}
else
{
lean_object* v___x_599_; 
lean_dec(v_pre_551_);
lean_dec_ref_known(v_declName_550_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_599_ = lean_box(0);
return v___x_599_;
}
}
else
{
lean_object* v___x_600_; 
lean_dec(v_declName_550_);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_600_ = lean_box(0);
return v___x_600_;
}
}
case 5:
{
lean_object* v_fn_601_; 
lean_inc_ref(v_fn_549_);
v_fn_601_ = lean_ctor_get(v_fn_549_, 0);
switch(lean_obj_tag(v_fn_601_))
{
case 4:
{
lean_object* v_declName_602_; 
v_declName_602_ = lean_ctor_get(v_fn_601_, 0);
lean_inc(v_declName_602_);
if (lean_obj_tag(v_declName_602_) == 1)
{
lean_object* v_pre_603_; 
v_pre_603_ = lean_ctor_get(v_declName_602_, 0);
lean_inc(v_pre_603_);
if (lean_obj_tag(v_pre_603_) == 1)
{
lean_object* v_pre_604_; 
v_pre_604_ = lean_ctor_get(v_pre_603_, 0);
lean_inc(v_pre_604_);
if (lean_obj_tag(v_pre_604_) == 1)
{
lean_object* v_pre_605_; 
v_pre_605_ = lean_ctor_get(v_pre_604_, 0);
if (lean_obj_tag(v_pre_605_) == 0)
{
lean_object* v_arg_606_; lean_object* v_arg_607_; lean_object* v_arg_608_; lean_object* v_arg_609_; lean_object* v_str_610_; lean_object* v_str_611_; lean_object* v_str_612_; lean_object* v___x_613_; uint8_t v___x_614_; 
v_arg_606_ = lean_ctor_get(v_fn_387_, 1);
lean_inc_ref(v_arg_606_);
lean_dec_ref_known(v_fn_387_, 2);
v_arg_607_ = lean_ctor_get(v_fn_460_, 1);
lean_inc_ref(v_arg_607_);
lean_dec_ref_known(v_fn_460_, 2);
v_arg_608_ = lean_ctor_get(v_fn_502_, 1);
lean_inc_ref(v_arg_608_);
lean_dec_ref_known(v_fn_502_, 2);
v_arg_609_ = lean_ctor_get(v_fn_549_, 1);
lean_inc_ref(v_arg_609_);
lean_dec_ref_known(v_fn_549_, 2);
v_str_610_ = lean_ctor_get(v_declName_602_, 1);
lean_inc_ref(v_str_610_);
lean_dec_ref_known(v_declName_602_, 2);
v_str_611_ = lean_ctor_get(v_pre_603_, 1);
lean_inc_ref(v_str_611_);
lean_dec_ref_known(v_pre_603_, 2);
v_str_612_ = lean_ctor_get(v_pre_604_, 1);
lean_inc_ref(v_str_612_);
lean_dec_ref_known(v_pre_604_, 2);
v___x_613_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__0));
v___x_614_ = lean_string_dec_eq(v_str_612_, v___x_613_);
lean_dec_ref(v_str_612_);
if (v___x_614_ == 0)
{
lean_object* v___x_615_; 
lean_dec_ref(v_str_611_);
lean_dec_ref(v_str_610_);
lean_dec_ref(v_arg_609_);
lean_dec_ref(v_arg_608_);
lean_dec_ref(v_arg_607_);
lean_dec_ref(v_arg_606_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_615_ = lean_box(0);
return v___x_615_;
}
else
{
lean_object* v___x_616_; uint8_t v___x_617_; 
v___x_616_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__1));
v___x_617_ = lean_string_dec_eq(v_str_611_, v___x_616_);
lean_dec_ref(v_str_611_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; 
lean_dec_ref(v_str_610_);
lean_dec_ref(v_arg_609_);
lean_dec_ref(v_arg_608_);
lean_dec_ref(v_arg_607_);
lean_dec_ref(v_arg_606_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_618_ = lean_box(0);
return v___x_618_;
}
else
{
lean_object* v___x_619_; uint8_t v___x_620_; 
v___x_619_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__10));
v___x_620_ = lean_string_dec_eq(v_str_610_, v___x_619_);
lean_dec_ref(v_str_610_);
if (v___x_620_ == 0)
{
lean_object* v___x_621_; 
lean_dec_ref(v_arg_609_);
lean_dec_ref(v_arg_608_);
lean_dec_ref(v_arg_607_);
lean_dec_ref(v_arg_606_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_621_ = lean_box(0);
return v___x_621_;
}
else
{
if (lean_obj_tag(v_arg_609_) == 9)
{
lean_object* v_a_622_; 
v_a_622_ = lean_ctor_get(v_arg_609_, 0);
lean_inc_ref(v_a_622_);
lean_dec_ref_known(v_arg_609_, 1);
if (lean_obj_tag(v_a_622_) == 1)
{
if (lean_obj_tag(v_arg_608_) == 9)
{
lean_object* v_a_623_; 
v_a_623_ = lean_ctor_get(v_arg_608_, 0);
lean_inc_ref(v_a_623_);
lean_dec_ref_known(v_arg_608_, 1);
if (lean_obj_tag(v_a_623_) == 1)
{
if (lean_obj_tag(v_arg_607_) == 9)
{
lean_object* v_a_624_; 
v_a_624_ = lean_ctor_get(v_arg_607_, 0);
lean_inc_ref(v_a_624_);
lean_dec_ref_known(v_arg_607_, 1);
if (lean_obj_tag(v_a_624_) == 1)
{
if (lean_obj_tag(v_arg_606_) == 9)
{
lean_object* v_a_625_; 
v_a_625_ = lean_ctor_get(v_arg_606_, 0);
lean_inc_ref(v_a_625_);
lean_dec_ref_known(v_arg_606_, 1);
if (lean_obj_tag(v_a_625_) == 1)
{
if (lean_obj_tag(v_arg_388_) == 9)
{
lean_object* v_a_626_; 
v_a_626_ = lean_ctor_get(v_arg_388_, 0);
lean_inc_ref(v_a_626_);
lean_dec_ref_known(v_arg_388_, 1);
if (lean_obj_tag(v_a_626_) == 1)
{
if (lean_obj_tag(v_arg_386_) == 9)
{
lean_object* v_a_627_; 
v_a_627_ = lean_ctor_get(v_arg_386_, 0);
lean_inc_ref(v_a_627_);
lean_dec_ref_known(v_arg_386_, 1);
if (lean_obj_tag(v_a_627_) == 1)
{
lean_object* v_val_628_; lean_object* v_val_629_; lean_object* v_val_630_; lean_object* v_val_631_; lean_object* v_val_632_; lean_object* v_val_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_641_; 
v_val_628_ = lean_ctor_get(v_a_622_, 0);
lean_inc_ref(v_val_628_);
lean_dec_ref_known(v_a_622_, 1);
v_val_629_ = lean_ctor_get(v_a_623_, 0);
lean_inc_ref(v_val_629_);
lean_dec_ref_known(v_a_623_, 1);
v_val_630_ = lean_ctor_get(v_a_624_, 0);
lean_inc_ref(v_val_630_);
lean_dec_ref_known(v_a_624_, 1);
v_val_631_ = lean_ctor_get(v_a_625_, 0);
lean_inc_ref(v_val_631_);
lean_dec_ref_known(v_a_625_, 1);
v_val_632_ = lean_ctor_get(v_a_626_, 0);
lean_inc_ref(v_val_632_);
lean_dec_ref_known(v_a_626_, 1);
v_val_633_ = lean_ctor_get(v_a_627_, 0);
v_isSharedCheck_641_ = !lean_is_exclusive(v_a_627_);
if (v_isSharedCheck_641_ == 0)
{
v___x_635_ = v_a_627_;
v_isShared_636_ = v_isSharedCheck_641_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_val_633_);
lean_dec(v_a_627_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_641_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_637_; lean_object* v___x_639_; 
v___x_637_ = l_Lean_Name_mkStr6(v_val_628_, v_val_629_, v_val_630_, v_val_631_, v_val_632_, v_val_633_);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 0, v___x_637_);
v___x_639_ = v___x_635_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_637_);
v___x_639_ = v_reuseFailAlloc_640_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
return v___x_639_;
}
}
}
else
{
lean_object* v___x_642_; 
lean_dec_ref(v_a_627_);
lean_dec_ref_known(v_a_626_, 1);
lean_dec_ref_known(v_a_625_, 1);
lean_dec_ref_known(v_a_624_, 1);
lean_dec_ref_known(v_a_623_, 1);
lean_dec_ref_known(v_a_622_, 1);
v___x_642_ = lean_box(0);
return v___x_642_;
}
}
else
{
lean_object* v___x_643_; 
lean_dec_ref_known(v_a_626_, 1);
lean_dec_ref_known(v_a_625_, 1);
lean_dec_ref_known(v_a_624_, 1);
lean_dec_ref_known(v_a_623_, 1);
lean_dec_ref_known(v_a_622_, 1);
lean_dec_ref(v_arg_386_);
v___x_643_ = lean_box(0);
return v___x_643_;
}
}
else
{
lean_object* v___x_644_; 
lean_dec_ref(v_a_626_);
lean_dec_ref_known(v_a_625_, 1);
lean_dec_ref_known(v_a_624_, 1);
lean_dec_ref_known(v_a_623_, 1);
lean_dec_ref_known(v_a_622_, 1);
lean_dec_ref(v_arg_386_);
v___x_644_ = lean_box(0);
return v___x_644_;
}
}
else
{
lean_object* v___x_645_; 
lean_dec_ref_known(v_a_625_, 1);
lean_dec_ref_known(v_a_624_, 1);
lean_dec_ref_known(v_a_623_, 1);
lean_dec_ref_known(v_a_622_, 1);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_645_ = lean_box(0);
return v___x_645_;
}
}
else
{
lean_object* v___x_646_; 
lean_dec_ref(v_a_625_);
lean_dec_ref_known(v_a_624_, 1);
lean_dec_ref_known(v_a_623_, 1);
lean_dec_ref_known(v_a_622_, 1);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_646_ = lean_box(0);
return v___x_646_;
}
}
else
{
lean_object* v___x_647_; 
lean_dec_ref_known(v_a_624_, 1);
lean_dec_ref_known(v_a_623_, 1);
lean_dec_ref_known(v_a_622_, 1);
lean_dec_ref(v_arg_606_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_647_ = lean_box(0);
return v___x_647_;
}
}
else
{
lean_object* v___x_648_; 
lean_dec_ref(v_a_624_);
lean_dec_ref_known(v_a_623_, 1);
lean_dec_ref_known(v_a_622_, 1);
lean_dec_ref(v_arg_606_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_648_ = lean_box(0);
return v___x_648_;
}
}
else
{
lean_object* v___x_649_; 
lean_dec_ref_known(v_a_623_, 1);
lean_dec_ref_known(v_a_622_, 1);
lean_dec_ref(v_arg_607_);
lean_dec_ref(v_arg_606_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_649_ = lean_box(0);
return v___x_649_;
}
}
else
{
lean_object* v___x_650_; 
lean_dec_ref(v_a_623_);
lean_dec_ref_known(v_a_622_, 1);
lean_dec_ref(v_arg_607_);
lean_dec_ref(v_arg_606_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_650_ = lean_box(0);
return v___x_650_;
}
}
else
{
lean_object* v___x_651_; 
lean_dec_ref_known(v_a_622_, 1);
lean_dec_ref(v_arg_608_);
lean_dec_ref(v_arg_607_);
lean_dec_ref(v_arg_606_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_651_ = lean_box(0);
return v___x_651_;
}
}
else
{
lean_object* v___x_652_; 
lean_dec_ref(v_a_622_);
lean_dec_ref(v_arg_608_);
lean_dec_ref(v_arg_607_);
lean_dec_ref(v_arg_606_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_652_ = lean_box(0);
return v___x_652_;
}
}
else
{
lean_object* v___x_653_; 
lean_dec_ref(v_arg_609_);
lean_dec_ref(v_arg_608_);
lean_dec_ref(v_arg_607_);
lean_dec_ref(v_arg_606_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_653_ = lean_box(0);
return v___x_653_;
}
}
}
}
}
else
{
lean_object* v___x_654_; 
lean_dec_ref_known(v_pre_604_, 2);
lean_dec_ref_known(v_pre_603_, 2);
lean_dec_ref_known(v_declName_602_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_654_ = lean_box(0);
return v___x_654_;
}
}
else
{
lean_object* v___x_655_; 
lean_dec_ref_known(v_pre_603_, 2);
lean_dec(v_pre_604_);
lean_dec_ref_known(v_declName_602_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_655_ = lean_box(0);
return v___x_655_;
}
}
else
{
lean_object* v___x_656_; 
lean_dec(v_pre_603_);
lean_dec_ref_known(v_declName_602_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_656_ = lean_box(0);
return v___x_656_;
}
}
else
{
lean_object* v___x_657_; 
lean_dec(v_declName_602_);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_657_ = lean_box(0);
return v___x_657_;
}
}
case 5:
{
lean_object* v_fn_658_; 
lean_inc_ref(v_fn_601_);
v_fn_658_ = lean_ctor_get(v_fn_601_, 0);
switch(lean_obj_tag(v_fn_658_))
{
case 4:
{
lean_object* v_declName_659_; 
v_declName_659_ = lean_ctor_get(v_fn_658_, 0);
lean_inc(v_declName_659_);
if (lean_obj_tag(v_declName_659_) == 1)
{
lean_object* v_pre_660_; 
v_pre_660_ = lean_ctor_get(v_declName_659_, 0);
lean_inc(v_pre_660_);
if (lean_obj_tag(v_pre_660_) == 1)
{
lean_object* v_pre_661_; 
v_pre_661_ = lean_ctor_get(v_pre_660_, 0);
lean_inc(v_pre_661_);
if (lean_obj_tag(v_pre_661_) == 1)
{
lean_object* v_pre_662_; 
v_pre_662_ = lean_ctor_get(v_pre_661_, 0);
if (lean_obj_tag(v_pre_662_) == 0)
{
lean_object* v_arg_663_; lean_object* v_arg_664_; lean_object* v_arg_665_; lean_object* v_arg_666_; lean_object* v_arg_667_; lean_object* v_str_668_; lean_object* v_str_669_; lean_object* v_str_670_; lean_object* v___x_671_; uint8_t v___x_672_; 
v_arg_663_ = lean_ctor_get(v_fn_387_, 1);
lean_inc_ref(v_arg_663_);
lean_dec_ref_known(v_fn_387_, 2);
v_arg_664_ = lean_ctor_get(v_fn_460_, 1);
lean_inc_ref(v_arg_664_);
lean_dec_ref_known(v_fn_460_, 2);
v_arg_665_ = lean_ctor_get(v_fn_502_, 1);
lean_inc_ref(v_arg_665_);
lean_dec_ref_known(v_fn_502_, 2);
v_arg_666_ = lean_ctor_get(v_fn_549_, 1);
lean_inc_ref(v_arg_666_);
lean_dec_ref_known(v_fn_549_, 2);
v_arg_667_ = lean_ctor_get(v_fn_601_, 1);
lean_inc_ref(v_arg_667_);
lean_dec_ref_known(v_fn_601_, 2);
v_str_668_ = lean_ctor_get(v_declName_659_, 1);
lean_inc_ref(v_str_668_);
lean_dec_ref_known(v_declName_659_, 2);
v_str_669_ = lean_ctor_get(v_pre_660_, 1);
lean_inc_ref(v_str_669_);
lean_dec_ref_known(v_pre_660_, 2);
v_str_670_ = lean_ctor_get(v_pre_661_, 1);
lean_inc_ref(v_str_670_);
lean_dec_ref_known(v_pre_661_, 2);
v___x_671_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__0));
v___x_672_ = lean_string_dec_eq(v_str_670_, v___x_671_);
lean_dec_ref(v_str_670_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; 
lean_dec_ref(v_str_669_);
lean_dec_ref(v_str_668_);
lean_dec_ref(v_arg_667_);
lean_dec_ref(v_arg_666_);
lean_dec_ref(v_arg_665_);
lean_dec_ref(v_arg_664_);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_673_ = lean_box(0);
return v___x_673_;
}
else
{
lean_object* v___x_674_; uint8_t v___x_675_; 
v___x_674_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__1));
v___x_675_ = lean_string_dec_eq(v_str_669_, v___x_674_);
lean_dec_ref(v_str_669_);
if (v___x_675_ == 0)
{
lean_object* v___x_676_; 
lean_dec_ref(v_str_668_);
lean_dec_ref(v_arg_667_);
lean_dec_ref(v_arg_666_);
lean_dec_ref(v_arg_665_);
lean_dec_ref(v_arg_664_);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_676_ = lean_box(0);
return v___x_676_;
}
else
{
lean_object* v___x_677_; uint8_t v___x_678_; 
v___x_677_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__11));
v___x_678_ = lean_string_dec_eq(v_str_668_, v___x_677_);
lean_dec_ref(v_str_668_);
if (v___x_678_ == 0)
{
lean_object* v___x_679_; 
lean_dec_ref(v_arg_667_);
lean_dec_ref(v_arg_666_);
lean_dec_ref(v_arg_665_);
lean_dec_ref(v_arg_664_);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_679_ = lean_box(0);
return v___x_679_;
}
else
{
if (lean_obj_tag(v_arg_667_) == 9)
{
lean_object* v_a_680_; 
v_a_680_ = lean_ctor_get(v_arg_667_, 0);
lean_inc_ref(v_a_680_);
lean_dec_ref_known(v_arg_667_, 1);
if (lean_obj_tag(v_a_680_) == 1)
{
if (lean_obj_tag(v_arg_666_) == 9)
{
lean_object* v_a_681_; 
v_a_681_ = lean_ctor_get(v_arg_666_, 0);
lean_inc_ref(v_a_681_);
lean_dec_ref_known(v_arg_666_, 1);
if (lean_obj_tag(v_a_681_) == 1)
{
if (lean_obj_tag(v_arg_665_) == 9)
{
lean_object* v_a_682_; 
v_a_682_ = lean_ctor_get(v_arg_665_, 0);
lean_inc_ref(v_a_682_);
lean_dec_ref_known(v_arg_665_, 1);
if (lean_obj_tag(v_a_682_) == 1)
{
if (lean_obj_tag(v_arg_664_) == 9)
{
lean_object* v_a_683_; 
v_a_683_ = lean_ctor_get(v_arg_664_, 0);
lean_inc_ref(v_a_683_);
lean_dec_ref_known(v_arg_664_, 1);
if (lean_obj_tag(v_a_683_) == 1)
{
if (lean_obj_tag(v_arg_663_) == 9)
{
lean_object* v_a_684_; 
v_a_684_ = lean_ctor_get(v_arg_663_, 0);
lean_inc_ref(v_a_684_);
lean_dec_ref_known(v_arg_663_, 1);
if (lean_obj_tag(v_a_684_) == 1)
{
if (lean_obj_tag(v_arg_388_) == 9)
{
lean_object* v_a_685_; 
v_a_685_ = lean_ctor_get(v_arg_388_, 0);
lean_inc_ref(v_a_685_);
lean_dec_ref_known(v_arg_388_, 1);
if (lean_obj_tag(v_a_685_) == 1)
{
if (lean_obj_tag(v_arg_386_) == 9)
{
lean_object* v_a_686_; 
v_a_686_ = lean_ctor_get(v_arg_386_, 0);
lean_inc_ref(v_a_686_);
lean_dec_ref_known(v_arg_386_, 1);
if (lean_obj_tag(v_a_686_) == 1)
{
lean_object* v_val_687_; lean_object* v_val_688_; lean_object* v_val_689_; lean_object* v_val_690_; lean_object* v_val_691_; lean_object* v_val_692_; lean_object* v_val_693_; lean_object* v___x_695_; uint8_t v_isShared_696_; uint8_t v_isSharedCheck_701_; 
v_val_687_ = lean_ctor_get(v_a_680_, 0);
lean_inc_ref(v_val_687_);
lean_dec_ref_known(v_a_680_, 1);
v_val_688_ = lean_ctor_get(v_a_681_, 0);
lean_inc_ref(v_val_688_);
lean_dec_ref_known(v_a_681_, 1);
v_val_689_ = lean_ctor_get(v_a_682_, 0);
lean_inc_ref(v_val_689_);
lean_dec_ref_known(v_a_682_, 1);
v_val_690_ = lean_ctor_get(v_a_683_, 0);
lean_inc_ref(v_val_690_);
lean_dec_ref_known(v_a_683_, 1);
v_val_691_ = lean_ctor_get(v_a_684_, 0);
lean_inc_ref(v_val_691_);
lean_dec_ref_known(v_a_684_, 1);
v_val_692_ = lean_ctor_get(v_a_685_, 0);
lean_inc_ref(v_val_692_);
lean_dec_ref_known(v_a_685_, 1);
v_val_693_ = lean_ctor_get(v_a_686_, 0);
v_isSharedCheck_701_ = !lean_is_exclusive(v_a_686_);
if (v_isSharedCheck_701_ == 0)
{
v___x_695_ = v_a_686_;
v_isShared_696_ = v_isSharedCheck_701_;
goto v_resetjp_694_;
}
else
{
lean_inc(v_val_693_);
lean_dec(v_a_686_);
v___x_695_ = lean_box(0);
v_isShared_696_ = v_isSharedCheck_701_;
goto v_resetjp_694_;
}
v_resetjp_694_:
{
lean_object* v___x_697_; lean_object* v___x_699_; 
v___x_697_ = l_Lean_Name_mkStr7(v_val_687_, v_val_688_, v_val_689_, v_val_690_, v_val_691_, v_val_692_, v_val_693_);
if (v_isShared_696_ == 0)
{
lean_ctor_set(v___x_695_, 0, v___x_697_);
v___x_699_ = v___x_695_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v___x_697_);
v___x_699_ = v_reuseFailAlloc_700_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
return v___x_699_;
}
}
}
else
{
lean_object* v___x_702_; 
lean_dec_ref(v_a_686_);
lean_dec_ref_known(v_a_685_, 1);
lean_dec_ref_known(v_a_684_, 1);
lean_dec_ref_known(v_a_683_, 1);
lean_dec_ref_known(v_a_682_, 1);
lean_dec_ref_known(v_a_681_, 1);
lean_dec_ref_known(v_a_680_, 1);
v___x_702_ = lean_box(0);
return v___x_702_;
}
}
else
{
lean_object* v___x_703_; 
lean_dec_ref_known(v_a_685_, 1);
lean_dec_ref_known(v_a_684_, 1);
lean_dec_ref_known(v_a_683_, 1);
lean_dec_ref_known(v_a_682_, 1);
lean_dec_ref_known(v_a_681_, 1);
lean_dec_ref_known(v_a_680_, 1);
lean_dec_ref(v_arg_386_);
v___x_703_ = lean_box(0);
return v___x_703_;
}
}
else
{
lean_object* v___x_704_; 
lean_dec_ref(v_a_685_);
lean_dec_ref_known(v_a_684_, 1);
lean_dec_ref_known(v_a_683_, 1);
lean_dec_ref_known(v_a_682_, 1);
lean_dec_ref_known(v_a_681_, 1);
lean_dec_ref_known(v_a_680_, 1);
lean_dec_ref(v_arg_386_);
v___x_704_ = lean_box(0);
return v___x_704_;
}
}
else
{
lean_object* v___x_705_; 
lean_dec_ref_known(v_a_684_, 1);
lean_dec_ref_known(v_a_683_, 1);
lean_dec_ref_known(v_a_682_, 1);
lean_dec_ref_known(v_a_681_, 1);
lean_dec_ref_known(v_a_680_, 1);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_705_ = lean_box(0);
return v___x_705_;
}
}
else
{
lean_object* v___x_706_; 
lean_dec_ref(v_a_684_);
lean_dec_ref_known(v_a_683_, 1);
lean_dec_ref_known(v_a_682_, 1);
lean_dec_ref_known(v_a_681_, 1);
lean_dec_ref_known(v_a_680_, 1);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_706_ = lean_box(0);
return v___x_706_;
}
}
else
{
lean_object* v___x_707_; 
lean_dec_ref_known(v_a_683_, 1);
lean_dec_ref_known(v_a_682_, 1);
lean_dec_ref_known(v_a_681_, 1);
lean_dec_ref_known(v_a_680_, 1);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_707_ = lean_box(0);
return v___x_707_;
}
}
else
{
lean_object* v___x_708_; 
lean_dec_ref(v_a_683_);
lean_dec_ref_known(v_a_682_, 1);
lean_dec_ref_known(v_a_681_, 1);
lean_dec_ref_known(v_a_680_, 1);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_708_ = lean_box(0);
return v___x_708_;
}
}
else
{
lean_object* v___x_709_; 
lean_dec_ref_known(v_a_682_, 1);
lean_dec_ref_known(v_a_681_, 1);
lean_dec_ref_known(v_a_680_, 1);
lean_dec_ref(v_arg_664_);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_709_ = lean_box(0);
return v___x_709_;
}
}
else
{
lean_object* v___x_710_; 
lean_dec_ref(v_a_682_);
lean_dec_ref_known(v_a_681_, 1);
lean_dec_ref_known(v_a_680_, 1);
lean_dec_ref(v_arg_664_);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_710_ = lean_box(0);
return v___x_710_;
}
}
else
{
lean_object* v___x_711_; 
lean_dec_ref_known(v_a_681_, 1);
lean_dec_ref_known(v_a_680_, 1);
lean_dec_ref(v_arg_665_);
lean_dec_ref(v_arg_664_);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_711_ = lean_box(0);
return v___x_711_;
}
}
else
{
lean_object* v___x_712_; 
lean_dec_ref(v_a_681_);
lean_dec_ref_known(v_a_680_, 1);
lean_dec_ref(v_arg_665_);
lean_dec_ref(v_arg_664_);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_712_ = lean_box(0);
return v___x_712_;
}
}
else
{
lean_object* v___x_713_; 
lean_dec_ref_known(v_a_680_, 1);
lean_dec_ref(v_arg_666_);
lean_dec_ref(v_arg_665_);
lean_dec_ref(v_arg_664_);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_713_ = lean_box(0);
return v___x_713_;
}
}
else
{
lean_object* v___x_714_; 
lean_dec_ref(v_a_680_);
lean_dec_ref(v_arg_666_);
lean_dec_ref(v_arg_665_);
lean_dec_ref(v_arg_664_);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_714_ = lean_box(0);
return v___x_714_;
}
}
else
{
lean_object* v___x_715_; 
lean_dec_ref(v_arg_667_);
lean_dec_ref(v_arg_666_);
lean_dec_ref(v_arg_665_);
lean_dec_ref(v_arg_664_);
lean_dec_ref(v_arg_663_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_715_ = lean_box(0);
return v___x_715_;
}
}
}
}
}
else
{
lean_object* v___x_716_; 
lean_dec_ref_known(v_pre_661_, 2);
lean_dec_ref_known(v_pre_660_, 2);
lean_dec_ref_known(v_declName_659_, 2);
lean_dec_ref_known(v_fn_601_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_716_ = lean_box(0);
return v___x_716_;
}
}
else
{
lean_object* v___x_717_; 
lean_dec_ref_known(v_pre_660_, 2);
lean_dec(v_pre_661_);
lean_dec_ref_known(v_declName_659_, 2);
lean_dec_ref_known(v_fn_601_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_717_ = lean_box(0);
return v___x_717_;
}
}
else
{
lean_object* v___x_718_; 
lean_dec(v_pre_660_);
lean_dec_ref_known(v_declName_659_, 2);
lean_dec_ref_known(v_fn_601_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_718_ = lean_box(0);
return v___x_718_;
}
}
else
{
lean_object* v___x_719_; 
lean_dec(v_declName_659_);
lean_dec_ref_known(v_fn_601_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_719_ = lean_box(0);
return v___x_719_;
}
}
case 5:
{
lean_object* v_fn_720_; 
lean_inc_ref(v_fn_658_);
v_fn_720_ = lean_ctor_get(v_fn_658_, 0);
if (lean_obj_tag(v_fn_720_) == 4)
{
lean_object* v_declName_721_; 
v_declName_721_ = lean_ctor_get(v_fn_720_, 0);
lean_inc(v_declName_721_);
if (lean_obj_tag(v_declName_721_) == 1)
{
lean_object* v_pre_722_; 
v_pre_722_ = lean_ctor_get(v_declName_721_, 0);
lean_inc(v_pre_722_);
if (lean_obj_tag(v_pre_722_) == 1)
{
lean_object* v_pre_723_; 
v_pre_723_ = lean_ctor_get(v_pre_722_, 0);
lean_inc(v_pre_723_);
if (lean_obj_tag(v_pre_723_) == 1)
{
lean_object* v_pre_724_; 
v_pre_724_ = lean_ctor_get(v_pre_723_, 0);
if (lean_obj_tag(v_pre_724_) == 0)
{
lean_object* v_arg_725_; lean_object* v_arg_726_; lean_object* v_arg_727_; lean_object* v_arg_728_; lean_object* v_arg_729_; lean_object* v_arg_730_; lean_object* v_str_731_; lean_object* v_str_732_; lean_object* v_str_733_; lean_object* v___x_734_; uint8_t v___x_735_; 
v_arg_725_ = lean_ctor_get(v_fn_387_, 1);
lean_inc_ref(v_arg_725_);
lean_dec_ref_known(v_fn_387_, 2);
v_arg_726_ = lean_ctor_get(v_fn_460_, 1);
lean_inc_ref(v_arg_726_);
lean_dec_ref_known(v_fn_460_, 2);
v_arg_727_ = lean_ctor_get(v_fn_502_, 1);
lean_inc_ref(v_arg_727_);
lean_dec_ref_known(v_fn_502_, 2);
v_arg_728_ = lean_ctor_get(v_fn_549_, 1);
lean_inc_ref(v_arg_728_);
lean_dec_ref_known(v_fn_549_, 2);
v_arg_729_ = lean_ctor_get(v_fn_601_, 1);
lean_inc_ref(v_arg_729_);
lean_dec_ref_known(v_fn_601_, 2);
v_arg_730_ = lean_ctor_get(v_fn_658_, 1);
lean_inc_ref(v_arg_730_);
lean_dec_ref_known(v_fn_658_, 2);
v_str_731_ = lean_ctor_get(v_declName_721_, 1);
lean_inc_ref(v_str_731_);
lean_dec_ref_known(v_declName_721_, 2);
v_str_732_ = lean_ctor_get(v_pre_722_, 1);
lean_inc_ref(v_str_732_);
lean_dec_ref_known(v_pre_722_, 2);
v_str_733_ = lean_ctor_get(v_pre_723_, 1);
lean_inc_ref(v_str_733_);
lean_dec_ref_known(v_pre_723_, 2);
v___x_734_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__0));
v___x_735_ = lean_string_dec_eq(v_str_733_, v___x_734_);
lean_dec_ref(v_str_733_);
if (v___x_735_ == 0)
{
lean_object* v___x_736_; 
lean_dec_ref(v_str_732_);
lean_dec_ref(v_str_731_);
lean_dec_ref(v_arg_730_);
lean_dec_ref(v_arg_729_);
lean_dec_ref(v_arg_728_);
lean_dec_ref(v_arg_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_736_ = lean_box(0);
return v___x_736_;
}
else
{
lean_object* v___x_737_; uint8_t v___x_738_; 
v___x_737_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__1));
v___x_738_ = lean_string_dec_eq(v_str_732_, v___x_737_);
lean_dec_ref(v_str_732_);
if (v___x_738_ == 0)
{
lean_object* v___x_739_; 
lean_dec_ref(v_str_731_);
lean_dec_ref(v_arg_730_);
lean_dec_ref(v_arg_729_);
lean_dec_ref(v_arg_728_);
lean_dec_ref(v_arg_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_739_ = lean_box(0);
return v___x_739_;
}
else
{
lean_object* v___x_740_; uint8_t v___x_741_; 
v___x_740_ = ((lean_object*)(l_Lean_Expr_name_x3f___closed__12));
v___x_741_ = lean_string_dec_eq(v_str_731_, v___x_740_);
lean_dec_ref(v_str_731_);
if (v___x_741_ == 0)
{
lean_object* v___x_742_; 
lean_dec_ref(v_arg_730_);
lean_dec_ref(v_arg_729_);
lean_dec_ref(v_arg_728_);
lean_dec_ref(v_arg_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_742_ = lean_box(0);
return v___x_742_;
}
else
{
if (lean_obj_tag(v_arg_730_) == 9)
{
lean_object* v_a_743_; 
v_a_743_ = lean_ctor_get(v_arg_730_, 0);
lean_inc_ref(v_a_743_);
lean_dec_ref_known(v_arg_730_, 1);
if (lean_obj_tag(v_a_743_) == 1)
{
if (lean_obj_tag(v_arg_729_) == 9)
{
lean_object* v_a_744_; 
v_a_744_ = lean_ctor_get(v_arg_729_, 0);
lean_inc_ref(v_a_744_);
lean_dec_ref_known(v_arg_729_, 1);
if (lean_obj_tag(v_a_744_) == 1)
{
if (lean_obj_tag(v_arg_728_) == 9)
{
lean_object* v_a_745_; 
v_a_745_ = lean_ctor_get(v_arg_728_, 0);
lean_inc_ref(v_a_745_);
lean_dec_ref_known(v_arg_728_, 1);
if (lean_obj_tag(v_a_745_) == 1)
{
if (lean_obj_tag(v_arg_727_) == 9)
{
lean_object* v_a_746_; 
v_a_746_ = lean_ctor_get(v_arg_727_, 0);
lean_inc_ref(v_a_746_);
lean_dec_ref_known(v_arg_727_, 1);
if (lean_obj_tag(v_a_746_) == 1)
{
if (lean_obj_tag(v_arg_726_) == 9)
{
lean_object* v_a_747_; 
v_a_747_ = lean_ctor_get(v_arg_726_, 0);
lean_inc_ref(v_a_747_);
lean_dec_ref_known(v_arg_726_, 1);
if (lean_obj_tag(v_a_747_) == 1)
{
if (lean_obj_tag(v_arg_725_) == 9)
{
lean_object* v_a_748_; 
v_a_748_ = lean_ctor_get(v_arg_725_, 0);
lean_inc_ref(v_a_748_);
lean_dec_ref_known(v_arg_725_, 1);
if (lean_obj_tag(v_a_748_) == 1)
{
if (lean_obj_tag(v_arg_388_) == 9)
{
lean_object* v_a_749_; 
v_a_749_ = lean_ctor_get(v_arg_388_, 0);
lean_inc_ref(v_a_749_);
lean_dec_ref_known(v_arg_388_, 1);
if (lean_obj_tag(v_a_749_) == 1)
{
if (lean_obj_tag(v_arg_386_) == 9)
{
lean_object* v_a_750_; 
v_a_750_ = lean_ctor_get(v_arg_386_, 0);
lean_inc_ref(v_a_750_);
lean_dec_ref_known(v_arg_386_, 1);
if (lean_obj_tag(v_a_750_) == 1)
{
lean_object* v_val_751_; lean_object* v_val_752_; lean_object* v_val_753_; lean_object* v_val_754_; lean_object* v_val_755_; lean_object* v_val_756_; lean_object* v_val_757_; lean_object* v_val_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_766_; 
v_val_751_ = lean_ctor_get(v_a_743_, 0);
lean_inc_ref(v_val_751_);
lean_dec_ref_known(v_a_743_, 1);
v_val_752_ = lean_ctor_get(v_a_744_, 0);
lean_inc_ref(v_val_752_);
lean_dec_ref_known(v_a_744_, 1);
v_val_753_ = lean_ctor_get(v_a_745_, 0);
lean_inc_ref(v_val_753_);
lean_dec_ref_known(v_a_745_, 1);
v_val_754_ = lean_ctor_get(v_a_746_, 0);
lean_inc_ref(v_val_754_);
lean_dec_ref_known(v_a_746_, 1);
v_val_755_ = lean_ctor_get(v_a_747_, 0);
lean_inc_ref(v_val_755_);
lean_dec_ref_known(v_a_747_, 1);
v_val_756_ = lean_ctor_get(v_a_748_, 0);
lean_inc_ref(v_val_756_);
lean_dec_ref_known(v_a_748_, 1);
v_val_757_ = lean_ctor_get(v_a_749_, 0);
lean_inc_ref(v_val_757_);
lean_dec_ref_known(v_a_749_, 1);
v_val_758_ = lean_ctor_get(v_a_750_, 0);
v_isSharedCheck_766_ = !lean_is_exclusive(v_a_750_);
if (v_isSharedCheck_766_ == 0)
{
v___x_760_ = v_a_750_;
v_isShared_761_ = v_isSharedCheck_766_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_val_758_);
lean_dec(v_a_750_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_766_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
lean_object* v___x_762_; lean_object* v___x_764_; 
v___x_762_ = l_Lean_Name_mkStr8(v_val_751_, v_val_752_, v_val_753_, v_val_754_, v_val_755_, v_val_756_, v_val_757_, v_val_758_);
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 0, v___x_762_);
v___x_764_ = v___x_760_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v___x_762_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
return v___x_764_;
}
}
}
else
{
lean_object* v___x_767_; 
lean_dec_ref(v_a_750_);
lean_dec_ref_known(v_a_749_, 1);
lean_dec_ref_known(v_a_748_, 1);
lean_dec_ref_known(v_a_747_, 1);
lean_dec_ref_known(v_a_746_, 1);
lean_dec_ref_known(v_a_745_, 1);
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
v___x_767_ = lean_box(0);
return v___x_767_;
}
}
else
{
lean_object* v___x_768_; 
lean_dec_ref_known(v_a_749_, 1);
lean_dec_ref_known(v_a_748_, 1);
lean_dec_ref_known(v_a_747_, 1);
lean_dec_ref_known(v_a_746_, 1);
lean_dec_ref_known(v_a_745_, 1);
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_386_);
v___x_768_ = lean_box(0);
return v___x_768_;
}
}
else
{
lean_object* v___x_769_; 
lean_dec_ref(v_a_749_);
lean_dec_ref_known(v_a_748_, 1);
lean_dec_ref_known(v_a_747_, 1);
lean_dec_ref_known(v_a_746_, 1);
lean_dec_ref_known(v_a_745_, 1);
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_386_);
v___x_769_ = lean_box(0);
return v___x_769_;
}
}
else
{
lean_object* v___x_770_; 
lean_dec_ref_known(v_a_748_, 1);
lean_dec_ref_known(v_a_747_, 1);
lean_dec_ref_known(v_a_746_, 1);
lean_dec_ref_known(v_a_745_, 1);
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_770_ = lean_box(0);
return v___x_770_;
}
}
else
{
lean_object* v___x_771_; 
lean_dec_ref(v_a_748_);
lean_dec_ref_known(v_a_747_, 1);
lean_dec_ref_known(v_a_746_, 1);
lean_dec_ref_known(v_a_745_, 1);
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_771_ = lean_box(0);
return v___x_771_;
}
}
else
{
lean_object* v___x_772_; 
lean_dec_ref_known(v_a_747_, 1);
lean_dec_ref_known(v_a_746_, 1);
lean_dec_ref_known(v_a_745_, 1);
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_772_ = lean_box(0);
return v___x_772_;
}
}
else
{
lean_object* v___x_773_; 
lean_dec_ref(v_a_747_);
lean_dec_ref_known(v_a_746_, 1);
lean_dec_ref_known(v_a_745_, 1);
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_773_ = lean_box(0);
return v___x_773_;
}
}
else
{
lean_object* v___x_774_; 
lean_dec_ref_known(v_a_746_, 1);
lean_dec_ref_known(v_a_745_, 1);
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_774_ = lean_box(0);
return v___x_774_;
}
}
else
{
lean_object* v___x_775_; 
lean_dec_ref(v_a_746_);
lean_dec_ref_known(v_a_745_, 1);
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_775_ = lean_box(0);
return v___x_775_;
}
}
else
{
lean_object* v___x_776_; 
lean_dec_ref_known(v_a_745_, 1);
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_776_ = lean_box(0);
return v___x_776_;
}
}
else
{
lean_object* v___x_777_; 
lean_dec_ref(v_a_745_);
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_777_ = lean_box(0);
return v___x_777_;
}
}
else
{
lean_object* v___x_778_; 
lean_dec_ref_known(v_a_744_, 1);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_728_);
lean_dec_ref(v_arg_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_778_ = lean_box(0);
return v___x_778_;
}
}
else
{
lean_object* v___x_779_; 
lean_dec_ref(v_a_744_);
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_728_);
lean_dec_ref(v_arg_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_779_ = lean_box(0);
return v___x_779_;
}
}
else
{
lean_object* v___x_780_; 
lean_dec_ref_known(v_a_743_, 1);
lean_dec_ref(v_arg_729_);
lean_dec_ref(v_arg_728_);
lean_dec_ref(v_arg_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_780_ = lean_box(0);
return v___x_780_;
}
}
else
{
lean_object* v___x_781_; 
lean_dec_ref(v_a_743_);
lean_dec_ref(v_arg_729_);
lean_dec_ref(v_arg_728_);
lean_dec_ref(v_arg_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_781_ = lean_box(0);
return v___x_781_;
}
}
else
{
lean_object* v___x_782_; 
lean_dec_ref(v_arg_730_);
lean_dec_ref(v_arg_729_);
lean_dec_ref(v_arg_728_);
lean_dec_ref(v_arg_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_782_ = lean_box(0);
return v___x_782_;
}
}
}
}
}
else
{
lean_object* v___x_783_; 
lean_dec_ref_known(v_pre_723_, 2);
lean_dec_ref_known(v_pre_722_, 2);
lean_dec_ref_known(v_declName_721_, 2);
lean_dec_ref_known(v_fn_658_, 2);
lean_dec_ref_known(v_fn_601_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_783_ = lean_box(0);
return v___x_783_;
}
}
else
{
lean_object* v___x_784_; 
lean_dec_ref_known(v_pre_722_, 2);
lean_dec(v_pre_723_);
lean_dec_ref_known(v_declName_721_, 2);
lean_dec_ref_known(v_fn_658_, 2);
lean_dec_ref_known(v_fn_601_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_784_ = lean_box(0);
return v___x_784_;
}
}
else
{
lean_object* v___x_785_; 
lean_dec(v_pre_722_);
lean_dec_ref_known(v_declName_721_, 2);
lean_dec_ref_known(v_fn_658_, 2);
lean_dec_ref_known(v_fn_601_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_785_ = lean_box(0);
return v___x_785_;
}
}
else
{
lean_object* v___x_786_; 
lean_dec(v_declName_721_);
lean_dec_ref_known(v_fn_658_, 2);
lean_dec_ref_known(v_fn_601_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_786_ = lean_box(0);
return v___x_786_;
}
}
else
{
lean_object* v___x_787_; 
lean_dec_ref_known(v_fn_658_, 2);
lean_dec_ref_known(v_fn_601_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_787_ = lean_box(0);
return v___x_787_;
}
}
default: 
{
lean_object* v___x_788_; 
lean_dec_ref_known(v_fn_601_, 2);
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_788_ = lean_box(0);
return v___x_788_;
}
}
}
default: 
{
lean_object* v___x_789_; 
lean_dec_ref_known(v_fn_549_, 2);
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_789_ = lean_box(0);
return v___x_789_;
}
}
}
default: 
{
lean_object* v___x_790_; 
lean_dec_ref_known(v_fn_502_, 2);
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_790_ = lean_box(0);
return v___x_790_;
}
}
}
default: 
{
lean_object* v___x_791_; 
lean_dec_ref_known(v_fn_460_, 2);
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_791_ = lean_box(0);
return v___x_791_;
}
}
}
default: 
{
lean_object* v___x_792_; 
lean_dec_ref_known(v_fn_387_, 2);
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_arg_386_);
v___x_792_ = lean_box(0);
return v___x_792_;
}
}
}
default: 
{
lean_object* v___x_793_; 
lean_dec_ref(v_arg_388_);
lean_dec_ref(v_fn_387_);
lean_dec_ref(v_arg_386_);
v___x_793_ = lean_box(0);
return v___x_793_;
}
}
v___jp_389_:
{
lean_object* v___x_391_; 
v___x_391_ = l_Lean_Expr_name_x3f(v_arg_388_);
if (lean_obj_tag(v___x_391_) == 0)
{
lean_dec(v_val_390_);
return v___x_391_;
}
else
{
lean_object* v_val_392_; lean_object* v___x_394_; uint8_t v_isShared_395_; uint8_t v_isSharedCheck_400_; 
v_val_392_ = lean_ctor_get(v___x_391_, 0);
v_isSharedCheck_400_ = !lean_is_exclusive(v___x_391_);
if (v_isSharedCheck_400_ == 0)
{
v___x_394_ = v___x_391_;
v_isShared_395_ = v_isSharedCheck_400_;
goto v_resetjp_393_;
}
else
{
lean_inc(v_val_392_);
lean_dec(v___x_391_);
v___x_394_ = lean_box(0);
v_isShared_395_ = v_isSharedCheck_400_;
goto v_resetjp_393_;
}
v_resetjp_393_:
{
lean_object* v___x_396_; lean_object* v___x_398_; 
v___x_396_ = l_Lean_Name_num___override(v_val_392_, v_val_390_);
if (v_isShared_395_ == 0)
{
lean_ctor_set(v___x_394_, 0, v___x_396_);
v___x_398_ = v___x_394_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v___x_396_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
}
}
}
default: 
{
lean_object* v___x_794_; 
lean_dec_ref_known(v_x_330_, 2);
v___x_794_ = lean_box(0);
return v___x_794_;
}
}
}
default: 
{
lean_object* v___x_795_; 
lean_dec_ref(v_x_330_);
v___x_795_ = lean_box(0);
return v___x_795_;
}
}
}
}
lean_object* runtime_initialize_Lean_Environment(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_Recognizers(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Environment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_Recognizers(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Environment(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_Recognizers(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Environment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Recognizers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_Recognizers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_Recognizers(builtin);
}
#ifdef __cplusplus
}
#endif
