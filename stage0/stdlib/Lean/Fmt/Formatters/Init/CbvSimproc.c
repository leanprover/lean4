// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.CbvSimproc
// Imports: public import Lean.Fmt.FmtM.Basic public import Lean.Fmt.Formatters.Init.Simproc meta import Init.CbvSimproc import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_fmtSimprocPatternLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtSimprocAttrLike(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtSimprocLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCbvSimproc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtCbvSimproc___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtCbvSimproc___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtCbvSimproc___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "command__Cbv_simproc____(_):=_"};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__4_value),LEAN_SCALAR_PTR_LITERAL(12, 189, 177, 127, 220, 246, 55, 104)}};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtCbvSimproc___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtCbvSimproc___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__7_value;
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__8_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__8_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__8_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__7_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__8_value;
static const lean_string_object l_Lean_Fmt_fmtCbvSimproc___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__9 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__9_value;
static const lean_string_object l_Lean_Fmt_fmtCbvSimproc___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__10 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__10_value;
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__11_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__11_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__9_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimproc___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__11_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__10_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Fmt_fmtCbvSimproc___closed__11 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimproc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimproc___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtCbvSimproc"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(78, 215, 187, 81, 181, 73, 75, 167)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___boxed(lean_object*);
static const lean_array_object l_Lean_Fmt_fmtCbvSimprocDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtCbvSimprocDecl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimprocDecl___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtCbvSimprocDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "command_Cbv_simproc_decl_(_):=_"};
static const lean_object* l_Lean_Fmt_fmtCbvSimprocDecl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimprocDecl___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimprocDecl___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimprocDecl___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimprocDecl___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimprocDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimprocDecl___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCbvSimprocDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(48, 241, 23, 23, 219, 215, 248, 52)}};
static const lean_object* l_Lean_Fmt_fmtCbvSimprocDecl___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimprocDecl___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtCbvSimprocDecl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 17, 206, 196, 228, 125, 221, 81)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "command__Builtin_cbv_simproc____(_):=_"};
static const lean_object* l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(232, 62, 116, 147, 179, 57, 251, 139)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimproc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimproc___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtBuiltinCbvSimproc"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 120, 139, 36, 67, 221, 228, 39)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "command_Builtin_cbv_simproc_decl_(_):=_"};
static const lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 202, 177, 39, 69, 237, 175, 236)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtBuiltinCbvSimprocDecl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 192, 26, 10, 202, 93, 192, 103)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCbvSimprocPattern___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "cbvSimprocPattern"};
static const lean_object* l_Lean_Fmt_fmtCbvSimprocPattern___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimprocPattern___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimprocPattern___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimprocPattern___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimprocPattern___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimprocPattern___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimprocPattern___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCbvSimprocPattern___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 75, 142, 45, 135, 67, 101, 69)}};
static const lean_object* l_Lean_Fmt_fmtCbvSimprocPattern___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimprocPattern___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocPattern(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocPattern___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtCbvSimprocPattern"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(124, 7, 220, 16, 186, 54, 218, 229)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "cbvSimprocPatternBuiltin"};
static const lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 134, 28, 30, 122, 199, 7, 31)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocPattern(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "fmtBuiltinCbvSimprocPattern"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(195, 66, 61, 1, 77, 221, 54, 122)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCbvSimprocAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Fmt_fmtCbvSimprocAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimprocAttr___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtCbvSimprocAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "cbvSimprocAttr"};
static const lean_object* l_Lean_Fmt_fmtCbvSimprocAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimprocAttr___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimprocAttr___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimprocAttr___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimprocAttr___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimprocAttr___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimprocAttr___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCbvSimprocAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtCbvSimprocAttr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCbvSimprocAttr___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtCbvSimprocAttr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(87, 243, 70, 210, 214, 166, 207, 129)}};
static const lean_object* l_Lean_Fmt_fmtCbvSimprocAttr___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtCbvSimprocAttr___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtCbvSimprocAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(220, 8, 210, 57, 120, 220, 161, 17)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "cbvSimprocBuiltinAttr"};
static const lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCbvSimprocAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(179, 203, 241, 108, 113, 206, 69, 37)}};
static const lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtBuiltinCbvSimprocAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtCbvSimproc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 20, 116, 78, 159, 179, 229, 70)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimproc(lean_object* v_x_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
lean_object* v___y_29_; lean_object* v___y_30_; lean_object* v___y_31_; lean_object* v___y_32_; lean_object* v___y_33_; lean_object* v___y_34_; lean_object* v___y_35_; lean_object* v___y_36_; lean_object* v___y_37_; lean_object* v___y_38_; lean_object* v___y_39_; lean_object* v___y_40_; lean_object* v___y_44_; lean_object* v___y_45_; lean_object* v___y_46_; lean_object* v___y_47_; lean_object* v_phase_x3f_48_; lean_object* v___y_49_; lean_object* v___y_50_; lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_79_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__5));
lean_inc(v_x_25_);
v___x_80_ = l_Lean_Syntax_isOfKind(v_x_25_, v___x_79_);
if (v___x_80_ == 0)
{
lean_object* v___x_81_; lean_object* v___x_82_; 
lean_dec(v_x_25_);
v___x_81_ = l_Lean_Fmt_Error_partialFormatter;
v___x_82_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
lean_ctor_set(v___x_82_, 1, v_a_27_);
return v___x_82_;
}
else
{
lean_object* v___x_83_; lean_object* v_docComment_x3f_85_; lean_object* v___y_86_; lean_object* v___y_87_; lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_83_ = lean_unsigned_to_nat(0u);
v___x_105_ = l_Lean_Syntax_getArg(v_x_25_, v___x_83_);
v___x_106_ = l_Lean_Syntax_isNone(v___x_105_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_107_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_105_);
v___x_108_ = l_Lean_Syntax_matchesNull(v___x_105_, v___x_107_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; lean_object* v___x_110_; 
lean_dec(v___x_105_);
lean_dec(v_x_25_);
v___x_109_ = l_Lean_Fmt_Error_partialFormatter;
v___x_110_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
lean_ctor_set(v___x_110_, 1, v_a_27_);
return v___x_110_;
}
else
{
lean_object* v_docComment_x3f_111_; lean_object* v___x_112_; uint8_t v___x_113_; 
v_docComment_x3f_111_ = l_Lean_Syntax_getArg(v___x_105_, v___x_83_);
lean_dec(v___x_105_);
v___x_112_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__11));
lean_inc(v_docComment_x3f_111_);
v___x_113_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_111_, v___x_112_);
if (v___x_113_ == 0)
{
lean_object* v___x_114_; lean_object* v___x_115_; 
lean_dec(v_docComment_x3f_111_);
lean_dec(v_x_25_);
v___x_114_ = l_Lean_Fmt_Error_partialFormatter;
v___x_115_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
lean_ctor_set(v___x_115_, 1, v_a_27_);
return v___x_115_;
}
else
{
lean_object* v___x_116_; 
v___x_116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_116_, 0, v_docComment_x3f_111_);
v_docComment_x3f_85_ = v___x_116_;
v___y_86_ = v_a_26_;
v___y_87_ = v_a_27_;
goto v___jp_84_;
}
}
}
else
{
lean_object* v___x_117_; 
lean_dec(v___x_105_);
v___x_117_ = lean_box(0);
v_docComment_x3f_85_ = v___x_117_;
v___y_86_ = v_a_26_;
v___y_87_ = v_a_27_;
goto v___jp_84_;
}
v___jp_84_:
{
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; 
v___x_88_ = lean_unsigned_to_nat(1u);
v___x_89_ = l_Lean_Syntax_getArg(v_x_25_, v___x_88_);
v___x_90_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__8));
lean_inc(v___x_89_);
v___x_91_ = l_Lean_Syntax_isOfKind(v___x_89_, v___x_90_);
if (v___x_91_ == 0)
{
lean_object* v___x_92_; lean_object* v___x_93_; 
lean_dec(v___x_89_);
lean_dec(v_docComment_x3f_85_);
lean_dec(v_x_25_);
v___x_92_ = l_Lean_Fmt_Error_partialFormatter;
v___x_93_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_93_, 0, v___x_92_);
lean_ctor_set(v___x_93_, 1, v___y_87_);
return v___x_93_;
}
else
{
lean_object* v___x_94_; lean_object* v_cbvSimprocTk_95_; lean_object* v___x_96_; lean_object* v___x_97_; uint8_t v___x_98_; 
v___x_94_ = lean_unsigned_to_nat(2u);
v_cbvSimprocTk_95_ = l_Lean_Syntax_getArg(v_x_25_, v___x_94_);
v___x_96_ = lean_unsigned_to_nat(3u);
v___x_97_ = l_Lean_Syntax_getArg(v_x_25_, v___x_96_);
v___x_98_ = l_Lean_Syntax_isNone(v___x_97_);
if (v___x_98_ == 0)
{
uint8_t v___x_99_; 
lean_inc(v___x_97_);
v___x_99_ = l_Lean_Syntax_matchesNull(v___x_97_, v___x_88_);
if (v___x_99_ == 0)
{
lean_object* v___x_100_; lean_object* v___x_101_; 
lean_dec(v___x_97_);
lean_dec(v_cbvSimprocTk_95_);
lean_dec(v___x_89_);
lean_dec(v_docComment_x3f_85_);
lean_dec(v_x_25_);
v___x_100_ = l_Lean_Fmt_Error_partialFormatter;
v___x_101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_101_, 0, v___x_100_);
lean_ctor_set(v___x_101_, 1, v___y_87_);
return v___x_101_;
}
else
{
lean_object* v_phase_x3f_102_; lean_object* v___x_103_; 
v_phase_x3f_102_ = l_Lean_Syntax_getArg(v___x_97_, v___x_83_);
lean_dec(v___x_97_);
v___x_103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_103_, 0, v_phase_x3f_102_);
v___y_44_ = v___x_88_;
v___y_45_ = v_cbvSimprocTk_95_;
v___y_46_ = v_docComment_x3f_85_;
v___y_47_ = v___x_89_;
v_phase_x3f_48_ = v___x_103_;
v___y_49_ = v___y_86_;
v___y_50_ = v___y_87_;
goto v___jp_43_;
}
}
else
{
lean_object* v___x_104_; 
lean_dec(v___x_97_);
v___x_104_ = lean_box(0);
v___y_44_ = v___x_88_;
v___y_45_ = v_cbvSimprocTk_95_;
v___y_46_ = v_docComment_x3f_85_;
v___y_47_ = v___x_89_;
v_phase_x3f_48_ = v___x_104_;
v___y_49_ = v___y_86_;
v___y_50_ = v___y_87_;
goto v___jp_43_;
}
}
}
}
v___jp_28_:
{
lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_41_ = lean_box(0);
v___x_42_ = l_Lean_Fmt_fmtSimprocLike(v___y_35_, v___y_29_, v___y_32_, v___y_40_, v___x_41_, v___x_41_, v___x_41_, v___y_38_, v___y_30_, v___y_37_, v___y_34_, v___y_36_, v___y_31_, v___y_39_, v___y_33_);
lean_dec_ref(v___y_29_);
return v___x_42_;
}
v___jp_43_:
{
lean_object* v___x_51_; lean_object* v_declId_52_; lean_object* v___x_53_; uint8_t v___x_54_; 
v___x_51_ = lean_unsigned_to_nat(4u);
v_declId_52_ = l_Lean_Syntax_getArg(v_x_25_, v___x_51_);
v___x_53_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__1));
lean_inc(v_declId_52_);
v___x_54_ = l_Lean_Syntax_isOfKind(v_declId_52_, v___x_53_);
if (v___x_54_ == 0)
{
lean_object* v___x_55_; lean_object* v___x_56_; 
lean_dec(v_declId_52_);
lean_dec(v_phase_x3f_48_);
lean_dec(v___y_47_);
lean_dec(v___y_46_);
lean_dec(v___y_45_);
lean_dec(v_x_25_);
v___x_55_ = l_Lean_Fmt_Error_partialFormatter;
v___x_56_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v___y_50_);
return v___x_56_;
}
else
{
lean_object* v___x_57_; lean_object* v_lparenTk_58_; lean_object* v___x_59_; lean_object* v_trigger_60_; lean_object* v___x_61_; lean_object* v_rparenTk_62_; lean_object* v___x_63_; lean_object* v_colonEqTk_64_; lean_object* v___x_65_; lean_object* v_body_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_57_ = lean_unsigned_to_nat(5u);
v_lparenTk_58_ = l_Lean_Syntax_getArg(v_x_25_, v___x_57_);
v___x_59_ = lean_unsigned_to_nat(6u);
v_trigger_60_ = l_Lean_Syntax_getArg(v_x_25_, v___x_59_);
v___x_61_ = lean_unsigned_to_nat(7u);
v_rparenTk_62_ = l_Lean_Syntax_getArg(v_x_25_, v___x_61_);
v___x_63_ = lean_unsigned_to_nat(8u);
v_colonEqTk_64_ = l_Lean_Syntax_getArg(v_x_25_, v___x_63_);
v___x_65_ = lean_unsigned_to_nat(9u);
v_body_66_ = l_Lean_Syntax_getArg(v_x_25_, v___x_65_);
lean_dec(v_x_25_);
v___x_67_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_67_, 0, v___y_47_);
v___x_68_ = lean_mk_empty_array_with_capacity(v___y_44_);
v___x_69_ = lean_array_push(v___x_68_, v___x_67_);
if (!lean_is_scalar(v_phase_x3f_48_))
{
lean_object* v_val_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_78_; 
v_val_71_ = lean_ctor_get(v_phase_x3f_48_, 0);
v_isSharedCheck_78_ = !lean_is_exclusive(v_phase_x3f_48_);
if (v_isSharedCheck_78_ == 0)
{
v___x_73_ = v_phase_x3f_48_;
v_isShared_74_ = v_isSharedCheck_78_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_val_71_);
lean_dec(v_phase_x3f_48_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_78_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v___x_76_; 
if (v_isShared_74_ == 0)
{
v___x_76_ = v___x_73_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v_val_71_);
v___x_76_ = v_reuseFailAlloc_77_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
v___y_29_ = v___x_69_;
v___y_30_ = v_lparenTk_58_;
v___y_31_ = v_body_66_;
v___y_32_ = v___y_45_;
v___y_33_ = v___y_50_;
v___y_34_ = v_rparenTk_62_;
v___y_35_ = v___y_46_;
v___y_36_ = v_colonEqTk_64_;
v___y_37_ = v_trigger_60_;
v___y_38_ = v_declId_52_;
v___y_39_ = v___y_49_;
v___y_40_ = v___x_76_;
goto v___jp_28_;
}
}
}
else
{
lean_object* v___x_70_; 
v___x_70_ = lean_box(0);
v___y_29_ = v___x_69_;
v___y_30_ = v_lparenTk_58_;
v___y_31_ = v_body_66_;
v___y_32_ = v___y_45_;
v___y_33_ = v___y_50_;
v___y_34_ = v_rparenTk_62_;
v___y_35_ = v___y_46_;
v___y_36_ = v_colonEqTk_64_;
v___y_37_ = v_trigger_60_;
v___y_38_ = v_declId_52_;
v___y_39_ = v___y_49_;
v___y_40_ = v___x_70_;
goto v___jp_28_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimproc___boxed(lean_object* v_x_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = l_Lean_Fmt_fmtCbvSimproc(v_x_118_, v_a_119_, v_a_120_);
lean_dec_ref(v_a_119_);
return v_res_121_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1(){
_start:
{
lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_129_ = l_Lean_Fmt_fmtAttribute;
v___x_130_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__5));
v___x_131_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___closed__2));
v___x_132_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCbvSimproc___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_129_, v___x_130_, v___x_131_, v___x_132_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___boxed(lean_object* v_a_135_){
_start:
{
lean_object* v_res_136_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1();
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocDecl(lean_object* v_x_144_, lean_object* v_a_145_, lean_object* v_a_146_){
_start:
{
lean_object* v_docComment_x3f_148_; lean_object* v___y_149_; lean_object* v___y_150_; lean_object* v___x_172_; uint8_t v___x_173_; 
v___x_172_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimprocDecl___closed__2));
lean_inc(v_x_144_);
v___x_173_ = l_Lean_Syntax_isOfKind(v_x_144_, v___x_172_);
if (v___x_173_ == 0)
{
lean_object* v___x_174_; lean_object* v___x_175_; 
lean_dec(v_x_144_);
v___x_174_ = l_Lean_Fmt_Error_partialFormatter;
v___x_175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_175_, 0, v___x_174_);
lean_ctor_set(v___x_175_, 1, v_a_146_);
return v___x_175_;
}
else
{
lean_object* v___x_176_; lean_object* v___x_177_; uint8_t v___x_178_; 
v___x_176_ = lean_unsigned_to_nat(0u);
v___x_177_ = l_Lean_Syntax_getArg(v_x_144_, v___x_176_);
v___x_178_ = l_Lean_Syntax_isNone(v___x_177_);
if (v___x_178_ == 0)
{
lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_179_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_177_);
v___x_180_ = l_Lean_Syntax_matchesNull(v___x_177_, v___x_179_);
if (v___x_180_ == 0)
{
lean_object* v___x_181_; lean_object* v___x_182_; 
lean_dec(v___x_177_);
lean_dec(v_x_144_);
v___x_181_ = l_Lean_Fmt_Error_partialFormatter;
v___x_182_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_182_, 0, v___x_181_);
lean_ctor_set(v___x_182_, 1, v_a_146_);
return v___x_182_;
}
else
{
lean_object* v_docComment_x3f_183_; lean_object* v___x_184_; uint8_t v___x_185_; 
v_docComment_x3f_183_ = l_Lean_Syntax_getArg(v___x_177_, v___x_176_);
lean_dec(v___x_177_);
v___x_184_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__11));
lean_inc(v_docComment_x3f_183_);
v___x_185_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_183_, v___x_184_);
if (v___x_185_ == 0)
{
lean_object* v___x_186_; lean_object* v___x_187_; 
lean_dec(v_docComment_x3f_183_);
lean_dec(v_x_144_);
v___x_186_ = l_Lean_Fmt_Error_partialFormatter;
v___x_187_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_187_, 0, v___x_186_);
lean_ctor_set(v___x_187_, 1, v_a_146_);
return v___x_187_;
}
else
{
lean_object* v___x_188_; 
v___x_188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_188_, 0, v_docComment_x3f_183_);
v_docComment_x3f_148_ = v___x_188_;
v___y_149_ = v_a_145_;
v___y_150_ = v_a_146_;
goto v___jp_147_;
}
}
}
else
{
lean_object* v___x_189_; 
lean_dec(v___x_177_);
v___x_189_ = lean_box(0);
v_docComment_x3f_148_ = v___x_189_;
v___y_149_ = v_a_145_;
v___y_150_ = v_a_146_;
goto v___jp_147_;
}
}
v___jp_147_:
{
lean_object* v___x_151_; lean_object* v_declId_152_; lean_object* v___x_153_; uint8_t v___x_154_; 
v___x_151_ = lean_unsigned_to_nat(2u);
v_declId_152_ = l_Lean_Syntax_getArg(v_x_144_, v___x_151_);
v___x_153_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__1));
lean_inc(v_declId_152_);
v___x_154_ = l_Lean_Syntax_isOfKind(v_declId_152_, v___x_153_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; lean_object* v___x_156_; 
lean_dec(v_declId_152_);
lean_dec(v_docComment_x3f_148_);
lean_dec(v_x_144_);
v___x_155_ = l_Lean_Fmt_Error_partialFormatter;
v___x_156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
lean_ctor_set(v___x_156_, 1, v___y_150_);
return v___x_156_;
}
else
{
lean_object* v___x_157_; lean_object* v_cbvSimprocDeclTk_158_; lean_object* v___x_159_; lean_object* v_lparenTk_160_; lean_object* v___x_161_; lean_object* v_trigger_162_; lean_object* v___x_163_; lean_object* v_rparenTk_164_; lean_object* v___x_165_; lean_object* v_colonEqTk_166_; lean_object* v___x_167_; lean_object* v_body_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_157_ = lean_unsigned_to_nat(1u);
v_cbvSimprocDeclTk_158_ = l_Lean_Syntax_getArg(v_x_144_, v___x_157_);
v___x_159_ = lean_unsigned_to_nat(3u);
v_lparenTk_160_ = l_Lean_Syntax_getArg(v_x_144_, v___x_159_);
v___x_161_ = lean_unsigned_to_nat(4u);
v_trigger_162_ = l_Lean_Syntax_getArg(v_x_144_, v___x_161_);
v___x_163_ = lean_unsigned_to_nat(5u);
v_rparenTk_164_ = l_Lean_Syntax_getArg(v_x_144_, v___x_163_);
v___x_165_ = lean_unsigned_to_nat(6u);
v_colonEqTk_166_ = l_Lean_Syntax_getArg(v_x_144_, v___x_165_);
v___x_167_ = lean_unsigned_to_nat(7u);
v_body_168_ = l_Lean_Syntax_getArg(v_x_144_, v___x_167_);
lean_dec(v_x_144_);
v___x_169_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimprocDecl___closed__0));
v___x_170_ = lean_box(0);
v___x_171_ = l_Lean_Fmt_fmtSimprocLike(v_docComment_x3f_148_, v___x_169_, v_cbvSimprocDeclTk_158_, v___x_170_, v___x_170_, v___x_170_, v___x_170_, v_declId_152_, v_lparenTk_160_, v_trigger_162_, v_rparenTk_164_, v_colonEqTk_166_, v_body_168_, v___y_149_, v___y_150_);
return v___x_171_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocDecl___boxed(lean_object* v_x_190_, lean_object* v_a_191_, lean_object* v_a_192_){
_start:
{
lean_object* v_res_193_; 
v_res_193_ = l_Lean_Fmt_fmtCbvSimprocDecl(v_x_190_, v_a_191_, v_a_192_);
lean_dec_ref(v_a_191_);
return v_res_193_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1(){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_200_ = l_Lean_Fmt_fmtAttribute;
v___x_201_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimprocDecl___closed__2));
v___x_202_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___closed__1));
v___x_203_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCbvSimprocDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_200_, v___x_201_, v___x_202_, v___x_203_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___boxed(lean_object* v_a_206_){
_start:
{
lean_object* v_res_207_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1();
v_res_207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_207_, 0, _res.v0);
}
return v_res_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimproc(lean_object* v_x_213_, lean_object* v_a_214_, lean_object* v_a_215_){
_start:
{
lean_object* v___y_217_; lean_object* v___y_218_; lean_object* v___y_219_; lean_object* v___y_220_; lean_object* v___y_221_; lean_object* v___y_222_; lean_object* v___y_223_; lean_object* v___y_224_; lean_object* v___y_225_; lean_object* v___y_226_; lean_object* v___y_227_; lean_object* v___y_228_; lean_object* v___y_232_; lean_object* v___y_233_; lean_object* v___y_234_; lean_object* v___y_235_; lean_object* v_phase_x3f_236_; lean_object* v___y_237_; lean_object* v___y_238_; lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_267_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__1));
lean_inc(v_x_213_);
v___x_268_ = l_Lean_Syntax_isOfKind(v_x_213_, v___x_267_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; lean_object* v___x_270_; 
lean_dec(v_x_213_);
v___x_269_ = l_Lean_Fmt_Error_partialFormatter;
v___x_270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
lean_ctor_set(v___x_270_, 1, v_a_215_);
return v___x_270_;
}
else
{
lean_object* v___x_271_; lean_object* v_docComment_x3f_273_; lean_object* v___y_274_; lean_object* v___y_275_; lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_271_ = lean_unsigned_to_nat(0u);
v___x_293_ = l_Lean_Syntax_getArg(v_x_213_, v___x_271_);
v___x_294_ = l_Lean_Syntax_isNone(v___x_293_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_295_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_293_);
v___x_296_ = l_Lean_Syntax_matchesNull(v___x_293_, v___x_295_);
if (v___x_296_ == 0)
{
lean_object* v___x_297_; lean_object* v___x_298_; 
lean_dec(v___x_293_);
lean_dec(v_x_213_);
v___x_297_ = l_Lean_Fmt_Error_partialFormatter;
v___x_298_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_298_, 0, v___x_297_);
lean_ctor_set(v___x_298_, 1, v_a_215_);
return v___x_298_;
}
else
{
lean_object* v_docComment_x3f_299_; lean_object* v___x_300_; uint8_t v___x_301_; 
v_docComment_x3f_299_ = l_Lean_Syntax_getArg(v___x_293_, v___x_271_);
lean_dec(v___x_293_);
v___x_300_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__11));
lean_inc(v_docComment_x3f_299_);
v___x_301_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_299_, v___x_300_);
if (v___x_301_ == 0)
{
lean_object* v___x_302_; lean_object* v___x_303_; 
lean_dec(v_docComment_x3f_299_);
lean_dec(v_x_213_);
v___x_302_ = l_Lean_Fmt_Error_partialFormatter;
v___x_303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_303_, 0, v___x_302_);
lean_ctor_set(v___x_303_, 1, v_a_215_);
return v___x_303_;
}
else
{
lean_object* v___x_304_; 
v___x_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_304_, 0, v_docComment_x3f_299_);
v_docComment_x3f_273_ = v___x_304_;
v___y_274_ = v_a_214_;
v___y_275_ = v_a_215_;
goto v___jp_272_;
}
}
}
else
{
lean_object* v___x_305_; 
lean_dec(v___x_293_);
v___x_305_ = lean_box(0);
v_docComment_x3f_273_ = v___x_305_;
v___y_274_ = v_a_214_;
v___y_275_ = v_a_215_;
goto v___jp_272_;
}
v___jp_272_:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_276_ = lean_unsigned_to_nat(1u);
v___x_277_ = l_Lean_Syntax_getArg(v_x_213_, v___x_276_);
v___x_278_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__8));
lean_inc(v___x_277_);
v___x_279_ = l_Lean_Syntax_isOfKind(v___x_277_, v___x_278_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; lean_object* v___x_281_; 
lean_dec(v___x_277_);
lean_dec(v_docComment_x3f_273_);
lean_dec(v_x_213_);
v___x_280_ = l_Lean_Fmt_Error_partialFormatter;
v___x_281_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
lean_ctor_set(v___x_281_, 1, v___y_275_);
return v___x_281_;
}
else
{
lean_object* v___x_282_; lean_object* v_builtinCbvSimprocTk_283_; lean_object* v___x_284_; lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_282_ = lean_unsigned_to_nat(2u);
v_builtinCbvSimprocTk_283_ = l_Lean_Syntax_getArg(v_x_213_, v___x_282_);
v___x_284_ = lean_unsigned_to_nat(3u);
v___x_285_ = l_Lean_Syntax_getArg(v_x_213_, v___x_284_);
v___x_286_ = l_Lean_Syntax_isNone(v___x_285_);
if (v___x_286_ == 0)
{
uint8_t v___x_287_; 
lean_inc(v___x_285_);
v___x_287_ = l_Lean_Syntax_matchesNull(v___x_285_, v___x_276_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; lean_object* v___x_289_; 
lean_dec(v___x_285_);
lean_dec(v_builtinCbvSimprocTk_283_);
lean_dec(v___x_277_);
lean_dec(v_docComment_x3f_273_);
lean_dec(v_x_213_);
v___x_288_ = l_Lean_Fmt_Error_partialFormatter;
v___x_289_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
lean_ctor_set(v___x_289_, 1, v___y_275_);
return v___x_289_;
}
else
{
lean_object* v_phase_x3f_290_; lean_object* v___x_291_; 
v_phase_x3f_290_ = l_Lean_Syntax_getArg(v___x_285_, v___x_271_);
lean_dec(v___x_285_);
v___x_291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_291_, 0, v_phase_x3f_290_);
v___y_232_ = v_builtinCbvSimprocTk_283_;
v___y_233_ = v___x_277_;
v___y_234_ = v___x_276_;
v___y_235_ = v_docComment_x3f_273_;
v_phase_x3f_236_ = v___x_291_;
v___y_237_ = v___y_274_;
v___y_238_ = v___y_275_;
goto v___jp_231_;
}
}
else
{
lean_object* v___x_292_; 
lean_dec(v___x_285_);
v___x_292_ = lean_box(0);
v___y_232_ = v_builtinCbvSimprocTk_283_;
v___y_233_ = v___x_277_;
v___y_234_ = v___x_276_;
v___y_235_ = v_docComment_x3f_273_;
v_phase_x3f_236_ = v___x_292_;
v___y_237_ = v___y_274_;
v___y_238_ = v___y_275_;
goto v___jp_231_;
}
}
}
}
v___jp_216_:
{
lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_229_ = lean_box(0);
v___x_230_ = l_Lean_Fmt_fmtSimprocLike(v___y_225_, v___y_220_, v___y_217_, v___y_228_, v___x_229_, v___x_229_, v___x_229_, v___y_223_, v___y_222_, v___y_221_, v___y_219_, v___y_218_, v___y_227_, v___y_226_, v___y_224_);
lean_dec_ref(v___y_220_);
return v___x_230_;
}
v___jp_231_:
{
lean_object* v___x_239_; lean_object* v_declId_240_; lean_object* v___x_241_; uint8_t v___x_242_; 
v___x_239_ = lean_unsigned_to_nat(4u);
v_declId_240_ = l_Lean_Syntax_getArg(v_x_213_, v___x_239_);
v___x_241_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__1));
lean_inc(v_declId_240_);
v___x_242_ = l_Lean_Syntax_isOfKind(v_declId_240_, v___x_241_);
if (v___x_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___x_244_; 
lean_dec(v_declId_240_);
lean_dec(v_phase_x3f_236_);
lean_dec(v___y_235_);
lean_dec(v___y_233_);
lean_dec(v___y_232_);
lean_dec(v_x_213_);
v___x_243_ = l_Lean_Fmt_Error_partialFormatter;
v___x_244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_244_, 0, v___x_243_);
lean_ctor_set(v___x_244_, 1, v___y_238_);
return v___x_244_;
}
else
{
lean_object* v___x_245_; lean_object* v_lparenTk_246_; lean_object* v___x_247_; lean_object* v_trigger_248_; lean_object* v___x_249_; lean_object* v_rparenTk_250_; lean_object* v___x_251_; lean_object* v_colonEqTk_252_; lean_object* v___x_253_; lean_object* v_body_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_245_ = lean_unsigned_to_nat(5u);
v_lparenTk_246_ = l_Lean_Syntax_getArg(v_x_213_, v___x_245_);
v___x_247_ = lean_unsigned_to_nat(6u);
v_trigger_248_ = l_Lean_Syntax_getArg(v_x_213_, v___x_247_);
v___x_249_ = lean_unsigned_to_nat(7u);
v_rparenTk_250_ = l_Lean_Syntax_getArg(v_x_213_, v___x_249_);
v___x_251_ = lean_unsigned_to_nat(8u);
v_colonEqTk_252_ = l_Lean_Syntax_getArg(v_x_213_, v___x_251_);
v___x_253_ = lean_unsigned_to_nat(9u);
v_body_254_ = l_Lean_Syntax_getArg(v_x_213_, v___x_253_);
lean_dec(v_x_213_);
v___x_255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_255_, 0, v___y_233_);
v___x_256_ = lean_mk_empty_array_with_capacity(v___y_234_);
v___x_257_ = lean_array_push(v___x_256_, v___x_255_);
if (!lean_is_scalar(v_phase_x3f_236_))
{
lean_object* v_val_259_; lean_object* v___x_261_; uint8_t v_isShared_262_; uint8_t v_isSharedCheck_266_; 
v_val_259_ = lean_ctor_get(v_phase_x3f_236_, 0);
v_isSharedCheck_266_ = !lean_is_exclusive(v_phase_x3f_236_);
if (v_isSharedCheck_266_ == 0)
{
v___x_261_ = v_phase_x3f_236_;
v_isShared_262_ = v_isSharedCheck_266_;
goto v_resetjp_260_;
}
else
{
lean_inc(v_val_259_);
lean_dec(v_phase_x3f_236_);
v___x_261_ = lean_box(0);
v_isShared_262_ = v_isSharedCheck_266_;
goto v_resetjp_260_;
}
v_resetjp_260_:
{
lean_object* v___x_264_; 
if (v_isShared_262_ == 0)
{
v___x_264_ = v___x_261_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_val_259_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
v___y_217_ = v___y_232_;
v___y_218_ = v_colonEqTk_252_;
v___y_219_ = v_rparenTk_250_;
v___y_220_ = v___x_257_;
v___y_221_ = v_trigger_248_;
v___y_222_ = v_lparenTk_246_;
v___y_223_ = v_declId_240_;
v___y_224_ = v___y_238_;
v___y_225_ = v___y_235_;
v___y_226_ = v___y_237_;
v___y_227_ = v_body_254_;
v___y_228_ = v___x_264_;
goto v___jp_216_;
}
}
}
else
{
lean_object* v___x_258_; 
v___x_258_ = lean_box(0);
v___y_217_ = v___y_232_;
v___y_218_ = v_colonEqTk_252_;
v___y_219_ = v_rparenTk_250_;
v___y_220_ = v___x_257_;
v___y_221_ = v_trigger_248_;
v___y_222_ = v_lparenTk_246_;
v___y_223_ = v_declId_240_;
v___y_224_ = v___y_238_;
v___y_225_ = v___y_235_;
v___y_226_ = v___y_237_;
v___y_227_ = v_body_254_;
v___y_228_ = v___x_258_;
goto v___jp_216_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimproc___boxed(lean_object* v_x_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_Lean_Fmt_fmtBuiltinCbvSimproc(v_x_306_, v_a_307_, v_a_308_);
lean_dec_ref(v_a_307_);
return v_res_309_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1(){
_start:
{
lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_316_ = l_Lean_Fmt_fmtAttribute;
v___x_317_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinCbvSimproc___closed__1));
v___x_318_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___closed__1));
v___x_319_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinCbvSimproc___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_316_, v___x_317_, v___x_318_, v___x_319_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___boxed(lean_object* v_a_322_){
_start:
{
lean_object* v_res_323_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1();
v_res_323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_323_, 0, _res.v0);
}
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocDecl(lean_object* v_x_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
lean_object* v_docComment_x3f_333_; lean_object* v___y_334_; lean_object* v___y_335_; lean_object* v___x_357_; uint8_t v___x_358_; 
v___x_357_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__1));
lean_inc(v_x_329_);
v___x_358_ = l_Lean_Syntax_isOfKind(v_x_329_, v___x_357_);
if (v___x_358_ == 0)
{
lean_object* v___x_359_; lean_object* v___x_360_; 
lean_dec(v_x_329_);
v___x_359_ = l_Lean_Fmt_Error_partialFormatter;
v___x_360_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_360_, 0, v___x_359_);
lean_ctor_set(v___x_360_, 1, v_a_331_);
return v___x_360_;
}
else
{
lean_object* v___x_361_; lean_object* v___x_362_; uint8_t v___x_363_; 
v___x_361_ = lean_unsigned_to_nat(0u);
v___x_362_ = l_Lean_Syntax_getArg(v_x_329_, v___x_361_);
v___x_363_ = l_Lean_Syntax_isNone(v___x_362_);
if (v___x_363_ == 0)
{
lean_object* v___x_364_; uint8_t v___x_365_; 
v___x_364_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_362_);
v___x_365_ = l_Lean_Syntax_matchesNull(v___x_362_, v___x_364_);
if (v___x_365_ == 0)
{
lean_object* v___x_366_; lean_object* v___x_367_; 
lean_dec(v___x_362_);
lean_dec(v_x_329_);
v___x_366_ = l_Lean_Fmt_Error_partialFormatter;
v___x_367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_367_, 0, v___x_366_);
lean_ctor_set(v___x_367_, 1, v_a_331_);
return v___x_367_;
}
else
{
lean_object* v_docComment_x3f_368_; lean_object* v___x_369_; uint8_t v___x_370_; 
v_docComment_x3f_368_ = l_Lean_Syntax_getArg(v___x_362_, v___x_361_);
lean_dec(v___x_362_);
v___x_369_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__11));
lean_inc(v_docComment_x3f_368_);
v___x_370_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_368_, v___x_369_);
if (v___x_370_ == 0)
{
lean_object* v___x_371_; lean_object* v___x_372_; 
lean_dec(v_docComment_x3f_368_);
lean_dec(v_x_329_);
v___x_371_ = l_Lean_Fmt_Error_partialFormatter;
v___x_372_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_372_, 0, v___x_371_);
lean_ctor_set(v___x_372_, 1, v_a_331_);
return v___x_372_;
}
else
{
lean_object* v___x_373_; 
v___x_373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_373_, 0, v_docComment_x3f_368_);
v_docComment_x3f_333_ = v___x_373_;
v___y_334_ = v_a_330_;
v___y_335_ = v_a_331_;
goto v___jp_332_;
}
}
}
else
{
lean_object* v___x_374_; 
lean_dec(v___x_362_);
v___x_374_ = lean_box(0);
v_docComment_x3f_333_ = v___x_374_;
v___y_334_ = v_a_330_;
v___y_335_ = v_a_331_;
goto v___jp_332_;
}
}
v___jp_332_:
{
lean_object* v___x_336_; lean_object* v_declId_337_; lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_336_ = lean_unsigned_to_nat(2u);
v_declId_337_ = l_Lean_Syntax_getArg(v_x_329_, v___x_336_);
v___x_338_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__1));
lean_inc(v_declId_337_);
v___x_339_ = l_Lean_Syntax_isOfKind(v_declId_337_, v___x_338_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; lean_object* v___x_341_; 
lean_dec(v_declId_337_);
lean_dec(v_docComment_x3f_333_);
lean_dec(v_x_329_);
v___x_340_ = l_Lean_Fmt_Error_partialFormatter;
v___x_341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
lean_ctor_set(v___x_341_, 1, v___y_335_);
return v___x_341_;
}
else
{
lean_object* v___x_342_; lean_object* v_builtinCbvSimprocDeclTk_343_; lean_object* v___x_344_; lean_object* v_lparenTk_345_; lean_object* v___x_346_; lean_object* v_trigger_347_; lean_object* v___x_348_; lean_object* v_rparenTk_349_; lean_object* v___x_350_; lean_object* v_colonEqTk_351_; lean_object* v___x_352_; lean_object* v_body_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_342_ = lean_unsigned_to_nat(1u);
v_builtinCbvSimprocDeclTk_343_ = l_Lean_Syntax_getArg(v_x_329_, v___x_342_);
v___x_344_ = lean_unsigned_to_nat(3u);
v_lparenTk_345_ = l_Lean_Syntax_getArg(v_x_329_, v___x_344_);
v___x_346_ = lean_unsigned_to_nat(4u);
v_trigger_347_ = l_Lean_Syntax_getArg(v_x_329_, v___x_346_);
v___x_348_ = lean_unsigned_to_nat(5u);
v_rparenTk_349_ = l_Lean_Syntax_getArg(v_x_329_, v___x_348_);
v___x_350_ = lean_unsigned_to_nat(6u);
v_colonEqTk_351_ = l_Lean_Syntax_getArg(v_x_329_, v___x_350_);
v___x_352_ = lean_unsigned_to_nat(7u);
v_body_353_ = l_Lean_Syntax_getArg(v_x_329_, v___x_352_);
lean_dec(v_x_329_);
v___x_354_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimprocDecl___closed__0));
v___x_355_ = lean_box(0);
v___x_356_ = l_Lean_Fmt_fmtSimprocLike(v_docComment_x3f_333_, v___x_354_, v_builtinCbvSimprocDeclTk_343_, v___x_355_, v___x_355_, v___x_355_, v___x_355_, v_declId_337_, v_lparenTk_345_, v_trigger_347_, v_rparenTk_349_, v_colonEqTk_351_, v_body_353_, v___y_334_, v___y_335_);
return v___x_356_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___boxed(lean_object* v_x_375_, lean_object* v_a_376_, lean_object* v_a_377_){
_start:
{
lean_object* v_res_378_; 
v_res_378_ = l_Lean_Fmt_fmtBuiltinCbvSimprocDecl(v_x_375_, v_a_376_, v_a_377_);
lean_dec_ref(v_a_376_);
return v_res_378_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1(){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_385_ = l_Lean_Fmt_fmtAttribute;
v___x_386_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___closed__1));
v___x_387_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___closed__1));
v___x_388_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinCbvSimprocDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_385_, v___x_386_, v___x_387_, v___x_388_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___boxed(lean_object* v_a_391_){
_start:
{
lean_object* v_res_392_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1();
v_res_392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_392_, 0, _res.v0);
}
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocPattern(lean_object* v_x_398_, lean_object* v_a_399_, lean_object* v_a_400_){
_start:
{
lean_object* v___x_401_; uint8_t v___x_402_; 
v___x_401_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimprocPattern___closed__1));
lean_inc(v_x_398_);
v___x_402_ = l_Lean_Syntax_isOfKind(v_x_398_, v___x_401_);
if (v___x_402_ == 0)
{
lean_object* v___x_403_; lean_object* v___x_404_; 
lean_dec(v_x_398_);
v___x_403_ = l_Lean_Fmt_Error_partialFormatter;
v___x_404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
lean_ctor_set(v___x_404_, 1, v_a_400_);
return v___x_404_;
}
else
{
lean_object* v___x_405_; lean_object* v_declId_406_; lean_object* v___x_407_; uint8_t v___x_408_; 
v___x_405_ = lean_unsigned_to_nat(3u);
v_declId_406_ = l_Lean_Syntax_getArg(v_x_398_, v___x_405_);
v___x_407_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__1));
lean_inc(v_declId_406_);
v___x_408_ = l_Lean_Syntax_isOfKind(v_declId_406_, v___x_407_);
if (v___x_408_ == 0)
{
lean_object* v___x_409_; lean_object* v___x_410_; 
lean_dec(v_declId_406_);
lean_dec(v_x_398_);
v___x_409_ = l_Lean_Fmt_Error_partialFormatter;
v___x_410_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_410_, 0, v___x_409_);
lean_ctor_set(v___x_410_, 1, v_a_400_);
return v___x_410_;
}
else
{
lean_object* v___x_411_; lean_object* v_cbvSimprocPatternTk_412_; lean_object* v___x_413_; lean_object* v_pattern_414_; lean_object* v___x_415_; lean_object* v_arrowTk_416_; lean_object* v___x_417_; 
v___x_411_ = lean_unsigned_to_nat(0u);
v_cbvSimprocPatternTk_412_ = l_Lean_Syntax_getArg(v_x_398_, v___x_411_);
v___x_413_ = lean_unsigned_to_nat(1u);
v_pattern_414_ = l_Lean_Syntax_getArg(v_x_398_, v___x_413_);
v___x_415_ = lean_unsigned_to_nat(2u);
v_arrowTk_416_ = l_Lean_Syntax_getArg(v_x_398_, v___x_415_);
lean_dec(v_x_398_);
v___x_417_ = l_Lean_Fmt_fmtSimprocPatternLike(v_cbvSimprocPatternTk_412_, v_pattern_414_, v_arrowTk_416_, v_declId_406_, v_a_399_, v_a_400_);
return v___x_417_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocPattern___boxed(lean_object* v_x_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Lean_Fmt_fmtCbvSimprocPattern(v_x_418_, v_a_419_, v_a_420_);
lean_dec_ref(v_a_419_);
return v_res_421_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1(){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_428_ = l_Lean_Fmt_fmtAttribute;
v___x_429_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimprocPattern___closed__1));
v___x_430_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___closed__1));
v___x_431_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCbvSimprocPattern___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_428_, v___x_429_, v___x_430_, v___x_431_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___boxed(lean_object* v_a_434_){
_start:
{
lean_object* v_res_435_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1();
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocPattern(lean_object* v_x_441_, lean_object* v_a_442_, lean_object* v_a_443_){
_start:
{
lean_object* v___x_444_; uint8_t v___x_445_; 
v___x_444_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__1));
lean_inc(v_x_441_);
v___x_445_ = l_Lean_Syntax_isOfKind(v_x_441_, v___x_444_);
if (v___x_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___x_447_; 
lean_dec(v_x_441_);
v___x_446_ = l_Lean_Fmt_Error_partialFormatter;
v___x_447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_447_, 0, v___x_446_);
lean_ctor_set(v___x_447_, 1, v_a_443_);
return v___x_447_;
}
else
{
lean_object* v___x_448_; lean_object* v_declId_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_448_ = lean_unsigned_to_nat(3u);
v_declId_449_ = l_Lean_Syntax_getArg(v_x_441_, v___x_448_);
v___x_450_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimproc___closed__1));
lean_inc(v_declId_449_);
v___x_451_ = l_Lean_Syntax_isOfKind(v_declId_449_, v___x_450_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; lean_object* v___x_453_; 
lean_dec(v_declId_449_);
lean_dec(v_x_441_);
v___x_452_ = l_Lean_Fmt_Error_partialFormatter;
v___x_453_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
lean_ctor_set(v___x_453_, 1, v_a_443_);
return v___x_453_;
}
else
{
lean_object* v___x_454_; lean_object* v_cbvSimprocPatternTk_455_; lean_object* v___x_456_; lean_object* v_pattern_457_; lean_object* v___x_458_; lean_object* v_arrowTk_459_; lean_object* v___x_460_; 
v___x_454_ = lean_unsigned_to_nat(0u);
v_cbvSimprocPatternTk_455_ = l_Lean_Syntax_getArg(v_x_441_, v___x_454_);
v___x_456_ = lean_unsigned_to_nat(1u);
v_pattern_457_ = l_Lean_Syntax_getArg(v_x_441_, v___x_456_);
v___x_458_ = lean_unsigned_to_nat(2u);
v_arrowTk_459_ = l_Lean_Syntax_getArg(v_x_441_, v___x_458_);
lean_dec(v_x_441_);
v___x_460_ = l_Lean_Fmt_fmtSimprocPatternLike(v_cbvSimprocPatternTk_455_, v_pattern_457_, v_arrowTk_459_, v_declId_449_, v_a_442_, v_a_443_);
return v___x_460_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___boxed(lean_object* v_x_461_, lean_object* v_a_462_, lean_object* v_a_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l_Lean_Fmt_fmtBuiltinCbvSimprocPattern(v_x_461_, v_a_462_, v_a_463_);
lean_dec_ref(v_a_462_);
return v_res_464_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1(){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_471_ = l_Lean_Fmt_fmtAttribute;
v___x_472_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___closed__1));
v___x_473_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___closed__1));
v___x_474_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinCbvSimprocPattern___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_471_, v___x_472_, v___x_473_, v___x_474_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___boxed(lean_object* v_a_477_){
_start:
{
lean_object* v_res_478_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1();
v_res_478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_478_, 0, _res.v0);
}
return v_res_478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocAttr(lean_object* v_x_486_, lean_object* v_a_487_, lean_object* v_a_488_){
_start:
{
lean_object* v___x_489_; uint8_t v___x_490_; 
v___x_489_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimprocAttr___closed__2));
lean_inc(v_x_486_);
v___x_490_ = l_Lean_Syntax_isOfKind(v_x_486_, v___x_489_);
if (v___x_490_ == 0)
{
lean_object* v___x_491_; lean_object* v___x_492_; 
lean_dec(v_x_486_);
v___x_491_ = l_Lean_Fmt_Error_partialFormatter;
v___x_492_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_492_, 0, v___x_491_);
lean_ctor_set(v___x_492_, 1, v_a_488_);
return v___x_492_;
}
else
{
lean_object* v___x_493_; lean_object* v_cbvSimprocTk_494_; lean_object* v___x_495_; lean_object* v___x_496_; uint8_t v___x_497_; 
v___x_493_ = lean_unsigned_to_nat(0u);
v_cbvSimprocTk_494_ = l_Lean_Syntax_getArg(v_x_486_, v___x_493_);
v___x_495_ = lean_unsigned_to_nat(1u);
v___x_496_ = l_Lean_Syntax_getArg(v_x_486_, v___x_495_);
lean_dec(v_x_486_);
v___x_497_ = l_Lean_Syntax_isNone(v___x_496_);
if (v___x_497_ == 0)
{
uint8_t v___x_498_; 
lean_inc(v___x_496_);
v___x_498_ = l_Lean_Syntax_matchesNull(v___x_496_, v___x_495_);
if (v___x_498_ == 0)
{
lean_object* v___x_499_; lean_object* v___x_500_; 
lean_dec(v___x_496_);
lean_dec(v_cbvSimprocTk_494_);
v___x_499_ = l_Lean_Fmt_Error_partialFormatter;
v___x_500_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_500_, 0, v___x_499_);
lean_ctor_set(v___x_500_, 1, v_a_488_);
return v___x_500_;
}
else
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_501_ = l_Lean_Syntax_getArg(v___x_496_, v___x_493_);
lean_dec(v___x_496_);
v___x_502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_502_, 0, v___x_501_);
v___x_503_ = l_Lean_Fmt_fmtSimprocAttrLike(v_cbvSimprocTk_494_, v___x_502_, v_a_487_, v_a_488_);
return v___x_503_;
}
}
else
{
lean_object* v___x_504_; lean_object* v___x_505_; 
lean_dec(v___x_496_);
v___x_504_ = lean_box(0);
v___x_505_ = l_Lean_Fmt_fmtSimprocAttrLike(v_cbvSimprocTk_494_, v___x_504_, v_a_487_, v_a_488_);
return v___x_505_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCbvSimprocAttr___boxed(lean_object* v_x_506_, lean_object* v_a_507_, lean_object* v_a_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_Lean_Fmt_fmtCbvSimprocAttr(v_x_506_, v_a_507_, v_a_508_);
lean_dec_ref(v_a_507_);
return v_res_509_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1(){
_start:
{
lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_516_ = l_Lean_Fmt_fmtAttribute;
v___x_517_ = ((lean_object*)(l_Lean_Fmt_fmtCbvSimprocAttr___closed__2));
v___x_518_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___closed__1));
v___x_519_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCbvSimprocAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_516_, v___x_517_, v___x_518_, v___x_519_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___boxed(lean_object* v_a_522_){
_start:
{
lean_object* v_res_523_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1();
v_res_523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_523_, 0, _res.v0);
}
return v_res_523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocAttr(lean_object* v_x_530_, lean_object* v_a_531_, lean_object* v_a_532_){
_start:
{
lean_object* v___x_533_; uint8_t v___x_534_; 
v___x_533_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__1));
lean_inc(v_x_530_);
v___x_534_ = l_Lean_Syntax_isOfKind(v_x_530_, v___x_533_);
if (v___x_534_ == 0)
{
lean_object* v___x_535_; lean_object* v___x_536_; 
lean_dec(v_x_530_);
v___x_535_ = l_Lean_Fmt_Error_partialFormatter;
v___x_536_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_536_, 0, v___x_535_);
lean_ctor_set(v___x_536_, 1, v_a_532_);
return v___x_536_;
}
else
{
lean_object* v___x_537_; lean_object* v_builtinCbvSimprocTk_538_; lean_object* v___x_539_; lean_object* v___x_540_; uint8_t v___x_541_; 
v___x_537_ = lean_unsigned_to_nat(0u);
v_builtinCbvSimprocTk_538_ = l_Lean_Syntax_getArg(v_x_530_, v___x_537_);
v___x_539_ = lean_unsigned_to_nat(1u);
v___x_540_ = l_Lean_Syntax_getArg(v_x_530_, v___x_539_);
lean_dec(v_x_530_);
v___x_541_ = l_Lean_Syntax_isNone(v___x_540_);
if (v___x_541_ == 0)
{
uint8_t v___x_542_; 
lean_inc(v___x_540_);
v___x_542_ = l_Lean_Syntax_matchesNull(v___x_540_, v___x_539_);
if (v___x_542_ == 0)
{
lean_object* v___x_543_; lean_object* v___x_544_; 
lean_dec(v___x_540_);
lean_dec(v_builtinCbvSimprocTk_538_);
v___x_543_ = l_Lean_Fmt_Error_partialFormatter;
v___x_544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_544_, 0, v___x_543_);
lean_ctor_set(v___x_544_, 1, v_a_532_);
return v___x_544_;
}
else
{
lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_545_ = l_Lean_Syntax_getArg(v___x_540_, v___x_537_);
lean_dec(v___x_540_);
v___x_546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_546_, 0, v___x_545_);
v___x_547_ = l_Lean_Fmt_fmtSimprocAttrLike(v_builtinCbvSimprocTk_538_, v___x_546_, v_a_531_, v_a_532_);
return v___x_547_;
}
}
else
{
lean_object* v___x_548_; lean_object* v___x_549_; 
lean_dec(v___x_540_);
v___x_548_ = lean_box(0);
v___x_549_ = l_Lean_Fmt_fmtSimprocAttrLike(v_builtinCbvSimprocTk_538_, v___x_548_, v_a_531_, v_a_532_);
return v___x_549_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___boxed(lean_object* v_x_550_, lean_object* v_a_551_, lean_object* v_a_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_Lean_Fmt_fmtBuiltinCbvSimprocAttr(v_x_550_, v_a_551_, v_a_552_);
lean_dec_ref(v_a_551_);
return v_res_553_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1(){
_start:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_560_ = l_Lean_Fmt_fmtAttribute;
v___x_561_ = ((lean_object*)(l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___closed__1));
v___x_562_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___closed__1));
v___x_563_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBuiltinCbvSimprocAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_560_, v___x_561_, v___x_562_, v___x_563_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___boxed(lean_object* v_a_566_){
_start:
{
lean_object* v_res_567_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1();
v_res_567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_567_, 0, _res.v0);
}
return v_res_567_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_CbvSimproc(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimproc___regBuiltin_Lean_Fmt_fmtCbvSimproc__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtCbvSimprocDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimproc___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimproc__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocDecl___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtCbvSimprocPattern__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocPattern___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocPattern__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtCbvSimprocAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_CbvSimproc_0__Lean_Fmt_fmtBuiltinCbvSimprocAttr___regBuiltin_Lean_Fmt_fmtBuiltinCbvSimprocAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_CbvSimproc(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_CbvSimproc(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_CbvSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Init_Simproc(uint8_t builtin);
lean_object* initialize_Init_CbvSimproc(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_CbvSimproc(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_CbvSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_CbvSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_CbvSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_CbvSimproc(builtin);
}
#ifdef __cplusplus
}
#endif
