// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Meta.Sym.DSimp.EvalGround
// Imports: public import Lean.Fmt.FmtM.Basic meta import Lean.Meta.Sym.DSimp.EvalGround import Init.Data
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
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sym"};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "DSimp"};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "commandDeclare_eval_bin__"};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__2_value),LEAN_SCALAR_PTR_LITERAL(243, 157, 148, 19, 62, 70, 252, 55)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__3_value),LEAN_SCALAR_PTR_LITERAL(98, 50, 33, 32, 79, 127, 42, 23)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__4_value),LEAN_SCALAR_PTR_LITERAL(200, 85, 248, 205, 229, 45, 238, 148)}};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__6_value;
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtDSimpDeclareEvalBin"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(85, 203, 244, 114, 224, 119, 97, 115)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "commandDeclare_eval_bin_bitwise__"};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__2_value),LEAN_SCALAR_PTR_LITERAL(243, 157, 148, 19, 62, 70, 252, 55)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__3_value),LEAN_SCALAR_PTR_LITERAL(98, 50, 33, 32, 79, 127, 42, 23)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__0_value),LEAN_SCALAR_PTR_LITERAL(132, 207, 121, 183, 190, 131, 8, 19)}};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "fmtDSimpDeclareEvalBinBitwise"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(100, 0, 128, 21, 205, 85, 156, 255)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "commandDeclare_eval_bin_bool_pred__"};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__2_value),LEAN_SCALAR_PTR_LITERAL(243, 157, 148, 19, 62, 70, 252, 55)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__3_value),LEAN_SCALAR_PTR_LITERAL(98, 50, 33, 32, 79, 127, 42, 23)}};
static const lean_ctor_object l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__0_value),LEAN_SCALAR_PTR_LITERAL(12, 155, 181, 87, 16, 207, 58, 83)}};
static const lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "fmtDSimpDeclareEvalBinBoolPred"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 202, 176, 230, 39, 35, 226, 236)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin(lean_object* v_x_15_, lean_object* v_a_16_, lean_object* v_a_17_){
_start:
{
lean_object* v___x_18_; uint8_t v___x_19_; 
v___x_18_ = ((lean_object*)(l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5));
lean_inc(v_x_15_);
v___x_19_ = l_Lean_Syntax_isOfKind(v_x_15_, v___x_18_);
if (v___x_19_ == 0)
{
lean_object* v___x_20_; lean_object* v___x_21_; 
lean_dec(v_x_15_);
v___x_20_ = l_Lean_Fmt_Error_partialFormatter;
v___x_21_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_21_, 0, v___x_20_);
lean_ctor_set(v___x_21_, 1, v_a_17_);
return v___x_21_;
}
else
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; uint8_t v___x_25_; 
v___x_22_ = lean_unsigned_to_nat(1u);
v___x_23_ = l_Lean_Syntax_getArg(v_x_15_, v___x_22_);
v___x_24_ = ((lean_object*)(l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__7));
lean_inc(v___x_23_);
v___x_25_ = l_Lean_Syntax_isOfKind(v___x_23_, v___x_24_);
if (v___x_25_ == 0)
{
lean_object* v___x_26_; lean_object* v___x_27_; 
lean_dec(v___x_23_);
lean_dec(v_x_15_);
v___x_26_ = l_Lean_Fmt_Error_partialFormatter;
v___x_27_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_27_, 0, v___x_26_);
lean_ctor_set(v___x_27_, 1, v_a_17_);
return v___x_27_;
}
else
{
lean_object* v___x_28_; lean_object* v_declareTk_29_; lean_object* v___x_30_; 
v___x_28_ = lean_unsigned_to_nat(0u);
v_declareTk_29_ = l_Lean_Syntax_getArg(v_x_15_, v___x_28_);
v___x_30_ = l_Lean_Fmt_fmt(v_declareTk_29_, v_a_16_, v_a_17_);
if (lean_ptr_tag(v___x_30_) == 0)
{
lean_object* v_a_31_; lean_object* v_a_32_; lean_object* v___x_33_; 
v_a_31_ = lean_ctor_get(v___x_30_, 0);
lean_inc(v_a_31_);
v_a_32_ = lean_ctor_get(v___x_30_, 1);
lean_inc(v_a_32_);
lean_dec_ref_known(v___x_30_, 2);
v___x_33_ = l_Lean_Fmt_fmt(v___x_23_, v_a_16_, v_a_32_);
if (lean_ptr_tag(v___x_33_) == 0)
{
lean_object* v_a_34_; lean_object* v_a_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
v_a_34_ = lean_ctor_get(v___x_33_, 0);
lean_inc(v_a_34_);
v_a_35_ = lean_ctor_get(v___x_33_, 1);
lean_inc(v_a_35_);
lean_dec_ref_known(v___x_33_, 2);
v___x_36_ = lean_unsigned_to_nat(2u);
v___x_37_ = l_Lean_Syntax_getArg(v_x_15_, v___x_36_);
lean_dec(v_x_15_);
v___x_38_ = l_Lean_Fmt_fmt(v___x_37_, v_a_16_, v_a_35_);
if (lean_ptr_tag(v___x_38_) == 0)
{
lean_object* v_a_39_; lean_object* v_a_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_55_; 
v_a_39_ = lean_ctor_get(v___x_38_, 0);
v_a_40_ = lean_ctor_get(v___x_38_, 1);
v_isSharedCheck_55_ = !lean_is_exclusive(v___x_38_);
if (v_isSharedCheck_55_ == 0)
{
v___x_42_ = v___x_38_;
v_isShared_43_ = v_isSharedCheck_55_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_a_40_);
lean_inc(v_a_39_);
lean_dec(v___x_38_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_55_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; uint8_t v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_53_; 
v___x_44_ = lean_unsigned_to_nat(3u);
v___x_45_ = lean_mk_empty_array_with_capacity(v___x_44_);
v___x_46_ = lean_array_push(v___x_45_, v_a_31_);
v___x_47_ = lean_array_push(v___x_46_, v_a_34_);
v___x_48_ = lean_array_push(v___x_47_, v_a_39_);
v___x_49_ = 0;
v___x_50_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_50_, 0, v___x_25_);
lean_ctor_set_uint8(v___x_50_, 1, v___x_49_);
lean_ctor_set_uint8(v___x_50_, 2, v___x_49_);
lean_ctor_set_uint8(v___x_50_, 3, v___x_49_);
v___x_51_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_48_, v___x_50_);
if (v_isShared_43_ == 0)
{
lean_ctor_set(v___x_42_, 0, v___x_51_);
v___x_53_ = v___x_42_;
goto v_reusejp_52_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v___x_51_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v_a_40_);
v___x_53_ = v_reuseFailAlloc_54_;
goto v_reusejp_52_;
}
v_reusejp_52_:
{
return v___x_53_;
}
}
}
else
{
lean_dec(v_a_34_);
lean_dec(v_a_31_);
return v___x_38_;
}
}
else
{
lean_dec(v_a_31_);
lean_dec(v_x_15_);
return v___x_33_;
}
}
else
{
lean_dec(v___x_23_);
lean_dec(v_x_15_);
return v___x_30_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBin___boxed(lean_object* v_x_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l_Lean_Fmt_fmtDSimpDeclareEvalBin(v_x_56_, v_a_57_, v_a_58_);
lean_dec_ref(v_a_57_);
return v_res_59_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1(){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_67_ = l_Lean_Fmt_fmtAttribute;
v___x_68_ = ((lean_object*)(l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__5));
v___x_69_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___closed__2));
v___x_70_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDSimpDeclareEvalBin___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_67_, v___x_68_, v___x_69_, v___x_70_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___boxed(lean_object* v_a_73_){
_start:
{
lean_object* v_res_74_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1();
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise(lean_object* v_x_82_, lean_object* v_a_83_, lean_object* v_a_84_){
_start:
{
lean_object* v___x_85_; uint8_t v___x_86_; 
v___x_85_ = ((lean_object*)(l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1));
lean_inc(v_x_82_);
v___x_86_ = l_Lean_Syntax_isOfKind(v_x_82_, v___x_85_);
if (v___x_86_ == 0)
{
lean_object* v___x_87_; lean_object* v___x_88_; 
lean_dec(v_x_82_);
v___x_87_ = l_Lean_Fmt_Error_partialFormatter;
v___x_88_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_88_, 0, v___x_87_);
lean_ctor_set(v___x_88_, 1, v_a_84_);
return v___x_88_;
}
else
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; uint8_t v___x_92_; 
v___x_89_ = lean_unsigned_to_nat(1u);
v___x_90_ = l_Lean_Syntax_getArg(v_x_82_, v___x_89_);
v___x_91_ = ((lean_object*)(l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__7));
lean_inc(v___x_90_);
v___x_92_ = l_Lean_Syntax_isOfKind(v___x_90_, v___x_91_);
if (v___x_92_ == 0)
{
lean_object* v___x_93_; lean_object* v___x_94_; 
lean_dec(v___x_90_);
lean_dec(v_x_82_);
v___x_93_ = l_Lean_Fmt_Error_partialFormatter;
v___x_94_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_94_, 0, v___x_93_);
lean_ctor_set(v___x_94_, 1, v_a_84_);
return v___x_94_;
}
else
{
lean_object* v___x_95_; lean_object* v_declareTk_96_; lean_object* v___x_97_; 
v___x_95_ = lean_unsigned_to_nat(0u);
v_declareTk_96_ = l_Lean_Syntax_getArg(v_x_82_, v___x_95_);
v___x_97_ = l_Lean_Fmt_fmt(v_declareTk_96_, v_a_83_, v_a_84_);
if (lean_ptr_tag(v___x_97_) == 0)
{
lean_object* v_a_98_; lean_object* v_a_99_; lean_object* v___x_100_; 
v_a_98_ = lean_ctor_get(v___x_97_, 0);
lean_inc(v_a_98_);
v_a_99_ = lean_ctor_get(v___x_97_, 1);
lean_inc(v_a_99_);
lean_dec_ref_known(v___x_97_, 2);
v___x_100_ = l_Lean_Fmt_fmt(v___x_90_, v_a_83_, v_a_99_);
if (lean_ptr_tag(v___x_100_) == 0)
{
lean_object* v_a_101_; lean_object* v_a_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v_a_101_ = lean_ctor_get(v___x_100_, 0);
lean_inc(v_a_101_);
v_a_102_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_a_102_);
lean_dec_ref_known(v___x_100_, 2);
v___x_103_ = lean_unsigned_to_nat(2u);
v___x_104_ = l_Lean_Syntax_getArg(v_x_82_, v___x_103_);
lean_dec(v_x_82_);
v___x_105_ = l_Lean_Fmt_fmt(v___x_104_, v_a_83_, v_a_102_);
if (lean_ptr_tag(v___x_105_) == 0)
{
lean_object* v_a_106_; lean_object* v_a_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_122_; 
v_a_106_ = lean_ctor_get(v___x_105_, 0);
v_a_107_ = lean_ctor_get(v___x_105_, 1);
v_isSharedCheck_122_ = !lean_is_exclusive(v___x_105_);
if (v_isSharedCheck_122_ == 0)
{
v___x_109_ = v___x_105_;
v_isShared_110_ = v_isSharedCheck_122_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_a_107_);
lean_inc(v_a_106_);
lean_dec(v___x_105_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_122_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; uint8_t v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_120_; 
v___x_111_ = lean_unsigned_to_nat(3u);
v___x_112_ = lean_mk_empty_array_with_capacity(v___x_111_);
v___x_113_ = lean_array_push(v___x_112_, v_a_98_);
v___x_114_ = lean_array_push(v___x_113_, v_a_101_);
v___x_115_ = lean_array_push(v___x_114_, v_a_106_);
v___x_116_ = 0;
v___x_117_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_117_, 0, v___x_92_);
lean_ctor_set_uint8(v___x_117_, 1, v___x_116_);
lean_ctor_set_uint8(v___x_117_, 2, v___x_116_);
lean_ctor_set_uint8(v___x_117_, 3, v___x_116_);
v___x_118_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_115_, v___x_117_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 0, v___x_118_);
v___x_120_ = v___x_109_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_121_; 
v_reuseFailAlloc_121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_121_, 0, v___x_118_);
lean_ctor_set(v_reuseFailAlloc_121_, 1, v_a_107_);
v___x_120_ = v_reuseFailAlloc_121_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
return v___x_120_;
}
}
}
else
{
lean_dec(v_a_101_);
lean_dec(v_a_98_);
return v___x_105_;
}
}
else
{
lean_dec(v_a_98_);
lean_dec(v_x_82_);
return v___x_100_;
}
}
else
{
lean_dec(v___x_90_);
lean_dec(v_x_82_);
return v___x_97_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___boxed(lean_object* v_x_123_, lean_object* v_a_124_, lean_object* v_a_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise(v_x_123_, v_a_124_, v_a_125_);
lean_dec_ref(v_a_124_);
return v_res_126_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1(){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_133_ = l_Lean_Fmt_fmtAttribute;
v___x_134_ = ((lean_object*)(l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___closed__1));
v___x_135_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___closed__1));
v___x_136_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_133_, v___x_134_, v___x_135_, v___x_136_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___boxed(lean_object* v_a_139_){
_start:
{
lean_object* v_res_140_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1();
v_res_140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_140_, 0, _res.v0);
}
return v_res_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred(lean_object* v_x_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v___x_151_; uint8_t v___x_152_; 
v___x_151_ = ((lean_object*)(l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1));
lean_inc(v_x_148_);
v___x_152_ = l_Lean_Syntax_isOfKind(v_x_148_, v___x_151_);
if (v___x_152_ == 0)
{
lean_object* v___x_153_; lean_object* v___x_154_; 
lean_dec(v_x_148_);
v___x_153_ = l_Lean_Fmt_Error_partialFormatter;
v___x_154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
lean_ctor_set(v___x_154_, 1, v_a_150_);
return v___x_154_;
}
else
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; uint8_t v___x_158_; 
v___x_155_ = lean_unsigned_to_nat(1u);
v___x_156_ = l_Lean_Syntax_getArg(v_x_148_, v___x_155_);
v___x_157_ = ((lean_object*)(l_Lean_Fmt_fmtDSimpDeclareEvalBin___closed__7));
lean_inc(v___x_156_);
v___x_158_ = l_Lean_Syntax_isOfKind(v___x_156_, v___x_157_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; 
lean_dec(v___x_156_);
lean_dec(v_x_148_);
v___x_159_ = l_Lean_Fmt_Error_partialFormatter;
v___x_160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
lean_ctor_set(v___x_160_, 1, v_a_150_);
return v___x_160_;
}
else
{
lean_object* v___x_161_; lean_object* v_declareTk_162_; lean_object* v___x_163_; 
v___x_161_ = lean_unsigned_to_nat(0u);
v_declareTk_162_ = l_Lean_Syntax_getArg(v_x_148_, v___x_161_);
v___x_163_ = l_Lean_Fmt_fmt(v_declareTk_162_, v_a_149_, v_a_150_);
if (lean_ptr_tag(v___x_163_) == 0)
{
lean_object* v_a_164_; lean_object* v_a_165_; lean_object* v___x_166_; 
v_a_164_ = lean_ctor_get(v___x_163_, 0);
lean_inc(v_a_164_);
v_a_165_ = lean_ctor_get(v___x_163_, 1);
lean_inc(v_a_165_);
lean_dec_ref_known(v___x_163_, 2);
v___x_166_ = l_Lean_Fmt_fmt(v___x_156_, v_a_149_, v_a_165_);
if (lean_ptr_tag(v___x_166_) == 0)
{
lean_object* v_a_167_; lean_object* v_a_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
v_a_167_ = lean_ctor_get(v___x_166_, 0);
lean_inc(v_a_167_);
v_a_168_ = lean_ctor_get(v___x_166_, 1);
lean_inc(v_a_168_);
lean_dec_ref_known(v___x_166_, 2);
v___x_169_ = lean_unsigned_to_nat(2u);
v___x_170_ = l_Lean_Syntax_getArg(v_x_148_, v___x_169_);
lean_dec(v_x_148_);
v___x_171_ = l_Lean_Fmt_fmt(v___x_170_, v_a_149_, v_a_168_);
if (lean_ptr_tag(v___x_171_) == 0)
{
lean_object* v_a_172_; lean_object* v_a_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_188_; 
v_a_172_ = lean_ctor_get(v___x_171_, 0);
v_a_173_ = lean_ctor_get(v___x_171_, 1);
v_isSharedCheck_188_ = !lean_is_exclusive(v___x_171_);
if (v_isSharedCheck_188_ == 0)
{
v___x_175_ = v___x_171_;
v_isShared_176_ = v_isSharedCheck_188_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_a_173_);
lean_inc(v_a_172_);
lean_dec(v___x_171_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_188_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; uint8_t v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_186_; 
v___x_177_ = lean_unsigned_to_nat(3u);
v___x_178_ = lean_mk_empty_array_with_capacity(v___x_177_);
v___x_179_ = lean_array_push(v___x_178_, v_a_164_);
v___x_180_ = lean_array_push(v___x_179_, v_a_167_);
v___x_181_ = lean_array_push(v___x_180_, v_a_172_);
v___x_182_ = 0;
v___x_183_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_183_, 0, v___x_158_);
lean_ctor_set_uint8(v___x_183_, 1, v___x_182_);
lean_ctor_set_uint8(v___x_183_, 2, v___x_182_);
lean_ctor_set_uint8(v___x_183_, 3, v___x_182_);
v___x_184_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_181_, v___x_183_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 0, v___x_184_);
v___x_186_ = v___x_175_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v___x_184_);
lean_ctor_set(v_reuseFailAlloc_187_, 1, v_a_173_);
v___x_186_ = v_reuseFailAlloc_187_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
return v___x_186_;
}
}
}
else
{
lean_dec(v_a_167_);
lean_dec(v_a_164_);
return v___x_171_;
}
}
else
{
lean_dec(v_a_164_);
lean_dec(v_x_148_);
return v___x_166_;
}
}
else
{
lean_dec(v___x_156_);
lean_dec(v_x_148_);
return v___x_163_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___boxed(lean_object* v_x_189_, lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred(v_x_189_, v_a_190_, v_a_191_);
lean_dec_ref(v_a_190_);
return v_res_192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1(){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_199_ = l_Lean_Fmt_fmtAttribute;
v___x_200_ = ((lean_object*)(l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___closed__1));
v___x_201_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___closed__1));
v___x_202_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_199_, v___x_200_, v___x_201_, v___x_202_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___boxed(lean_object* v_a_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1();
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
return v_res_206_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBin___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBin__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBitwise___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBitwise__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround_0__Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred___regBuiltin_Lean_Fmt_fmtDSimpDeclareEvalBinBoolPred__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_EvalGround(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Meta_Sym_DSimp_EvalGround(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_DSimp_EvalGround(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_DSimp_EvalGround(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Meta_Sym_DSimp_EvalGround(builtin);
}
#ifdef __cplusplus
}
#endif
