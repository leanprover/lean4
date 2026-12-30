// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Elab.ConfigEval.Commands
// Imports: public import Lean.Fmt.FmtM.Basic public import Lean.Fmt.Formatters.Lean.Parser.Term meta import Lean.Elab.ConfigEval.Commands meta import Lean.Parser.Command import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_convertBracketedBinders(lean_object*);
lean_object* l_Lean_Fmt_fmtBinders(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Fmt_Layouts_globalSignature(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtSeq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_whereDeclaration(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtDeclWithModifiers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedTerm(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_blocks(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalInstance___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalInstance___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalInstance___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ConfigEval"};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ensureEvalTermInstance"};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__7_value;
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__8_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__8_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__8_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__7_value),LEAN_SCALAR_PTR_LITERAL(188, 241, 114, 217, 47, 253, 4, 219)}};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "fmtEnsureEvalTermInstance"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(12, 29, 196, 188, 222, 217, 61, 155)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ensureEvalExprInstance"};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(170, 108, 175, 10, 248, 93, 94, 3)}};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalExprInstance(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalExprInstance___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "fmtEnsureEvalExprInstance"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 44, 94, 143, 249, 106, 103, 46)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "ensureEvalTermExprInstances"};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__0_value),LEAN_SCALAR_PTR_LITERAL(10, 66, 158, 168, 204, 221, 79, 184)}};
static const lean_object* l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalTermExprInstances(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalTermExprInstances___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "fmtEnsureEvalTermExprInstances"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 233, 165, 192, 67, 162, 184, 50)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "deriveEvalExprUsingMeta"};
static const lean_object* l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 116, 75, 98, 130, 21, 177, 80)}};
static const lean_object* l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeriveEvalExprUsingMeta(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "fmtDeriveEvalExprUsingMeta"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(10, 247, 105, 13, 202, 28, 190, 45)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConfigEntryOmit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "configEntryOmit"};
static const lean_object* l_Lean_Fmt_fmtConfigEntryOmit___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryOmit___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryOmit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryOmit___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryOmit___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryOmit___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryOmit___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryOmit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryOmit___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConfigEntryOmit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 140, 111, 202, 251, 168, 170, 75)}};
static const lean_object* l_Lean_Fmt_fmtConfigEntryOmit___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryOmit___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConfigEntryOmit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtConfigEntryOmit___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryOmit___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryOmit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryOmit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtConfigEntryOmit"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(165, 13, 116, 12, 225, 97, 199, 154)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "configEntryHandlerKeyPrefix"};
static const lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__0_value),LEAN_SCALAR_PTR_LITERAL(165, 45, 37, 228, 14, 221, 193, 71)}};
static const lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "fmtConfigEntryHandlerKeyPrefix"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 233, 58, 201, 207, 171, 152, 120)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "configEntryHandlerKey"};
static const lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__0_value),LEAN_SCALAR_PTR_LITERAL(25, 190, 73, 235, 170, 184, 39, 210)}};
static const lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "configEntryHandlerKeyWildcard"};
static const lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__2_value),LEAN_SCALAR_PTR_LITERAL(81, 192, 13, 21, 20, 44, 232, 93)}};
static const lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKey(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKey___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtConfigEntryHandlerKey"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 190, 77, 168, 124, 199, 217, 134)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConfigEntryHandler___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "configEntryHandler"};
static const lean_object* l_Lean_Fmt_fmtConfigEntryHandler___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryHandler___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandler___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandler___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandler___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandler___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandler___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntryHandler___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandler___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConfigEntryHandler___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 145, 34, 65, 77, 53, 67, 42)}};
static const lean_object* l_Lean_Fmt_fmtConfigEntryHandler___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntryHandler___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandler(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandler___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtConfigEntryHandler"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(138, 172, 224, 172, 2, 147, 1, 235)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConfigEntry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "configEntry"};
static const lean_object* l_Lean_Fmt_fmtConfigEntry___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntry___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntry___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntry___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntry___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntry___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntry___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtConfigEntry___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConfigEntry___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtConfigEntry___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 149, 160, 204, 146, 200, 218, 133)}};
static const lean_object* l_Lean_Fmt_fmtConfigEntry___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConfigEntry___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntry___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtConfigEntry"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(107, 53, 202, 11, 197, 144, 80, 2)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtWithConfigEntries___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "configEntries"};
static const lean_object* l_Lean_Fmt_fmtWithConfigEntries___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtWithConfigEntries___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtWithConfigEntries___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithConfigEntries___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithConfigEntries___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithConfigEntries___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithConfigEntries___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithConfigEntries___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithConfigEntries___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtWithConfigEntries___closed__0_value),LEAN_SCALAR_PTR_LITERAL(210, 127, 108, 166, 156, 181, 170, 30)}};
static const lean_object* l_Lean_Fmt_fmtWithConfigEntries___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtWithConfigEntries___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtWithConfigEntries___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l_Lean_Fmt_fmtWithConfigEntries___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtWithConfigEntries___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithConfigEntries(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithConfigEntries___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDefEvalConfigItemCmd_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDefEvalConfigItemCmd_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "defEvalConfigItemCmd"};
static const lean_object* l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 50, 201, 157, 117, 233, 235, 218)}};
static const lean_object* l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__3_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDefEvalConfigItemCmd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDefEvalConfigItemCmd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "fmtDefEvalConfigItemCmd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 58, 92, 117, 110, 52, 177, 183)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "declareCoreConfigElab"};
static const lean_object* l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__0_value),LEAN_SCALAR_PTR_LITERAL(178, 30, 123, 201, 158, 66, 128, 147)}};
static const lean_object* l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareCoreConfigElab(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareCoreConfigElab___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtDeclareCoreConfigElab"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 36, 34, 3, 79, 242, 68, 212)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDeclareTermConfigElab___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "declareTermConfigElab"};
static const lean_object* l_Lean_Fmt_fmtDeclareTermConfigElab___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDeclareTermConfigElab___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeclareTermConfigElab___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareTermConfigElab___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareTermConfigElab___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareTermConfigElab___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareTermConfigElab___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareTermConfigElab___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareTermConfigElab___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDeclareTermConfigElab___closed__0_value),LEAN_SCALAR_PTR_LITERAL(145, 108, 165, 103, 249, 154, 177, 123)}};
static const lean_object* l_Lean_Fmt_fmtDeclareTermConfigElab___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDeclareTermConfigElab___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareTermConfigElab(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareTermConfigElab___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtDeclareTermConfigElab"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 210, 76, 76, 19, 255, 222, 73)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDeclareTacticConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "declareTacticConfig"};
static const lean_object* l_Lean_Fmt_fmtDeclareTacticConfig___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDeclareTacticConfig___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeclareTacticConfig___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareTacticConfig___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareTacticConfig___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareTacticConfig___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareTacticConfig___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareTacticConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareTacticConfig___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDeclareTacticConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 17, 172, 247, 161, 0, 3, 195)}};
static const lean_object* l_Lean_Fmt_fmtDeclareTacticConfig___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDeclareTacticConfig___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareTacticConfig(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareTacticConfig___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtDeclareTacticConfig"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 79, 202, 94, 102, 123, 176, 102)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDeclareCommandConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "declareCommandConfig"};
static const lean_object* l_Lean_Fmt_fmtDeclareCommandConfig___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDeclareCommandConfig___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDeclareCommandConfig___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareCommandConfig___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareCommandConfig___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareCommandConfig___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareCommandConfig___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 8, 37, 243, 138, 220, 183, 157)}};
static const lean_ctor_object l_Lean_Fmt_fmtDeclareCommandConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDeclareCommandConfig___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDeclareCommandConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 49, 172, 65, 140, 146, 127, 103)}};
static const lean_object* l_Lean_Fmt_fmtDeclareCommandConfig___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDeclareCommandConfig___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareCommandConfig(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareCommandConfig___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "fmtDeclareCommandConfig"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 18, 209, 52, 77, 137, 116, 74)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalInstance(lean_object* v_visibility_x3f_4_, lean_object* v_attrKind_5_, lean_object* v_keywordTk_6_, lean_object* v_type_7_, lean_object* v_a_8_, lean_object* v_a_9_){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = l_Lean_Fmt_fmt(v_keywordTk_6_, v_a_8_, v_a_9_);
if (lean_ptr_tag(v___x_10_) == 0)
{
lean_object* v_a_11_; lean_object* v_a_12_; lean_object* v___x_13_; 
v_a_11_ = lean_ctor_get(v___x_10_, 0);
lean_inc(v_a_11_);
v_a_12_ = lean_ctor_get(v___x_10_, 1);
lean_inc(v_a_12_);
lean_dec_ref_known(v___x_10_, 2);
v___x_13_ = l_Lean_Fmt_fmt(v_type_7_, v_a_8_, v_a_12_);
if (lean_ptr_tag(v___x_13_) == 0)
{
lean_object* v_a_14_; lean_object* v_a_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; 
v_a_14_ = lean_ctor_get(v___x_13_, 0);
lean_inc(v_a_14_);
v_a_15_ = lean_ctor_get(v___x_13_, 1);
lean_inc(v_a_15_);
lean_dec_ref_known(v___x_13_, 2);
v___x_16_ = lean_unsigned_to_nat(2u);
v___x_17_ = lean_mk_empty_array_with_capacity(v___x_16_);
lean_inc_ref(v___x_17_);
v___x_18_ = lean_array_push(v___x_17_, v_a_11_);
v___x_19_ = lean_array_push(v___x_18_, v_a_14_);
v___x_20_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalInstance___closed__0));
v___x_21_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_19_, v___x_20_);
v___x_22_ = lean_box(0);
v___x_23_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_23_, 0, v_attrKind_5_);
v___x_24_ = lean_array_push(v___x_17_, v_visibility_x3f_4_);
v___x_25_ = lean_array_push(v___x_24_, v___x_23_);
v___x_26_ = l_Lean_Fmt_fmtDeclWithModifiers(v___x_22_, v___x_22_, v___x_25_, v___x_21_, v_a_8_, v_a_15_);
lean_dec_ref(v___x_25_);
return v___x_26_;
}
else
{
lean_dec(v_a_11_);
lean_dec(v_attrKind_5_);
lean_dec(v_visibility_x3f_4_);
return v___x_13_;
}
}
else
{
lean_dec(v_type_7_);
lean_dec(v_attrKind_5_);
lean_dec(v_visibility_x3f_4_);
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalInstance___boxed(lean_object* v_visibility_x3f_27_, lean_object* v_attrKind_28_, lean_object* v_keywordTk_29_, lean_object* v_type_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l_Lean_Fmt_fmtEnsureEvalInstance(v_visibility_x3f_27_, v_attrKind_28_, v_keywordTk_29_, v_type_30_, v_a_31_, v_a_32_);
lean_dec_ref(v_a_31_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance(lean_object* v_x_51_, lean_object* v_a_52_, lean_object* v_a_53_){
_start:
{
lean_object* v_visibility_x3f_55_; lean_object* v___y_56_; lean_object* v___y_57_; lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_79_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__8));
lean_inc(v_x_51_);
v___x_80_ = l_Lean_Syntax_isOfKind(v_x_51_, v___x_79_);
if (v___x_80_ == 0)
{
lean_object* v___x_81_; lean_object* v___x_82_; 
lean_dec(v_x_51_);
v___x_81_ = l_Lean_Fmt_Error_partialFormatter;
v___x_82_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
lean_ctor_set(v___x_82_, 1, v_a_53_);
return v___x_82_;
}
else
{
lean_object* v___x_83_; lean_object* v___x_84_; uint8_t v___x_85_; 
v___x_83_ = lean_unsigned_to_nat(0u);
v___x_84_ = l_Lean_Syntax_getArg(v_x_51_, v___x_83_);
v___x_85_ = l_Lean_Syntax_isNone(v___x_84_);
if (v___x_85_ == 0)
{
lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_86_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_84_);
v___x_87_ = l_Lean_Syntax_matchesNull(v___x_84_, v___x_86_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; lean_object* v___x_89_; 
lean_dec(v___x_84_);
lean_dec(v_x_51_);
v___x_88_ = l_Lean_Fmt_Error_partialFormatter;
v___x_89_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
lean_ctor_set(v___x_89_, 1, v_a_53_);
return v___x_89_;
}
else
{
lean_object* v_visibility_x3f_90_; lean_object* v___x_91_; 
v_visibility_x3f_90_ = l_Lean_Syntax_getArg(v___x_84_, v___x_83_);
lean_dec(v___x_84_);
v___x_91_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_91_, 0, v_visibility_x3f_90_);
v_visibility_x3f_55_ = v___x_91_;
v___y_56_ = v_a_52_;
v___y_57_ = v_a_53_;
goto v___jp_54_;
}
}
else
{
lean_object* v___x_92_; 
lean_dec(v___x_84_);
v___x_92_ = lean_box(0);
v_visibility_x3f_55_ = v___x_92_;
v___y_56_ = v_a_52_;
v___y_57_ = v_a_53_;
goto v___jp_54_;
}
}
v___jp_54_:
{
lean_object* v___x_58_; lean_object* v_attrKind_59_; lean_object* v___x_60_; uint8_t v___x_61_; 
v___x_58_ = lean_unsigned_to_nat(1u);
v_attrKind_59_ = l_Lean_Syntax_getArg(v_x_51_, v___x_58_);
v___x_60_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4));
lean_inc(v_attrKind_59_);
v___x_61_ = l_Lean_Syntax_isOfKind(v_attrKind_59_, v___x_60_);
if (v___x_61_ == 0)
{
lean_object* v___x_62_; lean_object* v___x_63_; 
lean_dec(v_attrKind_59_);
lean_dec(v_visibility_x3f_55_);
lean_dec(v_x_51_);
v___x_62_ = l_Lean_Fmt_Error_partialFormatter;
v___x_63_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_63_, 0, v___x_62_);
lean_ctor_set(v___x_63_, 1, v___y_57_);
return v___x_63_;
}
else
{
lean_object* v___x_64_; lean_object* v_keywordTk_65_; lean_object* v___x_66_; lean_object* v_type_67_; 
v___x_64_ = lean_unsigned_to_nat(2u);
v_keywordTk_65_ = l_Lean_Syntax_getArg(v_x_51_, v___x_64_);
v___x_66_ = lean_unsigned_to_nat(3u);
v_type_67_ = l_Lean_Syntax_getArg(v_x_51_, v___x_66_);
lean_dec(v_x_51_);
if (!lean_is_scalar(v_visibility_x3f_55_))
{
lean_object* v_val_70_; lean_object* v___x_72_; uint8_t v_isShared_73_; uint8_t v_isSharedCheck_78_; 
v_val_70_ = lean_ctor_get(v_visibility_x3f_55_, 0);
v_isSharedCheck_78_ = !lean_is_exclusive(v_visibility_x3f_55_);
if (v_isSharedCheck_78_ == 0)
{
v___x_72_ = v_visibility_x3f_55_;
v_isShared_73_ = v_isSharedCheck_78_;
goto v_resetjp_71_;
}
else
{
lean_inc(v_val_70_);
lean_dec(v_visibility_x3f_55_);
v___x_72_ = lean_box(0);
v_isShared_73_ = v_isSharedCheck_78_;
goto v_resetjp_71_;
}
v_resetjp_71_:
{
lean_object* v___x_75_; 
if (v_isShared_73_ == 0)
{
v___x_75_ = v___x_72_;
goto v_reusejp_74_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v_val_70_);
v___x_75_ = v_reuseFailAlloc_77_;
goto v_reusejp_74_;
}
v_reusejp_74_:
{
lean_object* v___x_76_; 
v___x_76_ = l_Lean_Fmt_fmtEnsureEvalInstance(v___x_75_, v_attrKind_59_, v_keywordTk_65_, v_type_67_, v___y_56_, v___y_57_);
return v___x_76_;
}
}
}
else
{
lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_68_ = lean_box(0);
v___x_69_ = l_Lean_Fmt_fmtEnsureEvalInstance(v___x_68_, v_attrKind_59_, v_keywordTk_65_, v_type_67_, v___y_56_, v___y_57_);
return v___x_69_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalTermInstance___boxed(lean_object* v_x_93_, lean_object* v_a_94_, lean_object* v_a_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l_Lean_Fmt_fmtEnsureEvalTermInstance(v_x_93_, v_a_94_, v_a_95_);
lean_dec_ref(v_a_94_);
return v_res_96_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1(){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; 
v___x_104_ = l_Lean_Fmt_fmtAttribute;
v___x_105_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__8));
v___x_106_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___closed__2));
v___x_107_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtEnsureEvalTermInstance___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_104_, v___x_105_, v___x_106_, v___x_107_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___boxed(lean_object* v_a_110_){
_start:
{
lean_object* v_res_111_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1();
v_res_111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_111_, 0, _res.v0);
}
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalExprInstance(lean_object* v_x_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v_visibility_x3f_122_; lean_object* v___y_123_; lean_object* v___y_124_; lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_146_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__1));
lean_inc(v_x_118_);
v___x_147_ = l_Lean_Syntax_isOfKind(v_x_118_, v___x_146_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; lean_object* v___x_149_; 
lean_dec(v_x_118_);
v___x_148_ = l_Lean_Fmt_Error_partialFormatter;
v___x_149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_149_, 0, v___x_148_);
lean_ctor_set(v___x_149_, 1, v_a_120_);
return v___x_149_;
}
else
{
lean_object* v___x_150_; lean_object* v___x_151_; uint8_t v___x_152_; 
v___x_150_ = lean_unsigned_to_nat(0u);
v___x_151_ = l_Lean_Syntax_getArg(v_x_118_, v___x_150_);
v___x_152_ = l_Lean_Syntax_isNone(v___x_151_);
if (v___x_152_ == 0)
{
lean_object* v___x_153_; uint8_t v___x_154_; 
v___x_153_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_151_);
v___x_154_ = l_Lean_Syntax_matchesNull(v___x_151_, v___x_153_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; lean_object* v___x_156_; 
lean_dec(v___x_151_);
lean_dec(v_x_118_);
v___x_155_ = l_Lean_Fmt_Error_partialFormatter;
v___x_156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
lean_ctor_set(v___x_156_, 1, v_a_120_);
return v___x_156_;
}
else
{
lean_object* v_visibility_x3f_157_; lean_object* v___x_158_; 
v_visibility_x3f_157_ = l_Lean_Syntax_getArg(v___x_151_, v___x_150_);
lean_dec(v___x_151_);
v___x_158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_158_, 0, v_visibility_x3f_157_);
v_visibility_x3f_122_ = v___x_158_;
v___y_123_ = v_a_119_;
v___y_124_ = v_a_120_;
goto v___jp_121_;
}
}
else
{
lean_object* v___x_159_; 
lean_dec(v___x_151_);
v___x_159_ = lean_box(0);
v_visibility_x3f_122_ = v___x_159_;
v___y_123_ = v_a_119_;
v___y_124_ = v_a_120_;
goto v___jp_121_;
}
}
v___jp_121_:
{
lean_object* v___x_125_; lean_object* v_attrKind_126_; lean_object* v___x_127_; uint8_t v___x_128_; 
v___x_125_ = lean_unsigned_to_nat(1u);
v_attrKind_126_ = l_Lean_Syntax_getArg(v_x_118_, v___x_125_);
v___x_127_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4));
lean_inc(v_attrKind_126_);
v___x_128_ = l_Lean_Syntax_isOfKind(v_attrKind_126_, v___x_127_);
if (v___x_128_ == 0)
{
lean_object* v___x_129_; lean_object* v___x_130_; 
lean_dec(v_attrKind_126_);
lean_dec(v_visibility_x3f_122_);
lean_dec(v_x_118_);
v___x_129_ = l_Lean_Fmt_Error_partialFormatter;
v___x_130_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
lean_ctor_set(v___x_130_, 1, v___y_124_);
return v___x_130_;
}
else
{
lean_object* v___x_131_; lean_object* v_keywordTk_132_; lean_object* v___x_133_; lean_object* v_type_134_; 
v___x_131_ = lean_unsigned_to_nat(2u);
v_keywordTk_132_ = l_Lean_Syntax_getArg(v_x_118_, v___x_131_);
v___x_133_ = lean_unsigned_to_nat(3u);
v_type_134_ = l_Lean_Syntax_getArg(v_x_118_, v___x_133_);
lean_dec(v_x_118_);
if (!lean_is_scalar(v_visibility_x3f_122_))
{
lean_object* v_val_137_; lean_object* v___x_139_; uint8_t v_isShared_140_; uint8_t v_isSharedCheck_145_; 
v_val_137_ = lean_ctor_get(v_visibility_x3f_122_, 0);
v_isSharedCheck_145_ = !lean_is_exclusive(v_visibility_x3f_122_);
if (v_isSharedCheck_145_ == 0)
{
v___x_139_ = v_visibility_x3f_122_;
v_isShared_140_ = v_isSharedCheck_145_;
goto v_resetjp_138_;
}
else
{
lean_inc(v_val_137_);
lean_dec(v_visibility_x3f_122_);
v___x_139_ = lean_box(0);
v_isShared_140_ = v_isSharedCheck_145_;
goto v_resetjp_138_;
}
v_resetjp_138_:
{
lean_object* v___x_142_; 
if (v_isShared_140_ == 0)
{
v___x_142_ = v___x_139_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v_val_137_);
v___x_142_ = v_reuseFailAlloc_144_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
lean_object* v___x_143_; 
v___x_143_ = l_Lean_Fmt_fmtEnsureEvalInstance(v___x_142_, v_attrKind_126_, v_keywordTk_132_, v_type_134_, v___y_123_, v___y_124_);
return v___x_143_;
}
}
}
else
{
lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_135_ = lean_box(0);
v___x_136_ = l_Lean_Fmt_fmtEnsureEvalInstance(v___x_135_, v_attrKind_126_, v_keywordTk_132_, v_type_134_, v___y_123_, v___y_124_);
return v___x_136_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalExprInstance___boxed(lean_object* v_x_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l_Lean_Fmt_fmtEnsureEvalExprInstance(v_x_160_, v_a_161_, v_a_162_);
lean_dec_ref(v_a_161_);
return v_res_163_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1(){
_start:
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_170_ = l_Lean_Fmt_fmtAttribute;
v___x_171_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalExprInstance___closed__1));
v___x_172_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___closed__1));
v___x_173_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtEnsureEvalExprInstance___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_170_, v___x_171_, v___x_172_, v___x_173_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___boxed(lean_object* v_a_176_){
_start:
{
lean_object* v_res_177_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1();
v_res_177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_177_, 0, _res.v0);
}
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalTermExprInstances(lean_object* v_x_184_, lean_object* v_a_185_, lean_object* v_a_186_){
_start:
{
lean_object* v_visibility_x3f_188_; lean_object* v___y_189_; lean_object* v___y_190_; lean_object* v___x_212_; uint8_t v___x_213_; 
v___x_212_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__1));
lean_inc(v_x_184_);
v___x_213_ = l_Lean_Syntax_isOfKind(v_x_184_, v___x_212_);
if (v___x_213_ == 0)
{
lean_object* v___x_214_; lean_object* v___x_215_; 
lean_dec(v_x_184_);
v___x_214_ = l_Lean_Fmt_Error_partialFormatter;
v___x_215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_215_, 0, v___x_214_);
lean_ctor_set(v___x_215_, 1, v_a_186_);
return v___x_215_;
}
else
{
lean_object* v___x_216_; lean_object* v___x_217_; uint8_t v___x_218_; 
v___x_216_ = lean_unsigned_to_nat(0u);
v___x_217_ = l_Lean_Syntax_getArg(v_x_184_, v___x_216_);
v___x_218_ = l_Lean_Syntax_isNone(v___x_217_);
if (v___x_218_ == 0)
{
lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_219_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_217_);
v___x_220_ = l_Lean_Syntax_matchesNull(v___x_217_, v___x_219_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; 
lean_dec(v___x_217_);
lean_dec(v_x_184_);
v___x_221_ = l_Lean_Fmt_Error_partialFormatter;
v___x_222_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_222_, 0, v___x_221_);
lean_ctor_set(v___x_222_, 1, v_a_186_);
return v___x_222_;
}
else
{
lean_object* v_visibility_x3f_223_; lean_object* v___x_224_; 
v_visibility_x3f_223_ = l_Lean_Syntax_getArg(v___x_217_, v___x_216_);
lean_dec(v___x_217_);
v___x_224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_224_, 0, v_visibility_x3f_223_);
v_visibility_x3f_188_ = v___x_224_;
v___y_189_ = v_a_185_;
v___y_190_ = v_a_186_;
goto v___jp_187_;
}
}
else
{
lean_object* v___x_225_; 
lean_dec(v___x_217_);
v___x_225_ = lean_box(0);
v_visibility_x3f_188_ = v___x_225_;
v___y_189_ = v_a_185_;
v___y_190_ = v_a_186_;
goto v___jp_187_;
}
}
v___jp_187_:
{
lean_object* v___x_191_; lean_object* v_attrKind_192_; lean_object* v___x_193_; uint8_t v___x_194_; 
v___x_191_ = lean_unsigned_to_nat(1u);
v_attrKind_192_ = l_Lean_Syntax_getArg(v_x_184_, v___x_191_);
v___x_193_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4));
lean_inc(v_attrKind_192_);
v___x_194_ = l_Lean_Syntax_isOfKind(v_attrKind_192_, v___x_193_);
if (v___x_194_ == 0)
{
lean_object* v___x_195_; lean_object* v___x_196_; 
lean_dec(v_attrKind_192_);
lean_dec(v_visibility_x3f_188_);
lean_dec(v_x_184_);
v___x_195_ = l_Lean_Fmt_Error_partialFormatter;
v___x_196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_196_, 0, v___x_195_);
lean_ctor_set(v___x_196_, 1, v___y_190_);
return v___x_196_;
}
else
{
lean_object* v___x_197_; lean_object* v_keywordTk_198_; lean_object* v___x_199_; lean_object* v_type_200_; 
v___x_197_ = lean_unsigned_to_nat(2u);
v_keywordTk_198_ = l_Lean_Syntax_getArg(v_x_184_, v___x_197_);
v___x_199_ = lean_unsigned_to_nat(3u);
v_type_200_ = l_Lean_Syntax_getArg(v_x_184_, v___x_199_);
lean_dec(v_x_184_);
if (!lean_is_scalar(v_visibility_x3f_188_))
{
lean_object* v_val_203_; lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_211_; 
v_val_203_ = lean_ctor_get(v_visibility_x3f_188_, 0);
v_isSharedCheck_211_ = !lean_is_exclusive(v_visibility_x3f_188_);
if (v_isSharedCheck_211_ == 0)
{
v___x_205_ = v_visibility_x3f_188_;
v_isShared_206_ = v_isSharedCheck_211_;
goto v_resetjp_204_;
}
else
{
lean_inc(v_val_203_);
lean_dec(v_visibility_x3f_188_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_211_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v___x_208_; 
if (v_isShared_206_ == 0)
{
v___x_208_ = v___x_205_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v_val_203_);
v___x_208_ = v_reuseFailAlloc_210_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
lean_object* v___x_209_; 
v___x_209_ = l_Lean_Fmt_fmtEnsureEvalInstance(v___x_208_, v_attrKind_192_, v_keywordTk_198_, v_type_200_, v___y_189_, v___y_190_);
return v___x_209_;
}
}
}
else
{
lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = lean_box(0);
v___x_202_ = l_Lean_Fmt_fmtEnsureEvalInstance(v___x_201_, v_attrKind_192_, v_keywordTk_198_, v_type_200_, v___y_189_, v___y_190_);
return v___x_202_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtEnsureEvalTermExprInstances___boxed(lean_object* v_x_226_, lean_object* v_a_227_, lean_object* v_a_228_){
_start:
{
lean_object* v_res_229_; 
v_res_229_ = l_Lean_Fmt_fmtEnsureEvalTermExprInstances(v_x_226_, v_a_227_, v_a_228_);
lean_dec_ref(v_a_227_);
return v_res_229_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1(){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_236_ = l_Lean_Fmt_fmtAttribute;
v___x_237_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalTermExprInstances___closed__1));
v___x_238_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___closed__1));
v___x_239_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtEnsureEvalTermExprInstances___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_236_, v___x_237_, v___x_238_, v___x_239_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___boxed(lean_object* v_a_242_){
_start:
{
lean_object* v_res_243_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1();
v_res_243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_243_, 0, _res.v0);
}
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeriveEvalExprUsingMeta(lean_object* v_x_250_, lean_object* v_a_251_, lean_object* v_a_252_){
_start:
{
lean_object* v_visibility_x3f_254_; lean_object* v___y_255_; lean_object* v___y_256_; lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_278_ = ((lean_object*)(l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__1));
lean_inc(v_x_250_);
v___x_279_ = l_Lean_Syntax_isOfKind(v_x_250_, v___x_278_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; lean_object* v___x_281_; 
lean_dec(v_x_250_);
v___x_280_ = l_Lean_Fmt_Error_partialFormatter;
v___x_281_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
lean_ctor_set(v___x_281_, 1, v_a_252_);
return v___x_281_;
}
else
{
lean_object* v___x_282_; lean_object* v___x_283_; uint8_t v___x_284_; 
v___x_282_ = lean_unsigned_to_nat(0u);
v___x_283_ = l_Lean_Syntax_getArg(v_x_250_, v___x_282_);
v___x_284_ = l_Lean_Syntax_isNone(v___x_283_);
if (v___x_284_ == 0)
{
lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_285_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_283_);
v___x_286_ = l_Lean_Syntax_matchesNull(v___x_283_, v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; lean_object* v___x_288_; 
lean_dec(v___x_283_);
lean_dec(v_x_250_);
v___x_287_ = l_Lean_Fmt_Error_partialFormatter;
v___x_288_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
lean_ctor_set(v___x_288_, 1, v_a_252_);
return v___x_288_;
}
else
{
lean_object* v_visibility_x3f_289_; lean_object* v___x_290_; 
v_visibility_x3f_289_ = l_Lean_Syntax_getArg(v___x_283_, v___x_282_);
lean_dec(v___x_283_);
v___x_290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_290_, 0, v_visibility_x3f_289_);
v_visibility_x3f_254_ = v___x_290_;
v___y_255_ = v_a_251_;
v___y_256_ = v_a_252_;
goto v___jp_253_;
}
}
else
{
lean_object* v___x_291_; 
lean_dec(v___x_283_);
v___x_291_ = lean_box(0);
v_visibility_x3f_254_ = v___x_291_;
v___y_255_ = v_a_251_;
v___y_256_ = v_a_252_;
goto v___jp_253_;
}
}
v___jp_253_:
{
lean_object* v___x_257_; lean_object* v_attrKind_258_; lean_object* v___x_259_; uint8_t v___x_260_; 
v___x_257_ = lean_unsigned_to_nat(1u);
v_attrKind_258_ = l_Lean_Syntax_getArg(v_x_250_, v___x_257_);
v___x_259_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4));
lean_inc(v_attrKind_258_);
v___x_260_ = l_Lean_Syntax_isOfKind(v_attrKind_258_, v___x_259_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; lean_object* v___x_262_; 
lean_dec(v_attrKind_258_);
lean_dec(v_visibility_x3f_254_);
lean_dec(v_x_250_);
v___x_261_ = l_Lean_Fmt_Error_partialFormatter;
v___x_262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_261_);
lean_ctor_set(v___x_262_, 1, v___y_256_);
return v___x_262_;
}
else
{
lean_object* v___x_263_; lean_object* v_keywordTk_264_; lean_object* v___x_265_; lean_object* v_type_266_; 
v___x_263_ = lean_unsigned_to_nat(2u);
v_keywordTk_264_ = l_Lean_Syntax_getArg(v_x_250_, v___x_263_);
v___x_265_ = lean_unsigned_to_nat(3u);
v_type_266_ = l_Lean_Syntax_getArg(v_x_250_, v___x_265_);
lean_dec(v_x_250_);
if (!lean_is_scalar(v_visibility_x3f_254_))
{
lean_object* v_val_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_277_; 
v_val_269_ = lean_ctor_get(v_visibility_x3f_254_, 0);
v_isSharedCheck_277_ = !lean_is_exclusive(v_visibility_x3f_254_);
if (v_isSharedCheck_277_ == 0)
{
v___x_271_ = v_visibility_x3f_254_;
v_isShared_272_ = v_isSharedCheck_277_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_val_269_);
lean_dec(v_visibility_x3f_254_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_277_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v___x_274_; 
if (v_isShared_272_ == 0)
{
v___x_274_ = v___x_271_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v_val_269_);
v___x_274_ = v_reuseFailAlloc_276_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
lean_object* v___x_275_; 
v___x_275_ = l_Lean_Fmt_fmtEnsureEvalInstance(v___x_274_, v_attrKind_258_, v_keywordTk_264_, v_type_266_, v___y_255_, v___y_256_);
return v___x_275_;
}
}
}
else
{
lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_267_ = lean_box(0);
v___x_268_ = l_Lean_Fmt_fmtEnsureEvalInstance(v___x_267_, v_attrKind_258_, v_keywordTk_264_, v_type_266_, v___y_255_, v___y_256_);
return v___x_268_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___boxed(lean_object* v_x_292_, lean_object* v_a_293_, lean_object* v_a_294_){
_start:
{
lean_object* v_res_295_; 
v_res_295_ = l_Lean_Fmt_fmtDeriveEvalExprUsingMeta(v_x_292_, v_a_293_, v_a_294_);
lean_dec_ref(v_a_293_);
return v_res_295_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1(){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_302_ = l_Lean_Fmt_fmtAttribute;
v___x_303_ = ((lean_object*)(l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___closed__1));
v___x_304_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___closed__1));
v___x_305_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDeriveEvalExprUsingMeta___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_302_, v___x_303_, v___x_304_, v___x_305_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___boxed(lean_object* v_a_308_){
_start:
{
lean_object* v_res_309_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1();
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryOmit(lean_object* v_x_317_, lean_object* v_a_318_, lean_object* v_a_319_){
_start:
{
lean_object* v___x_320_; uint8_t v___x_321_; 
v___x_320_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryOmit___closed__1));
lean_inc(v_x_317_);
v___x_321_ = l_Lean_Syntax_isOfKind(v_x_317_, v___x_320_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; lean_object* v___x_323_; 
lean_dec(v_x_317_);
v___x_322_ = l_Lean_Fmt_Error_partialFormatter;
v___x_323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
lean_ctor_set(v___x_323_, 1, v_a_319_);
return v___x_323_;
}
else
{
lean_object* v___x_324_; lean_object* v_omitTk_325_; lean_object* v___x_326_; 
v___x_324_ = lean_unsigned_to_nat(0u);
v_omitTk_325_ = l_Lean_Syntax_getArg(v_x_317_, v___x_324_);
v___x_326_ = l_Lean_Fmt_fmt(v_omitTk_325_, v_a_318_, v_a_319_);
if (lean_ptr_tag(v___x_326_) == 0)
{
lean_object* v_a_327_; lean_object* v_a_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v_fields_331_; lean_object* v___x_332_; 
v_a_327_ = lean_ctor_get(v___x_326_, 0);
lean_inc(v_a_327_);
v_a_328_ = lean_ctor_get(v___x_326_, 1);
lean_inc(v_a_328_);
lean_dec_ref_known(v___x_326_, 2);
v___x_329_ = lean_unsigned_to_nat(1u);
v___x_330_ = l_Lean_Syntax_getArg(v_x_317_, v___x_329_);
lean_dec(v_x_317_);
v_fields_331_ = l_Lean_Syntax_getArgs(v___x_330_);
lean_dec(v___x_330_);
v___x_332_ = l_Lean_Fmt_fmtTSepArray___redArg(v_fields_331_, v_a_318_, v_a_328_);
if (lean_ptr_tag(v___x_332_) == 0)
{
lean_object* v_a_333_; lean_object* v_a_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_344_; 
v_a_333_ = lean_ctor_get(v___x_332_, 0);
v_a_334_ = lean_ctor_get(v___x_332_, 1);
v_isSharedCheck_344_ = !lean_is_exclusive(v___x_332_);
if (v_isSharedCheck_344_ == 0)
{
v___x_336_ = v___x_332_;
v_isShared_337_ = v_isSharedCheck_344_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_a_334_);
lean_inc(v_a_333_);
lean_dec(v___x_332_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_344_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_338_; uint8_t v___x_339_; lean_object* v___x_340_; lean_object* v___x_342_; 
v___x_338_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryOmit___closed__2));
v___x_339_ = 1;
v___x_340_ = l_Lean_Fmt_Layouts_keywordPrefixedSepFill(v___x_338_, v_a_327_, v_a_333_, v___x_339_);
lean_dec(v_a_333_);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 0, v___x_340_);
v___x_342_ = v___x_336_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_343_, 1, v_a_334_);
v___x_342_ = v_reuseFailAlloc_343_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
return v___x_342_;
}
}
}
else
{
lean_object* v_a_345_; lean_object* v_a_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_353_; 
lean_dec(v_a_327_);
v_a_345_ = lean_ctor_get(v___x_332_, 0);
v_a_346_ = lean_ctor_get(v___x_332_, 1);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_332_);
if (v_isSharedCheck_353_ == 0)
{
v___x_348_ = v___x_332_;
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_a_346_);
lean_inc(v_a_345_);
lean_dec(v___x_332_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_351_; 
if (v_isShared_349_ == 0)
{
v___x_351_ = v___x_348_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v_a_345_);
lean_ctor_set(v_reuseFailAlloc_352_, 1, v_a_346_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
return v___x_351_;
}
}
}
}
else
{
lean_dec(v_x_317_);
return v___x_326_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryOmit___boxed(lean_object* v_x_354_, lean_object* v_a_355_, lean_object* v_a_356_){
_start:
{
lean_object* v_res_357_; 
v_res_357_ = l_Lean_Fmt_fmtConfigEntryOmit(v_x_354_, v_a_355_, v_a_356_);
lean_dec_ref(v_a_355_);
return v_res_357_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1(){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_364_ = l_Lean_Fmt_fmtAttribute;
v___x_365_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryOmit___closed__1));
v___x_366_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___closed__1));
v___x_367_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConfigEntryOmit___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_364_, v___x_365_, v___x_366_, v___x_367_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___boxed(lean_object* v_a_370_){
_start:
{
lean_object* v_res_371_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1();
v_res_371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_371_, 0, _res.v0);
}
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix(lean_object* v_x_381_, lean_object* v_a_382_, lean_object* v_a_383_){
_start:
{
lean_object* v___x_384_; uint8_t v___x_385_; 
v___x_384_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1));
lean_inc(v_x_381_);
v___x_385_ = l_Lean_Syntax_isOfKind(v_x_381_, v___x_384_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; lean_object* v___x_387_; 
lean_dec(v_x_381_);
v___x_386_ = l_Lean_Fmt_Error_partialFormatter;
v___x_387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
lean_ctor_set(v___x_387_, 1, v_a_383_);
return v___x_387_;
}
else
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v_dotTk_x3f_391_; lean_object* v_starTk_x3f_392_; lean_object* v___y_393_; lean_object* v___y_394_; lean_object* v___x_417_; uint8_t v___x_418_; 
v___x_388_ = lean_unsigned_to_nat(0u);
v___x_389_ = l_Lean_Syntax_getArg(v_x_381_, v___x_388_);
v___x_417_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__3));
lean_inc(v___x_389_);
v___x_418_ = l_Lean_Syntax_isOfKind(v___x_389_, v___x_417_);
if (v___x_418_ == 0)
{
lean_object* v___x_419_; lean_object* v___x_420_; 
lean_dec(v___x_389_);
lean_dec(v_x_381_);
v___x_419_ = l_Lean_Fmt_Error_partialFormatter;
v___x_420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_420_, 0, v___x_419_);
lean_ctor_set(v___x_420_, 1, v_a_383_);
return v___x_420_;
}
else
{
lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v___x_423_; 
v___x_421_ = lean_unsigned_to_nat(1u);
v___x_422_ = l_Lean_Syntax_getArg(v_x_381_, v___x_421_);
lean_dec(v_x_381_);
v___x_423_ = l_Lean_Syntax_isNone(v___x_422_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; uint8_t v___x_425_; 
v___x_424_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_422_);
v___x_425_ = l_Lean_Syntax_matchesNull(v___x_422_, v___x_424_);
if (v___x_425_ == 0)
{
lean_object* v___x_426_; lean_object* v___x_427_; 
lean_dec(v___x_422_);
lean_dec(v___x_389_);
v___x_426_ = l_Lean_Fmt_Error_partialFormatter;
v___x_427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
lean_ctor_set(v___x_427_, 1, v_a_383_);
return v___x_427_;
}
else
{
lean_object* v_dotTk_x3f_428_; lean_object* v_starTk_x3f_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v_dotTk_x3f_428_ = l_Lean_Syntax_getArg(v___x_422_, v___x_388_);
v_starTk_x3f_429_ = l_Lean_Syntax_getArg(v___x_422_, v___x_421_);
lean_dec(v___x_422_);
v___x_430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_430_, 0, v_dotTk_x3f_428_);
v___x_431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_431_, 0, v_starTk_x3f_429_);
v_dotTk_x3f_391_ = v___x_430_;
v_starTk_x3f_392_ = v___x_431_;
v___y_393_ = v_a_382_;
v___y_394_ = v_a_383_;
goto v___jp_390_;
}
}
else
{
lean_object* v___x_432_; 
lean_dec(v___x_422_);
v___x_432_ = lean_box(0);
v_dotTk_x3f_391_ = v___x_432_;
v_starTk_x3f_392_ = v___x_432_;
v___y_393_ = v_a_382_;
v___y_394_ = v_a_383_;
goto v___jp_390_;
}
}
v___jp_390_:
{
lean_object* v___x_395_; 
v___x_395_ = l_Lean_Fmt_fmt(v___x_389_, v___y_393_, v___y_394_);
if (lean_ptr_tag(v___x_395_) == 0)
{
lean_object* v_a_396_; lean_object* v_a_397_; lean_object* v___x_398_; 
v_a_396_ = lean_ctor_get(v___x_395_, 0);
lean_inc(v_a_396_);
v_a_397_ = lean_ctor_get(v___x_395_, 1);
lean_inc(v_a_397_);
lean_dec_ref_known(v___x_395_, 2);
v___x_398_ = l_Lean_Fmt_fmt_x3f(v_dotTk_x3f_391_, v___y_393_, v_a_397_);
if (lean_ptr_tag(v___x_398_) == 0)
{
lean_object* v_a_399_; lean_object* v_a_400_; lean_object* v___x_401_; 
v_a_399_ = lean_ctor_get(v___x_398_, 0);
lean_inc(v_a_399_);
v_a_400_ = lean_ctor_get(v___x_398_, 1);
lean_inc(v_a_400_);
lean_dec_ref_known(v___x_398_, 2);
v___x_401_ = l_Lean_Fmt_fmt_x3f(v_starTk_x3f_392_, v___y_393_, v_a_400_);
if (lean_ptr_tag(v___x_401_) == 0)
{
lean_object* v_a_402_; lean_object* v_a_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_416_; 
v_a_402_ = lean_ctor_get(v___x_401_, 0);
v_a_403_ = lean_ctor_get(v___x_401_, 1);
v_isSharedCheck_416_ = !lean_is_exclusive(v___x_401_);
if (v_isSharedCheck_416_ == 0)
{
v___x_405_ = v___x_401_;
v_isShared_406_ = v_isSharedCheck_416_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_a_403_);
lean_inc(v_a_402_);
lean_dec(v___x_401_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_416_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_414_; 
v___x_407_ = lean_unsigned_to_nat(3u);
v___x_408_ = lean_mk_empty_array_with_capacity(v___x_407_);
v___x_409_ = lean_array_push(v___x_408_, v_a_396_);
v___x_410_ = lean_array_push(v___x_409_, v_a_399_);
v___x_411_ = lean_array_push(v___x_410_, v_a_402_);
v___x_412_ = l_Lean_Fmt_Layouts_atomic(v___x_411_);
lean_dec_ref(v___x_411_);
if (v_isShared_406_ == 0)
{
lean_ctor_set(v___x_405_, 0, v___x_412_);
v___x_414_ = v___x_405_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_415_; 
v_reuseFailAlloc_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_415_, 0, v___x_412_);
lean_ctor_set(v_reuseFailAlloc_415_, 1, v_a_403_);
v___x_414_ = v_reuseFailAlloc_415_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
return v___x_414_;
}
}
}
else
{
lean_dec(v_a_399_);
lean_dec(v_a_396_);
return v___x_401_;
}
}
else
{
lean_dec(v_a_396_);
lean_dec(v_starTk_x3f_392_);
return v___x_398_;
}
}
else
{
lean_dec(v_starTk_x3f_392_);
lean_dec(v_dotTk_x3f_391_);
return v___x_395_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___boxed(lean_object* v_x_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix(v_x_433_, v_a_434_, v_a_435_);
lean_dec_ref(v_a_434_);
return v_res_436_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1(){
_start:
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_443_ = l_Lean_Fmt_fmtAttribute;
v___x_444_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1));
v___x_445_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___closed__1));
v___x_446_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_443_, v___x_444_, v___x_445_, v___x_446_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___boxed(lean_object* v_a_449_){
_start:
{
lean_object* v_res_450_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1();
v_res_450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_450_, 0, _res.v0);
}
return v_res_450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKey(lean_object* v_x_463_, lean_object* v_a_464_, lean_object* v_a_465_){
_start:
{
lean_object* v___x_466_; uint8_t v___x_467_; 
v___x_466_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1));
lean_inc(v_x_463_);
v___x_467_ = l_Lean_Syntax_isOfKind(v_x_463_, v___x_466_);
if (v___x_467_ == 0)
{
lean_object* v___x_468_; lean_object* v___x_469_; 
lean_dec(v_x_463_);
v___x_468_ = l_Lean_Fmt_Error_partialFormatter;
v___x_469_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_469_, 0, v___x_468_);
lean_ctor_set(v___x_469_, 1, v_a_465_);
return v___x_469_;
}
else
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
v___x_470_ = lean_unsigned_to_nat(0u);
v___x_471_ = l_Lean_Syntax_getArg(v_x_463_, v___x_470_);
lean_dec(v_x_463_);
v___x_472_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__1));
lean_inc(v___x_471_);
v___x_473_ = l_Lean_Syntax_isOfKind(v___x_471_, v___x_472_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_474_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__3));
lean_inc(v___x_471_);
v___x_475_ = l_Lean_Syntax_isOfKind(v___x_471_, v___x_474_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; lean_object* v___x_477_; 
lean_dec(v___x_471_);
v___x_476_ = l_Lean_Fmt_Error_partialFormatter;
v___x_477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
lean_ctor_set(v___x_477_, 1, v_a_465_);
return v___x_477_;
}
else
{
lean_object* v___x_478_; 
v___x_478_ = l_Lean_Fmt_fmt(v___x_471_, v_a_464_, v_a_465_);
return v___x_478_;
}
}
else
{
lean_object* v___x_479_; 
v___x_479_ = l_Lean_Fmt_fmt(v___x_471_, v_a_464_, v_a_465_);
return v___x_479_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandlerKey___boxed(lean_object* v_x_480_, lean_object* v_a_481_, lean_object* v_a_482_){
_start:
{
lean_object* v_res_483_; 
v_res_483_ = l_Lean_Fmt_fmtConfigEntryHandlerKey(v_x_480_, v_a_481_, v_a_482_);
lean_dec_ref(v_a_481_);
return v_res_483_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1(){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_490_ = l_Lean_Fmt_fmtAttribute;
v___x_491_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1));
v___x_492_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___closed__1));
v___x_493_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConfigEntryHandlerKey___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_490_, v___x_491_, v___x_492_, v___x_493_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___boxed(lean_object* v_a_496_){
_start:
{
lean_object* v_res_497_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1();
v_res_497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_497_, 0, _res.v0);
}
return v_res_497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandler(lean_object* v_x_504_, lean_object* v_a_505_, lean_object* v_a_506_){
_start:
{
lean_object* v___x_507_; uint8_t v___x_508_; 
v___x_507_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandler___closed__1));
lean_inc(v_x_504_);
v___x_508_ = l_Lean_Syntax_isOfKind(v_x_504_, v___x_507_);
if (v___x_508_ == 0)
{
lean_object* v___x_509_; lean_object* v___x_510_; 
lean_dec(v_x_504_);
v___x_509_ = l_Lean_Fmt_Error_partialFormatter;
v___x_510_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_510_, 0, v___x_509_);
lean_ctor_set(v___x_510_, 1, v_a_506_);
return v___x_510_;
}
else
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; uint8_t v___x_514_; 
v___x_511_ = lean_unsigned_to_nat(1u);
v___x_512_ = l_Lean_Syntax_getArg(v_x_504_, v___x_511_);
v___x_513_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKey___closed__1));
lean_inc(v___x_512_);
v___x_514_ = l_Lean_Syntax_isOfKind(v___x_512_, v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; 
lean_dec(v___x_512_);
lean_dec(v_x_504_);
v___x_515_ = l_Lean_Fmt_Error_partialFormatter;
v___x_516_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_516_, 0, v___x_515_);
lean_ctor_set(v___x_516_, 1, v_a_506_);
return v___x_516_;
}
else
{
lean_object* v___x_517_; lean_object* v_optionTk_518_; lean_object* v___x_519_; 
v___x_517_ = lean_unsigned_to_nat(0u);
v_optionTk_518_ = l_Lean_Syntax_getArg(v_x_504_, v___x_517_);
v___x_519_ = l_Lean_Fmt_fmt(v_optionTk_518_, v_a_505_, v_a_506_);
if (lean_ptr_tag(v___x_519_) == 0)
{
lean_object* v_a_520_; lean_object* v_a_521_; lean_object* v___x_522_; 
v_a_520_ = lean_ctor_get(v___x_519_, 0);
lean_inc(v_a_520_);
v_a_521_ = lean_ctor_get(v___x_519_, 1);
lean_inc(v_a_521_);
lean_dec_ref_known(v___x_519_, 2);
v___x_522_ = l_Lean_Fmt_fmt(v___x_512_, v_a_505_, v_a_521_);
if (lean_ptr_tag(v___x_522_) == 0)
{
lean_object* v_a_523_; lean_object* v_a_524_; lean_object* v___x_525_; lean_object* v_colonEqTk_526_; lean_object* v___x_527_; 
v_a_523_ = lean_ctor_get(v___x_522_, 0);
lean_inc(v_a_523_);
v_a_524_ = lean_ctor_get(v___x_522_, 1);
lean_inc(v_a_524_);
lean_dec_ref_known(v___x_522_, 2);
v___x_525_ = lean_unsigned_to_nat(2u);
v_colonEqTk_526_ = l_Lean_Syntax_getArg(v_x_504_, v___x_525_);
v___x_527_ = l_Lean_Fmt_fmt(v_colonEqTk_526_, v_a_505_, v_a_524_);
if (lean_ptr_tag(v___x_527_) == 0)
{
lean_object* v_a_528_; lean_object* v_a_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; 
v_a_528_ = lean_ctor_get(v___x_527_, 0);
lean_inc(v_a_528_);
v_a_529_ = lean_ctor_get(v___x_527_, 1);
lean_inc(v_a_529_);
lean_dec_ref_known(v___x_527_, 2);
v___x_530_ = lean_unsigned_to_nat(3u);
v___x_531_ = l_Lean_Syntax_getArg(v_x_504_, v___x_530_);
lean_dec(v_x_504_);
v___x_532_ = l_Lean_Fmt_fmt(v___x_531_, v_a_505_, v_a_529_);
if (lean_ptr_tag(v___x_532_) == 0)
{
lean_object* v_a_533_; lean_object* v_a_534_; lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_548_; 
v_a_533_ = lean_ctor_get(v___x_532_, 0);
v_a_534_ = lean_ctor_get(v___x_532_, 1);
v_isSharedCheck_548_ = !lean_is_exclusive(v___x_532_);
if (v_isSharedCheck_548_ == 0)
{
v___x_536_ = v___x_532_;
v_isShared_537_ = v_isSharedCheck_548_;
goto v_resetjp_535_;
}
else
{
lean_inc(v_a_534_);
lean_inc(v_a_533_);
lean_dec(v___x_532_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_548_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; uint8_t v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_546_; 
v___x_538_ = lean_mk_empty_array_with_capacity(v___x_525_);
v___x_539_ = lean_array_push(v___x_538_, v_a_520_);
v___x_540_ = lean_array_push(v___x_539_, v_a_523_);
v___x_541_ = 0;
v___x_542_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_542_, 0, v___x_514_);
lean_ctor_set_uint8(v___x_542_, 1, v___x_541_);
lean_ctor_set_uint8(v___x_542_, 2, v___x_541_);
lean_ctor_set_uint8(v___x_542_, 3, v___x_541_);
v___x_543_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_540_, v___x_542_);
v___x_544_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_543_, v_a_528_, v_a_533_, v___x_541_);
if (v_isShared_537_ == 0)
{
lean_ctor_set(v___x_536_, 0, v___x_544_);
v___x_546_ = v___x_536_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v___x_544_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v_a_534_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
return v___x_546_;
}
}
}
else
{
lean_dec(v_a_528_);
lean_dec(v_a_523_);
lean_dec(v_a_520_);
return v___x_532_;
}
}
else
{
lean_dec(v_a_523_);
lean_dec(v_a_520_);
lean_dec(v_x_504_);
return v___x_527_;
}
}
else
{
lean_dec(v_a_520_);
lean_dec(v_x_504_);
return v___x_522_;
}
}
else
{
lean_dec(v___x_512_);
lean_dec(v_x_504_);
return v___x_519_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntryHandler___boxed(lean_object* v_x_549_, lean_object* v_a_550_, lean_object* v_a_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_Lean_Fmt_fmtConfigEntryHandler(v_x_549_, v_a_550_, v_a_551_);
lean_dec_ref(v_a_550_);
return v_res_552_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1(){
_start:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_559_ = l_Lean_Fmt_fmtAttribute;
v___x_560_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandler___closed__1));
v___x_561_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___closed__1));
v___x_562_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConfigEntryHandler___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_559_, v___x_560_, v___x_561_, v___x_562_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___boxed(lean_object* v_a_565_){
_start:
{
lean_object* v_res_566_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1();
v_res_566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_566_, 0, _res.v0);
}
return v_res_566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntry(lean_object* v_x_573_, lean_object* v_a_574_, lean_object* v_a_575_){
_start:
{
lean_object* v___x_576_; uint8_t v___x_577_; 
v___x_576_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntry___closed__1));
lean_inc(v_x_573_);
v___x_577_ = l_Lean_Syntax_isOfKind(v_x_573_, v___x_576_);
if (v___x_577_ == 0)
{
lean_object* v___x_578_; lean_object* v___x_579_; 
lean_dec(v_x_573_);
v___x_578_ = l_Lean_Fmt_Error_partialFormatter;
v___x_579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_579_, 0, v___x_578_);
lean_ctor_set(v___x_579_, 1, v_a_575_);
return v___x_579_;
}
else
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_580_ = lean_unsigned_to_nat(0u);
v___x_581_ = l_Lean_Syntax_getArg(v_x_573_, v___x_580_);
lean_dec(v_x_573_);
v___x_582_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryOmit___closed__1));
lean_inc(v___x_581_);
v___x_583_ = l_Lean_Syntax_isOfKind(v___x_581_, v___x_582_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_584_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandler___closed__1));
lean_inc(v___x_581_);
v___x_585_ = l_Lean_Syntax_isOfKind(v___x_581_, v___x_584_);
if (v___x_585_ == 0)
{
lean_object* v___x_586_; lean_object* v___x_587_; 
lean_dec(v___x_581_);
v___x_586_ = l_Lean_Fmt_Error_partialFormatter;
v___x_587_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_587_, 0, v___x_586_);
lean_ctor_set(v___x_587_, 1, v_a_575_);
return v___x_587_;
}
else
{
lean_object* v___x_588_; 
v___x_588_ = l_Lean_Fmt_fmt(v___x_581_, v_a_574_, v_a_575_);
return v___x_588_;
}
}
else
{
lean_object* v___x_589_; 
v___x_589_ = l_Lean_Fmt_fmt(v___x_581_, v_a_574_, v_a_575_);
return v___x_589_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConfigEntry___boxed(lean_object* v_x_590_, lean_object* v_a_591_, lean_object* v_a_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Lean_Fmt_fmtConfigEntry(v_x_590_, v_a_591_, v_a_592_);
lean_dec_ref(v_a_591_);
return v_res_593_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1(){
_start:
{
lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_600_ = l_Lean_Fmt_fmtAttribute;
v___x_601_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntry___closed__1));
v___x_602_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___closed__1));
v___x_603_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConfigEntry___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_600_, v___x_601_, v___x_602_, v___x_603_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___boxed(lean_object* v_a_606_){
_start:
{
lean_object* v_res_607_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1();
v_res_607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_607_, 0, _res.v0);
}
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithConfigEntries(lean_object* v_signature_615_, lean_object* v_configEntries_x3f_616_, lean_object* v_a_617_, lean_object* v_a_618_){
_start:
{
if (lean_obj_tag(v_configEntries_x3f_616_) == 1)
{
lean_object* v_val_619_; lean_object* v___x_620_; uint8_t v___x_621_; 
v_val_619_ = lean_ctor_get(v_configEntries_x3f_616_, 0);
lean_inc_n(v_val_619_, 2);
lean_dec_ref_known(v_configEntries_x3f_616_, 1);
v___x_620_ = ((lean_object*)(l_Lean_Fmt_fmtWithConfigEntries___closed__1));
v___x_621_ = l_Lean_Syntax_isOfKind(v_val_619_, v___x_620_);
if (v___x_621_ == 0)
{
lean_object* v___x_622_; lean_object* v___x_623_; 
lean_dec(v_val_619_);
lean_dec_ref(v_signature_615_);
v___x_622_ = l_Lean_Fmt_Error_partialFormatter;
v___x_623_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_623_, 0, v___x_622_);
lean_ctor_set(v___x_623_, 1, v_a_618_);
return v___x_623_;
}
else
{
lean_object* v___x_624_; lean_object* v_whereTk_625_; lean_object* v___x_626_; 
v___x_624_ = lean_unsigned_to_nat(0u);
v_whereTk_625_ = l_Lean_Syntax_getArg(v_val_619_, v___x_624_);
v___x_626_ = l_Lean_Fmt_fmt(v_whereTk_625_, v_a_617_, v_a_618_);
if (lean_ptr_tag(v___x_626_) == 0)
{
lean_object* v_a_627_; lean_object* v_a_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v_entries_632_; lean_object* v___x_633_; lean_object* v___x_634_; 
v_a_627_ = lean_ctor_get(v___x_626_, 0);
lean_inc(v_a_627_);
v_a_628_ = lean_ctor_get(v___x_626_, 1);
lean_inc(v_a_628_);
lean_dec_ref_known(v___x_626_, 2);
v___x_629_ = lean_unsigned_to_nat(1u);
v___x_630_ = l_Lean_Syntax_getArg(v_val_619_, v___x_629_);
lean_dec(v_val_619_);
v___x_631_ = ((lean_object*)(l_Lean_Fmt_fmtWithConfigEntries___closed__2));
v_entries_632_ = l_Lean_Syntax_getArgs(v___x_630_);
lean_dec(v___x_630_);
v___x_633_ = lean_box(0);
v___x_634_ = l_Lean_Fmt_fmtSeq___redArg(v___x_631_, v_entries_632_, v___x_633_, v_a_617_, v_a_628_);
lean_dec_ref(v_entries_632_);
if (lean_ptr_tag(v___x_634_) == 0)
{
lean_object* v_a_635_; lean_object* v_a_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_644_; 
v_a_635_ = lean_ctor_get(v___x_634_, 0);
v_a_636_ = lean_ctor_get(v___x_634_, 1);
v_isSharedCheck_644_ = !lean_is_exclusive(v___x_634_);
if (v_isSharedCheck_644_ == 0)
{
v___x_638_ = v___x_634_;
v_isShared_639_ = v_isSharedCheck_644_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_a_636_);
lean_inc(v_a_635_);
lean_dec(v___x_634_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_644_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v___x_640_; lean_object* v___x_642_; 
v___x_640_ = l_Lean_Fmt_Layouts_whereDeclaration(v_signature_615_, v_a_627_, v_a_635_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 0, v___x_640_);
v___x_642_ = v___x_638_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v___x_640_);
lean_ctor_set(v_reuseFailAlloc_643_, 1, v_a_636_);
v___x_642_ = v_reuseFailAlloc_643_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
return v___x_642_;
}
}
}
else
{
lean_dec(v_a_627_);
lean_dec_ref(v_signature_615_);
return v___x_634_;
}
}
else
{
lean_dec(v_val_619_);
lean_dec_ref(v_signature_615_);
return v___x_626_;
}
}
}
else
{
lean_object* v___x_645_; 
lean_dec(v_configEntries_x3f_616_);
v___x_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_645_, 0, v_signature_615_);
lean_ctor_set(v___x_645_, 1, v_a_618_);
return v___x_645_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithConfigEntries___boxed(lean_object* v_signature_646_, lean_object* v_configEntries_x3f_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_Lean_Fmt_fmtWithConfigEntries(v_signature_646_, v_configEntries_x3f_647_, v_a_648_, v_a_649_);
lean_dec_ref(v_a_648_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDefEvalConfigItemCmd_spec__0(size_t v_sz_651_, size_t v_i_652_, lean_object* v_bs_653_){
_start:
{
uint8_t v___x_654_; 
v___x_654_ = lean_usize_dec_lt(v_i_652_, v_sz_651_);
if (v___x_654_ == 0)
{
lean_object* v___x_655_; 
v___x_655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_655_, 0, v_bs_653_);
return v___x_655_;
}
else
{
lean_object* v_v_656_; lean_object* v___x_657_; lean_object* v_bs_x27_658_; size_t v___x_659_; size_t v___x_660_; lean_object* v___x_661_; 
v_v_656_ = lean_array_uget(v_bs_653_, v_i_652_);
v___x_657_ = lean_unsigned_to_nat(0u);
v_bs_x27_658_ = lean_array_uset(v_bs_653_, v_i_652_, v___x_657_);
v___x_659_ = ((size_t)1ULL);
v___x_660_ = lean_usize_add(v_i_652_, v___x_659_);
v___x_661_ = lean_array_uset(v_bs_x27_658_, v_i_652_, v_v_656_);
v_i_652_ = v___x_660_;
v_bs_653_ = v___x_661_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDefEvalConfigItemCmd_spec__0___boxed(lean_object* v_sz_663_, lean_object* v_i_664_, lean_object* v_bs_665_){
_start:
{
size_t v_sz_boxed_666_; size_t v_i_boxed_667_; lean_object* v_res_668_; 
v_sz_boxed_666_ = lean_unbox_usize(v_sz_663_);
lean_dec(v_sz_663_);
v_i_boxed_667_ = lean_unbox_usize(v_i_664_);
lean_dec(v_i_664_);
v_res_668_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDefEvalConfigItemCmd_spec__0(v_sz_boxed_666_, v_i_boxed_667_, v_bs_665_);
return v_res_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDefEvalConfigItemCmd(lean_object* v_x_682_, lean_object* v_a_683_, lean_object* v_a_684_){
_start:
{
lean_object* v___y_686_; lean_object* v___y_687_; lean_object* v___y_688_; lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___y_691_; lean_object* v___y_692_; lean_object* v___y_693_; lean_object* v___x_699_; uint8_t v___x_700_; lean_object* v___y_702_; lean_object* v___y_703_; lean_object* v___y_704_; lean_object* v___y_705_; lean_object* v___y_706_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v___y_709_; lean_object* v___y_710_; lean_object* v_configEntries_x3f_711_; lean_object* v___y_712_; lean_object* v___y_713_; 
v___x_699_ = ((lean_object*)(l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__1));
lean_inc(v_x_682_);
v___x_700_ = l_Lean_Syntax_isOfKind(v_x_682_, v___x_699_);
if (v___x_700_ == 0)
{
lean_object* v___x_764_; lean_object* v___x_765_; 
lean_dec(v_x_682_);
v___x_764_ = l_Lean_Fmt_Error_partialFormatter;
v___x_765_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_765_, 0, v___x_764_);
lean_ctor_set(v___x_765_, 1, v_a_684_);
return v___x_765_;
}
else
{
lean_object* v___x_766_; lean_object* v___y_768_; lean_object* v___y_769_; lean_object* v_visibility_x3f_770_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v_docComment_x3f_823_; lean_object* v___y_824_; lean_object* v___y_825_; lean_object* v___x_835_; uint8_t v___x_836_; 
v___x_766_ = lean_unsigned_to_nat(0u);
v___x_835_ = l_Lean_Syntax_getArg(v_x_682_, v___x_766_);
v___x_836_ = l_Lean_Syntax_isNone(v___x_835_);
if (v___x_836_ == 0)
{
lean_object* v___x_837_; uint8_t v___x_838_; 
v___x_837_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_835_);
v___x_838_ = l_Lean_Syntax_matchesNull(v___x_835_, v___x_837_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; lean_object* v___x_840_; 
lean_dec(v___x_835_);
lean_dec(v_x_682_);
v___x_839_ = l_Lean_Fmt_Error_partialFormatter;
v___x_840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_840_, 0, v___x_839_);
lean_ctor_set(v___x_840_, 1, v_a_684_);
return v___x_840_;
}
else
{
lean_object* v_docComment_x3f_841_; lean_object* v___x_842_; uint8_t v___x_843_; 
v_docComment_x3f_841_ = l_Lean_Syntax_getArg(v___x_835_, v___x_766_);
lean_dec(v___x_835_);
v___x_842_ = ((lean_object*)(l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4));
lean_inc(v_docComment_x3f_841_);
v___x_843_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_841_, v___x_842_);
if (v___x_843_ == 0)
{
lean_object* v___x_844_; lean_object* v___x_845_; 
lean_dec(v_docComment_x3f_841_);
lean_dec(v_x_682_);
v___x_844_ = l_Lean_Fmt_Error_partialFormatter;
v___x_845_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_845_, 0, v___x_844_);
lean_ctor_set(v___x_845_, 1, v_a_684_);
return v___x_845_;
}
else
{
lean_object* v___x_846_; 
v___x_846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_846_, 0, v_docComment_x3f_841_);
v_docComment_x3f_823_ = v___x_846_;
v___y_824_ = v_a_683_;
v___y_825_ = v_a_684_;
goto v___jp_822_;
}
}
}
else
{
lean_object* v___x_847_; 
lean_dec(v___x_835_);
v___x_847_ = lean_box(0);
v_docComment_x3f_823_ = v___x_847_;
v___y_824_ = v_a_683_;
v___y_825_ = v_a_684_;
goto v___jp_822_;
}
v___jp_767_:
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; uint8_t v___x_776_; 
v___x_773_ = lean_unsigned_to_nat(2u);
v___x_774_ = l_Lean_Syntax_getArg(v_x_682_, v___x_773_);
v___x_775_ = ((lean_object*)(l_Lean_Fmt_fmtEnsureEvalTermInstance___closed__4));
lean_inc(v___x_774_);
v___x_776_ = l_Lean_Syntax_isOfKind(v___x_774_, v___x_775_);
if (v___x_776_ == 0)
{
lean_object* v___x_777_; lean_object* v___x_778_; 
lean_dec(v___x_774_);
lean_dec(v_visibility_x3f_770_);
lean_dec(v___y_768_);
lean_dec(v_x_682_);
v___x_777_ = l_Lean_Fmt_Error_partialFormatter;
v___x_778_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
lean_ctor_set(v___x_778_, 1, v___y_772_);
return v___x_778_;
}
else
{
lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v___x_779_ = lean_unsigned_to_nat(4u);
v___x_780_ = l_Lean_Syntax_getArg(v_x_682_, v___x_779_);
v___x_781_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__3));
lean_inc(v___x_780_);
v___x_782_ = l_Lean_Syntax_isOfKind(v___x_780_, v___x_781_);
if (v___x_782_ == 0)
{
lean_object* v___x_783_; lean_object* v___x_784_; 
lean_dec(v___x_780_);
lean_dec(v___x_774_);
lean_dec(v_visibility_x3f_770_);
lean_dec(v___y_768_);
lean_dec(v_x_682_);
v___x_783_ = l_Lean_Fmt_Error_partialFormatter;
v___x_784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_784_, 0, v___x_783_);
lean_ctor_set(v___x_784_, 1, v___y_772_);
return v___x_784_;
}
else
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; size_t v_sz_788_; size_t v___x_789_; lean_object* v___x_790_; 
v___x_785_ = lean_unsigned_to_nat(5u);
v___x_786_ = l_Lean_Syntax_getArg(v_x_682_, v___x_785_);
v___x_787_ = l_Lean_Syntax_getArgs(v___x_786_);
lean_dec(v___x_786_);
v_sz_788_ = lean_array_size(v___x_787_);
v___x_789_ = ((size_t)0ULL);
v___x_790_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDefEvalConfigItemCmd_spec__0(v_sz_788_, v___x_789_, v___x_787_);
if (!lean_is_scalar(v___x_790_))
{
lean_object* v_val_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_821_; 
v_val_793_ = lean_ctor_get(v___x_790_, 0);
v_isSharedCheck_821_ = !lean_is_exclusive(v___x_790_);
if (v_isSharedCheck_821_ == 0)
{
v___x_795_ = v___x_790_;
v_isShared_796_ = v_isSharedCheck_821_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_val_793_);
lean_dec(v___x_790_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_821_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_797_; lean_object* v___x_798_; uint8_t v___x_799_; 
v___x_797_ = lean_unsigned_to_nat(7u);
v___x_798_ = l_Lean_Syntax_getArg(v_x_682_, v___x_797_);
lean_inc(v___x_798_);
v___x_799_ = l_Lean_Syntax_isOfKind(v___x_798_, v___x_781_);
if (v___x_799_ == 0)
{
lean_object* v___x_800_; lean_object* v___x_801_; 
lean_dec(v___x_798_);
lean_del_object(v___x_795_);
lean_dec(v_val_793_);
lean_dec(v___x_780_);
lean_dec(v___x_774_);
lean_dec(v_visibility_x3f_770_);
lean_dec(v___y_768_);
lean_dec(v_x_682_);
v___x_800_ = l_Lean_Fmt_Error_partialFormatter;
v___x_801_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_801_, 0, v___x_800_);
lean_ctor_set(v___x_801_, 1, v___y_772_);
return v___x_801_;
}
else
{
lean_object* v___x_802_; lean_object* v_defTk_803_; lean_object* v___x_804_; lean_object* v_forTk_805_; lean_object* v___x_806_; lean_object* v___x_807_; uint8_t v___x_808_; 
v___x_802_ = lean_unsigned_to_nat(3u);
v_defTk_803_ = l_Lean_Syntax_getArg(v_x_682_, v___x_802_);
v___x_804_ = lean_unsigned_to_nat(6u);
v_forTk_805_ = l_Lean_Syntax_getArg(v_x_682_, v___x_804_);
v___x_806_ = lean_unsigned_to_nat(8u);
v___x_807_ = l_Lean_Syntax_getArg(v_x_682_, v___x_806_);
lean_dec(v_x_682_);
v___x_808_ = l_Lean_Syntax_isNone(v___x_807_);
if (v___x_808_ == 0)
{
uint8_t v___x_809_; 
lean_inc(v___x_807_);
v___x_809_ = l_Lean_Syntax_matchesNull(v___x_807_, v___y_769_);
if (v___x_809_ == 0)
{
lean_object* v___x_810_; lean_object* v___x_811_; 
lean_dec(v___x_807_);
lean_dec(v_forTk_805_);
lean_dec(v_defTk_803_);
lean_dec(v___x_798_);
lean_del_object(v___x_795_);
lean_dec(v_val_793_);
lean_dec(v___x_780_);
lean_dec(v___x_774_);
lean_dec(v_visibility_x3f_770_);
lean_dec(v___y_768_);
v___x_810_ = l_Lean_Fmt_Error_partialFormatter;
v___x_811_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_811_, 0, v___x_810_);
lean_ctor_set(v___x_811_, 1, v___y_772_);
return v___x_811_;
}
else
{
lean_object* v_configEntries_x3f_812_; lean_object* v___x_813_; uint8_t v___x_814_; 
v_configEntries_x3f_812_ = l_Lean_Syntax_getArg(v___x_807_, v___x_766_);
lean_dec(v___x_807_);
v___x_813_ = ((lean_object*)(l_Lean_Fmt_fmtWithConfigEntries___closed__1));
lean_inc(v_configEntries_x3f_812_);
v___x_814_ = l_Lean_Syntax_isOfKind(v_configEntries_x3f_812_, v___x_813_);
if (v___x_814_ == 0)
{
lean_object* v___x_815_; lean_object* v___x_816_; 
lean_dec(v_configEntries_x3f_812_);
lean_dec(v_forTk_805_);
lean_dec(v_defTk_803_);
lean_dec(v___x_798_);
lean_del_object(v___x_795_);
lean_dec(v_val_793_);
lean_dec(v___x_780_);
lean_dec(v___x_774_);
lean_dec(v_visibility_x3f_770_);
lean_dec(v___y_768_);
v___x_815_ = l_Lean_Fmt_Error_partialFormatter;
v___x_816_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_816_, 0, v___x_815_);
lean_ctor_set(v___x_816_, 1, v___y_772_);
return v___x_816_;
}
else
{
lean_object* v___x_818_; 
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 0, v_configEntries_x3f_812_);
v___x_818_ = v___x_795_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v_configEntries_x3f_812_);
v___x_818_ = v_reuseFailAlloc_819_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
v___y_702_ = v___y_768_;
v___y_703_ = v_defTk_803_;
v___y_704_ = v___x_774_;
v___y_705_ = v___x_798_;
v___y_706_ = v_visibility_x3f_770_;
v___y_707_ = v_forTk_805_;
v___y_708_ = v_val_793_;
v___y_709_ = v___x_780_;
v___y_710_ = v___x_773_;
v_configEntries_x3f_711_ = v___x_818_;
v___y_712_ = v___y_771_;
v___y_713_ = v___y_772_;
goto v___jp_701_;
}
}
}
}
else
{
lean_object* v___x_820_; 
lean_dec(v___x_807_);
lean_del_object(v___x_795_);
v___x_820_ = lean_box(0);
v___y_702_ = v___y_768_;
v___y_703_ = v_defTk_803_;
v___y_704_ = v___x_774_;
v___y_705_ = v___x_798_;
v___y_706_ = v_visibility_x3f_770_;
v___y_707_ = v_forTk_805_;
v___y_708_ = v_val_793_;
v___y_709_ = v___x_780_;
v___y_710_ = v___x_773_;
v_configEntries_x3f_711_ = v___x_820_;
v___y_712_ = v___y_771_;
v___y_713_ = v___y_772_;
goto v___jp_701_;
}
}
}
}
else
{
lean_object* v___x_791_; lean_object* v___x_792_; 
lean_dec(v___x_780_);
lean_dec(v___x_774_);
lean_dec(v_visibility_x3f_770_);
lean_dec(v___y_768_);
lean_dec(v_x_682_);
v___x_791_ = l_Lean_Fmt_Error_partialFormatter;
v___x_792_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_792_, 0, v___x_791_);
lean_ctor_set(v___x_792_, 1, v___y_772_);
return v___x_792_;
}
}
}
}
v___jp_822_:
{
lean_object* v___x_826_; lean_object* v___x_827_; uint8_t v___x_828_; 
v___x_826_ = lean_unsigned_to_nat(1u);
v___x_827_ = l_Lean_Syntax_getArg(v_x_682_, v___x_826_);
v___x_828_ = l_Lean_Syntax_isNone(v___x_827_);
if (v___x_828_ == 0)
{
uint8_t v___x_829_; 
lean_inc(v___x_827_);
v___x_829_ = l_Lean_Syntax_matchesNull(v___x_827_, v___x_826_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; lean_object* v___x_831_; 
lean_dec(v___x_827_);
lean_dec(v_docComment_x3f_823_);
lean_dec(v_x_682_);
v___x_830_ = l_Lean_Fmt_Error_partialFormatter;
v___x_831_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_831_, 0, v___x_830_);
lean_ctor_set(v___x_831_, 1, v___y_825_);
return v___x_831_;
}
else
{
lean_object* v_visibility_x3f_832_; lean_object* v___x_833_; 
v_visibility_x3f_832_ = l_Lean_Syntax_getArg(v___x_827_, v___x_766_);
lean_dec(v___x_827_);
v___x_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_833_, 0, v_visibility_x3f_832_);
v___y_768_ = v_docComment_x3f_823_;
v___y_769_ = v___x_826_;
v_visibility_x3f_770_ = v___x_833_;
v___y_771_ = v___y_824_;
v___y_772_ = v___y_825_;
goto v___jp_767_;
}
}
else
{
lean_object* v___x_834_; 
lean_dec(v___x_827_);
v___x_834_ = lean_box(0);
v___y_768_ = v_docComment_x3f_823_;
v___y_769_ = v___x_826_;
v_visibility_x3f_770_ = v___x_834_;
v___y_771_ = v___y_824_;
v___y_772_ = v___y_825_;
goto v___jp_767_;
}
}
}
v___jp_685_:
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_694_, 0, v___y_688_);
v___x_695_ = lean_mk_empty_array_with_capacity(v___y_692_);
v___x_696_ = lean_array_push(v___x_695_, v___y_693_);
v___x_697_ = lean_array_push(v___x_696_, v___x_694_);
v___x_698_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_687_, v___y_689_, v___x_697_, v___y_691_, v___y_690_, v___y_686_);
lean_dec_ref(v___x_697_);
return v___x_698_;
}
v___jp_701_:
{
lean_object* v___x_714_; 
v___x_714_ = l_Lean_Fmt_fmt(v___y_703_, v___y_712_, v___y_713_);
if (lean_ptr_tag(v___x_714_) == 0)
{
lean_object* v_a_715_; lean_object* v_a_716_; lean_object* v___x_717_; 
v_a_715_ = lean_ctor_get(v___x_714_, 0);
lean_inc(v_a_715_);
v_a_716_ = lean_ctor_get(v___x_714_, 1);
lean_inc(v_a_716_);
lean_dec_ref_known(v___x_714_, 2);
v___x_717_ = l_Lean_Fmt_fmt(v___y_709_, v___y_712_, v_a_716_);
if (lean_ptr_tag(v___x_717_) == 0)
{
lean_object* v_a_718_; lean_object* v_a_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
v_a_718_ = lean_ctor_get(v___x_717_, 0);
lean_inc(v_a_718_);
v_a_719_ = lean_ctor_get(v___x_717_, 1);
lean_inc(v_a_719_);
lean_dec_ref_known(v___x_717_, 2);
v___x_720_ = l_Lean_Fmt_convertBracketedBinders(v___y_708_);
v___x_721_ = l_Lean_Fmt_fmtBinders(v___x_720_, v___y_712_, v_a_719_);
if (lean_ptr_tag(v___x_721_) == 0)
{
lean_object* v_a_722_; lean_object* v_a_723_; lean_object* v___x_724_; 
v_a_722_ = lean_ctor_get(v___x_721_, 0);
lean_inc(v_a_722_);
v_a_723_ = lean_ctor_get(v___x_721_, 1);
lean_inc(v_a_723_);
lean_dec_ref_known(v___x_721_, 2);
v___x_724_ = l_Lean_Fmt_fmt(v___y_707_, v___y_712_, v_a_723_);
if (lean_ptr_tag(v___x_724_) == 0)
{
lean_object* v_a_725_; lean_object* v_a_726_; lean_object* v___x_727_; 
v_a_725_ = lean_ctor_get(v___x_724_, 0);
lean_inc(v_a_725_);
v_a_726_ = lean_ctor_get(v___x_724_, 1);
lean_inc(v_a_726_);
lean_dec_ref_known(v___x_724_, 2);
v___x_727_ = l_Lean_Fmt_fmt(v___y_705_, v___y_712_, v_a_726_);
if (lean_ptr_tag(v___x_727_) == 0)
{
lean_object* v_a_728_; lean_object* v_a_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; uint8_t v___x_735_; lean_object* v___x_736_; uint8_t v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v_a_728_ = lean_ctor_get(v___x_727_, 0);
lean_inc(v_a_728_);
v_a_729_ = lean_ctor_get(v___x_727_, 1);
lean_inc(v_a_729_);
lean_dec_ref_known(v___x_727_, 2);
v___x_730_ = lean_mk_empty_array_with_capacity(v___y_710_);
lean_inc_ref(v___x_730_);
v___x_731_ = lean_array_push(v___x_730_, v_a_715_);
v___x_732_ = lean_array_push(v___x_731_, v_a_718_);
v___x_733_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_734_ = l_Lean_Fmt_Layouts_globalSignature(v___x_732_, v_a_722_, v___x_733_, v___x_733_);
lean_dec(v_a_722_);
lean_dec_ref(v___x_732_);
v___x_735_ = 1;
v___x_736_ = l_Lean_Fmt_Layouts_keywordPrefixedTerm(v_a_725_, v_a_728_, v___x_735_);
v___x_737_ = 0;
v___x_738_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_738_, 0, v___x_734_);
lean_ctor_set_uint8(v___x_738_, sizeof(void*)*1, v___x_737_);
v___x_739_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_739_, 0, v___x_736_);
lean_ctor_set_uint8(v___x_739_, sizeof(void*)*1, v___x_700_);
v___x_740_ = lean_array_push(v___x_730_, v___x_738_);
v___x_741_ = lean_array_push(v___x_740_, v___x_739_);
v___x_742_ = l_Lean_Fmt_Layouts_blocks(v___x_741_, v___x_700_);
lean_dec_ref(v___x_741_);
v___x_743_ = l_Lean_Fmt_fmtWithConfigEntries(v___x_742_, v_configEntries_x3f_711_, v___y_712_, v_a_729_);
if (lean_ptr_tag(v___x_743_) == 0)
{
lean_object* v_a_744_; lean_object* v_a_745_; lean_object* v___x_746_; 
v_a_744_ = lean_ctor_get(v___x_743_, 0);
lean_inc(v_a_744_);
v_a_745_ = lean_ctor_get(v___x_743_, 1);
lean_inc(v_a_745_);
lean_dec_ref_known(v___x_743_, 2);
v___x_746_ = lean_box(0);
if (!lean_is_scalar(v___y_706_))
{
lean_object* v_val_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_754_; 
v_val_747_ = lean_ctor_get(v___y_706_, 0);
v_isSharedCheck_754_ = !lean_is_exclusive(v___y_706_);
if (v_isSharedCheck_754_ == 0)
{
v___x_749_ = v___y_706_;
v_isShared_750_ = v_isSharedCheck_754_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_val_747_);
lean_dec(v___y_706_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_754_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v___x_752_; 
if (v_isShared_750_ == 0)
{
v___x_752_ = v___x_749_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v_val_747_);
v___x_752_ = v_reuseFailAlloc_753_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
v___y_686_ = v_a_745_;
v___y_687_ = v___y_702_;
v___y_688_ = v___y_704_;
v___y_689_ = v___x_746_;
v___y_690_ = v___y_712_;
v___y_691_ = v_a_744_;
v___y_692_ = v___y_710_;
v___y_693_ = v___x_752_;
goto v___jp_685_;
}
}
}
else
{
v___y_686_ = v_a_745_;
v___y_687_ = v___y_702_;
v___y_688_ = v___y_704_;
v___y_689_ = v___x_746_;
v___y_690_ = v___y_712_;
v___y_691_ = v_a_744_;
v___y_692_ = v___y_710_;
v___y_693_ = v___x_746_;
goto v___jp_685_;
}
}
else
{
lean_dec(v___y_706_);
lean_dec(v___y_704_);
lean_dec(v___y_702_);
return v___x_743_;
}
}
else
{
lean_dec(v_a_725_);
lean_dec(v_a_722_);
lean_dec(v_a_718_);
lean_dec(v_a_715_);
lean_dec(v_configEntries_x3f_711_);
lean_dec(v___y_706_);
lean_dec(v___y_704_);
lean_dec(v___y_702_);
return v___x_727_;
}
}
else
{
lean_dec(v_a_722_);
lean_dec(v_a_718_);
lean_dec(v_a_715_);
lean_dec(v_configEntries_x3f_711_);
lean_dec(v___y_706_);
lean_dec(v___y_705_);
lean_dec(v___y_704_);
lean_dec(v___y_702_);
return v___x_724_;
}
}
else
{
lean_object* v_a_755_; lean_object* v_a_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_763_; 
lean_dec(v_a_718_);
lean_dec(v_a_715_);
lean_dec(v_configEntries_x3f_711_);
lean_dec(v___y_707_);
lean_dec(v___y_706_);
lean_dec(v___y_705_);
lean_dec(v___y_704_);
lean_dec(v___y_702_);
v_a_755_ = lean_ctor_get(v___x_721_, 0);
v_a_756_ = lean_ctor_get(v___x_721_, 1);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_721_);
if (v_isSharedCheck_763_ == 0)
{
v___x_758_ = v___x_721_;
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_a_756_);
lean_inc(v_a_755_);
lean_dec(v___x_721_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_761_; 
if (v_isShared_759_ == 0)
{
v___x_761_ = v___x_758_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_a_755_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_a_756_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
}
}
else
{
lean_dec(v_a_715_);
lean_dec(v_configEntries_x3f_711_);
lean_dec_ref(v___y_708_);
lean_dec(v___y_707_);
lean_dec(v___y_706_);
lean_dec(v___y_705_);
lean_dec(v___y_704_);
lean_dec(v___y_702_);
return v___x_717_;
}
}
else
{
lean_dec(v_configEntries_x3f_711_);
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
lean_dec(v___y_707_);
lean_dec(v___y_706_);
lean_dec(v___y_705_);
lean_dec(v___y_704_);
lean_dec(v___y_702_);
return v___x_714_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDefEvalConfigItemCmd___boxed(lean_object* v_x_848_, lean_object* v_a_849_, lean_object* v_a_850_){
_start:
{
lean_object* v_res_851_; 
v_res_851_ = l_Lean_Fmt_fmtDefEvalConfigItemCmd(v_x_848_, v_a_849_, v_a_850_);
lean_dec_ref(v_a_849_);
return v_res_851_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1(){
_start:
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_858_ = l_Lean_Fmt_fmtAttribute;
v___x_859_ = ((lean_object*)(l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__1));
v___x_860_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___closed__1));
v___x_861_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDefEvalConfigItemCmd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_858_, v___x_859_, v___x_860_, v___x_861_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___boxed(lean_object* v_a_864_){
_start:
{
lean_object* v_res_865_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1();
v_res_865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_865_, 0, _res.v0);
}
return v_res_865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareConfig(lean_object* v_docComment_x3f_866_, lean_object* v_visibility_x3f_867_, lean_object* v_declTk_868_, lean_object* v_elabId_869_, lean_object* v_structId_870_, lean_object* v_binders_871_, lean_object* v_configEntries_x3f_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
lean_object* v___x_875_; 
v___x_875_ = l_Lean_Fmt_fmt(v_declTk_868_, v_a_873_, v_a_874_);
if (lean_ptr_tag(v___x_875_) == 0)
{
lean_object* v_a_876_; lean_object* v_a_877_; lean_object* v___x_878_; 
v_a_876_ = lean_ctor_get(v___x_875_, 0);
lean_inc(v_a_876_);
v_a_877_ = lean_ctor_get(v___x_875_, 1);
lean_inc(v_a_877_);
lean_dec_ref_known(v___x_875_, 2);
v___x_878_ = l_Lean_Fmt_fmt(v_elabId_869_, v_a_873_, v_a_877_);
if (lean_ptr_tag(v___x_878_) == 0)
{
lean_object* v_a_879_; lean_object* v_a_880_; lean_object* v___x_881_; 
v_a_879_ = lean_ctor_get(v___x_878_, 0);
lean_inc(v_a_879_);
v_a_880_ = lean_ctor_get(v___x_878_, 1);
lean_inc(v_a_880_);
lean_dec_ref_known(v___x_878_, 2);
v___x_881_ = l_Lean_Fmt_fmt(v_structId_870_, v_a_873_, v_a_880_);
if (lean_ptr_tag(v___x_881_) == 0)
{
lean_object* v_a_882_; lean_object* v_a_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v_a_882_ = lean_ctor_get(v___x_881_, 0);
lean_inc(v_a_882_);
v_a_883_ = lean_ctor_get(v___x_881_, 1);
lean_inc(v_a_883_);
lean_dec_ref_known(v___x_881_, 2);
v___x_884_ = l_Lean_Fmt_convertBracketedBinders(v_binders_871_);
v___x_885_ = l_Lean_Fmt_fmtBinders(v___x_884_, v_a_873_, v_a_883_);
if (lean_ptr_tag(v___x_885_) == 0)
{
lean_object* v_a_886_; lean_object* v_a_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
v_a_886_ = lean_ctor_get(v___x_885_, 0);
lean_inc(v_a_886_);
v_a_887_ = lean_ctor_get(v___x_885_, 1);
lean_inc(v_a_887_);
lean_dec_ref_known(v___x_885_, 2);
v___x_888_ = lean_unsigned_to_nat(3u);
v___x_889_ = lean_mk_empty_array_with_capacity(v___x_888_);
v___x_890_ = lean_array_push(v___x_889_, v_a_876_);
v___x_891_ = lean_array_push(v___x_890_, v_a_879_);
v___x_892_ = lean_array_push(v___x_891_, v_a_882_);
v___x_893_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_894_ = l_Lean_Fmt_Layouts_globalSignature(v___x_892_, v_a_886_, v___x_893_, v___x_893_);
lean_dec(v_a_886_);
lean_dec_ref(v___x_892_);
v___x_895_ = l_Lean_Fmt_fmtWithConfigEntries(v___x_894_, v_configEntries_x3f_872_, v_a_873_, v_a_887_);
if (lean_ptr_tag(v___x_895_) == 0)
{
lean_object* v_a_896_; lean_object* v_a_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; 
v_a_896_ = lean_ctor_get(v___x_895_, 0);
lean_inc(v_a_896_);
v_a_897_ = lean_ctor_get(v___x_895_, 1);
lean_inc(v_a_897_);
lean_dec_ref_known(v___x_895_, 2);
v___x_898_ = lean_box(0);
v___x_899_ = lean_unsigned_to_nat(1u);
v___x_900_ = lean_mk_empty_array_with_capacity(v___x_899_);
v___x_901_ = lean_array_push(v___x_900_, v_visibility_x3f_867_);
v___x_902_ = l_Lean_Fmt_fmtDeclWithModifiers(v_docComment_x3f_866_, v___x_898_, v___x_901_, v_a_896_, v_a_873_, v_a_897_);
lean_dec_ref(v___x_901_);
return v___x_902_;
}
else
{
lean_dec(v_visibility_x3f_867_);
lean_dec(v_docComment_x3f_866_);
return v___x_895_;
}
}
else
{
lean_object* v_a_903_; lean_object* v_a_904_; lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_911_; 
lean_dec(v_a_882_);
lean_dec(v_a_879_);
lean_dec(v_a_876_);
lean_dec(v_configEntries_x3f_872_);
lean_dec(v_visibility_x3f_867_);
lean_dec(v_docComment_x3f_866_);
v_a_903_ = lean_ctor_get(v___x_885_, 0);
v_a_904_ = lean_ctor_get(v___x_885_, 1);
v_isSharedCheck_911_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_911_ == 0)
{
v___x_906_ = v___x_885_;
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
else
{
lean_inc(v_a_904_);
lean_inc(v_a_903_);
lean_dec(v___x_885_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v___x_909_; 
if (v_isShared_907_ == 0)
{
v___x_909_ = v___x_906_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v_a_903_);
lean_ctor_set(v_reuseFailAlloc_910_, 1, v_a_904_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
}
}
else
{
lean_dec(v_a_879_);
lean_dec(v_a_876_);
lean_dec(v_configEntries_x3f_872_);
lean_dec_ref(v_binders_871_);
lean_dec(v_visibility_x3f_867_);
lean_dec(v_docComment_x3f_866_);
return v___x_881_;
}
}
else
{
lean_dec(v_a_876_);
lean_dec(v_configEntries_x3f_872_);
lean_dec_ref(v_binders_871_);
lean_dec(v_structId_870_);
lean_dec(v_visibility_x3f_867_);
lean_dec(v_docComment_x3f_866_);
return v___x_878_;
}
}
else
{
lean_dec(v_configEntries_x3f_872_);
lean_dec_ref(v_binders_871_);
lean_dec(v_structId_870_);
lean_dec(v_elabId_869_);
lean_dec(v_visibility_x3f_867_);
lean_dec(v_docComment_x3f_866_);
return v___x_875_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareConfig___boxed(lean_object* v_docComment_x3f_912_, lean_object* v_visibility_x3f_913_, lean_object* v_declTk_914_, lean_object* v_elabId_915_, lean_object* v_structId_916_, lean_object* v_binders_917_, lean_object* v_configEntries_x3f_918_, lean_object* v_a_919_, lean_object* v_a_920_){
_start:
{
lean_object* v_res_921_; 
v_res_921_ = l_Lean_Fmt_fmtDeclareConfig(v_docComment_x3f_912_, v_visibility_x3f_913_, v_declTk_914_, v_elabId_915_, v_structId_916_, v_binders_917_, v_configEntries_x3f_918_, v_a_919_, v_a_920_);
lean_dec_ref(v_a_919_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareCoreConfigElab(lean_object* v_x_928_, lean_object* v_a_929_, lean_object* v_a_930_){
_start:
{
lean_object* v___y_932_; lean_object* v___y_933_; lean_object* v___y_934_; lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v___y_937_; lean_object* v_configEntries_x3f_938_; lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___x_952_; uint8_t v___x_953_; 
v___x_952_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__1));
lean_inc(v_x_928_);
v___x_953_ = l_Lean_Syntax_isOfKind(v_x_928_, v___x_952_);
if (v___x_953_ == 0)
{
lean_object* v___x_954_; lean_object* v___x_955_; 
lean_dec(v_x_928_);
v___x_954_ = l_Lean_Fmt_Error_partialFormatter;
v___x_955_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_955_, 0, v___x_954_);
lean_ctor_set(v___x_955_, 1, v_a_930_);
return v___x_955_;
}
else
{
lean_object* v___x_956_; lean_object* v___y_958_; lean_object* v___y_959_; lean_object* v_visibility_x3f_960_; lean_object* v___y_961_; lean_object* v___y_962_; lean_object* v_docComment_x3f_1005_; lean_object* v___y_1006_; lean_object* v___y_1007_; lean_object* v___x_1017_; uint8_t v___x_1018_; 
v___x_956_ = lean_unsigned_to_nat(0u);
v___x_1017_ = l_Lean_Syntax_getArg(v_x_928_, v___x_956_);
v___x_1018_ = l_Lean_Syntax_isNone(v___x_1017_);
if (v___x_1018_ == 0)
{
lean_object* v___x_1019_; uint8_t v___x_1020_; 
v___x_1019_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1017_);
v___x_1020_ = l_Lean_Syntax_matchesNull(v___x_1017_, v___x_1019_);
if (v___x_1020_ == 0)
{
lean_object* v___x_1021_; lean_object* v___x_1022_; 
lean_dec(v___x_1017_);
lean_dec(v_x_928_);
v___x_1021_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1022_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1021_);
lean_ctor_set(v___x_1022_, 1, v_a_930_);
return v___x_1022_;
}
else
{
lean_object* v_docComment_x3f_1023_; lean_object* v___x_1024_; uint8_t v___x_1025_; 
v_docComment_x3f_1023_ = l_Lean_Syntax_getArg(v___x_1017_, v___x_956_);
lean_dec(v___x_1017_);
v___x_1024_ = ((lean_object*)(l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4));
lean_inc(v_docComment_x3f_1023_);
v___x_1025_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_1023_, v___x_1024_);
if (v___x_1025_ == 0)
{
lean_object* v___x_1026_; lean_object* v___x_1027_; 
lean_dec(v_docComment_x3f_1023_);
lean_dec(v_x_928_);
v___x_1026_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1027_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1026_);
lean_ctor_set(v___x_1027_, 1, v_a_930_);
return v___x_1027_;
}
else
{
lean_object* v___x_1028_; 
v___x_1028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1028_, 0, v_docComment_x3f_1023_);
v_docComment_x3f_1005_ = v___x_1028_;
v___y_1006_ = v_a_929_;
v___y_1007_ = v_a_930_;
goto v___jp_1004_;
}
}
}
else
{
lean_object* v___x_1029_; 
lean_dec(v___x_1017_);
v___x_1029_ = lean_box(0);
v_docComment_x3f_1005_ = v___x_1029_;
v___y_1006_ = v_a_929_;
v___y_1007_ = v_a_930_;
goto v___jp_1004_;
}
v___jp_957_:
{
lean_object* v___x_963_; lean_object* v_elabId_964_; lean_object* v___x_965_; uint8_t v___x_966_; 
v___x_963_ = lean_unsigned_to_nat(3u);
v_elabId_964_ = l_Lean_Syntax_getArg(v_x_928_, v___x_963_);
v___x_965_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__3));
lean_inc(v_elabId_964_);
v___x_966_ = l_Lean_Syntax_isOfKind(v_elabId_964_, v___x_965_);
if (v___x_966_ == 0)
{
lean_object* v___x_967_; lean_object* v___x_968_; 
lean_dec(v_elabId_964_);
lean_dec(v_visibility_x3f_960_);
lean_dec(v___y_958_);
lean_dec(v_x_928_);
v___x_967_ = l_Lean_Fmt_Error_partialFormatter;
v___x_968_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_968_, 0, v___x_967_);
lean_ctor_set(v___x_968_, 1, v___y_962_);
return v___x_968_;
}
else
{
lean_object* v___x_969_; lean_object* v_structId_970_; uint8_t v___x_971_; 
v___x_969_ = lean_unsigned_to_nat(4u);
v_structId_970_ = l_Lean_Syntax_getArg(v_x_928_, v___x_969_);
lean_inc(v_structId_970_);
v___x_971_ = l_Lean_Syntax_isOfKind(v_structId_970_, v___x_965_);
if (v___x_971_ == 0)
{
lean_object* v___x_972_; lean_object* v___x_973_; 
lean_dec(v_structId_970_);
lean_dec(v_elabId_964_);
lean_dec(v_visibility_x3f_960_);
lean_dec(v___y_958_);
lean_dec(v_x_928_);
v___x_972_ = l_Lean_Fmt_Error_partialFormatter;
v___x_973_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
lean_ctor_set(v___x_973_, 1, v___y_962_);
return v___x_973_;
}
else
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; size_t v_sz_977_; size_t v___x_978_; lean_object* v___x_979_; 
v___x_974_ = lean_unsigned_to_nat(5u);
v___x_975_ = l_Lean_Syntax_getArg(v_x_928_, v___x_974_);
v___x_976_ = l_Lean_Syntax_getArgs(v___x_975_);
lean_dec(v___x_975_);
v_sz_977_ = lean_array_size(v___x_976_);
v___x_978_ = ((size_t)0ULL);
v___x_979_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDefEvalConfigItemCmd_spec__0(v_sz_977_, v___x_978_, v___x_976_);
if (!lean_is_scalar(v___x_979_))
{
lean_object* v_val_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_1003_; 
v_val_982_ = lean_ctor_get(v___x_979_, 0);
v_isSharedCheck_1003_ = !lean_is_exclusive(v___x_979_);
if (v_isSharedCheck_1003_ == 0)
{
v___x_984_ = v___x_979_;
v_isShared_985_ = v_isSharedCheck_1003_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_val_982_);
lean_dec(v___x_979_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_1003_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___x_986_; lean_object* v_declTk_987_; lean_object* v___x_988_; lean_object* v___x_989_; uint8_t v___x_990_; 
v___x_986_ = lean_unsigned_to_nat(2u);
v_declTk_987_ = l_Lean_Syntax_getArg(v_x_928_, v___x_986_);
v___x_988_ = lean_unsigned_to_nat(6u);
v___x_989_ = l_Lean_Syntax_getArg(v_x_928_, v___x_988_);
lean_dec(v_x_928_);
v___x_990_ = l_Lean_Syntax_isNone(v___x_989_);
if (v___x_990_ == 0)
{
uint8_t v___x_991_; 
lean_inc(v___x_989_);
v___x_991_ = l_Lean_Syntax_matchesNull(v___x_989_, v___y_959_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; lean_object* v___x_993_; 
lean_dec(v___x_989_);
lean_dec(v_declTk_987_);
lean_del_object(v___x_984_);
lean_dec(v_val_982_);
lean_dec(v_structId_970_);
lean_dec(v_elabId_964_);
lean_dec(v_visibility_x3f_960_);
lean_dec(v___y_958_);
v___x_992_ = l_Lean_Fmt_Error_partialFormatter;
v___x_993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_993_, 0, v___x_992_);
lean_ctor_set(v___x_993_, 1, v___y_962_);
return v___x_993_;
}
else
{
lean_object* v_configEntries_x3f_994_; lean_object* v___x_995_; uint8_t v___x_996_; 
v_configEntries_x3f_994_ = l_Lean_Syntax_getArg(v___x_989_, v___x_956_);
lean_dec(v___x_989_);
v___x_995_ = ((lean_object*)(l_Lean_Fmt_fmtWithConfigEntries___closed__1));
lean_inc(v_configEntries_x3f_994_);
v___x_996_ = l_Lean_Syntax_isOfKind(v_configEntries_x3f_994_, v___x_995_);
if (v___x_996_ == 0)
{
lean_object* v___x_997_; lean_object* v___x_998_; 
lean_dec(v_configEntries_x3f_994_);
lean_dec(v_declTk_987_);
lean_del_object(v___x_984_);
lean_dec(v_val_982_);
lean_dec(v_structId_970_);
lean_dec(v_elabId_964_);
lean_dec(v_visibility_x3f_960_);
lean_dec(v___y_958_);
v___x_997_ = l_Lean_Fmt_Error_partialFormatter;
v___x_998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_998_, 0, v___x_997_);
lean_ctor_set(v___x_998_, 1, v___y_962_);
return v___x_998_;
}
else
{
lean_object* v___x_1000_; 
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 0, v_configEntries_x3f_994_);
v___x_1000_ = v___x_984_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v_configEntries_x3f_994_);
v___x_1000_ = v_reuseFailAlloc_1001_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
v___y_932_ = v_val_982_;
v___y_933_ = v_elabId_964_;
v___y_934_ = v_declTk_987_;
v___y_935_ = v___y_958_;
v___y_936_ = v_structId_970_;
v___y_937_ = v_visibility_x3f_960_;
v_configEntries_x3f_938_ = v___x_1000_;
v___y_939_ = v___y_961_;
v___y_940_ = v___y_962_;
goto v___jp_931_;
}
}
}
}
else
{
lean_object* v___x_1002_; 
lean_dec(v___x_989_);
lean_del_object(v___x_984_);
v___x_1002_ = lean_box(0);
v___y_932_ = v_val_982_;
v___y_933_ = v_elabId_964_;
v___y_934_ = v_declTk_987_;
v___y_935_ = v___y_958_;
v___y_936_ = v_structId_970_;
v___y_937_ = v_visibility_x3f_960_;
v_configEntries_x3f_938_ = v___x_1002_;
v___y_939_ = v___y_961_;
v___y_940_ = v___y_962_;
goto v___jp_931_;
}
}
}
else
{
lean_object* v___x_980_; lean_object* v___x_981_; 
lean_dec(v_structId_970_);
lean_dec(v_elabId_964_);
lean_dec(v_visibility_x3f_960_);
lean_dec(v___y_958_);
lean_dec(v_x_928_);
v___x_980_ = l_Lean_Fmt_Error_partialFormatter;
v___x_981_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_981_, 0, v___x_980_);
lean_ctor_set(v___x_981_, 1, v___y_962_);
return v___x_981_;
}
}
}
}
v___jp_1004_:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; uint8_t v___x_1010_; 
v___x_1008_ = lean_unsigned_to_nat(1u);
v___x_1009_ = l_Lean_Syntax_getArg(v_x_928_, v___x_1008_);
v___x_1010_ = l_Lean_Syntax_isNone(v___x_1009_);
if (v___x_1010_ == 0)
{
uint8_t v___x_1011_; 
lean_inc(v___x_1009_);
v___x_1011_ = l_Lean_Syntax_matchesNull(v___x_1009_, v___x_1008_);
if (v___x_1011_ == 0)
{
lean_object* v___x_1012_; lean_object* v___x_1013_; 
lean_dec(v___x_1009_);
lean_dec(v_docComment_x3f_1005_);
lean_dec(v_x_928_);
v___x_1012_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1013_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1012_);
lean_ctor_set(v___x_1013_, 1, v___y_1007_);
return v___x_1013_;
}
else
{
lean_object* v_visibility_x3f_1014_; lean_object* v___x_1015_; 
v_visibility_x3f_1014_ = l_Lean_Syntax_getArg(v___x_1009_, v___x_956_);
lean_dec(v___x_1009_);
v___x_1015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1015_, 0, v_visibility_x3f_1014_);
v___y_958_ = v_docComment_x3f_1005_;
v___y_959_ = v___x_1008_;
v_visibility_x3f_960_ = v___x_1015_;
v___y_961_ = v___y_1006_;
v___y_962_ = v___y_1007_;
goto v___jp_957_;
}
}
else
{
lean_object* v___x_1016_; 
lean_dec(v___x_1009_);
v___x_1016_ = lean_box(0);
v___y_958_ = v_docComment_x3f_1005_;
v___y_959_ = v___x_1008_;
v_visibility_x3f_960_ = v___x_1016_;
v___y_961_ = v___y_1006_;
v___y_962_ = v___y_1007_;
goto v___jp_957_;
}
}
}
v___jp_931_:
{
if (!lean_is_scalar(v___y_937_))
{
lean_object* v_val_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_951_; 
v_val_943_ = lean_ctor_get(v___y_937_, 0);
v_isSharedCheck_951_ = !lean_is_exclusive(v___y_937_);
if (v_isSharedCheck_951_ == 0)
{
v___x_945_ = v___y_937_;
v_isShared_946_ = v_isSharedCheck_951_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_val_943_);
lean_dec(v___y_937_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_951_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v___x_948_; 
if (v_isShared_946_ == 0)
{
v___x_948_ = v___x_945_;
goto v_reusejp_947_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v_val_943_);
v___x_948_ = v_reuseFailAlloc_950_;
goto v_reusejp_947_;
}
v_reusejp_947_:
{
lean_object* v___x_949_; 
v___x_949_ = l_Lean_Fmt_fmtDeclareConfig(v___y_935_, v___x_948_, v___y_934_, v___y_933_, v___y_936_, v___y_932_, v_configEntries_x3f_938_, v___y_939_, v___y_940_);
return v___x_949_;
}
}
}
else
{
lean_object* v___x_941_; lean_object* v___x_942_; 
v___x_941_ = lean_box(0);
v___x_942_ = l_Lean_Fmt_fmtDeclareConfig(v___y_935_, v___x_941_, v___y_934_, v___y_933_, v___y_936_, v___y_932_, v_configEntries_x3f_938_, v___y_939_, v___y_940_);
return v___x_942_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareCoreConfigElab___boxed(lean_object* v_x_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_){
_start:
{
lean_object* v_res_1033_; 
v_res_1033_ = l_Lean_Fmt_fmtDeclareCoreConfigElab(v_x_1030_, v_a_1031_, v_a_1032_);
lean_dec_ref(v_a_1031_);
return v_res_1033_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1(){
_start:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1040_ = l_Lean_Fmt_fmtAttribute;
v___x_1041_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareCoreConfigElab___closed__1));
v___x_1042_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___closed__1));
v___x_1043_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDeclareCoreConfigElab___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1040_, v___x_1041_, v___x_1042_, v___x_1043_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___boxed(lean_object* v_a_1046_){
_start:
{
lean_object* v_res_1047_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1();
v_res_1047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1047_, 0, _res.v0);
}
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareTermConfigElab(lean_object* v_x_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_){
_start:
{
lean_object* v___y_1058_; lean_object* v___y_1059_; lean_object* v___y_1060_; lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v___y_1063_; lean_object* v_configEntries_x3f_1064_; lean_object* v___y_1065_; lean_object* v___y_1066_; lean_object* v___x_1078_; uint8_t v___x_1079_; 
v___x_1078_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareTermConfigElab___closed__1));
lean_inc(v_x_1054_);
v___x_1079_ = l_Lean_Syntax_isOfKind(v_x_1054_, v___x_1078_);
if (v___x_1079_ == 0)
{
lean_object* v___x_1080_; lean_object* v___x_1081_; 
lean_dec(v_x_1054_);
v___x_1080_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1081_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1080_);
lean_ctor_set(v___x_1081_, 1, v_a_1056_);
return v___x_1081_;
}
else
{
lean_object* v___x_1082_; lean_object* v___y_1084_; lean_object* v___y_1085_; lean_object* v_visibility_x3f_1086_; lean_object* v___y_1087_; lean_object* v___y_1088_; lean_object* v_docComment_x3f_1131_; lean_object* v___y_1132_; lean_object* v___y_1133_; lean_object* v___x_1143_; uint8_t v___x_1144_; 
v___x_1082_ = lean_unsigned_to_nat(0u);
v___x_1143_ = l_Lean_Syntax_getArg(v_x_1054_, v___x_1082_);
v___x_1144_ = l_Lean_Syntax_isNone(v___x_1143_);
if (v___x_1144_ == 0)
{
lean_object* v___x_1145_; uint8_t v___x_1146_; 
v___x_1145_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1143_);
v___x_1146_ = l_Lean_Syntax_matchesNull(v___x_1143_, v___x_1145_);
if (v___x_1146_ == 0)
{
lean_object* v___x_1147_; lean_object* v___x_1148_; 
lean_dec(v___x_1143_);
lean_dec(v_x_1054_);
v___x_1147_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1147_);
lean_ctor_set(v___x_1148_, 1, v_a_1056_);
return v___x_1148_;
}
else
{
lean_object* v_docComment_x3f_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; 
v_docComment_x3f_1149_ = l_Lean_Syntax_getArg(v___x_1143_, v___x_1082_);
lean_dec(v___x_1143_);
v___x_1150_ = ((lean_object*)(l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4));
lean_inc(v_docComment_x3f_1149_);
v___x_1151_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_1149_, v___x_1150_);
if (v___x_1151_ == 0)
{
lean_object* v___x_1152_; lean_object* v___x_1153_; 
lean_dec(v_docComment_x3f_1149_);
lean_dec(v_x_1054_);
v___x_1152_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1153_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1153_, 0, v___x_1152_);
lean_ctor_set(v___x_1153_, 1, v_a_1056_);
return v___x_1153_;
}
else
{
lean_object* v___x_1154_; 
v___x_1154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1154_, 0, v_docComment_x3f_1149_);
v_docComment_x3f_1131_ = v___x_1154_;
v___y_1132_ = v_a_1055_;
v___y_1133_ = v_a_1056_;
goto v___jp_1130_;
}
}
}
else
{
lean_object* v___x_1155_; 
lean_dec(v___x_1143_);
v___x_1155_ = lean_box(0);
v_docComment_x3f_1131_ = v___x_1155_;
v___y_1132_ = v_a_1055_;
v___y_1133_ = v_a_1056_;
goto v___jp_1130_;
}
v___jp_1083_:
{
lean_object* v___x_1089_; lean_object* v_elabId_1090_; lean_object* v___x_1091_; uint8_t v___x_1092_; 
v___x_1089_ = lean_unsigned_to_nat(3u);
v_elabId_1090_ = l_Lean_Syntax_getArg(v_x_1054_, v___x_1089_);
v___x_1091_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__3));
lean_inc(v_elabId_1090_);
v___x_1092_ = l_Lean_Syntax_isOfKind(v_elabId_1090_, v___x_1091_);
if (v___x_1092_ == 0)
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
lean_dec(v_elabId_1090_);
lean_dec(v_visibility_x3f_1086_);
lean_dec(v___y_1085_);
lean_dec(v_x_1054_);
v___x_1093_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1094_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1093_);
lean_ctor_set(v___x_1094_, 1, v___y_1088_);
return v___x_1094_;
}
else
{
lean_object* v___x_1095_; lean_object* v_structId_1096_; uint8_t v___x_1097_; 
v___x_1095_ = lean_unsigned_to_nat(4u);
v_structId_1096_ = l_Lean_Syntax_getArg(v_x_1054_, v___x_1095_);
lean_inc(v_structId_1096_);
v___x_1097_ = l_Lean_Syntax_isOfKind(v_structId_1096_, v___x_1091_);
if (v___x_1097_ == 0)
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
lean_dec(v_structId_1096_);
lean_dec(v_elabId_1090_);
lean_dec(v_visibility_x3f_1086_);
lean_dec(v___y_1085_);
lean_dec(v_x_1054_);
v___x_1098_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1099_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1098_);
lean_ctor_set(v___x_1099_, 1, v___y_1088_);
return v___x_1099_;
}
else
{
lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; size_t v_sz_1103_; size_t v___x_1104_; lean_object* v___x_1105_; 
v___x_1100_ = lean_unsigned_to_nat(5u);
v___x_1101_ = l_Lean_Syntax_getArg(v_x_1054_, v___x_1100_);
v___x_1102_ = l_Lean_Syntax_getArgs(v___x_1101_);
lean_dec(v___x_1101_);
v_sz_1103_ = lean_array_size(v___x_1102_);
v___x_1104_ = ((size_t)0ULL);
v___x_1105_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDefEvalConfigItemCmd_spec__0(v_sz_1103_, v___x_1104_, v___x_1102_);
if (!lean_is_scalar(v___x_1105_))
{
lean_object* v_val_1108_; lean_object* v___x_1110_; uint8_t v_isShared_1111_; uint8_t v_isSharedCheck_1129_; 
v_val_1108_ = lean_ctor_get(v___x_1105_, 0);
v_isSharedCheck_1129_ = !lean_is_exclusive(v___x_1105_);
if (v_isSharedCheck_1129_ == 0)
{
v___x_1110_ = v___x_1105_;
v_isShared_1111_ = v_isSharedCheck_1129_;
goto v_resetjp_1109_;
}
else
{
lean_inc(v_val_1108_);
lean_dec(v___x_1105_);
v___x_1110_ = lean_box(0);
v_isShared_1111_ = v_isSharedCheck_1129_;
goto v_resetjp_1109_;
}
v_resetjp_1109_:
{
lean_object* v___x_1112_; lean_object* v_declTk_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; uint8_t v___x_1116_; 
v___x_1112_ = lean_unsigned_to_nat(2u);
v_declTk_1113_ = l_Lean_Syntax_getArg(v_x_1054_, v___x_1112_);
v___x_1114_ = lean_unsigned_to_nat(6u);
v___x_1115_ = l_Lean_Syntax_getArg(v_x_1054_, v___x_1114_);
lean_dec(v_x_1054_);
v___x_1116_ = l_Lean_Syntax_isNone(v___x_1115_);
if (v___x_1116_ == 0)
{
uint8_t v___x_1117_; 
lean_inc(v___x_1115_);
v___x_1117_ = l_Lean_Syntax_matchesNull(v___x_1115_, v___y_1084_);
if (v___x_1117_ == 0)
{
lean_object* v___x_1118_; lean_object* v___x_1119_; 
lean_dec(v___x_1115_);
lean_dec(v_declTk_1113_);
lean_del_object(v___x_1110_);
lean_dec(v_val_1108_);
lean_dec(v_structId_1096_);
lean_dec(v_elabId_1090_);
lean_dec(v_visibility_x3f_1086_);
lean_dec(v___y_1085_);
v___x_1118_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1118_);
lean_ctor_set(v___x_1119_, 1, v___y_1088_);
return v___x_1119_;
}
else
{
lean_object* v_configEntries_x3f_1120_; lean_object* v___x_1121_; uint8_t v___x_1122_; 
v_configEntries_x3f_1120_ = l_Lean_Syntax_getArg(v___x_1115_, v___x_1082_);
lean_dec(v___x_1115_);
v___x_1121_ = ((lean_object*)(l_Lean_Fmt_fmtWithConfigEntries___closed__1));
lean_inc(v_configEntries_x3f_1120_);
v___x_1122_ = l_Lean_Syntax_isOfKind(v_configEntries_x3f_1120_, v___x_1121_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; lean_object* v___x_1124_; 
lean_dec(v_configEntries_x3f_1120_);
lean_dec(v_declTk_1113_);
lean_del_object(v___x_1110_);
lean_dec(v_val_1108_);
lean_dec(v_structId_1096_);
lean_dec(v_elabId_1090_);
lean_dec(v_visibility_x3f_1086_);
lean_dec(v___y_1085_);
v___x_1123_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1124_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1124_, 0, v___x_1123_);
lean_ctor_set(v___x_1124_, 1, v___y_1088_);
return v___x_1124_;
}
else
{
lean_object* v___x_1126_; 
if (v_isShared_1111_ == 0)
{
lean_ctor_set(v___x_1110_, 0, v_configEntries_x3f_1120_);
v___x_1126_ = v___x_1110_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v_configEntries_x3f_1120_);
v___x_1126_ = v_reuseFailAlloc_1127_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
v___y_1058_ = v_structId_1096_;
v___y_1059_ = v_val_1108_;
v___y_1060_ = v_declTk_1113_;
v___y_1061_ = v___y_1085_;
v___y_1062_ = v_elabId_1090_;
v___y_1063_ = v_visibility_x3f_1086_;
v_configEntries_x3f_1064_ = v___x_1126_;
v___y_1065_ = v___y_1087_;
v___y_1066_ = v___y_1088_;
goto v___jp_1057_;
}
}
}
}
else
{
lean_object* v___x_1128_; 
lean_dec(v___x_1115_);
lean_del_object(v___x_1110_);
v___x_1128_ = lean_box(0);
v___y_1058_ = v_structId_1096_;
v___y_1059_ = v_val_1108_;
v___y_1060_ = v_declTk_1113_;
v___y_1061_ = v___y_1085_;
v___y_1062_ = v_elabId_1090_;
v___y_1063_ = v_visibility_x3f_1086_;
v_configEntries_x3f_1064_ = v___x_1128_;
v___y_1065_ = v___y_1087_;
v___y_1066_ = v___y_1088_;
goto v___jp_1057_;
}
}
}
else
{
lean_object* v___x_1106_; lean_object* v___x_1107_; 
lean_dec(v_structId_1096_);
lean_dec(v_elabId_1090_);
lean_dec(v_visibility_x3f_1086_);
lean_dec(v___y_1085_);
lean_dec(v_x_1054_);
v___x_1106_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1107_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1107_, 0, v___x_1106_);
lean_ctor_set(v___x_1107_, 1, v___y_1088_);
return v___x_1107_;
}
}
}
}
v___jp_1130_:
{
lean_object* v___x_1134_; lean_object* v___x_1135_; uint8_t v___x_1136_; 
v___x_1134_ = lean_unsigned_to_nat(1u);
v___x_1135_ = l_Lean_Syntax_getArg(v_x_1054_, v___x_1134_);
v___x_1136_ = l_Lean_Syntax_isNone(v___x_1135_);
if (v___x_1136_ == 0)
{
uint8_t v___x_1137_; 
lean_inc(v___x_1135_);
v___x_1137_ = l_Lean_Syntax_matchesNull(v___x_1135_, v___x_1134_);
if (v___x_1137_ == 0)
{
lean_object* v___x_1138_; lean_object* v___x_1139_; 
lean_dec(v___x_1135_);
lean_dec(v_docComment_x3f_1131_);
lean_dec(v_x_1054_);
v___x_1138_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1139_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1139_, 0, v___x_1138_);
lean_ctor_set(v___x_1139_, 1, v___y_1133_);
return v___x_1139_;
}
else
{
lean_object* v_visibility_x3f_1140_; lean_object* v___x_1141_; 
v_visibility_x3f_1140_ = l_Lean_Syntax_getArg(v___x_1135_, v___x_1082_);
lean_dec(v___x_1135_);
v___x_1141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1141_, 0, v_visibility_x3f_1140_);
v___y_1084_ = v___x_1134_;
v___y_1085_ = v_docComment_x3f_1131_;
v_visibility_x3f_1086_ = v___x_1141_;
v___y_1087_ = v___y_1132_;
v___y_1088_ = v___y_1133_;
goto v___jp_1083_;
}
}
else
{
lean_object* v___x_1142_; 
lean_dec(v___x_1135_);
v___x_1142_ = lean_box(0);
v___y_1084_ = v___x_1134_;
v___y_1085_ = v_docComment_x3f_1131_;
v_visibility_x3f_1086_ = v___x_1142_;
v___y_1087_ = v___y_1132_;
v___y_1088_ = v___y_1133_;
goto v___jp_1083_;
}
}
}
v___jp_1057_:
{
if (!lean_is_scalar(v___y_1063_))
{
lean_object* v_val_1069_; lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1077_; 
v_val_1069_ = lean_ctor_get(v___y_1063_, 0);
v_isSharedCheck_1077_ = !lean_is_exclusive(v___y_1063_);
if (v_isSharedCheck_1077_ == 0)
{
v___x_1071_ = v___y_1063_;
v_isShared_1072_ = v_isSharedCheck_1077_;
goto v_resetjp_1070_;
}
else
{
lean_inc(v_val_1069_);
lean_dec(v___y_1063_);
v___x_1071_ = lean_box(0);
v_isShared_1072_ = v_isSharedCheck_1077_;
goto v_resetjp_1070_;
}
v_resetjp_1070_:
{
lean_object* v___x_1074_; 
if (v_isShared_1072_ == 0)
{
v___x_1074_ = v___x_1071_;
goto v_reusejp_1073_;
}
else
{
lean_object* v_reuseFailAlloc_1076_; 
v_reuseFailAlloc_1076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1076_, 0, v_val_1069_);
v___x_1074_ = v_reuseFailAlloc_1076_;
goto v_reusejp_1073_;
}
v_reusejp_1073_:
{
lean_object* v___x_1075_; 
v___x_1075_ = l_Lean_Fmt_fmtDeclareConfig(v___y_1061_, v___x_1074_, v___y_1060_, v___y_1062_, v___y_1058_, v___y_1059_, v_configEntries_x3f_1064_, v___y_1065_, v___y_1066_);
return v___x_1075_;
}
}
}
else
{
lean_object* v___x_1067_; lean_object* v___x_1068_; 
v___x_1067_ = lean_box(0);
v___x_1068_ = l_Lean_Fmt_fmtDeclareConfig(v___y_1061_, v___x_1067_, v___y_1060_, v___y_1062_, v___y_1058_, v___y_1059_, v_configEntries_x3f_1064_, v___y_1065_, v___y_1066_);
return v___x_1068_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareTermConfigElab___boxed(lean_object* v_x_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v_res_1159_; 
v_res_1159_ = l_Lean_Fmt_fmtDeclareTermConfigElab(v_x_1156_, v_a_1157_, v_a_1158_);
lean_dec_ref(v_a_1157_);
return v_res_1159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1(){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; 
v___x_1166_ = l_Lean_Fmt_fmtAttribute;
v___x_1167_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareTermConfigElab___closed__1));
v___x_1168_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___closed__1));
v___x_1169_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDeclareTermConfigElab___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1166_, v___x_1167_, v___x_1168_, v___x_1169_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___boxed(lean_object* v_a_1172_){
_start:
{
lean_object* v_res_1173_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1();
v_res_1173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1173_, 0, _res.v0);
}
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareTacticConfig(lean_object* v_x_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_){
_start:
{
lean_object* v___y_1184_; lean_object* v___y_1185_; lean_object* v___y_1186_; lean_object* v___y_1187_; lean_object* v___y_1188_; lean_object* v___y_1189_; lean_object* v_configEntries_x3f_1190_; lean_object* v___y_1191_; lean_object* v___y_1192_; lean_object* v___x_1204_; uint8_t v___x_1205_; 
v___x_1204_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareTacticConfig___closed__1));
lean_inc(v_x_1180_);
v___x_1205_ = l_Lean_Syntax_isOfKind(v_x_1180_, v___x_1204_);
if (v___x_1205_ == 0)
{
lean_object* v___x_1206_; lean_object* v___x_1207_; 
lean_dec(v_x_1180_);
v___x_1206_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1206_);
lean_ctor_set(v___x_1207_, 1, v_a_1182_);
return v___x_1207_;
}
else
{
lean_object* v___x_1208_; lean_object* v___y_1210_; lean_object* v___y_1211_; lean_object* v_visibility_x3f_1212_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v_docComment_x3f_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___x_1269_; uint8_t v___x_1270_; 
v___x_1208_ = lean_unsigned_to_nat(0u);
v___x_1269_ = l_Lean_Syntax_getArg(v_x_1180_, v___x_1208_);
v___x_1270_ = l_Lean_Syntax_isNone(v___x_1269_);
if (v___x_1270_ == 0)
{
lean_object* v___x_1271_; uint8_t v___x_1272_; 
v___x_1271_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1269_);
v___x_1272_ = l_Lean_Syntax_matchesNull(v___x_1269_, v___x_1271_);
if (v___x_1272_ == 0)
{
lean_object* v___x_1273_; lean_object* v___x_1274_; 
lean_dec(v___x_1269_);
lean_dec(v_x_1180_);
v___x_1273_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
lean_ctor_set(v___x_1274_, 1, v_a_1182_);
return v___x_1274_;
}
else
{
lean_object* v_docComment_x3f_1275_; lean_object* v___x_1276_; uint8_t v___x_1277_; 
v_docComment_x3f_1275_ = l_Lean_Syntax_getArg(v___x_1269_, v___x_1208_);
lean_dec(v___x_1269_);
v___x_1276_ = ((lean_object*)(l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4));
lean_inc(v_docComment_x3f_1275_);
v___x_1277_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_1275_, v___x_1276_);
if (v___x_1277_ == 0)
{
lean_object* v___x_1278_; lean_object* v___x_1279_; 
lean_dec(v_docComment_x3f_1275_);
lean_dec(v_x_1180_);
v___x_1278_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1278_);
lean_ctor_set(v___x_1279_, 1, v_a_1182_);
return v___x_1279_;
}
else
{
lean_object* v___x_1280_; 
v___x_1280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1280_, 0, v_docComment_x3f_1275_);
v_docComment_x3f_1257_ = v___x_1280_;
v___y_1258_ = v_a_1181_;
v___y_1259_ = v_a_1182_;
goto v___jp_1256_;
}
}
}
else
{
lean_object* v___x_1281_; 
lean_dec(v___x_1269_);
v___x_1281_ = lean_box(0);
v_docComment_x3f_1257_ = v___x_1281_;
v___y_1258_ = v_a_1181_;
v___y_1259_ = v_a_1182_;
goto v___jp_1256_;
}
v___jp_1209_:
{
lean_object* v___x_1215_; lean_object* v_elabId_1216_; lean_object* v___x_1217_; uint8_t v___x_1218_; 
v___x_1215_ = lean_unsigned_to_nat(3u);
v_elabId_1216_ = l_Lean_Syntax_getArg(v_x_1180_, v___x_1215_);
v___x_1217_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__3));
lean_inc(v_elabId_1216_);
v___x_1218_ = l_Lean_Syntax_isOfKind(v_elabId_1216_, v___x_1217_);
if (v___x_1218_ == 0)
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
lean_dec(v_elabId_1216_);
lean_dec(v_visibility_x3f_1212_);
lean_dec(v___y_1210_);
lean_dec(v_x_1180_);
v___x_1219_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1219_);
lean_ctor_set(v___x_1220_, 1, v___y_1214_);
return v___x_1220_;
}
else
{
lean_object* v___x_1221_; lean_object* v_structId_1222_; uint8_t v___x_1223_; 
v___x_1221_ = lean_unsigned_to_nat(4u);
v_structId_1222_ = l_Lean_Syntax_getArg(v_x_1180_, v___x_1221_);
lean_inc(v_structId_1222_);
v___x_1223_ = l_Lean_Syntax_isOfKind(v_structId_1222_, v___x_1217_);
if (v___x_1223_ == 0)
{
lean_object* v___x_1224_; lean_object* v___x_1225_; 
lean_dec(v_structId_1222_);
lean_dec(v_elabId_1216_);
lean_dec(v_visibility_x3f_1212_);
lean_dec(v___y_1210_);
lean_dec(v_x_1180_);
v___x_1224_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1225_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1225_, 0, v___x_1224_);
lean_ctor_set(v___x_1225_, 1, v___y_1214_);
return v___x_1225_;
}
else
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; size_t v_sz_1229_; size_t v___x_1230_; lean_object* v___x_1231_; 
v___x_1226_ = lean_unsigned_to_nat(5u);
v___x_1227_ = l_Lean_Syntax_getArg(v_x_1180_, v___x_1226_);
v___x_1228_ = l_Lean_Syntax_getArgs(v___x_1227_);
lean_dec(v___x_1227_);
v_sz_1229_ = lean_array_size(v___x_1228_);
v___x_1230_ = ((size_t)0ULL);
v___x_1231_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDefEvalConfigItemCmd_spec__0(v_sz_1229_, v___x_1230_, v___x_1228_);
if (!lean_is_scalar(v___x_1231_))
{
lean_object* v_val_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1255_; 
v_val_1234_ = lean_ctor_get(v___x_1231_, 0);
v_isSharedCheck_1255_ = !lean_is_exclusive(v___x_1231_);
if (v_isSharedCheck_1255_ == 0)
{
v___x_1236_ = v___x_1231_;
v_isShared_1237_ = v_isSharedCheck_1255_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_val_1234_);
lean_dec(v___x_1231_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1255_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v___x_1238_; lean_object* v_declTk_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; uint8_t v___x_1242_; 
v___x_1238_ = lean_unsigned_to_nat(2u);
v_declTk_1239_ = l_Lean_Syntax_getArg(v_x_1180_, v___x_1238_);
v___x_1240_ = lean_unsigned_to_nat(6u);
v___x_1241_ = l_Lean_Syntax_getArg(v_x_1180_, v___x_1240_);
lean_dec(v_x_1180_);
v___x_1242_ = l_Lean_Syntax_isNone(v___x_1241_);
if (v___x_1242_ == 0)
{
uint8_t v___x_1243_; 
lean_inc(v___x_1241_);
v___x_1243_ = l_Lean_Syntax_matchesNull(v___x_1241_, v___y_1211_);
if (v___x_1243_ == 0)
{
lean_object* v___x_1244_; lean_object* v___x_1245_; 
lean_dec(v___x_1241_);
lean_dec(v_declTk_1239_);
lean_del_object(v___x_1236_);
lean_dec(v_val_1234_);
lean_dec(v_structId_1222_);
lean_dec(v_elabId_1216_);
lean_dec(v_visibility_x3f_1212_);
lean_dec(v___y_1210_);
v___x_1244_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1245_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1245_, 0, v___x_1244_);
lean_ctor_set(v___x_1245_, 1, v___y_1214_);
return v___x_1245_;
}
else
{
lean_object* v_configEntries_x3f_1246_; lean_object* v___x_1247_; uint8_t v___x_1248_; 
v_configEntries_x3f_1246_ = l_Lean_Syntax_getArg(v___x_1241_, v___x_1208_);
lean_dec(v___x_1241_);
v___x_1247_ = ((lean_object*)(l_Lean_Fmt_fmtWithConfigEntries___closed__1));
lean_inc(v_configEntries_x3f_1246_);
v___x_1248_ = l_Lean_Syntax_isOfKind(v_configEntries_x3f_1246_, v___x_1247_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1249_; lean_object* v___x_1250_; 
lean_dec(v_configEntries_x3f_1246_);
lean_dec(v_declTk_1239_);
lean_del_object(v___x_1236_);
lean_dec(v_val_1234_);
lean_dec(v_structId_1222_);
lean_dec(v_elabId_1216_);
lean_dec(v_visibility_x3f_1212_);
lean_dec(v___y_1210_);
v___x_1249_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1250_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1250_, 0, v___x_1249_);
lean_ctor_set(v___x_1250_, 1, v___y_1214_);
return v___x_1250_;
}
else
{
lean_object* v___x_1252_; 
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 0, v_configEntries_x3f_1246_);
v___x_1252_ = v___x_1236_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_configEntries_x3f_1246_);
v___x_1252_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
v___y_1184_ = v___y_1210_;
v___y_1185_ = v_visibility_x3f_1212_;
v___y_1186_ = v_val_1234_;
v___y_1187_ = v_declTk_1239_;
v___y_1188_ = v_structId_1222_;
v___y_1189_ = v_elabId_1216_;
v_configEntries_x3f_1190_ = v___x_1252_;
v___y_1191_ = v___y_1213_;
v___y_1192_ = v___y_1214_;
goto v___jp_1183_;
}
}
}
}
else
{
lean_object* v___x_1254_; 
lean_dec(v___x_1241_);
lean_del_object(v___x_1236_);
v___x_1254_ = lean_box(0);
v___y_1184_ = v___y_1210_;
v___y_1185_ = v_visibility_x3f_1212_;
v___y_1186_ = v_val_1234_;
v___y_1187_ = v_declTk_1239_;
v___y_1188_ = v_structId_1222_;
v___y_1189_ = v_elabId_1216_;
v_configEntries_x3f_1190_ = v___x_1254_;
v___y_1191_ = v___y_1213_;
v___y_1192_ = v___y_1214_;
goto v___jp_1183_;
}
}
}
else
{
lean_object* v___x_1232_; lean_object* v___x_1233_; 
lean_dec(v_structId_1222_);
lean_dec(v_elabId_1216_);
lean_dec(v_visibility_x3f_1212_);
lean_dec(v___y_1210_);
lean_dec(v_x_1180_);
v___x_1232_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1233_, 0, v___x_1232_);
lean_ctor_set(v___x_1233_, 1, v___y_1214_);
return v___x_1233_;
}
}
}
}
v___jp_1256_:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; uint8_t v___x_1262_; 
v___x_1260_ = lean_unsigned_to_nat(1u);
v___x_1261_ = l_Lean_Syntax_getArg(v_x_1180_, v___x_1260_);
v___x_1262_ = l_Lean_Syntax_isNone(v___x_1261_);
if (v___x_1262_ == 0)
{
uint8_t v___x_1263_; 
lean_inc(v___x_1261_);
v___x_1263_ = l_Lean_Syntax_matchesNull(v___x_1261_, v___x_1260_);
if (v___x_1263_ == 0)
{
lean_object* v___x_1264_; lean_object* v___x_1265_; 
lean_dec(v___x_1261_);
lean_dec(v_docComment_x3f_1257_);
lean_dec(v_x_1180_);
v___x_1264_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1265_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1265_, 0, v___x_1264_);
lean_ctor_set(v___x_1265_, 1, v___y_1259_);
return v___x_1265_;
}
else
{
lean_object* v_visibility_x3f_1266_; lean_object* v___x_1267_; 
v_visibility_x3f_1266_ = l_Lean_Syntax_getArg(v___x_1261_, v___x_1208_);
lean_dec(v___x_1261_);
v___x_1267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1267_, 0, v_visibility_x3f_1266_);
v___y_1210_ = v_docComment_x3f_1257_;
v___y_1211_ = v___x_1260_;
v_visibility_x3f_1212_ = v___x_1267_;
v___y_1213_ = v___y_1258_;
v___y_1214_ = v___y_1259_;
goto v___jp_1209_;
}
}
else
{
lean_object* v___x_1268_; 
lean_dec(v___x_1261_);
v___x_1268_ = lean_box(0);
v___y_1210_ = v_docComment_x3f_1257_;
v___y_1211_ = v___x_1260_;
v_visibility_x3f_1212_ = v___x_1268_;
v___y_1213_ = v___y_1258_;
v___y_1214_ = v___y_1259_;
goto v___jp_1209_;
}
}
}
v___jp_1183_:
{
if (!lean_is_scalar(v___y_1185_))
{
lean_object* v_val_1195_; lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1203_; 
v_val_1195_ = lean_ctor_get(v___y_1185_, 0);
v_isSharedCheck_1203_ = !lean_is_exclusive(v___y_1185_);
if (v_isSharedCheck_1203_ == 0)
{
v___x_1197_ = v___y_1185_;
v_isShared_1198_ = v_isSharedCheck_1203_;
goto v_resetjp_1196_;
}
else
{
lean_inc(v_val_1195_);
lean_dec(v___y_1185_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1203_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v___x_1200_; 
if (v_isShared_1198_ == 0)
{
v___x_1200_ = v___x_1197_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v_val_1195_);
v___x_1200_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
lean_object* v___x_1201_; 
v___x_1201_ = l_Lean_Fmt_fmtDeclareConfig(v___y_1184_, v___x_1200_, v___y_1187_, v___y_1189_, v___y_1188_, v___y_1186_, v_configEntries_x3f_1190_, v___y_1191_, v___y_1192_);
return v___x_1201_;
}
}
}
else
{
lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1193_ = lean_box(0);
v___x_1194_ = l_Lean_Fmt_fmtDeclareConfig(v___y_1184_, v___x_1193_, v___y_1187_, v___y_1189_, v___y_1188_, v___y_1186_, v_configEntries_x3f_1190_, v___y_1191_, v___y_1192_);
return v___x_1194_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareTacticConfig___boxed(lean_object* v_x_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_){
_start:
{
lean_object* v_res_1285_; 
v_res_1285_ = l_Lean_Fmt_fmtDeclareTacticConfig(v_x_1282_, v_a_1283_, v_a_1284_);
lean_dec_ref(v_a_1283_);
return v_res_1285_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1(){
_start:
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___x_1292_ = l_Lean_Fmt_fmtAttribute;
v___x_1293_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareTacticConfig___closed__1));
v___x_1294_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___closed__1));
v___x_1295_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDeclareTacticConfig___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1292_, v___x_1293_, v___x_1294_, v___x_1295_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___boxed(lean_object* v_a_1298_){
_start:
{
lean_object* v_res_1299_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1();
v_res_1299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1299_, 0, _res.v0);
}
return v_res_1299_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareCommandConfig(lean_object* v_x_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_){
_start:
{
lean_object* v___y_1310_; lean_object* v___y_1311_; lean_object* v___y_1312_; lean_object* v___y_1313_; lean_object* v___y_1314_; lean_object* v___y_1315_; lean_object* v_configEntries_x3f_1316_; lean_object* v___y_1317_; lean_object* v___y_1318_; lean_object* v___x_1330_; uint8_t v___x_1331_; 
v___x_1330_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareCommandConfig___closed__1));
lean_inc(v_x_1306_);
v___x_1331_ = l_Lean_Syntax_isOfKind(v_x_1306_, v___x_1330_);
if (v___x_1331_ == 0)
{
lean_object* v___x_1332_; lean_object* v___x_1333_; 
lean_dec(v_x_1306_);
v___x_1332_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1333_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1332_);
lean_ctor_set(v___x_1333_, 1, v_a_1308_);
return v___x_1333_;
}
else
{
lean_object* v___x_1334_; lean_object* v___y_1336_; lean_object* v___y_1337_; lean_object* v_visibility_x3f_1338_; lean_object* v___y_1339_; lean_object* v___y_1340_; lean_object* v_docComment_x3f_1383_; lean_object* v___y_1384_; lean_object* v___y_1385_; lean_object* v___x_1395_; uint8_t v___x_1396_; 
v___x_1334_ = lean_unsigned_to_nat(0u);
v___x_1395_ = l_Lean_Syntax_getArg(v_x_1306_, v___x_1334_);
v___x_1396_ = l_Lean_Syntax_isNone(v___x_1395_);
if (v___x_1396_ == 0)
{
lean_object* v___x_1397_; uint8_t v___x_1398_; 
v___x_1397_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1395_);
v___x_1398_ = l_Lean_Syntax_matchesNull(v___x_1395_, v___x_1397_);
if (v___x_1398_ == 0)
{
lean_object* v___x_1399_; lean_object* v___x_1400_; 
lean_dec(v___x_1395_);
lean_dec(v_x_1306_);
v___x_1399_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1399_);
lean_ctor_set(v___x_1400_, 1, v_a_1308_);
return v___x_1400_;
}
else
{
lean_object* v_docComment_x3f_1401_; lean_object* v___x_1402_; uint8_t v___x_1403_; 
v_docComment_x3f_1401_ = l_Lean_Syntax_getArg(v___x_1395_, v___x_1334_);
lean_dec(v___x_1395_);
v___x_1402_ = ((lean_object*)(l_Lean_Fmt_fmtDefEvalConfigItemCmd___closed__4));
lean_inc(v_docComment_x3f_1401_);
v___x_1403_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_1401_, v___x_1402_);
if (v___x_1403_ == 0)
{
lean_object* v___x_1404_; lean_object* v___x_1405_; 
lean_dec(v_docComment_x3f_1401_);
lean_dec(v_x_1306_);
v___x_1404_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1404_);
lean_ctor_set(v___x_1405_, 1, v_a_1308_);
return v___x_1405_;
}
else
{
lean_object* v___x_1406_; 
v___x_1406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1406_, 0, v_docComment_x3f_1401_);
v_docComment_x3f_1383_ = v___x_1406_;
v___y_1384_ = v_a_1307_;
v___y_1385_ = v_a_1308_;
goto v___jp_1382_;
}
}
}
else
{
lean_object* v___x_1407_; 
lean_dec(v___x_1395_);
v___x_1407_ = lean_box(0);
v_docComment_x3f_1383_ = v___x_1407_;
v___y_1384_ = v_a_1307_;
v___y_1385_ = v_a_1308_;
goto v___jp_1382_;
}
v___jp_1335_:
{
lean_object* v___x_1341_; lean_object* v_elabId_1342_; lean_object* v___x_1343_; uint8_t v___x_1344_; 
v___x_1341_ = lean_unsigned_to_nat(3u);
v_elabId_1342_ = l_Lean_Syntax_getArg(v_x_1306_, v___x_1341_);
v___x_1343_ = ((lean_object*)(l_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___closed__3));
lean_inc(v_elabId_1342_);
v___x_1344_ = l_Lean_Syntax_isOfKind(v_elabId_1342_, v___x_1343_);
if (v___x_1344_ == 0)
{
lean_object* v___x_1345_; lean_object* v___x_1346_; 
lean_dec(v_elabId_1342_);
lean_dec(v_visibility_x3f_1338_);
lean_dec(v___y_1336_);
lean_dec(v_x_1306_);
v___x_1345_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1346_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1346_, 0, v___x_1345_);
lean_ctor_set(v___x_1346_, 1, v___y_1340_);
return v___x_1346_;
}
else
{
lean_object* v___x_1347_; lean_object* v_structId_1348_; uint8_t v___x_1349_; 
v___x_1347_ = lean_unsigned_to_nat(4u);
v_structId_1348_ = l_Lean_Syntax_getArg(v_x_1306_, v___x_1347_);
lean_inc(v_structId_1348_);
v___x_1349_ = l_Lean_Syntax_isOfKind(v_structId_1348_, v___x_1343_);
if (v___x_1349_ == 0)
{
lean_object* v___x_1350_; lean_object* v___x_1351_; 
lean_dec(v_structId_1348_);
lean_dec(v_elabId_1342_);
lean_dec(v_visibility_x3f_1338_);
lean_dec(v___y_1336_);
lean_dec(v_x_1306_);
v___x_1350_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1351_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1350_);
lean_ctor_set(v___x_1351_, 1, v___y_1340_);
return v___x_1351_;
}
else
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; size_t v_sz_1355_; size_t v___x_1356_; lean_object* v___x_1357_; 
v___x_1352_ = lean_unsigned_to_nat(5u);
v___x_1353_ = l_Lean_Syntax_getArg(v_x_1306_, v___x_1352_);
v___x_1354_ = l_Lean_Syntax_getArgs(v___x_1353_);
lean_dec(v___x_1353_);
v_sz_1355_ = lean_array_size(v___x_1354_);
v___x_1356_ = ((size_t)0ULL);
v___x_1357_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDefEvalConfigItemCmd_spec__0(v_sz_1355_, v___x_1356_, v___x_1354_);
if (!lean_is_scalar(v___x_1357_))
{
lean_object* v_val_1360_; lean_object* v___x_1362_; uint8_t v_isShared_1363_; uint8_t v_isSharedCheck_1381_; 
v_val_1360_ = lean_ctor_get(v___x_1357_, 0);
v_isSharedCheck_1381_ = !lean_is_exclusive(v___x_1357_);
if (v_isSharedCheck_1381_ == 0)
{
v___x_1362_ = v___x_1357_;
v_isShared_1363_ = v_isSharedCheck_1381_;
goto v_resetjp_1361_;
}
else
{
lean_inc(v_val_1360_);
lean_dec(v___x_1357_);
v___x_1362_ = lean_box(0);
v_isShared_1363_ = v_isSharedCheck_1381_;
goto v_resetjp_1361_;
}
v_resetjp_1361_:
{
lean_object* v___x_1364_; lean_object* v_declTk_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; 
v___x_1364_ = lean_unsigned_to_nat(2u);
v_declTk_1365_ = l_Lean_Syntax_getArg(v_x_1306_, v___x_1364_);
v___x_1366_ = lean_unsigned_to_nat(6u);
v___x_1367_ = l_Lean_Syntax_getArg(v_x_1306_, v___x_1366_);
lean_dec(v_x_1306_);
v___x_1368_ = l_Lean_Syntax_isNone(v___x_1367_);
if (v___x_1368_ == 0)
{
uint8_t v___x_1369_; 
lean_inc(v___x_1367_);
v___x_1369_ = l_Lean_Syntax_matchesNull(v___x_1367_, v___y_1337_);
if (v___x_1369_ == 0)
{
lean_object* v___x_1370_; lean_object* v___x_1371_; 
lean_dec(v___x_1367_);
lean_dec(v_declTk_1365_);
lean_del_object(v___x_1362_);
lean_dec(v_val_1360_);
lean_dec(v_structId_1348_);
lean_dec(v_elabId_1342_);
lean_dec(v_visibility_x3f_1338_);
lean_dec(v___y_1336_);
v___x_1370_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1371_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1371_, 0, v___x_1370_);
lean_ctor_set(v___x_1371_, 1, v___y_1340_);
return v___x_1371_;
}
else
{
lean_object* v_configEntries_x3f_1372_; lean_object* v___x_1373_; uint8_t v___x_1374_; 
v_configEntries_x3f_1372_ = l_Lean_Syntax_getArg(v___x_1367_, v___x_1334_);
lean_dec(v___x_1367_);
v___x_1373_ = ((lean_object*)(l_Lean_Fmt_fmtWithConfigEntries___closed__1));
lean_inc(v_configEntries_x3f_1372_);
v___x_1374_ = l_Lean_Syntax_isOfKind(v_configEntries_x3f_1372_, v___x_1373_);
if (v___x_1374_ == 0)
{
lean_object* v___x_1375_; lean_object* v___x_1376_; 
lean_dec(v_configEntries_x3f_1372_);
lean_dec(v_declTk_1365_);
lean_del_object(v___x_1362_);
lean_dec(v_val_1360_);
lean_dec(v_structId_1348_);
lean_dec(v_elabId_1342_);
lean_dec(v_visibility_x3f_1338_);
lean_dec(v___y_1336_);
v___x_1375_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1376_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1376_, 0, v___x_1375_);
lean_ctor_set(v___x_1376_, 1, v___y_1340_);
return v___x_1376_;
}
else
{
lean_object* v___x_1378_; 
if (v_isShared_1363_ == 0)
{
lean_ctor_set(v___x_1362_, 0, v_configEntries_x3f_1372_);
v___x_1378_ = v___x_1362_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v_configEntries_x3f_1372_);
v___x_1378_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
v___y_1310_ = v___y_1336_;
v___y_1311_ = v_visibility_x3f_1338_;
v___y_1312_ = v_val_1360_;
v___y_1313_ = v_structId_1348_;
v___y_1314_ = v_elabId_1342_;
v___y_1315_ = v_declTk_1365_;
v_configEntries_x3f_1316_ = v___x_1378_;
v___y_1317_ = v___y_1339_;
v___y_1318_ = v___y_1340_;
goto v___jp_1309_;
}
}
}
}
else
{
lean_object* v___x_1380_; 
lean_dec(v___x_1367_);
lean_del_object(v___x_1362_);
v___x_1380_ = lean_box(0);
v___y_1310_ = v___y_1336_;
v___y_1311_ = v_visibility_x3f_1338_;
v___y_1312_ = v_val_1360_;
v___y_1313_ = v_structId_1348_;
v___y_1314_ = v_elabId_1342_;
v___y_1315_ = v_declTk_1365_;
v_configEntries_x3f_1316_ = v___x_1380_;
v___y_1317_ = v___y_1339_;
v___y_1318_ = v___y_1340_;
goto v___jp_1309_;
}
}
}
else
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
lean_dec(v_structId_1348_);
lean_dec(v_elabId_1342_);
lean_dec(v_visibility_x3f_1338_);
lean_dec(v___y_1336_);
lean_dec(v_x_1306_);
v___x_1358_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1358_);
lean_ctor_set(v___x_1359_, 1, v___y_1340_);
return v___x_1359_;
}
}
}
}
v___jp_1382_:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; uint8_t v___x_1388_; 
v___x_1386_ = lean_unsigned_to_nat(1u);
v___x_1387_ = l_Lean_Syntax_getArg(v_x_1306_, v___x_1386_);
v___x_1388_ = l_Lean_Syntax_isNone(v___x_1387_);
if (v___x_1388_ == 0)
{
uint8_t v___x_1389_; 
lean_inc(v___x_1387_);
v___x_1389_ = l_Lean_Syntax_matchesNull(v___x_1387_, v___x_1386_);
if (v___x_1389_ == 0)
{
lean_object* v___x_1390_; lean_object* v___x_1391_; 
lean_dec(v___x_1387_);
lean_dec(v_docComment_x3f_1383_);
lean_dec(v_x_1306_);
v___x_1390_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1391_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1390_);
lean_ctor_set(v___x_1391_, 1, v___y_1385_);
return v___x_1391_;
}
else
{
lean_object* v_visibility_x3f_1392_; lean_object* v___x_1393_; 
v_visibility_x3f_1392_ = l_Lean_Syntax_getArg(v___x_1387_, v___x_1334_);
lean_dec(v___x_1387_);
v___x_1393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1393_, 0, v_visibility_x3f_1392_);
v___y_1336_ = v_docComment_x3f_1383_;
v___y_1337_ = v___x_1386_;
v_visibility_x3f_1338_ = v___x_1393_;
v___y_1339_ = v___y_1384_;
v___y_1340_ = v___y_1385_;
goto v___jp_1335_;
}
}
else
{
lean_object* v___x_1394_; 
lean_dec(v___x_1387_);
v___x_1394_ = lean_box(0);
v___y_1336_ = v_docComment_x3f_1383_;
v___y_1337_ = v___x_1386_;
v_visibility_x3f_1338_ = v___x_1394_;
v___y_1339_ = v___y_1384_;
v___y_1340_ = v___y_1385_;
goto v___jp_1335_;
}
}
}
v___jp_1309_:
{
if (!lean_is_scalar(v___y_1311_))
{
lean_object* v_val_1321_; lean_object* v___x_1323_; uint8_t v_isShared_1324_; uint8_t v_isSharedCheck_1329_; 
v_val_1321_ = lean_ctor_get(v___y_1311_, 0);
v_isSharedCheck_1329_ = !lean_is_exclusive(v___y_1311_);
if (v_isSharedCheck_1329_ == 0)
{
v___x_1323_ = v___y_1311_;
v_isShared_1324_ = v_isSharedCheck_1329_;
goto v_resetjp_1322_;
}
else
{
lean_inc(v_val_1321_);
lean_dec(v___y_1311_);
v___x_1323_ = lean_box(0);
v_isShared_1324_ = v_isSharedCheck_1329_;
goto v_resetjp_1322_;
}
v_resetjp_1322_:
{
lean_object* v___x_1326_; 
if (v_isShared_1324_ == 0)
{
v___x_1326_ = v___x_1323_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v_val_1321_);
v___x_1326_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
lean_object* v___x_1327_; 
v___x_1327_ = l_Lean_Fmt_fmtDeclareConfig(v___y_1310_, v___x_1326_, v___y_1315_, v___y_1314_, v___y_1313_, v___y_1312_, v_configEntries_x3f_1316_, v___y_1317_, v___y_1318_);
return v___x_1327_;
}
}
}
else
{
lean_object* v___x_1319_; lean_object* v___x_1320_; 
v___x_1319_ = lean_box(0);
v___x_1320_ = l_Lean_Fmt_fmtDeclareConfig(v___y_1310_, v___x_1319_, v___y_1315_, v___y_1314_, v___y_1313_, v___y_1312_, v_configEntries_x3f_1316_, v___y_1317_, v___y_1318_);
return v___x_1320_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDeclareCommandConfig___boxed(lean_object* v_x_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_){
_start:
{
lean_object* v_res_1411_; 
v_res_1411_ = l_Lean_Fmt_fmtDeclareCommandConfig(v_x_1408_, v_a_1409_, v_a_1410_);
lean_dec_ref(v_a_1409_);
return v_res_1411_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1(){
_start:
{
lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; 
v___x_1418_ = l_Lean_Fmt_fmtAttribute;
v___x_1419_ = ((lean_object*)(l_Lean_Fmt_fmtDeclareCommandConfig___closed__1));
v___x_1420_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___closed__1));
v___x_1421_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDeclareCommandConfig___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1418_, v___x_1419_, v___x_1420_, v___x_1421_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___boxed(lean_object* v_a_1424_){
_start:
{
lean_object* v_res_1425_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1();
v_res_1425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1425_, 0, _res.v0);
}
return v_res_1425_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalTermInstance__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalExprInstance___regBuiltin_Lean_Fmt_fmtEnsureEvalExprInstance__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtEnsureEvalTermExprInstances___regBuiltin_Lean_Fmt_fmtEnsureEvalTermExprInstances__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeriveEvalExprUsingMeta___regBuiltin_Lean_Fmt_fmtDeriveEvalExprUsingMeta__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryOmit___regBuiltin_Lean_Fmt_fmtConfigEntryOmit__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKeyPrefix___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKeyPrefix__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandlerKey___regBuiltin_Lean_Fmt_fmtConfigEntryHandlerKey__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntryHandler___regBuiltin_Lean_Fmt_fmtConfigEntryHandler__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtConfigEntry___regBuiltin_Lean_Fmt_fmtConfigEntry__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDefEvalConfigItemCmd___regBuiltin_Lean_Fmt_fmtDefEvalConfigItemCmd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCoreConfigElab___regBuiltin_Lean_Fmt_fmtDeclareCoreConfigElab__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTermConfigElab___regBuiltin_Lean_Fmt_fmtDeclareTermConfigElab__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareTacticConfig___regBuiltin_Lean_Fmt_fmtDeclareTacticConfig__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands_0__Lean_Fmt_fmtDeclareCommandConfig___regBuiltin_Lean_Fmt_fmtDeclareCommandConfig__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Elab_ConfigEval_Commands(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Command(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Elab_ConfigEval_Commands(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Term(uint8_t builtin);
lean_object* initialize_Lean_Elab_ConfigEval_Commands(uint8_t builtin);
lean_object* initialize_Lean_Parser_Command(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_ConfigEval_Commands(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Elab_ConfigEval_Commands(builtin);
}
#ifdef __cplusplus
}
#endif
