// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Data.Json.Elab
// Imports: public import Lean.Fmt.FmtM.Basic meta import Lean.Data.Json.Elab import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_hardNested(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_nl;
lean_object* l_Lean_Fmt_TaggedDoc_stickyCombine(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_maybeFlattened(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtArrayLit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_sepArray(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtJsonTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtJsonTerm___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtJsonTerm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Json"};
static const lean_object* l_Lean_Fmt_fmtJsonTerm___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtJsonTerm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "termJson%_"};
static const lean_object* l_Lean_Fmt_fmtJsonTerm___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonTerm___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonTerm___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(215, 126, 99, 176, 35, 107, 201, 11)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonTerm___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 92, 195, 143, 253, 86, 166, 134)}};
static const lean_object* l_Lean_Fmt_fmtJsonTerm___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonTerm(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonTerm___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtJsonTerm"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(53, 231, 133, 7, 226, 192, 114, 2)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtJsonObject___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "json{_}"};
static const lean_object* l_Lean_Fmt_fmtJsonObject___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtJsonObject___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonObject___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonObject___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonObject___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(215, 126, 99, 176, 35, 107, 201, 11)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonObject___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonObject___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtJsonObject___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 3, 125, 168, 133, 55, 242, 236)}};
static const lean_object* l_Lean_Fmt_fmtJsonObject___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtJsonObject___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtJsonObject___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtJsonObject___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtJsonObject___closed__2_value;
static lean_once_cell_t l_Lean_Fmt_fmtJsonObject___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtJsonObject___closed__3;
static lean_once_cell_t l_Lean_Fmt_fmtJsonObject___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtJsonObject___closed__4;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonObject(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonObject___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtJsonObject"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(20, 160, 64, 214, 131, 40, 220, 2)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtJsonField___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "jsonField"};
static const lean_object* l_Lean_Fmt_fmtJsonField___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtJsonField___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonField___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonField___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonField___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(215, 126, 99, 176, 35, 107, 201, 11)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonField___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonField___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtJsonField___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 231, 71, 34, 65, 247, 44, 17)}};
static const lean_object* l_Lean_Fmt_fmtJsonField___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtJsonField___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtJsonField___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "jsonIdent"};
static const lean_object* l_Lean_Fmt_fmtJsonField___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtJsonField___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonField___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonField___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonField___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(215, 126, 99, 176, 35, 107, 201, 11)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonField___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonField___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtJsonField___closed__2_value),LEAN_SCALAR_PTR_LITERAL(100, 130, 95, 3, 148, 30, 174, 174)}};
static const lean_object* l_Lean_Fmt_fmtJsonField___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtJsonField___closed__3_value;
static const lean_closure_object l_Lean_Fmt_fmtJsonField___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_nested, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_fmtJsonField___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtJsonField___closed__4_value;
static lean_once_cell_t l_Lean_Fmt_fmtJsonField___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtJsonField___closed__5;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonField(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonField___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtJsonField"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(160, 111, 31, 187, 180, 57, 182, 27)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtJsonIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtJsonIdent___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtJsonIdent___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonIdent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonIdent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtJsonIdent___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtJsonIdent___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtJsonIdent___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Fmt_fmtJsonIdent___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtJsonIdent___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonIdent___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonIdent___closed__2_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Fmt_fmtJsonIdent___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtJsonIdent___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonIdent(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonIdent___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtJsonIdent"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(20, 149, 212, 245, 200, 95, 130, 214)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtJsonArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "json[_]"};
static const lean_object* l_Lean_Fmt_fmtJsonArray___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtJsonArray___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonArray___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonArray___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonArray___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(215, 126, 99, 176, 35, 107, 201, 11)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonArray___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonArray___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtJsonArray___closed__0_value),LEAN_SCALAR_PTR_LITERAL(40, 228, 226, 42, 58, 91, 155, 101)}};
static const lean_object* l_Lean_Fmt_fmtJsonArray___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtJsonArray___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonArray___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtJsonArray"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 102, 101, 62, 20, 147, 39, 159)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtJsonNum___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtJsonNum___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtJsonNum___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonNum___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonNum___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtJsonNum___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtJsonNum___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtJsonNum___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "json-_"};
static const lean_object* l_Lean_Fmt_fmtJsonNum___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtJsonNum___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonNum___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonNum___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonNum___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(215, 126, 99, 176, 35, 107, 201, 11)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonNum___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonNum___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtJsonNum___closed__2_value),LEAN_SCALAR_PTR_LITERAL(215, 118, 11, 235, 35, 246, 227, 21)}};
static const lean_object* l_Lean_Fmt_fmtJsonNum___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtJsonNum___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonNum(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonNum___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtJsonNum"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 222, 111, 142, 108, 86, 247, 57)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtJsonScientific___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "scientific"};
static const lean_object* l_Lean_Fmt_fmtJsonScientific___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtJsonScientific___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonScientific___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonScientific___closed__0_value),LEAN_SCALAR_PTR_LITERAL(219, 104, 254, 176, 65, 57, 101, 179)}};
static const lean_object* l_Lean_Fmt_fmtJsonScientific___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtJsonScientific___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtJsonScientific___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "json-__1"};
static const lean_object* l_Lean_Fmt_fmtJsonScientific___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtJsonScientific___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonScientific___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonScientific___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonScientific___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(215, 126, 99, 176, 35, 107, 201, 11)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonScientific___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonScientific___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtJsonScientific___closed__2_value),LEAN_SCALAR_PTR_LITERAL(222, 117, 171, 240, 190, 70, 117, 11)}};
static const lean_object* l_Lean_Fmt_fmtJsonScientific___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtJsonScientific___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonScientific(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonScientific___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtJsonScientific"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(4, 204, 227, 2, 14, 112, 53, 38)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtJsonStr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "json_"};
static const lean_object* l_Lean_Fmt_fmtJsonStr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtJsonStr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtJsonStr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonStr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonStr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(215, 126, 99, 176, 35, 107, 201, 11)}};
static const lean_ctor_object l_Lean_Fmt_fmtJsonStr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtJsonStr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtJsonStr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 121, 188, 241, 213, 216, 202, 40)}};
static const lean_object* l_Lean_Fmt_fmtJsonStr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtJsonStr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonStr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonStr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtJsonStr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtJsonTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 196, 150, 144, 152, 165, 127, 192)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonTerm(lean_object* v_x_8_, lean_object* v_a_9_, lean_object* v_a_10_){
_start:
{
lean_object* v___x_11_; uint8_t v___x_12_; 
v___x_11_ = ((lean_object*)(l_Lean_Fmt_fmtJsonTerm___closed__3));
lean_inc(v_x_8_);
v___x_12_ = l_Lean_Syntax_isOfKind(v_x_8_, v___x_11_);
if (v___x_12_ == 0)
{
lean_object* v___x_13_; lean_object* v___x_14_; 
lean_dec(v_x_8_);
v___x_13_ = l_Lean_Fmt_Error_partialFormatter;
v___x_14_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_14_, 0, v___x_13_);
lean_ctor_set(v___x_14_, 1, v_a_10_);
return v___x_14_;
}
else
{
lean_object* v___x_15_; lean_object* v_jsonTk_16_; lean_object* v___x_17_; 
v___x_15_ = lean_unsigned_to_nat(0u);
v_jsonTk_16_ = l_Lean_Syntax_getArg(v_x_8_, v___x_15_);
v___x_17_ = l_Lean_Fmt_fmt(v_jsonTk_16_, v_a_9_, v_a_10_);
if (lean_ptr_tag(v___x_17_) == 0)
{
lean_object* v_a_18_; lean_object* v_a_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
v_a_18_ = lean_ctor_get(v___x_17_, 0);
lean_inc(v_a_18_);
v_a_19_ = lean_ctor_get(v___x_17_, 1);
lean_inc(v_a_19_);
lean_dec_ref_known(v___x_17_, 2);
v___x_20_ = lean_unsigned_to_nat(1u);
v___x_21_ = l_Lean_Syntax_getArg(v_x_8_, v___x_20_);
lean_dec(v_x_8_);
v___x_22_ = l_Lean_Fmt_fmt(v___x_21_, v_a_9_, v_a_19_);
if (lean_ptr_tag(v___x_22_) == 0)
{
lean_object* v_a_23_; lean_object* v_a_24_; lean_object* v___x_26_; uint8_t v_isShared_27_; uint8_t v_isSharedCheck_38_; 
v_a_23_ = lean_ctor_get(v___x_22_, 0);
v_a_24_ = lean_ctor_get(v___x_22_, 1);
v_isSharedCheck_38_ = !lean_is_exclusive(v___x_22_);
if (v_isSharedCheck_38_ == 0)
{
v___x_26_ = v___x_22_;
v_isShared_27_ = v_isSharedCheck_38_;
goto v_resetjp_25_;
}
else
{
lean_inc(v_a_24_);
lean_inc(v_a_23_);
lean_dec(v___x_22_);
v___x_26_ = lean_box(0);
v_isShared_27_ = v_isSharedCheck_38_;
goto v_resetjp_25_;
}
v_resetjp_25_:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; uint8_t v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_36_; 
v___x_28_ = lean_unsigned_to_nat(2u);
v___x_29_ = lean_mk_empty_array_with_capacity(v___x_28_);
v___x_30_ = lean_array_push(v___x_29_, v_a_18_);
v___x_31_ = lean_array_push(v___x_30_, v_a_23_);
v___x_32_ = 0;
v___x_33_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_33_, 0, v___x_12_);
lean_ctor_set_uint8(v___x_33_, 1, v___x_32_);
lean_ctor_set_uint8(v___x_33_, 2, v___x_32_);
lean_ctor_set_uint8(v___x_33_, 3, v___x_32_);
v___x_34_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_31_, v___x_33_);
if (v_isShared_27_ == 0)
{
lean_ctor_set(v___x_26_, 0, v___x_34_);
v___x_36_ = v___x_26_;
goto v_reusejp_35_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v___x_34_);
lean_ctor_set(v_reuseFailAlloc_37_, 1, v_a_24_);
v___x_36_ = v_reuseFailAlloc_37_;
goto v_reusejp_35_;
}
v_reusejp_35_:
{
return v___x_36_;
}
}
}
else
{
lean_dec(v_a_18_);
return v___x_22_;
}
}
else
{
lean_dec(v_x_8_);
return v___x_17_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonTerm___boxed(lean_object* v_x_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v_res_42_; 
v_res_42_ = l_Lean_Fmt_fmtJsonTerm(v_x_39_, v_a_40_, v_a_41_);
lean_dec_ref(v_a_40_);
return v_res_42_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1(){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_50_ = l_Lean_Fmt_fmtAttribute;
v___x_51_ = ((lean_object*)(l_Lean_Fmt_fmtJsonTerm___closed__3));
v___x_52_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___closed__2));
v___x_53_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtJsonTerm___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_50_, v___x_51_, v___x_52_, v___x_53_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___boxed(lean_object* v_a_56_){
_start:
{
lean_object* v_res_57_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1();
v_res_57_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_57_, 0, _res.v0);
}
return v_res_57_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtJsonObject___closed__3(void){
_start:
{
lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_64_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_65_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_65_, 0, v___x_64_);
return v___x_65_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtJsonObject___closed__4(void){
_start:
{
uint8_t v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_66_ = 1;
v___x_67_ = lean_obj_once(&l_Lean_Fmt_fmtJsonObject___closed__3, &l_Lean_Fmt_fmtJsonObject___closed__3_once, _init_l_Lean_Fmt_fmtJsonObject___closed__3);
v___x_68_ = lean_box(0);
v___x_69_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_69_, 0, v___x_68_);
lean_ctor_set(v___x_69_, 1, v___x_67_);
lean_ctor_set_uint8(v___x_69_, sizeof(void*)*2, v___x_66_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonObject(lean_object* v_x_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
lean_object* v___x_73_; uint8_t v___x_74_; 
v___x_73_ = ((lean_object*)(l_Lean_Fmt_fmtJsonObject___closed__1));
lean_inc(v_x_70_);
v___x_74_ = l_Lean_Syntax_isOfKind(v_x_70_, v___x_73_);
if (v___x_74_ == 0)
{
lean_object* v___x_75_; lean_object* v___x_76_; 
lean_dec(v_x_70_);
v___x_75_ = l_Lean_Fmt_Error_partialFormatter;
v___x_76_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
lean_ctor_set(v___x_76_, 1, v_a_72_);
return v___x_76_;
}
else
{
lean_object* v___x_77_; lean_object* v_lbTk_78_; lean_object* v___x_79_; 
v___x_77_ = lean_unsigned_to_nat(0u);
v_lbTk_78_ = l_Lean_Syntax_getArg(v_x_70_, v___x_77_);
v___x_79_ = l_Lean_Fmt_fmt(v_lbTk_78_, v_a_71_, v_a_72_);
if (lean_ptr_tag(v___x_79_) == 0)
{
lean_object* v_a_80_; lean_object* v_a_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v_fields_84_; lean_object* v___x_85_; 
v_a_80_ = lean_ctor_get(v___x_79_, 0);
lean_inc(v_a_80_);
v_a_81_ = lean_ctor_get(v___x_79_, 1);
lean_inc(v_a_81_);
lean_dec_ref_known(v___x_79_, 2);
v___x_82_ = lean_unsigned_to_nat(1u);
v___x_83_ = l_Lean_Syntax_getArg(v_x_70_, v___x_82_);
v_fields_84_ = l_Lean_Syntax_getArgs(v___x_83_);
lean_dec(v___x_83_);
v___x_85_ = l_Lean_Fmt_fmtTSepArray___redArg(v_fields_84_, v_a_71_, v_a_81_);
if (lean_ptr_tag(v___x_85_) == 0)
{
lean_object* v_a_86_; lean_object* v_a_87_; lean_object* v___x_88_; lean_object* v_rbTk_89_; lean_object* v___x_90_; 
v_a_86_ = lean_ctor_get(v___x_85_, 0);
lean_inc(v_a_86_);
v_a_87_ = lean_ctor_get(v___x_85_, 1);
lean_inc(v_a_87_);
lean_dec_ref_known(v___x_85_, 2);
v___x_88_ = lean_unsigned_to_nat(2u);
v_rbTk_89_ = l_Lean_Syntax_getArg(v_x_70_, v___x_88_);
lean_dec(v_x_70_);
v___x_90_ = l_Lean_Fmt_fmt(v_rbTk_89_, v_a_71_, v_a_87_);
if (lean_ptr_tag(v___x_90_) == 0)
{
lean_object* v_a_91_; lean_object* v_a_92_; lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_106_; 
v_a_91_ = lean_ctor_get(v___x_90_, 0);
v_a_92_ = lean_ctor_get(v___x_90_, 1);
v_isSharedCheck_106_ = !lean_is_exclusive(v___x_90_);
if (v_isSharedCheck_106_ == 0)
{
v___x_94_ = v___x_90_;
v_isShared_95_ = v_isSharedCheck_106_;
goto v_resetjp_93_;
}
else
{
lean_inc(v_a_92_);
lean_inc(v_a_91_);
lean_dec(v___x_90_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_106_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; uint8_t v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_104_; 
v___x_96_ = ((lean_object*)(l_Lean_Fmt_fmtJsonObject___closed__2));
v___x_97_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_98_ = lean_obj_once(&l_Lean_Fmt_fmtJsonObject___closed__4, &l_Lean_Fmt_fmtJsonObject___closed__4_once, _init_l_Lean_Fmt_fmtJsonObject___closed__4);
v___x_99_ = l_Lean_Fmt_Layouts_sepArray(v___x_96_, v_a_86_, v___x_98_);
lean_dec(v_a_86_);
v___x_100_ = 1;
v___x_101_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_101_, 0, v___x_97_);
lean_ctor_set_uint8(v___x_101_, sizeof(void*)*1, v___x_74_);
lean_ctor_set_uint8(v___x_101_, sizeof(void*)*1 + 1, v___x_100_);
v___x_102_ = l_Lean_Fmt_Layouts_bracketed(v_a_80_, v___x_99_, v_a_91_, v___x_101_);
if (v_isShared_95_ == 0)
{
lean_ctor_set(v___x_94_, 0, v___x_102_);
v___x_104_ = v___x_94_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_105_; 
v_reuseFailAlloc_105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_105_, 0, v___x_102_);
lean_ctor_set(v_reuseFailAlloc_105_, 1, v_a_92_);
v___x_104_ = v_reuseFailAlloc_105_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
return v___x_104_;
}
}
}
else
{
lean_dec(v_a_86_);
lean_dec(v_a_80_);
return v___x_90_;
}
}
else
{
lean_object* v_a_107_; lean_object* v_a_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_115_; 
lean_dec(v_a_80_);
lean_dec(v_x_70_);
v_a_107_ = lean_ctor_get(v___x_85_, 0);
v_a_108_ = lean_ctor_get(v___x_85_, 1);
v_isSharedCheck_115_ = !lean_is_exclusive(v___x_85_);
if (v_isSharedCheck_115_ == 0)
{
v___x_110_ = v___x_85_;
v_isShared_111_ = v_isSharedCheck_115_;
goto v_resetjp_109_;
}
else
{
lean_inc(v_a_108_);
lean_inc(v_a_107_);
lean_dec(v___x_85_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_115_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_113_; 
if (v_isShared_111_ == 0)
{
v___x_113_ = v___x_110_;
goto v_reusejp_112_;
}
else
{
lean_object* v_reuseFailAlloc_114_; 
v_reuseFailAlloc_114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_114_, 0, v_a_107_);
lean_ctor_set(v_reuseFailAlloc_114_, 1, v_a_108_);
v___x_113_ = v_reuseFailAlloc_114_;
goto v_reusejp_112_;
}
v_reusejp_112_:
{
return v___x_113_;
}
}
}
}
else
{
lean_dec(v_x_70_);
return v___x_79_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonObject___boxed(lean_object* v_x_116_, lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l_Lean_Fmt_fmtJsonObject(v_x_116_, v_a_117_, v_a_118_);
lean_dec_ref(v_a_117_);
return v_res_119_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1(){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_126_ = l_Lean_Fmt_fmtAttribute;
v___x_127_ = ((lean_object*)(l_Lean_Fmt_fmtJsonObject___closed__1));
v___x_128_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___closed__1));
v___x_129_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtJsonObject___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_126_, v___x_127_, v___x_128_, v___x_129_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___boxed(lean_object* v_a_132_){
_start:
{
lean_object* v_res_133_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1();
v_res_133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_133_, 0, _res.v0);
}
return v_res_133_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtJsonField___closed__5(void){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_145_ = ((lean_object*)(l_Lean_Fmt_fmtJsonField___closed__4));
v___x_146_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
lean_ctor_set(v___x_147_, 1, v___x_145_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonField(lean_object* v_x_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v___x_151_; uint8_t v___x_152_; 
v___x_151_ = ((lean_object*)(l_Lean_Fmt_fmtJsonField___closed__1));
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
v___x_155_ = lean_unsigned_to_nat(0u);
v___x_156_ = l_Lean_Syntax_getArg(v_x_148_, v___x_155_);
v___x_157_ = ((lean_object*)(l_Lean_Fmt_fmtJsonField___closed__3));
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
lean_object* v___x_161_; 
v___x_161_ = l_Lean_Fmt_fmt(v___x_156_, v_a_149_, v_a_150_);
if (lean_ptr_tag(v___x_161_) == 0)
{
lean_object* v_a_162_; lean_object* v_a_163_; lean_object* v___x_164_; lean_object* v_colonTk_165_; lean_object* v___x_166_; 
v_a_162_ = lean_ctor_get(v___x_161_, 0);
lean_inc(v_a_162_);
v_a_163_ = lean_ctor_get(v___x_161_, 1);
lean_inc(v_a_163_);
lean_dec_ref_known(v___x_161_, 2);
v___x_164_ = lean_unsigned_to_nat(1u);
v_colonTk_165_ = l_Lean_Syntax_getArg(v_x_148_, v___x_164_);
v___x_166_ = l_Lean_Fmt_fmt(v_colonTk_165_, v_a_149_, v_a_163_);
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
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_186_; 
v___x_177_ = l_Lean_Fmt_TaggedDoc_hardNested(v_a_162_);
v___x_178_ = lean_mk_empty_array_with_capacity(v___x_169_);
v___x_179_ = lean_array_push(v___x_178_, v___x_177_);
v___x_180_ = lean_array_push(v___x_179_, v_a_167_);
v___x_181_ = l_Lean_Fmt_Layouts_atomic(v___x_180_);
lean_dec_ref(v___x_180_);
v___x_182_ = lean_obj_once(&l_Lean_Fmt_fmtJsonField___closed__5, &l_Lean_Fmt_fmtJsonField___closed__5_once, _init_l_Lean_Fmt_fmtJsonField___closed__5);
v___x_183_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v___x_181_, v___x_182_, v_a_172_, v___x_158_);
v___x_184_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_183_);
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
lean_dec(v_a_162_);
return v___x_171_;
}
}
else
{
lean_dec(v_a_162_);
lean_dec(v_x_148_);
return v___x_166_;
}
}
else
{
lean_dec(v_x_148_);
return v___x_161_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonField___boxed(lean_object* v_x_189_, lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Lean_Fmt_fmtJsonField(v_x_189_, v_a_190_, v_a_191_);
lean_dec_ref(v_a_190_);
return v_res_192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1(){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_199_ = l_Lean_Fmt_fmtAttribute;
v___x_200_ = ((lean_object*)(l_Lean_Fmt_fmtJsonField___closed__1));
v___x_201_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___closed__1));
v___x_202_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtJsonField___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_199_, v___x_200_, v___x_201_, v___x_202_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___boxed(lean_object* v_a_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1();
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonIdent(lean_object* v_x_213_, lean_object* v_a_214_, lean_object* v_a_215_){
_start:
{
lean_object* v___x_216_; uint8_t v___x_217_; 
v___x_216_ = ((lean_object*)(l_Lean_Fmt_fmtJsonField___closed__3));
lean_inc(v_x_213_);
v___x_217_ = l_Lean_Syntax_isOfKind(v_x_213_, v___x_216_);
if (v___x_217_ == 0)
{
lean_object* v___x_218_; lean_object* v___x_219_; 
lean_dec(v_x_213_);
v___x_218_ = l_Lean_Fmt_Error_partialFormatter;
v___x_219_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_219_, 0, v___x_218_);
lean_ctor_set(v___x_219_, 1, v_a_215_);
return v___x_219_;
}
else
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_220_ = lean_unsigned_to_nat(0u);
v___x_221_ = l_Lean_Syntax_getArg(v_x_213_, v___x_220_);
lean_dec(v_x_213_);
v___x_222_ = ((lean_object*)(l_Lean_Fmt_fmtJsonIdent___closed__1));
lean_inc(v___x_221_);
v___x_223_ = l_Lean_Syntax_isOfKind(v___x_221_, v___x_222_);
if (v___x_223_ == 0)
{
lean_object* v___x_224_; uint8_t v___x_225_; 
v___x_224_ = ((lean_object*)(l_Lean_Fmt_fmtJsonIdent___closed__3));
lean_inc(v___x_221_);
v___x_225_ = l_Lean_Syntax_isOfKind(v___x_221_, v___x_224_);
if (v___x_225_ == 0)
{
lean_object* v___x_226_; lean_object* v___x_227_; 
lean_dec(v___x_221_);
v___x_226_ = l_Lean_Fmt_Error_partialFormatter;
v___x_227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_227_, 0, v___x_226_);
lean_ctor_set(v___x_227_, 1, v_a_215_);
return v___x_227_;
}
else
{
lean_object* v___x_228_; 
v___x_228_ = l_Lean_Fmt_fmt(v___x_221_, v_a_214_, v_a_215_);
return v___x_228_;
}
}
else
{
lean_object* v___x_229_; 
v___x_229_ = l_Lean_Fmt_fmt(v___x_221_, v_a_214_, v_a_215_);
return v___x_229_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonIdent___boxed(lean_object* v_x_230_, lean_object* v_a_231_, lean_object* v_a_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_Lean_Fmt_fmtJsonIdent(v_x_230_, v_a_231_, v_a_232_);
lean_dec_ref(v_a_231_);
return v_res_233_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1(){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_240_ = l_Lean_Fmt_fmtAttribute;
v___x_241_ = ((lean_object*)(l_Lean_Fmt_fmtJsonField___closed__3));
v___x_242_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___closed__1));
v___x_243_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtJsonIdent___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_240_, v___x_241_, v___x_242_, v___x_243_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___boxed(lean_object* v_a_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1();
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonArray(lean_object* v_x_253_, lean_object* v_a_254_, lean_object* v_a_255_){
_start:
{
lean_object* v___x_256_; uint8_t v___x_257_; 
v___x_256_ = ((lean_object*)(l_Lean_Fmt_fmtJsonArray___closed__1));
lean_inc(v_x_253_);
v___x_257_ = l_Lean_Syntax_isOfKind(v_x_253_, v___x_256_);
if (v___x_257_ == 0)
{
lean_object* v___x_258_; lean_object* v___x_259_; 
lean_dec(v_x_253_);
v___x_258_ = l_Lean_Fmt_Error_partialFormatter;
v___x_259_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_259_, 0, v___x_258_);
lean_ctor_set(v___x_259_, 1, v_a_255_);
return v___x_259_;
}
else
{
lean_object* v___x_260_; lean_object* v_lbTk_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v_rbTk_265_; lean_object* v_elems_266_; lean_object* v___x_267_; 
v___x_260_ = lean_unsigned_to_nat(0u);
v_lbTk_261_ = l_Lean_Syntax_getArg(v_x_253_, v___x_260_);
v___x_262_ = lean_unsigned_to_nat(1u);
v___x_263_ = l_Lean_Syntax_getArg(v_x_253_, v___x_262_);
v___x_264_ = lean_unsigned_to_nat(2u);
v_rbTk_265_ = l_Lean_Syntax_getArg(v_x_253_, v___x_264_);
lean_dec(v_x_253_);
v_elems_266_ = l_Lean_Syntax_getArgs(v___x_263_);
lean_dec(v___x_263_);
v___x_267_ = l_Lean_Fmt_fmtArrayLit___redArg(v_lbTk_261_, v_elems_266_, v_rbTk_265_, v_a_254_, v_a_255_);
lean_dec_ref(v_elems_266_);
return v___x_267_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonArray___boxed(lean_object* v_x_268_, lean_object* v_a_269_, lean_object* v_a_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l_Lean_Fmt_fmtJsonArray(v_x_268_, v_a_269_, v_a_270_);
lean_dec_ref(v_a_269_);
return v_res_271_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1(){
_start:
{
lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_278_ = l_Lean_Fmt_fmtAttribute;
v___x_279_ = ((lean_object*)(l_Lean_Fmt_fmtJsonArray___closed__1));
v___x_280_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___closed__1));
v___x_281_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtJsonArray___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_278_, v___x_279_, v___x_280_, v___x_281_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___boxed(lean_object* v_a_284_){
_start:
{
lean_object* v_res_285_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1();
v_res_285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_285_, 0, _res.v0);
}
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonNum(lean_object* v_x_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
lean_object* v_minusTk_x3f_298_; lean_object* v___y_299_; lean_object* v___y_300_; lean_object* v___x_322_; uint8_t v___x_323_; 
v___x_322_ = ((lean_object*)(l_Lean_Fmt_fmtJsonNum___closed__3));
lean_inc(v_x_294_);
v___x_323_ = l_Lean_Syntax_isOfKind(v_x_294_, v___x_322_);
if (v___x_323_ == 0)
{
lean_object* v___x_324_; lean_object* v___x_325_; 
lean_dec(v_x_294_);
v___x_324_ = l_Lean_Fmt_Error_partialFormatter;
v___x_325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_325_, 0, v___x_324_);
lean_ctor_set(v___x_325_, 1, v_a_296_);
return v___x_325_;
}
else
{
lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_326_ = lean_unsigned_to_nat(0u);
v___x_327_ = l_Lean_Syntax_getArg(v_x_294_, v___x_326_);
v___x_328_ = l_Lean_Syntax_isNone(v___x_327_);
if (v___x_328_ == 0)
{
lean_object* v___x_329_; uint8_t v___x_330_; 
v___x_329_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_327_);
v___x_330_ = l_Lean_Syntax_matchesNull(v___x_327_, v___x_329_);
if (v___x_330_ == 0)
{
lean_object* v___x_331_; lean_object* v___x_332_; 
lean_dec(v___x_327_);
lean_dec(v_x_294_);
v___x_331_ = l_Lean_Fmt_Error_partialFormatter;
v___x_332_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_332_, 0, v___x_331_);
lean_ctor_set(v___x_332_, 1, v_a_296_);
return v___x_332_;
}
else
{
lean_object* v_minusTk_x3f_333_; lean_object* v___x_334_; 
v_minusTk_x3f_333_ = l_Lean_Syntax_getArg(v___x_327_, v___x_326_);
lean_dec(v___x_327_);
v___x_334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_334_, 0, v_minusTk_x3f_333_);
v_minusTk_x3f_298_ = v___x_334_;
v___y_299_ = v_a_295_;
v___y_300_ = v_a_296_;
goto v___jp_297_;
}
}
else
{
lean_object* v___x_335_; 
lean_dec(v___x_327_);
v___x_335_ = lean_box(0);
v_minusTk_x3f_298_ = v___x_335_;
v___y_299_ = v_a_295_;
v___y_300_ = v_a_296_;
goto v___jp_297_;
}
}
v___jp_297_:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_301_ = lean_unsigned_to_nat(1u);
v___x_302_ = l_Lean_Syntax_getArg(v_x_294_, v___x_301_);
lean_dec(v_x_294_);
v___x_303_ = ((lean_object*)(l_Lean_Fmt_fmtJsonNum___closed__1));
lean_inc(v___x_302_);
v___x_304_ = l_Lean_Syntax_isOfKind(v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; lean_object* v___x_306_; 
lean_dec(v___x_302_);
lean_dec(v_minusTk_x3f_298_);
v___x_305_ = l_Lean_Fmt_Error_partialFormatter;
v___x_306_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_305_);
lean_ctor_set(v___x_306_, 1, v___y_300_);
return v___x_306_;
}
else
{
lean_object* v___x_307_; 
v___x_307_ = l_Lean_Fmt_fmt_x3f(v_minusTk_x3f_298_, v___y_299_, v___y_300_);
if (lean_ptr_tag(v___x_307_) == 0)
{
lean_object* v_a_308_; lean_object* v_a_309_; lean_object* v___x_310_; 
v_a_308_ = lean_ctor_get(v___x_307_, 0);
lean_inc(v_a_308_);
v_a_309_ = lean_ctor_get(v___x_307_, 1);
lean_inc(v_a_309_);
lean_dec_ref_known(v___x_307_, 2);
v___x_310_ = l_Lean_Fmt_fmt(v___x_302_, v___y_299_, v_a_309_);
if (lean_ptr_tag(v___x_310_) == 0)
{
lean_object* v_a_311_; lean_object* v_a_312_; lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_321_; 
v_a_311_ = lean_ctor_get(v___x_310_, 0);
v_a_312_ = lean_ctor_get(v___x_310_, 1);
v_isSharedCheck_321_ = !lean_is_exclusive(v___x_310_);
if (v_isSharedCheck_321_ == 0)
{
v___x_314_ = v___x_310_;
v_isShared_315_ = v_isSharedCheck_321_;
goto v_resetjp_313_;
}
else
{
lean_inc(v_a_312_);
lean_inc(v_a_311_);
lean_dec(v___x_310_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_321_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
uint8_t v___x_316_; lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_316_ = 0;
v___x_317_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_308_, v_a_311_, v___x_316_);
if (v_isShared_315_ == 0)
{
lean_ctor_set(v___x_314_, 0, v___x_317_);
v___x_319_ = v___x_314_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_320_, 1, v_a_312_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
return v___x_319_;
}
}
}
else
{
lean_dec(v_a_308_);
return v___x_310_;
}
}
else
{
lean_dec(v___x_302_);
return v___x_307_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonNum___boxed(lean_object* v_x_336_, lean_object* v_a_337_, lean_object* v_a_338_){
_start:
{
lean_object* v_res_339_; 
v_res_339_ = l_Lean_Fmt_fmtJsonNum(v_x_336_, v_a_337_, v_a_338_);
lean_dec_ref(v_a_337_);
return v_res_339_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1(){
_start:
{
lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; 
v___x_346_ = l_Lean_Fmt_fmtAttribute;
v___x_347_ = ((lean_object*)(l_Lean_Fmt_fmtJsonNum___closed__3));
v___x_348_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___closed__1));
v___x_349_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtJsonNum___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_346_, v___x_347_, v___x_348_, v___x_349_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___boxed(lean_object* v_a_352_){
_start:
{
lean_object* v_res_353_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1();
v_res_353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_353_, 0, _res.v0);
}
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonScientific(lean_object* v_x_362_, lean_object* v_a_363_, lean_object* v_a_364_){
_start:
{
lean_object* v_minusTk_x3f_366_; lean_object* v___y_367_; lean_object* v___y_368_; lean_object* v___x_390_; uint8_t v___x_391_; 
v___x_390_ = ((lean_object*)(l_Lean_Fmt_fmtJsonScientific___closed__3));
lean_inc(v_x_362_);
v___x_391_ = l_Lean_Syntax_isOfKind(v_x_362_, v___x_390_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; lean_object* v___x_393_; 
lean_dec(v_x_362_);
v___x_392_ = l_Lean_Fmt_Error_partialFormatter;
v___x_393_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_393_, 0, v___x_392_);
lean_ctor_set(v___x_393_, 1, v_a_364_);
return v___x_393_;
}
else
{
lean_object* v___x_394_; lean_object* v___x_395_; uint8_t v___x_396_; 
v___x_394_ = lean_unsigned_to_nat(0u);
v___x_395_ = l_Lean_Syntax_getArg(v_x_362_, v___x_394_);
v___x_396_ = l_Lean_Syntax_isNone(v___x_395_);
if (v___x_396_ == 0)
{
lean_object* v___x_397_; uint8_t v___x_398_; 
v___x_397_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_395_);
v___x_398_ = l_Lean_Syntax_matchesNull(v___x_395_, v___x_397_);
if (v___x_398_ == 0)
{
lean_object* v___x_399_; lean_object* v___x_400_; 
lean_dec(v___x_395_);
lean_dec(v_x_362_);
v___x_399_ = l_Lean_Fmt_Error_partialFormatter;
v___x_400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_400_, 0, v___x_399_);
lean_ctor_set(v___x_400_, 1, v_a_364_);
return v___x_400_;
}
else
{
lean_object* v_minusTk_x3f_401_; lean_object* v___x_402_; 
v_minusTk_x3f_401_ = l_Lean_Syntax_getArg(v___x_395_, v___x_394_);
lean_dec(v___x_395_);
v___x_402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_402_, 0, v_minusTk_x3f_401_);
v_minusTk_x3f_366_ = v___x_402_;
v___y_367_ = v_a_363_;
v___y_368_ = v_a_364_;
goto v___jp_365_;
}
}
else
{
lean_object* v___x_403_; 
lean_dec(v___x_395_);
v___x_403_ = lean_box(0);
v_minusTk_x3f_366_ = v___x_403_;
v___y_367_ = v_a_363_;
v___y_368_ = v_a_364_;
goto v___jp_365_;
}
}
v___jp_365_:
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; uint8_t v___x_372_; 
v___x_369_ = lean_unsigned_to_nat(1u);
v___x_370_ = l_Lean_Syntax_getArg(v_x_362_, v___x_369_);
lean_dec(v_x_362_);
v___x_371_ = ((lean_object*)(l_Lean_Fmt_fmtJsonScientific___closed__1));
lean_inc(v___x_370_);
v___x_372_ = l_Lean_Syntax_isOfKind(v___x_370_, v___x_371_);
if (v___x_372_ == 0)
{
lean_object* v___x_373_; lean_object* v___x_374_; 
lean_dec(v___x_370_);
lean_dec(v_minusTk_x3f_366_);
v___x_373_ = l_Lean_Fmt_Error_partialFormatter;
v___x_374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_374_, 0, v___x_373_);
lean_ctor_set(v___x_374_, 1, v___y_368_);
return v___x_374_;
}
else
{
lean_object* v___x_375_; 
v___x_375_ = l_Lean_Fmt_fmt_x3f(v_minusTk_x3f_366_, v___y_367_, v___y_368_);
if (lean_ptr_tag(v___x_375_) == 0)
{
lean_object* v_a_376_; lean_object* v_a_377_; lean_object* v___x_378_; 
v_a_376_ = lean_ctor_get(v___x_375_, 0);
lean_inc(v_a_376_);
v_a_377_ = lean_ctor_get(v___x_375_, 1);
lean_inc(v_a_377_);
lean_dec_ref_known(v___x_375_, 2);
v___x_378_ = l_Lean_Fmt_fmt(v___x_370_, v___y_367_, v_a_377_);
if (lean_ptr_tag(v___x_378_) == 0)
{
lean_object* v_a_379_; lean_object* v_a_380_; lean_object* v___x_382_; uint8_t v_isShared_383_; uint8_t v_isSharedCheck_389_; 
v_a_379_ = lean_ctor_get(v___x_378_, 0);
v_a_380_ = lean_ctor_get(v___x_378_, 1);
v_isSharedCheck_389_ = !lean_is_exclusive(v___x_378_);
if (v_isSharedCheck_389_ == 0)
{
v___x_382_ = v___x_378_;
v_isShared_383_ = v_isSharedCheck_389_;
goto v_resetjp_381_;
}
else
{
lean_inc(v_a_380_);
lean_inc(v_a_379_);
lean_dec(v___x_378_);
v___x_382_ = lean_box(0);
v_isShared_383_ = v_isSharedCheck_389_;
goto v_resetjp_381_;
}
v_resetjp_381_:
{
uint8_t v___x_384_; lean_object* v___x_385_; lean_object* v___x_387_; 
v___x_384_ = 0;
v___x_385_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_376_, v_a_379_, v___x_384_);
if (v_isShared_383_ == 0)
{
lean_ctor_set(v___x_382_, 0, v___x_385_);
v___x_387_ = v___x_382_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_a_380_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
else
{
lean_dec(v_a_376_);
return v___x_378_;
}
}
else
{
lean_dec(v___x_370_);
return v___x_375_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonScientific___boxed(lean_object* v_x_404_, lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l_Lean_Fmt_fmtJsonScientific(v_x_404_, v_a_405_, v_a_406_);
lean_dec_ref(v_a_405_);
return v_res_407_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1(){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_414_ = l_Lean_Fmt_fmtAttribute;
v___x_415_ = ((lean_object*)(l_Lean_Fmt_fmtJsonScientific___closed__3));
v___x_416_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___closed__1));
v___x_417_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtJsonScientific___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_414_, v___x_415_, v___x_416_, v___x_417_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___boxed(lean_object* v_a_420_){
_start:
{
lean_object* v_res_421_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1();
v_res_421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_421_, 0, _res.v0);
}
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonStr(lean_object* v_x_427_, lean_object* v_a_428_, lean_object* v_a_429_){
_start:
{
lean_object* v___x_430_; uint8_t v___x_431_; 
v___x_430_ = ((lean_object*)(l_Lean_Fmt_fmtJsonStr___closed__1));
lean_inc(v_x_427_);
v___x_431_ = l_Lean_Syntax_isOfKind(v_x_427_, v___x_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; lean_object* v___x_433_; 
lean_dec(v_x_427_);
v___x_432_ = l_Lean_Fmt_Error_partialFormatter;
v___x_433_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_433_, 0, v___x_432_);
lean_ctor_set(v___x_433_, 1, v_a_429_);
return v___x_433_;
}
else
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; uint8_t v___x_437_; 
v___x_434_ = lean_unsigned_to_nat(0u);
v___x_435_ = l_Lean_Syntax_getArg(v_x_427_, v___x_434_);
lean_dec(v_x_427_);
v___x_436_ = ((lean_object*)(l_Lean_Fmt_fmtJsonIdent___closed__3));
lean_inc(v___x_435_);
v___x_437_ = l_Lean_Syntax_isOfKind(v___x_435_, v___x_436_);
if (v___x_437_ == 0)
{
lean_object* v___x_438_; lean_object* v___x_439_; 
lean_dec(v___x_435_);
v___x_438_ = l_Lean_Fmt_Error_partialFormatter;
v___x_439_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_438_);
lean_ctor_set(v___x_439_, 1, v_a_429_);
return v___x_439_;
}
else
{
lean_object* v___x_440_; 
v___x_440_ = l_Lean_Fmt_fmt(v___x_435_, v_a_428_, v_a_429_);
return v___x_440_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtJsonStr___boxed(lean_object* v_x_441_, lean_object* v_a_442_, lean_object* v_a_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_Lean_Fmt_fmtJsonStr(v_x_441_, v_a_442_, v_a_443_);
lean_dec_ref(v_a_442_);
return v_res_444_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1(){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; 
v___x_451_ = l_Lean_Fmt_fmtAttribute;
v___x_452_ = ((lean_object*)(l_Lean_Fmt_fmtJsonStr___closed__1));
v___x_453_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___closed__1));
v___x_454_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtJsonStr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_451_, v___x_452_, v___x_453_, v___x_454_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___boxed(lean_object* v_a_457_){
_start:
{
lean_object* v_res_458_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1();
v_res_458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_458_, 0, _res.v0);
}
return v_res_458_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Data_Json_Elab(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonTerm___regBuiltin_Lean_Fmt_fmtJsonTerm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonObject___regBuiltin_Lean_Fmt_fmtJsonObject__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonField___regBuiltin_Lean_Fmt_fmtJsonField__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonIdent___regBuiltin_Lean_Fmt_fmtJsonIdent__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonArray___regBuiltin_Lean_Fmt_fmtJsonArray__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonNum___regBuiltin_Lean_Fmt_fmtJsonNum__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonScientific___regBuiltin_Lean_Fmt_fmtJsonScientific__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Data_Json_Elab_0__Lean_Fmt_fmtJsonStr___regBuiltin_Lean_Fmt_fmtJsonStr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Data_Json_Elab(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Data_Json_Elab(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Data_Json_Elab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Data_Json_Elab(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Data_Json_Elab(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Json_Elab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Data_Json_Elab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Data_Json_Elab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Data_Json_Elab(builtin);
}
#ifdef __cplusplus
}
#endif
