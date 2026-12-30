// Lean compiler output
// Module: Lake.Formatters.Build.Data
// Imports: public import Lean.Fmt.FmtM.Basic meta import Lake.Build.Data import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtDeclarationSignature(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtDeclWithModifiers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_globalSignature(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
static const lean_string_object l_Lake_Formatters_fmtDataTypeDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lake_Formatters_fmtDataTypeDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtDataTypeDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lake_Formatters_fmtDataTypeDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__1_value;
static const lean_array_object l_Lake_Formatters_fmtDataTypeDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Formatters_fmtDataTypeDecl___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__2_value;
static const lean_string_object l_Lake_Formatters_fmtDataTypeDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l_Lake_Formatters_fmtDataTypeDecl___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value;
static const lean_string_object l_Lake_Formatters_fmtDataTypeDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "dataTypeDecl"};
static const lean_object* l_Lake_Formatters_fmtDataTypeDecl___closed__4 = (const lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__4_value;
static const lean_ctor_object l_Lake_Formatters_fmtDataTypeDecl___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtDataTypeDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__5_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__4_value),LEAN_SCALAR_PTR_LITERAL(143, 208, 230, 96, 184, 13, 30, 26)}};
static const lean_object* l_Lake_Formatters_fmtDataTypeDecl___closed__5 = (const lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__5_value;
static const lean_string_object l_Lake_Formatters_fmtDataTypeDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lake_Formatters_fmtDataTypeDecl___closed__6 = (const lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__6_value;
static const lean_string_object l_Lake_Formatters_fmtDataTypeDecl___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lake_Formatters_fmtDataTypeDecl___closed__7 = (const lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__7_value;
static const lean_string_object l_Lake_Formatters_fmtDataTypeDecl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lake_Formatters_fmtDataTypeDecl___closed__8 = (const lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__8_value;
static const lean_string_object l_Lake_Formatters_fmtDataTypeDecl___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lake_Formatters_fmtDataTypeDecl___closed__9 = (const lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__9_value;
static const lean_ctor_object l_Lake_Formatters_fmtDataTypeDecl___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__6_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lake_Formatters_fmtDataTypeDecl___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__10_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lake_Formatters_fmtDataTypeDecl___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__10_value_aux_1),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__8_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lake_Formatters_fmtDataTypeDecl___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__10_value_aux_2),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__9_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lake_Formatters_fmtDataTypeDecl___closed__10 = (const lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__10_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDataTypeDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDataTypeDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Formatters"};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__0_value;
static const lean_string_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtDataTypeDecl"};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__1_value;
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__2_value_aux_0),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__2_value_aux_1),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(248, 72, 251, 122, 252, 99, 166, 215)}};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__2 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtBuiltinFacetCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "builtinFacetCommand"};
static const lean_object* l_Lake_Formatters_fmtBuiltinFacetCommand___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtBuiltinFacetCommand___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtBuiltinFacetCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtBuiltinFacetCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtBuiltinFacetCommand___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtBuiltinFacetCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 118, 124, 184, 192, 242, 254, 60)}};
static const lean_object* l_Lake_Formatters_fmtBuiltinFacetCommand___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtBuiltinFacetCommand___closed__1_value;
static const lean_array_object l_Lake_Formatters_fmtBuiltinFacetCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Formatters_fmtBuiltinFacetCommand___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtBuiltinFacetCommand___closed__2_value;
static const lean_string_object l_Lake_Formatters_fmtBuiltinFacetCommand___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l_Lake_Formatters_fmtBuiltinFacetCommand___closed__3 = (const lean_object*)&l_Lake_Formatters_fmtBuiltinFacetCommand___closed__3_value;
static const lean_ctor_object l_Lake_Formatters_fmtBuiltinFacetCommand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtBuiltinFacetCommand___closed__3_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l_Lake_Formatters_fmtBuiltinFacetCommand___closed__4 = (const lean_object*)&l_Lake_Formatters_fmtBuiltinFacetCommand___closed__4_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtBuiltinFacetCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtBuiltinFacetCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtBuiltinFacetCommand"};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 194, 57, 147, 94, 91, 44, 199)}};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___boxed(lean_object*);
static const lean_array_object l_Lake_Formatters_fmtFacetDataDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Formatters_fmtFacetDataDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtFacetDataDecl___closed__0_value;
static const lean_string_object l_Lake_Formatters_fmtFacetDataDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "facetDataDecl"};
static const lean_object* l_Lake_Formatters_fmtFacetDataDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtFacetDataDecl___closed__1_value;
static const lean_ctor_object l_Lake_Formatters_fmtFacetDataDecl___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtFacetDataDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtFacetDataDecl___closed__2_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtFacetDataDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(122, 4, 106, 30, 217, 73, 248, 83)}};
static const lean_object* l_Lake_Formatters_fmtFacetDataDecl___closed__2 = (const lean_object*)&l_Lake_Formatters_fmtFacetDataDecl___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFacetDataDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFacetDataDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtFacetDataDecl"};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(191, 100, 35, 249, 170, 96, 39, 161)}};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtCustomDataDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "customDataDecl"};
static const lean_object* l_Lake_Formatters_fmtCustomDataDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtCustomDataDecl___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtCustomDataDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtCustomDataDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtCustomDataDecl___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtCustomDataDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 51, 251, 114, 214, 40, 109, 65)}};
static const lean_object* l_Lake_Formatters_fmtCustomDataDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtCustomDataDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtCustomDataDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtCustomDataDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtCustomDataDecl"};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(4, 4, 162, 20, 191, 28, 157, 241)}};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtPackageDataDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "packageDataDecl"};
static const lean_object* l_Lake_Formatters_fmtPackageDataDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtPackageDataDecl___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtPackageDataDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtPackageDataDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtPackageDataDecl___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtPackageDataDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 160, 98, 6, 154, 122, 231, 28)}};
static const lean_object* l_Lake_Formatters_fmtPackageDataDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtPackageDataDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageDataDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageDataDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtPackageDataDecl"};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 157, 230, 147, 252, 188, 110, 45)}};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtModuleDataDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "moduleDataDecl"};
static const lean_object* l_Lake_Formatters_fmtModuleDataDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtModuleDataDecl___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtModuleDataDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtModuleDataDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtModuleDataDecl___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtModuleDataDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(186, 236, 99, 131, 4, 228, 74, 185)}};
static const lean_object* l_Lake_Formatters_fmtModuleDataDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtModuleDataDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleDataDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleDataDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtModuleDataDecl"};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(30, 237, 15, 43, 11, 5, 44, 200)}};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___boxed(lean_object*);
static const lean_string_object l_Lake_Formatters_fmtLibraryDataDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "libraryDataDecl"};
static const lean_object* l_Lake_Formatters_fmtLibraryDataDecl___closed__0 = (const lean_object*)&l_Lake_Formatters_fmtLibraryDataDecl___closed__0_value;
static const lean_ctor_object l_Lake_Formatters_fmtLibraryDataDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Formatters_fmtLibraryDataDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Formatters_fmtLibraryDataDecl___closed__1_value_aux_0),((lean_object*)&l_Lake_Formatters_fmtLibraryDataDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 126, 44, 46, 121, 159, 210, 189)}};
static const lean_object* l_Lake_Formatters_fmtLibraryDataDecl___closed__1 = (const lean_object*)&l_Lake_Formatters_fmtLibraryDataDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLibraryDataDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLibraryDataDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtLibraryDataDecl"};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__0 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Formatters_fmtDataTypeDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 221, 165, 186, 116, 133, 231, 135)}};
static const lean_ctor_object l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 187, 255, 179, 70, 187, 6, 92)}};
static const lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__1 = (const lean_object*)&l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1();
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDataTypeDecl(lean_object* v_x_20_, lean_object* v_a_21_, lean_object* v_a_22_){
_start:
{
lean_object* v_docComment_x3f_24_; lean_object* v___y_25_; lean_object* v___y_26_; lean_object* v___x_50_; uint8_t v___x_51_; 
v___x_50_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__5));
lean_inc(v_x_20_);
v___x_51_ = l_Lean_Syntax_isOfKind(v_x_20_, v___x_50_);
if (v___x_51_ == 0)
{
lean_object* v___x_52_; lean_object* v___x_53_; 
lean_dec(v_x_20_);
v___x_52_ = l_Lean_Fmt_Error_partialFormatter;
v___x_53_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_53_, 0, v___x_52_);
lean_ctor_set(v___x_53_, 1, v_a_22_);
return v___x_53_;
}
else
{
lean_object* v___x_54_; lean_object* v___x_55_; uint8_t v___x_56_; 
v___x_54_ = lean_unsigned_to_nat(0u);
v___x_55_ = l_Lean_Syntax_getArg(v_x_20_, v___x_54_);
v___x_56_ = l_Lean_Syntax_isNone(v___x_55_);
if (v___x_56_ == 0)
{
lean_object* v___x_57_; uint8_t v___x_58_; 
v___x_57_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_55_);
v___x_58_ = l_Lean_Syntax_matchesNull(v___x_55_, v___x_57_);
if (v___x_58_ == 0)
{
lean_object* v___x_59_; lean_object* v___x_60_; 
lean_dec(v___x_55_);
lean_dec(v_x_20_);
v___x_59_ = l_Lean_Fmt_Error_partialFormatter;
v___x_60_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_60_, 0, v___x_59_);
lean_ctor_set(v___x_60_, 1, v_a_22_);
return v___x_60_;
}
else
{
lean_object* v_docComment_x3f_61_; lean_object* v___x_62_; uint8_t v___x_63_; 
v_docComment_x3f_61_ = l_Lean_Syntax_getArg(v___x_55_, v___x_54_);
lean_dec(v___x_55_);
v___x_62_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__10));
lean_inc(v_docComment_x3f_61_);
v___x_63_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_61_, v___x_62_);
if (v___x_63_ == 0)
{
lean_object* v___x_64_; lean_object* v___x_65_; 
lean_dec(v_docComment_x3f_61_);
lean_dec(v_x_20_);
v___x_64_ = l_Lean_Fmt_Error_partialFormatter;
v___x_65_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_65_, 0, v___x_64_);
lean_ctor_set(v___x_65_, 1, v_a_22_);
return v___x_65_;
}
else
{
lean_object* v___x_66_; 
v___x_66_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_66_, 0, v_docComment_x3f_61_);
v_docComment_x3f_24_ = v___x_66_;
v___y_25_ = v_a_21_;
v___y_26_ = v_a_22_;
goto v___jp_23_;
}
}
}
else
{
lean_object* v___x_67_; 
lean_dec(v___x_55_);
v___x_67_ = lean_box(0);
v_docComment_x3f_24_ = v___x_67_;
v___y_25_ = v_a_21_;
v___y_26_ = v_a_22_;
goto v___jp_23_;
}
}
v___jp_23_:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; uint8_t v___x_30_; 
v___x_27_ = lean_unsigned_to_nat(2u);
v___x_28_ = l_Lean_Syntax_getArg(v_x_20_, v___x_27_);
v___x_29_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__1));
lean_inc(v___x_28_);
v___x_30_ = l_Lean_Syntax_isOfKind(v___x_28_, v___x_29_);
if (v___x_30_ == 0)
{
lean_object* v___x_31_; lean_object* v___x_32_; 
lean_dec(v___x_28_);
lean_dec(v_docComment_x3f_24_);
lean_dec(v_x_20_);
v___x_31_ = l_Lean_Fmt_Error_partialFormatter;
v___x_32_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_32_, 0, v___x_31_);
lean_ctor_set(v___x_32_, 1, v___y_26_);
return v___x_32_;
}
else
{
lean_object* v___x_33_; lean_object* v_dataTypeTk_34_; lean_object* v___x_35_; lean_object* v_typeAscriptionTk_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_33_ = lean_unsigned_to_nat(1u);
v_dataTypeTk_34_ = l_Lean_Syntax_getArg(v_x_20_, v___x_33_);
v___x_35_ = lean_unsigned_to_nat(3u);
v_typeAscriptionTk_36_ = l_Lean_Syntax_getArg(v_x_20_, v___x_35_);
v___x_37_ = lean_unsigned_to_nat(4u);
v___x_38_ = l_Lean_Syntax_getArg(v_x_20_, v___x_37_);
lean_dec(v_x_20_);
v___x_39_ = lean_mk_empty_array_with_capacity(v___x_33_);
v___x_40_ = lean_array_push(v___x_39_, v_dataTypeTk_34_);
v___x_41_ = lean_box(0);
v___x_42_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_42_, 0, v___x_28_);
v___x_43_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__2));
v___x_44_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_44_, 0, v_typeAscriptionTk_36_);
v___x_45_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_45_, 0, v___x_38_);
v___x_46_ = l_Lean_Fmt_fmtDeclarationSignature(v___x_40_, v___x_41_, v___x_42_, v___x_43_, v___x_44_, v___x_45_, v___y_25_, v___y_26_);
if (lean_ptr_tag(v___x_46_) == 0)
{
lean_object* v_a_47_; lean_object* v_a_48_; lean_object* v___x_49_; 
v_a_47_ = lean_ctor_get(v___x_46_, 0);
lean_inc(v_a_47_);
v_a_48_ = lean_ctor_get(v___x_46_, 1);
lean_inc(v_a_48_);
lean_dec_ref_known(v___x_46_, 2);
v___x_49_ = l_Lean_Fmt_fmtDeclWithModifiers(v_docComment_x3f_24_, v___x_41_, v___x_43_, v_a_47_, v___y_25_, v_a_48_);
return v___x_49_;
}
else
{
lean_dec(v_docComment_x3f_24_);
return v___x_46_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtDataTypeDecl___boxed(lean_object* v_x_68_, lean_object* v_a_69_, lean_object* v_a_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l_Lake_Formatters_fmtDataTypeDecl(v_x_68_, v_a_69_, v_a_70_);
lean_dec_ref(v_a_69_);
return v_res_71_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1(){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_79_ = l_Lean_Fmt_fmtAttribute;
v___x_80_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__5));
v___x_81_ = ((lean_object*)(l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___closed__2));
v___x_82_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtDataTypeDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_79_, v___x_80_, v___x_81_, v___x_82_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___boxed(lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1();
v_res_86_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_86_, 0, _res.v0);
}
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtBuiltinFacetCommand(lean_object* v_x_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
lean_object* v___x_99_; uint8_t v___x_100_; 
v___x_99_ = ((lean_object*)(l_Lake_Formatters_fmtBuiltinFacetCommand___closed__1));
lean_inc(v_x_96_);
v___x_100_ = l_Lean_Syntax_isOfKind(v_x_96_, v___x_99_);
if (v___x_100_ == 0)
{
lean_object* v___x_101_; lean_object* v___x_102_; 
lean_dec(v_x_96_);
v___x_101_ = l_Lean_Fmt_Error_partialFormatter;
v___x_102_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_102_, 0, v___x_101_);
lean_ctor_set(v___x_102_, 1, v_a_98_);
return v___x_102_;
}
else
{
lean_object* v___x_103_; lean_object* v___y_105_; lean_object* v___y_106_; lean_object* v___y_107_; lean_object* v___y_108_; lean_object* v___y_109_; lean_object* v___y_110_; lean_object* v___y_111_; lean_object* v___y_112_; lean_object* v___y_113_; lean_object* v___y_114_; lean_object* v___y_115_; lean_object* v___y_116_; lean_object* v___y_155_; lean_object* v___y_156_; lean_object* v_id_x3f_157_; lean_object* v_atTk_x3f_158_; lean_object* v___y_159_; lean_object* v___y_160_; lean_object* v_docComment_x3f_191_; lean_object* v___y_192_; lean_object* v___y_193_; lean_object* v___x_216_; uint8_t v___x_217_; 
v___x_103_ = lean_unsigned_to_nat(0u);
v___x_216_ = l_Lean_Syntax_getArg(v_x_96_, v___x_103_);
v___x_217_ = l_Lean_Syntax_isNone(v___x_216_);
if (v___x_217_ == 0)
{
lean_object* v___x_218_; uint8_t v___x_219_; 
v___x_218_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_216_);
v___x_219_ = l_Lean_Syntax_matchesNull(v___x_216_, v___x_218_);
if (v___x_219_ == 0)
{
lean_object* v___x_220_; lean_object* v___x_221_; 
lean_dec(v___x_216_);
lean_dec(v_x_96_);
v___x_220_ = l_Lean_Fmt_Error_partialFormatter;
v___x_221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_220_);
lean_ctor_set(v___x_221_, 1, v_a_98_);
return v___x_221_;
}
else
{
lean_object* v_docComment_x3f_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
v_docComment_x3f_222_ = l_Lean_Syntax_getArg(v___x_216_, v___x_103_);
lean_dec(v___x_216_);
v___x_223_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__10));
lean_inc(v_docComment_x3f_222_);
v___x_224_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_222_, v___x_223_);
if (v___x_224_ == 0)
{
lean_object* v___x_225_; lean_object* v___x_226_; 
lean_dec(v_docComment_x3f_222_);
lean_dec(v_x_96_);
v___x_225_ = l_Lean_Fmt_Error_partialFormatter;
v___x_226_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_226_, 0, v___x_225_);
lean_ctor_set(v___x_226_, 1, v_a_98_);
return v___x_226_;
}
else
{
lean_object* v___x_227_; 
v___x_227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_227_, 0, v_docComment_x3f_222_);
v_docComment_x3f_191_ = v___x_227_;
v___y_192_ = v_a_97_;
v___y_193_ = v_a_98_;
goto v___jp_190_;
}
}
}
else
{
lean_object* v___x_228_; 
lean_dec(v___x_216_);
v___x_228_ = lean_box(0);
v_docComment_x3f_191_ = v___x_228_;
v___y_192_ = v_a_97_;
v___y_193_ = v_a_98_;
goto v___jp_190_;
}
v___jp_104_:
{
lean_object* v___x_117_; 
v___x_117_ = l_Lean_Fmt_fmt_x3f(v___y_116_, v___y_107_, v___y_113_);
if (lean_ptr_tag(v___x_117_) == 0)
{
lean_object* v_a_118_; lean_object* v_a_119_; lean_object* v___x_120_; 
v_a_118_ = lean_ctor_get(v___x_117_, 0);
lean_inc(v_a_118_);
v_a_119_ = lean_ctor_get(v___x_117_, 1);
lean_inc(v_a_119_);
lean_dec_ref_known(v___x_117_, 2);
v___x_120_ = l_Lean_Fmt_fmt_x3f(v___y_114_, v___y_107_, v_a_119_);
if (lean_ptr_tag(v___x_120_) == 0)
{
lean_object* v_a_121_; lean_object* v_a_122_; lean_object* v___x_123_; 
v_a_121_ = lean_ctor_get(v___x_120_, 0);
lean_inc(v_a_121_);
v_a_122_ = lean_ctor_get(v___x_120_, 1);
lean_inc(v_a_122_);
lean_dec_ref_known(v___x_120_, 2);
v___x_123_ = l_Lean_Fmt_fmt(v___y_108_, v___y_107_, v_a_122_);
if (lean_ptr_tag(v___x_123_) == 0)
{
lean_object* v_a_124_; lean_object* v_a_125_; lean_object* v___x_126_; 
v_a_124_ = lean_ctor_get(v___x_123_, 0);
lean_inc(v_a_124_);
v_a_125_ = lean_ctor_get(v___x_123_, 1);
lean_inc(v_a_125_);
lean_dec_ref_known(v___x_123_, 2);
v___x_126_ = l_Lean_Fmt_fmt(v___y_105_, v___y_107_, v_a_125_);
if (lean_ptr_tag(v___x_126_) == 0)
{
lean_object* v_a_127_; lean_object* v_a_128_; lean_object* v___x_129_; 
v_a_127_ = lean_ctor_get(v___x_126_, 0);
lean_inc(v_a_127_);
v_a_128_ = lean_ctor_get(v___x_126_, 1);
lean_inc(v_a_128_);
lean_dec_ref_known(v___x_126_, 2);
v___x_129_ = l_Lean_Fmt_fmt(v___y_115_, v___y_107_, v_a_128_);
if (lean_ptr_tag(v___x_129_) == 0)
{
lean_object* v_a_130_; lean_object* v_a_131_; lean_object* v___x_132_; 
v_a_130_ = lean_ctor_get(v___x_129_, 0);
lean_inc(v_a_130_);
v_a_131_ = lean_ctor_get(v___x_129_, 1);
lean_inc(v_a_131_);
lean_dec_ref_known(v___x_129_, 2);
v___x_132_ = l_Lean_Fmt_fmt(v___y_110_, v___y_107_, v_a_131_);
if (lean_ptr_tag(v___x_132_) == 0)
{
lean_object* v_a_133_; lean_object* v_a_134_; lean_object* v___x_135_; 
v_a_133_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_a_133_);
v_a_134_ = lean_ctor_get(v___x_132_, 1);
lean_inc(v_a_134_);
lean_dec_ref_known(v___x_132_, 2);
v___x_135_ = l_Lean_Fmt_fmt(v___y_109_, v___y_107_, v_a_134_);
if (lean_ptr_tag(v___x_135_) == 0)
{
lean_object* v_a_136_; lean_object* v_a_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; uint8_t v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v_a_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_a_136_);
v_a_137_ = lean_ctor_get(v___x_135_, 1);
lean_inc(v_a_137_);
lean_dec_ref_known(v___x_135_, 2);
v___x_138_ = lean_mk_empty_array_with_capacity(v___y_106_);
v___x_139_ = lean_array_push(v___x_138_, v_a_118_);
v___x_140_ = lean_array_push(v___x_139_, v_a_121_);
v___x_141_ = lean_array_push(v___x_140_, v_a_124_);
v___x_142_ = 0;
v___x_143_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_143_, 0, v___x_100_);
lean_ctor_set_uint8(v___x_143_, 1, v___x_142_);
lean_ctor_set_uint8(v___x_143_, 2, v___x_100_);
lean_ctor_set_uint8(v___x_143_, 3, v___x_100_);
v___x_144_ = l_Lean_Fmt_Layouts_infixOperator(v___x_141_, v___x_143_);
lean_dec_ref_known(v___x_143_, 0);
v___x_145_ = lean_unsigned_to_nat(2u);
v___x_146_ = lean_mk_empty_array_with_capacity(v___x_145_);
v___x_147_ = lean_array_push(v___x_146_, v___y_112_);
v___x_148_ = lean_array_push(v___x_147_, v___x_144_);
v___x_149_ = ((lean_object*)(l_Lake_Formatters_fmtBuiltinFacetCommand___closed__2));
v___x_150_ = l_Lean_Fmt_Layouts_globalSignature(v___x_148_, v___x_149_, v_a_127_, v_a_130_);
lean_dec_ref(v___x_148_);
v___x_151_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_150_, v_a_133_, v_a_136_, v___x_142_);
v___x_152_ = lean_box(0);
v___x_153_ = l_Lean_Fmt_fmtDeclWithModifiers(v___y_111_, v___x_152_, v___x_149_, v___x_151_, v___y_107_, v_a_137_);
return v___x_153_;
}
else
{
lean_dec(v_a_133_);
lean_dec(v_a_130_);
lean_dec(v_a_127_);
lean_dec(v_a_124_);
lean_dec(v_a_121_);
lean_dec(v_a_118_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
return v___x_135_;
}
}
else
{
lean_dec(v_a_130_);
lean_dec(v_a_127_);
lean_dec(v_a_124_);
lean_dec(v_a_121_);
lean_dec(v_a_118_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
lean_dec(v___y_109_);
return v___x_132_;
}
}
else
{
lean_dec(v_a_127_);
lean_dec(v_a_124_);
lean_dec(v_a_121_);
lean_dec(v_a_118_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
lean_dec(v___y_110_);
lean_dec(v___y_109_);
return v___x_129_;
}
}
else
{
lean_dec(v_a_124_);
lean_dec(v_a_121_);
lean_dec(v_a_118_);
lean_dec(v___y_115_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
lean_dec(v___y_110_);
lean_dec(v___y_109_);
return v___x_126_;
}
}
else
{
lean_dec(v_a_121_);
lean_dec(v_a_118_);
lean_dec(v___y_115_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
lean_dec(v___y_110_);
lean_dec(v___y_109_);
lean_dec(v___y_105_);
return v___x_123_;
}
}
else
{
lean_dec(v_a_118_);
lean_dec(v___y_115_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
lean_dec(v___y_110_);
lean_dec(v___y_109_);
lean_dec(v___y_108_);
lean_dec(v___y_105_);
return v___x_120_;
}
}
else
{
lean_dec(v___y_115_);
lean_dec(v___y_114_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
lean_dec(v___y_110_);
lean_dec(v___y_109_);
lean_dec(v___y_108_);
lean_dec(v___y_105_);
return v___x_117_;
}
}
v___jp_154_:
{
lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_161_ = lean_unsigned_to_nat(3u);
v___x_162_ = l_Lean_Syntax_getArg(v_x_96_, v___x_161_);
v___x_163_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__1));
lean_inc(v___x_162_);
v___x_164_ = l_Lean_Syntax_isOfKind(v___x_162_, v___x_163_);
if (v___x_164_ == 0)
{
lean_object* v___x_165_; lean_object* v___x_166_; 
lean_dec(v___x_162_);
lean_dec(v_atTk_x3f_158_);
lean_dec(v_id_x3f_157_);
lean_dec(v___y_156_);
lean_dec(v___y_155_);
lean_dec(v_x_96_);
v___x_165_ = l_Lean_Fmt_Error_partialFormatter;
v___x_166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_166_, 0, v___x_165_);
lean_ctor_set(v___x_166_, 1, v___y_160_);
return v___x_166_;
}
else
{
lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_167_ = lean_unsigned_to_nat(5u);
v___x_168_ = l_Lean_Syntax_getArg(v_x_96_, v___x_167_);
lean_inc(v___x_168_);
v___x_169_ = l_Lean_Syntax_isOfKind(v___x_168_, v___x_163_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; lean_object* v___x_171_; 
lean_dec(v___x_168_);
lean_dec(v___x_162_);
lean_dec(v_atTk_x3f_158_);
lean_dec(v_id_x3f_157_);
lean_dec(v___y_156_);
lean_dec(v___y_155_);
lean_dec(v_x_96_);
v___x_170_ = l_Lean_Fmt_Error_partialFormatter;
v___x_171_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_171_, 0, v___x_170_);
lean_ctor_set(v___x_171_, 1, v___y_160_);
return v___x_171_;
}
else
{
lean_object* v___x_172_; 
v___x_172_ = l_Lean_Fmt_fmt(v___y_156_, v___y_159_, v___y_160_);
if (lean_ptr_tag(v___x_172_) == 0)
{
lean_object* v_a_173_; lean_object* v_a_174_; lean_object* v___x_175_; lean_object* v_typeAscriptionTk_176_; lean_object* v___x_177_; lean_object* v_arrowTk_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v_a_173_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_a_173_);
v_a_174_ = lean_ctor_get(v___x_172_, 1);
lean_inc(v_a_174_);
lean_dec_ref_known(v___x_172_, 2);
v___x_175_ = lean_unsigned_to_nat(4u);
v_typeAscriptionTk_176_ = l_Lean_Syntax_getArg(v_x_96_, v___x_175_);
v___x_177_ = lean_unsigned_to_nat(6u);
v_arrowTk_178_ = l_Lean_Syntax_getArg(v_x_96_, v___x_177_);
v___x_179_ = lean_unsigned_to_nat(7u);
v___x_180_ = l_Lean_Syntax_getArg(v_x_96_, v___x_179_);
lean_dec(v_x_96_);
if (!lean_is_scalar(v_id_x3f_157_))
{
lean_object* v_val_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_189_; 
v_val_182_ = lean_ctor_get(v_id_x3f_157_, 0);
v_isSharedCheck_189_ = !lean_is_exclusive(v_id_x3f_157_);
if (v_isSharedCheck_189_ == 0)
{
v___x_184_ = v_id_x3f_157_;
v_isShared_185_ = v_isSharedCheck_189_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_val_182_);
lean_dec(v_id_x3f_157_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_189_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_187_; 
if (v_isShared_185_ == 0)
{
v___x_187_ = v___x_184_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v_val_182_);
v___x_187_ = v_reuseFailAlloc_188_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
v___y_105_ = v_typeAscriptionTk_176_;
v___y_106_ = v___x_161_;
v___y_107_ = v___y_159_;
v___y_108_ = v___x_162_;
v___y_109_ = v___x_180_;
v___y_110_ = v_arrowTk_178_;
v___y_111_ = v___y_155_;
v___y_112_ = v_a_173_;
v___y_113_ = v_a_174_;
v___y_114_ = v_atTk_x3f_158_;
v___y_115_ = v___x_168_;
v___y_116_ = v___x_187_;
goto v___jp_104_;
}
}
}
else
{
lean_object* v___x_181_; 
v___x_181_ = lean_box(0);
v___y_105_ = v_typeAscriptionTk_176_;
v___y_106_ = v___x_161_;
v___y_107_ = v___y_159_;
v___y_108_ = v___x_162_;
v___y_109_ = v___x_180_;
v___y_110_ = v_arrowTk_178_;
v___y_111_ = v___y_155_;
v___y_112_ = v_a_173_;
v___y_113_ = v_a_174_;
v___y_114_ = v_atTk_x3f_158_;
v___y_115_ = v___x_168_;
v___y_116_ = v___x_181_;
goto v___jp_104_;
}
}
else
{
lean_dec(v___x_168_);
lean_dec(v___x_162_);
lean_dec(v_atTk_x3f_158_);
lean_dec(v_id_x3f_157_);
lean_dec(v___y_155_);
lean_dec(v_x_96_);
return v___x_172_;
}
}
}
}
v___jp_190_:
{
lean_object* v___x_194_; lean_object* v_builtinFacetTk_195_; lean_object* v___x_196_; lean_object* v___x_197_; uint8_t v___x_198_; 
v___x_194_ = lean_unsigned_to_nat(1u);
v_builtinFacetTk_195_ = l_Lean_Syntax_getArg(v_x_96_, v___x_194_);
v___x_196_ = lean_unsigned_to_nat(2u);
v___x_197_ = l_Lean_Syntax_getArg(v_x_96_, v___x_196_);
v___x_198_ = l_Lean_Syntax_isNone(v___x_197_);
if (v___x_198_ == 0)
{
uint8_t v___x_199_; 
lean_inc(v___x_197_);
v___x_199_ = l_Lean_Syntax_matchesNull(v___x_197_, v___x_194_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; lean_object* v___x_201_; 
lean_dec(v___x_197_);
lean_dec(v_builtinFacetTk_195_);
lean_dec(v_docComment_x3f_191_);
lean_dec(v_x_96_);
v___x_200_ = l_Lean_Fmt_Error_partialFormatter;
v___x_201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_201_, 0, v___x_200_);
lean_ctor_set(v___x_201_, 1, v___y_193_);
return v___x_201_;
}
else
{
lean_object* v___x_202_; lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_202_ = l_Lean_Syntax_getArg(v___x_197_, v___x_103_);
lean_dec(v___x_197_);
v___x_203_ = ((lean_object*)(l_Lake_Formatters_fmtBuiltinFacetCommand___closed__4));
lean_inc(v___x_202_);
v___x_204_ = l_Lean_Syntax_isOfKind(v___x_202_, v___x_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v___x_206_; 
lean_dec(v___x_202_);
lean_dec(v_builtinFacetTk_195_);
lean_dec(v_docComment_x3f_191_);
lean_dec(v_x_96_);
v___x_205_ = l_Lean_Fmt_Error_partialFormatter;
v___x_206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
lean_ctor_set(v___x_206_, 1, v___y_193_);
return v___x_206_;
}
else
{
lean_object* v_id_x3f_207_; lean_object* v___x_208_; uint8_t v___x_209_; 
v_id_x3f_207_ = l_Lean_Syntax_getArg(v___x_202_, v___x_103_);
v___x_208_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__1));
lean_inc(v_id_x3f_207_);
v___x_209_ = l_Lean_Syntax_isOfKind(v_id_x3f_207_, v___x_208_);
if (v___x_209_ == 0)
{
lean_object* v___x_210_; lean_object* v___x_211_; 
lean_dec(v_id_x3f_207_);
lean_dec(v___x_202_);
lean_dec(v_builtinFacetTk_195_);
lean_dec(v_docComment_x3f_191_);
lean_dec(v_x_96_);
v___x_210_ = l_Lean_Fmt_Error_partialFormatter;
v___x_211_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_211_, 0, v___x_210_);
lean_ctor_set(v___x_211_, 1, v___y_193_);
return v___x_211_;
}
else
{
lean_object* v_atTk_x3f_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v_atTk_x3f_212_ = l_Lean_Syntax_getArg(v___x_202_, v___x_194_);
lean_dec(v___x_202_);
v___x_213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_213_, 0, v_id_x3f_207_);
v___x_214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_214_, 0, v_atTk_x3f_212_);
v___y_155_ = v_docComment_x3f_191_;
v___y_156_ = v_builtinFacetTk_195_;
v_id_x3f_157_ = v___x_213_;
v_atTk_x3f_158_ = v___x_214_;
v___y_159_ = v___y_192_;
v___y_160_ = v___y_193_;
goto v___jp_154_;
}
}
}
}
else
{
lean_object* v___x_215_; 
lean_dec(v___x_197_);
v___x_215_ = lean_box(0);
v___y_155_ = v_docComment_x3f_191_;
v___y_156_ = v_builtinFacetTk_195_;
v_id_x3f_157_ = v___x_215_;
v_atTk_x3f_158_ = v___x_215_;
v___y_159_ = v___y_192_;
v___y_160_ = v___y_193_;
goto v___jp_154_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtBuiltinFacetCommand___boxed(lean_object* v_x_229_, lean_object* v_a_230_, lean_object* v_a_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = l_Lake_Formatters_fmtBuiltinFacetCommand(v_x_229_, v_a_230_, v_a_231_);
lean_dec_ref(v_a_230_);
return v_res_232_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1(){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_239_ = l_Lean_Fmt_fmtAttribute;
v___x_240_ = ((lean_object*)(l_Lake_Formatters_fmtBuiltinFacetCommand___closed__1));
v___x_241_ = ((lean_object*)(l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___closed__1));
v___x_242_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtBuiltinFacetCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_239_, v___x_240_, v___x_241_, v___x_242_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___boxed(lean_object* v_a_245_){
_start:
{
lean_object* v_res_246_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1();
v_res_246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_246_, 0, _res.v0);
}
return v_res_246_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFacetDataDecl(lean_object* v_x_253_, lean_object* v_a_254_, lean_object* v_a_255_){
_start:
{
lean_object* v_docComment_x3f_257_; lean_object* v___y_258_; lean_object* v___y_259_; lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_289_ = ((lean_object*)(l_Lake_Formatters_fmtFacetDataDecl___closed__2));
lean_inc(v_x_253_);
v___x_290_ = l_Lean_Syntax_isOfKind(v_x_253_, v___x_289_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; lean_object* v___x_292_; 
lean_dec(v_x_253_);
v___x_291_ = l_Lean_Fmt_Error_partialFormatter;
v___x_292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_292_, 0, v___x_291_);
lean_ctor_set(v___x_292_, 1, v_a_255_);
return v___x_292_;
}
else
{
lean_object* v___x_293_; lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_293_ = lean_unsigned_to_nat(0u);
v___x_294_ = l_Lean_Syntax_getArg(v_x_253_, v___x_293_);
v___x_295_ = l_Lean_Syntax_isNone(v___x_294_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_296_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_294_);
v___x_297_ = l_Lean_Syntax_matchesNull(v___x_294_, v___x_296_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; lean_object* v___x_299_; 
lean_dec(v___x_294_);
lean_dec(v_x_253_);
v___x_298_ = l_Lean_Fmt_Error_partialFormatter;
v___x_299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
lean_ctor_set(v___x_299_, 1, v_a_255_);
return v___x_299_;
}
else
{
lean_object* v_docComment_x3f_300_; lean_object* v___x_301_; uint8_t v___x_302_; 
v_docComment_x3f_300_ = l_Lean_Syntax_getArg(v___x_294_, v___x_293_);
lean_dec(v___x_294_);
v___x_301_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__10));
lean_inc(v_docComment_x3f_300_);
v___x_302_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_300_, v___x_301_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; lean_object* v___x_304_; 
lean_dec(v_docComment_x3f_300_);
lean_dec(v_x_253_);
v___x_303_ = l_Lean_Fmt_Error_partialFormatter;
v___x_304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
lean_ctor_set(v___x_304_, 1, v_a_255_);
return v___x_304_;
}
else
{
lean_object* v___x_305_; 
v___x_305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_305_, 0, v_docComment_x3f_300_);
v_docComment_x3f_257_ = v___x_305_;
v___y_258_ = v_a_254_;
v___y_259_ = v_a_255_;
goto v___jp_256_;
}
}
}
else
{
lean_object* v___x_306_; 
lean_dec(v___x_294_);
v___x_306_ = lean_box(0);
v_docComment_x3f_257_ = v___x_306_;
v___y_258_ = v_a_254_;
v___y_259_ = v_a_255_;
goto v___jp_256_;
}
}
v___jp_256_:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_260_ = lean_unsigned_to_nat(2u);
v___x_261_ = l_Lean_Syntax_getArg(v_x_253_, v___x_260_);
v___x_262_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__1));
lean_inc(v___x_261_);
v___x_263_ = l_Lean_Syntax_isOfKind(v___x_261_, v___x_262_);
if (v___x_263_ == 0)
{
lean_object* v___x_264_; lean_object* v___x_265_; 
lean_dec(v___x_261_);
lean_dec(v_docComment_x3f_257_);
lean_dec(v_x_253_);
v___x_264_ = l_Lean_Fmt_Error_partialFormatter;
v___x_265_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_264_);
lean_ctor_set(v___x_265_, 1, v___y_259_);
return v___x_265_;
}
else
{
lean_object* v___x_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_266_ = lean_unsigned_to_nat(3u);
v___x_267_ = l_Lean_Syntax_getArg(v_x_253_, v___x_266_);
lean_inc(v___x_267_);
v___x_268_ = l_Lean_Syntax_isOfKind(v___x_267_, v___x_262_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; lean_object* v___x_270_; 
lean_dec(v___x_267_);
lean_dec(v___x_261_);
lean_dec(v_docComment_x3f_257_);
lean_dec(v_x_253_);
v___x_269_ = l_Lean_Fmt_Error_partialFormatter;
v___x_270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
lean_ctor_set(v___x_270_, 1, v___y_259_);
return v___x_270_;
}
else
{
lean_object* v___x_271_; lean_object* v_facetDataTk_272_; lean_object* v___x_273_; lean_object* v_typeAscriptionTk_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_271_ = lean_unsigned_to_nat(1u);
v_facetDataTk_272_ = l_Lean_Syntax_getArg(v_x_253_, v___x_271_);
v___x_273_ = lean_unsigned_to_nat(4u);
v_typeAscriptionTk_274_ = l_Lean_Syntax_getArg(v_x_253_, v___x_273_);
v___x_275_ = lean_unsigned_to_nat(5u);
v___x_276_ = l_Lean_Syntax_getArg(v_x_253_, v___x_275_);
lean_dec(v_x_253_);
v___x_277_ = lean_mk_empty_array_with_capacity(v___x_271_);
lean_inc_ref(v___x_277_);
v___x_278_ = lean_array_push(v___x_277_, v_facetDataTk_272_);
v___x_279_ = lean_box(0);
v___x_280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_280_, 0, v___x_261_);
v___x_281_ = lean_array_push(v___x_277_, v___x_267_);
v___x_282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_282_, 0, v_typeAscriptionTk_274_);
v___x_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_283_, 0, v___x_276_);
v___x_284_ = l_Lean_Fmt_fmtDeclarationSignature(v___x_278_, v___x_279_, v___x_280_, v___x_281_, v___x_282_, v___x_283_, v___y_258_, v___y_259_);
if (lean_ptr_tag(v___x_284_) == 0)
{
lean_object* v_a_285_; lean_object* v_a_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v_a_285_ = lean_ctor_get(v___x_284_, 0);
lean_inc(v_a_285_);
v_a_286_ = lean_ctor_get(v___x_284_, 1);
lean_inc(v_a_286_);
lean_dec_ref_known(v___x_284_, 2);
v___x_287_ = ((lean_object*)(l_Lake_Formatters_fmtFacetDataDecl___closed__0));
v___x_288_ = l_Lean_Fmt_fmtDeclWithModifiers(v_docComment_x3f_257_, v___x_279_, v___x_287_, v_a_285_, v___y_258_, v_a_286_);
return v___x_288_;
}
else
{
lean_dec(v_docComment_x3f_257_);
return v___x_284_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtFacetDataDecl___boxed(lean_object* v_x_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
lean_object* v_res_310_; 
v_res_310_ = l_Lake_Formatters_fmtFacetDataDecl(v_x_307_, v_a_308_, v_a_309_);
lean_dec_ref(v_a_308_);
return v_res_310_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1(){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_317_ = l_Lean_Fmt_fmtAttribute;
v___x_318_ = ((lean_object*)(l_Lake_Formatters_fmtFacetDataDecl___closed__2));
v___x_319_ = ((lean_object*)(l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___closed__1));
v___x_320_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtFacetDataDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_317_, v___x_318_, v___x_319_, v___x_320_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___boxed(lean_object* v_a_323_){
_start:
{
lean_object* v_res_324_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1();
v_res_324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_324_, 0, _res.v0);
}
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtCustomDataDecl(lean_object* v_x_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
lean_object* v_docComment_x3f_333_; lean_object* v___y_334_; lean_object* v___y_335_; lean_object* v___x_365_; uint8_t v___x_366_; 
v___x_365_ = ((lean_object*)(l_Lake_Formatters_fmtCustomDataDecl___closed__1));
lean_inc(v_x_329_);
v___x_366_ = l_Lean_Syntax_isOfKind(v_x_329_, v___x_365_);
if (v___x_366_ == 0)
{
lean_object* v___x_367_; lean_object* v___x_368_; 
lean_dec(v_x_329_);
v___x_367_ = l_Lean_Fmt_Error_partialFormatter;
v___x_368_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_368_, 0, v___x_367_);
lean_ctor_set(v___x_368_, 1, v_a_331_);
return v___x_368_;
}
else
{
lean_object* v___x_369_; lean_object* v___x_370_; uint8_t v___x_371_; 
v___x_369_ = lean_unsigned_to_nat(0u);
v___x_370_ = l_Lean_Syntax_getArg(v_x_329_, v___x_369_);
v___x_371_ = l_Lean_Syntax_isNone(v___x_370_);
if (v___x_371_ == 0)
{
lean_object* v___x_372_; uint8_t v___x_373_; 
v___x_372_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_370_);
v___x_373_ = l_Lean_Syntax_matchesNull(v___x_370_, v___x_372_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; lean_object* v___x_375_; 
lean_dec(v___x_370_);
lean_dec(v_x_329_);
v___x_374_ = l_Lean_Fmt_Error_partialFormatter;
v___x_375_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
lean_ctor_set(v___x_375_, 1, v_a_331_);
return v___x_375_;
}
else
{
lean_object* v_docComment_x3f_376_; lean_object* v___x_377_; uint8_t v___x_378_; 
v_docComment_x3f_376_ = l_Lean_Syntax_getArg(v___x_370_, v___x_369_);
lean_dec(v___x_370_);
v___x_377_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__10));
lean_inc(v_docComment_x3f_376_);
v___x_378_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_376_, v___x_377_);
if (v___x_378_ == 0)
{
lean_object* v___x_379_; lean_object* v___x_380_; 
lean_dec(v_docComment_x3f_376_);
lean_dec(v_x_329_);
v___x_379_ = l_Lean_Fmt_Error_partialFormatter;
v___x_380_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_380_, 0, v___x_379_);
lean_ctor_set(v___x_380_, 1, v_a_331_);
return v___x_380_;
}
else
{
lean_object* v___x_381_; 
v___x_381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_381_, 0, v_docComment_x3f_376_);
v_docComment_x3f_333_ = v___x_381_;
v___y_334_ = v_a_330_;
v___y_335_ = v_a_331_;
goto v___jp_332_;
}
}
}
else
{
lean_object* v___x_382_; 
lean_dec(v___x_370_);
v___x_382_ = lean_box(0);
v_docComment_x3f_333_ = v___x_382_;
v___y_334_ = v_a_330_;
v___y_335_ = v_a_331_;
goto v___jp_332_;
}
}
v___jp_332_:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_336_ = lean_unsigned_to_nat(2u);
v___x_337_ = l_Lean_Syntax_getArg(v_x_329_, v___x_336_);
v___x_338_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__1));
lean_inc(v___x_337_);
v___x_339_ = l_Lean_Syntax_isOfKind(v___x_337_, v___x_338_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; lean_object* v___x_341_; 
lean_dec(v___x_337_);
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
lean_object* v___x_342_; lean_object* v___x_343_; uint8_t v___x_344_; 
v___x_342_ = lean_unsigned_to_nat(3u);
v___x_343_ = l_Lean_Syntax_getArg(v_x_329_, v___x_342_);
lean_inc(v___x_343_);
v___x_344_ = l_Lean_Syntax_isOfKind(v___x_343_, v___x_338_);
if (v___x_344_ == 0)
{
lean_object* v___x_345_; lean_object* v___x_346_; 
lean_dec(v___x_343_);
lean_dec(v___x_337_);
lean_dec(v_docComment_x3f_333_);
lean_dec(v_x_329_);
v___x_345_ = l_Lean_Fmt_Error_partialFormatter;
v___x_346_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_346_, 0, v___x_345_);
lean_ctor_set(v___x_346_, 1, v___y_335_);
return v___x_346_;
}
else
{
lean_object* v___x_347_; lean_object* v_customDataTk_348_; lean_object* v___x_349_; lean_object* v_typeAscriptionTk_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_347_ = lean_unsigned_to_nat(1u);
v_customDataTk_348_ = l_Lean_Syntax_getArg(v_x_329_, v___x_347_);
v___x_349_ = lean_unsigned_to_nat(4u);
v_typeAscriptionTk_350_ = l_Lean_Syntax_getArg(v_x_329_, v___x_349_);
v___x_351_ = lean_unsigned_to_nat(5u);
v___x_352_ = l_Lean_Syntax_getArg(v_x_329_, v___x_351_);
lean_dec(v_x_329_);
v___x_353_ = lean_mk_empty_array_with_capacity(v___x_347_);
lean_inc_ref(v___x_353_);
v___x_354_ = lean_array_push(v___x_353_, v_customDataTk_348_);
v___x_355_ = lean_box(0);
v___x_356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_356_, 0, v___x_337_);
v___x_357_ = lean_array_push(v___x_353_, v___x_343_);
v___x_358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_358_, 0, v_typeAscriptionTk_350_);
v___x_359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_359_, 0, v___x_352_);
v___x_360_ = l_Lean_Fmt_fmtDeclarationSignature(v___x_354_, v___x_355_, v___x_356_, v___x_357_, v___x_358_, v___x_359_, v___y_334_, v___y_335_);
if (lean_ptr_tag(v___x_360_) == 0)
{
lean_object* v_a_361_; lean_object* v_a_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v_a_361_ = lean_ctor_get(v___x_360_, 0);
lean_inc(v_a_361_);
v_a_362_ = lean_ctor_get(v___x_360_, 1);
lean_inc(v_a_362_);
lean_dec_ref_known(v___x_360_, 2);
v___x_363_ = ((lean_object*)(l_Lake_Formatters_fmtFacetDataDecl___closed__0));
v___x_364_ = l_Lean_Fmt_fmtDeclWithModifiers(v_docComment_x3f_333_, v___x_355_, v___x_363_, v_a_361_, v___y_334_, v_a_362_);
return v___x_364_;
}
else
{
lean_dec(v_docComment_x3f_333_);
return v___x_360_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtCustomDataDecl___boxed(lean_object* v_x_383_, lean_object* v_a_384_, lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_Lake_Formatters_fmtCustomDataDecl(v_x_383_, v_a_384_, v_a_385_);
lean_dec_ref(v_a_384_);
return v_res_386_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1(){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_393_ = l_Lean_Fmt_fmtAttribute;
v___x_394_ = ((lean_object*)(l_Lake_Formatters_fmtCustomDataDecl___closed__1));
v___x_395_ = ((lean_object*)(l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___closed__1));
v___x_396_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtCustomDataDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_393_, v___x_394_, v___x_395_, v___x_396_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___boxed(lean_object* v_a_399_){
_start:
{
lean_object* v_res_400_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1();
v_res_400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_400_, 0, _res.v0);
}
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageDataDecl(lean_object* v_x_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
lean_object* v_docComment_x3f_409_; lean_object* v___y_410_; lean_object* v___y_411_; lean_object* v___x_435_; uint8_t v___x_436_; 
v___x_435_ = ((lean_object*)(l_Lake_Formatters_fmtPackageDataDecl___closed__1));
lean_inc(v_x_405_);
v___x_436_ = l_Lean_Syntax_isOfKind(v_x_405_, v___x_435_);
if (v___x_436_ == 0)
{
lean_object* v___x_437_; lean_object* v___x_438_; 
lean_dec(v_x_405_);
v___x_437_ = l_Lean_Fmt_Error_partialFormatter;
v___x_438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_438_, 0, v___x_437_);
lean_ctor_set(v___x_438_, 1, v_a_407_);
return v___x_438_;
}
else
{
lean_object* v___x_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_439_ = lean_unsigned_to_nat(0u);
v___x_440_ = l_Lean_Syntax_getArg(v_x_405_, v___x_439_);
v___x_441_ = l_Lean_Syntax_isNone(v___x_440_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; uint8_t v___x_443_; 
v___x_442_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_440_);
v___x_443_ = l_Lean_Syntax_matchesNull(v___x_440_, v___x_442_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; 
lean_dec(v___x_440_);
lean_dec(v_x_405_);
v___x_444_ = l_Lean_Fmt_Error_partialFormatter;
v___x_445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_445_, 0, v___x_444_);
lean_ctor_set(v___x_445_, 1, v_a_407_);
return v___x_445_;
}
else
{
lean_object* v_docComment_x3f_446_; lean_object* v___x_447_; uint8_t v___x_448_; 
v_docComment_x3f_446_ = l_Lean_Syntax_getArg(v___x_440_, v___x_439_);
lean_dec(v___x_440_);
v___x_447_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__10));
lean_inc(v_docComment_x3f_446_);
v___x_448_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_446_, v___x_447_);
if (v___x_448_ == 0)
{
lean_object* v___x_449_; lean_object* v___x_450_; 
lean_dec(v_docComment_x3f_446_);
lean_dec(v_x_405_);
v___x_449_ = l_Lean_Fmt_Error_partialFormatter;
v___x_450_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_450_, 0, v___x_449_);
lean_ctor_set(v___x_450_, 1, v_a_407_);
return v___x_450_;
}
else
{
lean_object* v___x_451_; 
v___x_451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_451_, 0, v_docComment_x3f_446_);
v_docComment_x3f_409_ = v___x_451_;
v___y_410_ = v_a_406_;
v___y_411_ = v_a_407_;
goto v___jp_408_;
}
}
}
else
{
lean_object* v___x_452_; 
lean_dec(v___x_440_);
v___x_452_ = lean_box(0);
v_docComment_x3f_409_ = v___x_452_;
v___y_410_ = v_a_406_;
v___y_411_ = v_a_407_;
goto v___jp_408_;
}
}
v___jp_408_:
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v___x_415_; 
v___x_412_ = lean_unsigned_to_nat(2u);
v___x_413_ = l_Lean_Syntax_getArg(v_x_405_, v___x_412_);
v___x_414_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__1));
lean_inc(v___x_413_);
v___x_415_ = l_Lean_Syntax_isOfKind(v___x_413_, v___x_414_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; lean_object* v___x_417_; 
lean_dec(v___x_413_);
lean_dec(v_docComment_x3f_409_);
lean_dec(v_x_405_);
v___x_416_ = l_Lean_Fmt_Error_partialFormatter;
v___x_417_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_417_, 0, v___x_416_);
lean_ctor_set(v___x_417_, 1, v___y_411_);
return v___x_417_;
}
else
{
lean_object* v___x_418_; lean_object* v_packageDataTk_419_; lean_object* v___x_420_; lean_object* v_typeAscriptionTk_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_418_ = lean_unsigned_to_nat(1u);
v_packageDataTk_419_ = l_Lean_Syntax_getArg(v_x_405_, v___x_418_);
v___x_420_ = lean_unsigned_to_nat(3u);
v_typeAscriptionTk_421_ = l_Lean_Syntax_getArg(v_x_405_, v___x_420_);
v___x_422_ = lean_unsigned_to_nat(4u);
v___x_423_ = l_Lean_Syntax_getArg(v_x_405_, v___x_422_);
lean_dec(v_x_405_);
v___x_424_ = lean_mk_empty_array_with_capacity(v___x_418_);
v___x_425_ = lean_array_push(v___x_424_, v_packageDataTk_419_);
v___x_426_ = lean_box(0);
v___x_427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_427_, 0, v___x_413_);
v___x_428_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__2));
v___x_429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_429_, 0, v_typeAscriptionTk_421_);
v___x_430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_430_, 0, v___x_423_);
v___x_431_ = l_Lean_Fmt_fmtDeclarationSignature(v___x_425_, v___x_426_, v___x_427_, v___x_428_, v___x_429_, v___x_430_, v___y_410_, v___y_411_);
if (lean_ptr_tag(v___x_431_) == 0)
{
lean_object* v_a_432_; lean_object* v_a_433_; lean_object* v___x_434_; 
v_a_432_ = lean_ctor_get(v___x_431_, 0);
lean_inc(v_a_432_);
v_a_433_ = lean_ctor_get(v___x_431_, 1);
lean_inc(v_a_433_);
lean_dec_ref_known(v___x_431_, 2);
v___x_434_ = l_Lean_Fmt_fmtDeclWithModifiers(v_docComment_x3f_409_, v___x_426_, v___x_428_, v_a_432_, v___y_410_, v_a_433_);
return v___x_434_;
}
else
{
lean_dec(v_docComment_x3f_409_);
return v___x_431_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtPackageDataDecl___boxed(lean_object* v_x_453_, lean_object* v_a_454_, lean_object* v_a_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_Lake_Formatters_fmtPackageDataDecl(v_x_453_, v_a_454_, v_a_455_);
lean_dec_ref(v_a_454_);
return v_res_456_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1(){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_463_ = l_Lean_Fmt_fmtAttribute;
v___x_464_ = ((lean_object*)(l_Lake_Formatters_fmtPackageDataDecl___closed__1));
v___x_465_ = ((lean_object*)(l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___closed__1));
v___x_466_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtPackageDataDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_463_, v___x_464_, v___x_465_, v___x_466_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___boxed(lean_object* v_a_469_){
_start:
{
lean_object* v_res_470_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1();
v_res_470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_470_, 0, _res.v0);
}
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleDataDecl(lean_object* v_x_475_, lean_object* v_a_476_, lean_object* v_a_477_){
_start:
{
lean_object* v_docComment_x3f_479_; lean_object* v___y_480_; lean_object* v___y_481_; lean_object* v___x_505_; uint8_t v___x_506_; 
v___x_505_ = ((lean_object*)(l_Lake_Formatters_fmtModuleDataDecl___closed__1));
lean_inc(v_x_475_);
v___x_506_ = l_Lean_Syntax_isOfKind(v_x_475_, v___x_505_);
if (v___x_506_ == 0)
{
lean_object* v___x_507_; lean_object* v___x_508_; 
lean_dec(v_x_475_);
v___x_507_ = l_Lean_Fmt_Error_partialFormatter;
v___x_508_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_508_, 0, v___x_507_);
lean_ctor_set(v___x_508_, 1, v_a_477_);
return v___x_508_;
}
else
{
lean_object* v___x_509_; lean_object* v___x_510_; uint8_t v___x_511_; 
v___x_509_ = lean_unsigned_to_nat(0u);
v___x_510_ = l_Lean_Syntax_getArg(v_x_475_, v___x_509_);
v___x_511_ = l_Lean_Syntax_isNone(v___x_510_);
if (v___x_511_ == 0)
{
lean_object* v___x_512_; uint8_t v___x_513_; 
v___x_512_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_510_);
v___x_513_ = l_Lean_Syntax_matchesNull(v___x_510_, v___x_512_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; lean_object* v___x_515_; 
lean_dec(v___x_510_);
lean_dec(v_x_475_);
v___x_514_ = l_Lean_Fmt_Error_partialFormatter;
v___x_515_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
lean_ctor_set(v___x_515_, 1, v_a_477_);
return v___x_515_;
}
else
{
lean_object* v_docComment_x3f_516_; lean_object* v___x_517_; uint8_t v___x_518_; 
v_docComment_x3f_516_ = l_Lean_Syntax_getArg(v___x_510_, v___x_509_);
lean_dec(v___x_510_);
v___x_517_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__10));
lean_inc(v_docComment_x3f_516_);
v___x_518_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_516_, v___x_517_);
if (v___x_518_ == 0)
{
lean_object* v___x_519_; lean_object* v___x_520_; 
lean_dec(v_docComment_x3f_516_);
lean_dec(v_x_475_);
v___x_519_ = l_Lean_Fmt_Error_partialFormatter;
v___x_520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_519_);
lean_ctor_set(v___x_520_, 1, v_a_477_);
return v___x_520_;
}
else
{
lean_object* v___x_521_; 
v___x_521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_521_, 0, v_docComment_x3f_516_);
v_docComment_x3f_479_ = v___x_521_;
v___y_480_ = v_a_476_;
v___y_481_ = v_a_477_;
goto v___jp_478_;
}
}
}
else
{
lean_object* v___x_522_; 
lean_dec(v___x_510_);
v___x_522_ = lean_box(0);
v_docComment_x3f_479_ = v___x_522_;
v___y_480_ = v_a_476_;
v___y_481_ = v_a_477_;
goto v___jp_478_;
}
}
v___jp_478_:
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_482_ = lean_unsigned_to_nat(2u);
v___x_483_ = l_Lean_Syntax_getArg(v_x_475_, v___x_482_);
v___x_484_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__1));
lean_inc(v___x_483_);
v___x_485_ = l_Lean_Syntax_isOfKind(v___x_483_, v___x_484_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; lean_object* v___x_487_; 
lean_dec(v___x_483_);
lean_dec(v_docComment_x3f_479_);
lean_dec(v_x_475_);
v___x_486_ = l_Lean_Fmt_Error_partialFormatter;
v___x_487_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_487_, 0, v___x_486_);
lean_ctor_set(v___x_487_, 1, v___y_481_);
return v___x_487_;
}
else
{
lean_object* v___x_488_; lean_object* v_moduleDataTk_489_; lean_object* v___x_490_; lean_object* v_typeAscriptionTk_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_488_ = lean_unsigned_to_nat(1u);
v_moduleDataTk_489_ = l_Lean_Syntax_getArg(v_x_475_, v___x_488_);
v___x_490_ = lean_unsigned_to_nat(3u);
v_typeAscriptionTk_491_ = l_Lean_Syntax_getArg(v_x_475_, v___x_490_);
v___x_492_ = lean_unsigned_to_nat(4u);
v___x_493_ = l_Lean_Syntax_getArg(v_x_475_, v___x_492_);
lean_dec(v_x_475_);
v___x_494_ = lean_mk_empty_array_with_capacity(v___x_488_);
v___x_495_ = lean_array_push(v___x_494_, v_moduleDataTk_489_);
v___x_496_ = lean_box(0);
v___x_497_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_497_, 0, v___x_483_);
v___x_498_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__2));
v___x_499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_499_, 0, v_typeAscriptionTk_491_);
v___x_500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_500_, 0, v___x_493_);
v___x_501_ = l_Lean_Fmt_fmtDeclarationSignature(v___x_495_, v___x_496_, v___x_497_, v___x_498_, v___x_499_, v___x_500_, v___y_480_, v___y_481_);
if (lean_ptr_tag(v___x_501_) == 0)
{
lean_object* v_a_502_; lean_object* v_a_503_; lean_object* v___x_504_; 
v_a_502_ = lean_ctor_get(v___x_501_, 0);
lean_inc(v_a_502_);
v_a_503_ = lean_ctor_get(v___x_501_, 1);
lean_inc(v_a_503_);
lean_dec_ref_known(v___x_501_, 2);
v___x_504_ = l_Lean_Fmt_fmtDeclWithModifiers(v_docComment_x3f_479_, v___x_496_, v___x_498_, v_a_502_, v___y_480_, v_a_503_);
return v___x_504_;
}
else
{
lean_dec(v_docComment_x3f_479_);
return v___x_501_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtModuleDataDecl___boxed(lean_object* v_x_523_, lean_object* v_a_524_, lean_object* v_a_525_){
_start:
{
lean_object* v_res_526_; 
v_res_526_ = l_Lake_Formatters_fmtModuleDataDecl(v_x_523_, v_a_524_, v_a_525_);
lean_dec_ref(v_a_524_);
return v_res_526_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1(){
_start:
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_533_ = l_Lean_Fmt_fmtAttribute;
v___x_534_ = ((lean_object*)(l_Lake_Formatters_fmtModuleDataDecl___closed__1));
v___x_535_ = ((lean_object*)(l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___closed__1));
v___x_536_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtModuleDataDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_533_, v___x_534_, v___x_535_, v___x_536_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___boxed(lean_object* v_a_539_){
_start:
{
lean_object* v_res_540_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1();
v_res_540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_540_, 0, _res.v0);
}
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLibraryDataDecl(lean_object* v_x_545_, lean_object* v_a_546_, lean_object* v_a_547_){
_start:
{
lean_object* v_docComment_x3f_549_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v___x_575_; uint8_t v___x_576_; 
v___x_575_ = ((lean_object*)(l_Lake_Formatters_fmtLibraryDataDecl___closed__1));
lean_inc(v_x_545_);
v___x_576_ = l_Lean_Syntax_isOfKind(v_x_545_, v___x_575_);
if (v___x_576_ == 0)
{
lean_object* v___x_577_; lean_object* v___x_578_; 
lean_dec(v_x_545_);
v___x_577_ = l_Lean_Fmt_Error_partialFormatter;
v___x_578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_578_, 0, v___x_577_);
lean_ctor_set(v___x_578_, 1, v_a_547_);
return v___x_578_;
}
else
{
lean_object* v___x_579_; lean_object* v___x_580_; uint8_t v___x_581_; 
v___x_579_ = lean_unsigned_to_nat(0u);
v___x_580_ = l_Lean_Syntax_getArg(v_x_545_, v___x_579_);
v___x_581_ = l_Lean_Syntax_isNone(v___x_580_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_582_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_580_);
v___x_583_ = l_Lean_Syntax_matchesNull(v___x_580_, v___x_582_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; lean_object* v___x_585_; 
lean_dec(v___x_580_);
lean_dec(v_x_545_);
v___x_584_ = l_Lean_Fmt_Error_partialFormatter;
v___x_585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_585_, 0, v___x_584_);
lean_ctor_set(v___x_585_, 1, v_a_547_);
return v___x_585_;
}
else
{
lean_object* v_docComment_x3f_586_; lean_object* v___x_587_; uint8_t v___x_588_; 
v_docComment_x3f_586_ = l_Lean_Syntax_getArg(v___x_580_, v___x_579_);
lean_dec(v___x_580_);
v___x_587_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__10));
lean_inc(v_docComment_x3f_586_);
v___x_588_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_586_, v___x_587_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; lean_object* v___x_590_; 
lean_dec(v_docComment_x3f_586_);
lean_dec(v_x_545_);
v___x_589_ = l_Lean_Fmt_Error_partialFormatter;
v___x_590_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_590_, 0, v___x_589_);
lean_ctor_set(v___x_590_, 1, v_a_547_);
return v___x_590_;
}
else
{
lean_object* v___x_591_; 
v___x_591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_591_, 0, v_docComment_x3f_586_);
v_docComment_x3f_549_ = v___x_591_;
v___y_550_ = v_a_546_;
v___y_551_ = v_a_547_;
goto v___jp_548_;
}
}
}
else
{
lean_object* v___x_592_; 
lean_dec(v___x_580_);
v___x_592_ = lean_box(0);
v_docComment_x3f_549_ = v___x_592_;
v___y_550_ = v_a_546_;
v___y_551_ = v_a_547_;
goto v___jp_548_;
}
}
v___jp_548_:
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; uint8_t v___x_555_; 
v___x_552_ = lean_unsigned_to_nat(2u);
v___x_553_ = l_Lean_Syntax_getArg(v_x_545_, v___x_552_);
v___x_554_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__1));
lean_inc(v___x_553_);
v___x_555_ = l_Lean_Syntax_isOfKind(v___x_553_, v___x_554_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; lean_object* v___x_557_; 
lean_dec(v___x_553_);
lean_dec(v_docComment_x3f_549_);
lean_dec(v_x_545_);
v___x_556_ = l_Lean_Fmt_Error_partialFormatter;
v___x_557_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_557_, 0, v___x_556_);
lean_ctor_set(v___x_557_, 1, v___y_551_);
return v___x_557_;
}
else
{
lean_object* v___x_558_; lean_object* v_libraryDataTk_559_; lean_object* v___x_560_; lean_object* v_typeAscriptionTk_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_558_ = lean_unsigned_to_nat(1u);
v_libraryDataTk_559_ = l_Lean_Syntax_getArg(v_x_545_, v___x_558_);
v___x_560_ = lean_unsigned_to_nat(3u);
v_typeAscriptionTk_561_ = l_Lean_Syntax_getArg(v_x_545_, v___x_560_);
v___x_562_ = lean_unsigned_to_nat(4u);
v___x_563_ = l_Lean_Syntax_getArg(v_x_545_, v___x_562_);
lean_dec(v_x_545_);
v___x_564_ = lean_mk_empty_array_with_capacity(v___x_558_);
v___x_565_ = lean_array_push(v___x_564_, v_libraryDataTk_559_);
v___x_566_ = lean_box(0);
v___x_567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_567_, 0, v___x_553_);
v___x_568_ = ((lean_object*)(l_Lake_Formatters_fmtDataTypeDecl___closed__2));
v___x_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_569_, 0, v_typeAscriptionTk_561_);
v___x_570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_570_, 0, v___x_563_);
v___x_571_ = l_Lean_Fmt_fmtDeclarationSignature(v___x_565_, v___x_566_, v___x_567_, v___x_568_, v___x_569_, v___x_570_, v___y_550_, v___y_551_);
if (lean_ptr_tag(v___x_571_) == 0)
{
lean_object* v_a_572_; lean_object* v_a_573_; lean_object* v___x_574_; 
v_a_572_ = lean_ctor_get(v___x_571_, 0);
lean_inc(v_a_572_);
v_a_573_ = lean_ctor_get(v___x_571_, 1);
lean_inc(v_a_573_);
lean_dec_ref_known(v___x_571_, 2);
v___x_574_ = l_Lean_Fmt_fmtDeclWithModifiers(v_docComment_x3f_549_, v___x_566_, v___x_568_, v_a_572_, v___y_550_, v_a_573_);
return v___x_574_;
}
else
{
lean_dec(v_docComment_x3f_549_);
return v___x_571_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Formatters_fmtLibraryDataDecl___boxed(lean_object* v_x_593_, lean_object* v_a_594_, lean_object* v_a_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_Lake_Formatters_fmtLibraryDataDecl(v_x_593_, v_a_594_, v_a_595_);
lean_dec_ref(v_a_594_);
return v_res_596_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1(){
_start:
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_603_ = l_Lean_Fmt_fmtAttribute;
v___x_604_ = ((lean_object*)(l_Lake_Formatters_fmtLibraryDataDecl___closed__1));
v___x_605_ = ((lean_object*)(l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___closed__1));
v___x_606_ = lean_alloc_closure((void*)(l_Lake_Formatters_fmtLibraryDataDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_603_, v___x_604_, v___x_605_, v___x_606_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___boxed(lean_object* v_a_609_){
_start:
{
lean_object* v_res_610_; 
{
struct lean_results_1 _res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1();
v_res_610_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_610_, 0, _res.v0);
}
return v_res_610_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Formatters_Build_Data(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtDataTypeDecl___regBuiltin_Lake_Formatters_fmtDataTypeDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtBuiltinFacetCommand___regBuiltin_Lake_Formatters_fmtBuiltinFacetCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtFacetDataDecl___regBuiltin_Lake_Formatters_fmtFacetDataDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtCustomDataDecl___regBuiltin_Lake_Formatters_fmtCustomDataDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtPackageDataDecl___regBuiltin_Lake_Formatters_fmtPackageDataDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtModuleDataDecl___regBuiltin_Lake_Formatters_fmtModuleDataDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lake_Formatters_Build_Data_0__Lake_Formatters_fmtLibraryDataDecl___regBuiltin_Lake_Formatters_fmtLibraryDataDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lake_Build_Data(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Formatters_Build_Data(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lake_Build_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lake_Build_Data(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Formatters_Build_Data(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Formatters_Build_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Formatters_Build_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Formatters_Build_Data(builtin);
}
#ifdef __cplusplus
}
#endif
