// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Meta.Tactic.Grind.Parser
// Imports: public import Lean.Fmt.Formatters.Lean.Parser.Term.Basic public import Lean.Fmt.FmtM.Basic meta import Lean.Meta.Tactic.Grind.Parser import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_blocks(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_sepFill(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_lines(lean_object*);
lean_object* l_Lean_Fmt_Layouts_whereDeclaration(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_horizontalOrVertical(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtGrindIdentCnstr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtGrindIdentCnstr___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindIdentCnstr___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentCnstr___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentCnstr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentCnstr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentCnstr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 1}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentLtCnstr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentLtCnstr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLtCnstr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLtCnstr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLtCnstr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLtCnstr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTermCnstr___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTermCnstr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTermCnstr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTermCnstr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqCnstr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqCnstr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqCnstr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqCnstr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindIsValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtGrindIsValue___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtGrindIsValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtGrindIsValue___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindIsValue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtGrindIsValue___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtGrindIsValue___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "GrindCnstr"};
static const lean_object* l_Lean_Fmt_fmtGrindIsValue___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtGrindIsValue___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "isValue"};
static const lean_object* l_Lean_Fmt_fmtGrindIsValue___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsValue___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsValue___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsValue___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsValue___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsValue___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__5_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__4_value),LEAN_SCALAR_PTR_LITERAL(142, 127, 91, 31, 152, 192, 239, 0)}};
static const lean_object* l_Lean_Fmt_fmtGrindIsValue___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtGrindIsValue___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtGrindIsValue___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__6_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsValue___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtGrindIsValue___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsValue(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsValue___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGrindIsValue"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 18, 138, 96, 161, 146, 172, 130)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindIsStrictValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "isStrictValue"};
static const lean_object* l_Lean_Fmt_fmtGrindIsStrictValue___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsStrictValue___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsStrictValue___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsStrictValue___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsStrictValue___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsStrictValue___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsStrictValue___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsStrictValue___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsStrictValue___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsStrictValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsStrictValue___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindIsStrictValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(80, 167, 118, 192, 170, 54, 174, 22)}};
static const lean_object* l_Lean_Fmt_fmtGrindIsStrictValue___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsStrictValue___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsStrictValue(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsStrictValue___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtGrindIsStrictValue"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 184, 234, 112, 192, 165, 105, 106)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindNotValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "notValue"};
static const lean_object* l_Lean_Fmt_fmtGrindNotValue___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindNotValue___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotValue___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotValue___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotValue___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotValue___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotValue___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotValue___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotValue___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotValue___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindNotValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(5, 180, 19, 60, 251, 16, 248, 4)}};
static const lean_object* l_Lean_Fmt_fmtGrindNotValue___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindNotValue___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotValue(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotValue___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindNotValue"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(66, 20, 141, 85, 116, 116, 76, 141)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindNotStrictValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "notStrictValue"};
static const lean_object* l_Lean_Fmt_fmtGrindNotStrictValue___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindNotStrictValue___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotStrictValue___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotStrictValue___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotStrictValue___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotStrictValue___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotStrictValue___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotStrictValue___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotStrictValue___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotStrictValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotStrictValue___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindNotStrictValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(36, 251, 19, 154, 122, 46, 102, 83)}};
static const lean_object* l_Lean_Fmt_fmtGrindNotStrictValue___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindNotStrictValue___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotStrictValue(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotStrictValue___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtGrindNotStrictValue"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 180, 197, 154, 140, 8, 144, 73)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindIsGround___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "isGround"};
static const lean_object* l_Lean_Fmt_fmtGrindIsGround___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsGround___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsGround___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsGround___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsGround___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsGround___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsGround___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsGround___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsGround___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindIsGround___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindIsGround___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindIsGround___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 99, 47, 57, 220, 158, 80, 177)}};
static const lean_object* l_Lean_Fmt_fmtGrindIsGround___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindIsGround___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsGround(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsGround___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindIsGround"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 43, 247, 243, 96, 98, 6, 78)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSizeLt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "sizeLt"};
static const lean_object* l_Lean_Fmt_fmtGrindSizeLt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSizeLt___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSizeLt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSizeLt___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSizeLt___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSizeLt___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSizeLt___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSizeLt___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSizeLt___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSizeLt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSizeLt___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindSizeLt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(210, 251, 30, 194, 200, 196, 155, 146)}};
static const lean_object* l_Lean_Fmt_fmtGrindSizeLt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSizeLt___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindSizeLt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtGrindSizeLt___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindSizeLt___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSizeLt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindSizeLt___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtGrindSizeLt___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindSizeLt___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSizeLt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSizeLt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtGrindSizeLt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 129, 166, 205, 255, 166, 168, 167)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindDepthLt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "depthLt"};
static const lean_object* l_Lean_Fmt_fmtGrindDepthLt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindDepthLt___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindDepthLt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDepthLt___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDepthLt___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDepthLt___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDepthLt___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDepthLt___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDepthLt___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDepthLt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDepthLt___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindDepthLt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(184, 13, 145, 164, 157, 20, 85, 11)}};
static const lean_object* l_Lean_Fmt_fmtGrindDepthLt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindDepthLt___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDepthLt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDepthLt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGrindDepthLt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 185, 203, 168, 246, 29, 133, 102)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindGenLt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "genLt"};
static const lean_object* l_Lean_Fmt_fmtGrindGenLt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindGenLt___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindGenLt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindGenLt___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindGenLt___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindGenLt___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindGenLt___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindGenLt___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindGenLt___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindGenLt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindGenLt___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindGenLt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 6, 178, 35, 133, 139, 189, 47)}};
static const lean_object* l_Lean_Fmt_fmtGrindGenLt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindGenLt___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindGenLt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindGenLt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindGenLt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(98, 147, 214, 222, 185, 104, 144, 88)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindMaxInsts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "maxInsts"};
static const lean_object* l_Lean_Fmt_fmtGrindMaxInsts___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindMaxInsts___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindMaxInsts___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindMaxInsts___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindMaxInsts___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindMaxInsts___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindMaxInsts___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindMaxInsts___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindMaxInsts___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindMaxInsts___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindMaxInsts___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindMaxInsts___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 108, 68, 184, 240, 212, 209, 21)}};
static const lean_object* l_Lean_Fmt_fmtGrindMaxInsts___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindMaxInsts___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindMaxInsts(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindMaxInsts___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindMaxInsts"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 123, 59, 122, 166, 47, 35, 1)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindGuard___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "guard"};
static const lean_object* l_Lean_Fmt_fmtGrindGuard___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindGuard___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindGuard___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindGuard___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindGuard___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindGuard___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindGuard___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindGuard___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindGuard___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindGuard___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindGuard___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindGuard___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 187, 126, 138, 230, 109, 238, 75)}};
static const lean_object* l_Lean_Fmt_fmtGrindGuard___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindGuard___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindGuard(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindGuard___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindGuard"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 69, 88, 103, 71, 213, 192, 9)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindCheck___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "check"};
static const lean_object* l_Lean_Fmt_fmtGrindCheck___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindCheck___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindCheck___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCheck___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCheck___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCheck___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCheck___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCheck___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCheck___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCheck___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCheck___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindCheck___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 211, 65, 46, 115, 168, 222, 235)}};
static const lean_object* l_Lean_Fmt_fmtGrindCheck___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindCheck___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCheck(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCheck___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindCheck"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(129, 118, 97, 123, 232, 90, 80, 103)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindNotDefEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "notDefEq"};
static const lean_object* l_Lean_Fmt_fmtGrindNotDefEq___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindNotDefEq___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotDefEq___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotDefEq___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotDefEq___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotDefEq___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotDefEq___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotDefEq___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotDefEq___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNotDefEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNotDefEq___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindNotDefEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(183, 71, 120, 134, 181, 74, 206, 169)}};
static const lean_object* l_Lean_Fmt_fmtGrindNotDefEq___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindNotDefEq___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotDefEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotDefEq___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindNotDefEq"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(158, 166, 236, 90, 184, 175, 146, 0)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindDefEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "defEq"};
static const lean_object* l_Lean_Fmt_fmtGrindDefEq___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindDefEq___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindDefEq___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDefEq___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDefEq___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDefEq___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDefEq___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDefEq___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDefEq___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(11, 28, 170, 8, 100, 241, 75, 105)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDefEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDefEq___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindDefEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 16, 176, 15, 194, 80, 158, 173)}};
static const lean_object* l_Lean_Fmt_fmtGrindDefEq___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindDefEq___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDefEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDefEq___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindDefEq"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(156, 115, 245, 193, 23, 132, 28, 46)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindPattern___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "grindPattern"};
static const lean_object* l_Lean_Fmt_fmtGrindPattern___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__0_value),LEAN_SCALAR_PTR_LITERAL(231, 150, 72, 45, 239, 118, 187, 30)}};
static const lean_object* l_Lean_Fmt_fmtGrindPattern___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindPattern___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Fmt_fmtGrindPattern___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtGrindPattern___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l_Lean_Fmt_fmtGrindPattern___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l_Lean_Fmt_fmtGrindPattern___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__4_value;
static const lean_array_object l_Lean_Fmt_fmtGrindPattern___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtGrindPattern___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtGrindPattern___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtGrindPattern___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtGrindPattern___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "grindPatternCnstrs"};
static const lean_object* l_Lean_Fmt_fmtGrindPattern___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__7_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__8_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__8_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindPattern___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__8_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__7_value),LEAN_SCALAR_PTR_LITERAL(9, 242, 154, 125, 67, 48, 229, 39)}};
static const lean_object* l_Lean_Fmt_fmtGrindPattern___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtGrindPattern___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPattern(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPattern___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGrindPattern"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 37, 232, 251, 53, 34, 172, 45)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtInitGrindNorm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "initGrindNorm"};
static const lean_object* l_Lean_Fmt_fmtInitGrindNorm___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtInitGrindNorm___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtInitGrindNorm___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtInitGrindNorm___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInitGrindNorm___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtInitGrindNorm___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInitGrindNorm___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtInitGrindNorm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtInitGrindNorm___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtInitGrindNorm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(252, 56, 244, 141, 180, 41, 47, 38)}};
static const lean_object* l_Lean_Fmt_fmtInitGrindNorm___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtInitGrindNorm___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInitGrindNorm(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInitGrindNorm___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtInitGrindNorm"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindIsValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(80, 224, 238, 215, 174, 218, 21, 73)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentCnstr___redArg(lean_object* v_tk_4_, lean_object* v_id_5_, lean_object* v_a_6_, lean_object* v_a_7_){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l_Lean_Fmt_fmt(v_tk_4_, v_a_6_, v_a_7_);
if (lean_ptr_tag(v___x_8_) == 0)
{
lean_object* v_a_9_; lean_object* v_a_10_; lean_object* v___x_11_; 
v_a_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_a_9_);
v_a_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_a_10_);
lean_dec_ref_known(v___x_8_, 2);
v___x_11_ = l_Lean_Fmt_fmt(v_id_5_, v_a_6_, v_a_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v_a_12_; lean_object* v_a_13_; lean_object* v___x_15_; uint8_t v_isShared_16_; uint8_t v_isSharedCheck_26_; 
v_a_12_ = lean_ctor_get(v___x_11_, 0);
v_a_13_ = lean_ctor_get(v___x_11_, 1);
v_isSharedCheck_26_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_26_ == 0)
{
v___x_15_ = v___x_11_;
v_isShared_16_ = v_isSharedCheck_26_;
goto v_resetjp_14_;
}
else
{
lean_inc(v_a_13_);
lean_inc(v_a_12_);
lean_dec(v___x_11_);
v___x_15_ = lean_box(0);
v_isShared_16_ = v_isSharedCheck_26_;
goto v_resetjp_14_;
}
v_resetjp_14_:
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_24_; 
v___x_17_ = lean_unsigned_to_nat(2u);
v___x_18_ = lean_mk_empty_array_with_capacity(v___x_17_);
v___x_19_ = lean_array_push(v___x_18_, v_a_9_);
v___x_20_ = lean_array_push(v___x_19_, v_a_12_);
v___x_21_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIdentCnstr___redArg___closed__0));
v___x_22_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_20_, v___x_21_);
if (v_isShared_16_ == 0)
{
lean_ctor_set(v___x_15_, 0, v___x_22_);
v___x_24_ = v___x_15_;
goto v_reusejp_23_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v___x_22_);
lean_ctor_set(v_reuseFailAlloc_25_, 1, v_a_13_);
v___x_24_ = v_reuseFailAlloc_25_;
goto v_reusejp_23_;
}
v_reusejp_23_:
{
return v___x_24_;
}
}
}
else
{
lean_dec(v_a_9_);
return v___x_11_;
}
}
else
{
lean_dec(v_id_5_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentCnstr___redArg___boxed(lean_object* v_tk_27_, lean_object* v_id_28_, lean_object* v_a_29_, lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_tk_27_, v_id_28_, v_a_29_, v_a_30_);
lean_dec_ref(v_a_29_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentCnstr(lean_object* v_tk_32_, lean_object* v_id_33_, lean_object* v___semiTk_x3f_34_, lean_object* v_a_35_, lean_object* v_a_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_tk_32_, v_id_33_, v_a_35_, v_a_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentCnstr___boxed(lean_object* v_tk_38_, lean_object* v_id_39_, lean_object* v___semiTk_x3f_40_, lean_object* v_a_41_, lean_object* v_a_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_Lean_Fmt_fmtGrindIdentCnstr(v_tk_38_, v_id_39_, v___semiTk_x3f_40_, v_a_41_, v_a_42_);
lean_dec_ref(v_a_41_);
lean_dec(v___semiTk_x3f_40_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg(lean_object* v_tk_47_, lean_object* v_id_48_, lean_object* v_ltTk_49_, lean_object* v_n_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l_Lean_Fmt_fmt(v_tk_47_, v_a_51_, v_a_52_);
if (lean_ptr_tag(v___x_53_) == 0)
{
lean_object* v_a_54_; lean_object* v_a_55_; lean_object* v___x_56_; 
v_a_54_ = lean_ctor_get(v___x_53_, 0);
lean_inc(v_a_54_);
v_a_55_ = lean_ctor_get(v___x_53_, 1);
lean_inc(v_a_55_);
lean_dec_ref_known(v___x_53_, 2);
v___x_56_ = l_Lean_Fmt_fmt(v_id_48_, v_a_51_, v_a_55_);
if (lean_ptr_tag(v___x_56_) == 0)
{
lean_object* v_a_57_; lean_object* v_a_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v_a_57_ = lean_ctor_get(v___x_56_, 0);
lean_inc(v_a_57_);
v_a_58_ = lean_ctor_get(v___x_56_, 1);
lean_inc(v_a_58_);
lean_dec_ref_known(v___x_56_, 2);
v___x_59_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIdentCnstr___redArg___closed__0));
v___x_60_ = l_Lean_Fmt_fmt(v_ltTk_49_, v_a_51_, v_a_58_);
if (lean_ptr_tag(v___x_60_) == 0)
{
lean_object* v_a_61_; lean_object* v_a_62_; lean_object* v___x_63_; 
v_a_61_ = lean_ctor_get(v___x_60_, 0);
lean_inc(v_a_61_);
v_a_62_ = lean_ctor_get(v___x_60_, 1);
lean_inc(v_a_62_);
lean_dec_ref_known(v___x_60_, 2);
v___x_63_ = l_Lean_Fmt_fmt(v_n_50_, v_a_51_, v_a_62_);
if (lean_ptr_tag(v___x_63_) == 0)
{
lean_object* v_a_64_; lean_object* v_a_65_; lean_object* v___x_67_; uint8_t v_isShared_68_; uint8_t v_isSharedCheck_84_; 
v_a_64_ = lean_ctor_get(v___x_63_, 0);
v_a_65_ = lean_ctor_get(v___x_63_, 1);
v_isSharedCheck_84_ = !lean_is_exclusive(v___x_63_);
if (v_isSharedCheck_84_ == 0)
{
v___x_67_ = v___x_63_;
v_isShared_68_ = v_isSharedCheck_84_;
goto v_resetjp_66_;
}
else
{
lean_inc(v_a_65_);
lean_inc(v_a_64_);
lean_dec(v___x_63_);
v___x_67_ = lean_box(0);
v_isShared_68_ = v_isSharedCheck_84_;
goto v_resetjp_66_;
}
v_resetjp_66_:
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_82_; 
v___x_69_ = lean_unsigned_to_nat(2u);
v___x_70_ = lean_mk_empty_array_with_capacity(v___x_69_);
v___x_71_ = lean_array_push(v___x_70_, v_a_54_);
v___x_72_ = lean_array_push(v___x_71_, v_a_57_);
v___x_73_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_72_, v___x_59_);
v___x_74_ = lean_unsigned_to_nat(3u);
v___x_75_ = lean_mk_empty_array_with_capacity(v___x_74_);
v___x_76_ = lean_array_push(v___x_75_, v___x_73_);
v___x_77_ = lean_array_push(v___x_76_, v_a_61_);
v___x_78_ = lean_array_push(v___x_77_, v_a_64_);
v___x_79_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg___closed__0));
v___x_80_ = l_Lean_Fmt_Layouts_infixOperator(v___x_78_, v___x_79_);
if (v_isShared_68_ == 0)
{
lean_ctor_set(v___x_67_, 0, v___x_80_);
v___x_82_ = v___x_67_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v___x_80_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v_a_65_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
return v___x_82_;
}
}
}
else
{
lean_dec(v_a_61_);
lean_dec(v_a_57_);
lean_dec(v_a_54_);
return v___x_63_;
}
}
else
{
lean_dec(v_a_57_);
lean_dec(v_a_54_);
lean_dec(v_n_50_);
return v___x_60_;
}
}
else
{
lean_dec(v_a_54_);
lean_dec(v_n_50_);
lean_dec(v_ltTk_49_);
return v___x_56_;
}
}
else
{
lean_dec(v_n_50_);
lean_dec(v_ltTk_49_);
lean_dec(v_id_48_);
return v___x_53_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg___boxed(lean_object* v_tk_85_, lean_object* v_id_86_, lean_object* v_ltTk_87_, lean_object* v_n_88_, lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg(v_tk_85_, v_id_86_, v_ltTk_87_, v_n_88_, v_a_89_, v_a_90_);
lean_dec_ref(v_a_89_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentLtCnstr(lean_object* v_tk_92_, lean_object* v_id_93_, lean_object* v_ltTk_94_, lean_object* v_n_95_, lean_object* v___semiTk_x3f_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
lean_object* v___x_99_; 
v___x_99_ = l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg(v_tk_92_, v_id_93_, v_ltTk_94_, v_n_95_, v_a_97_, v_a_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIdentLtCnstr___boxed(lean_object* v_tk_100_, lean_object* v_id_101_, lean_object* v_ltTk_102_, lean_object* v_n_103_, lean_object* v___semiTk_x3f_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l_Lean_Fmt_fmtGrindIdentLtCnstr(v_tk_100_, v_id_101_, v_ltTk_102_, v_n_103_, v___semiTk_x3f_104_, v_a_105_, v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec(v___semiTk_x3f_104_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLtCnstr___redArg(lean_object* v_tk_108_, lean_object* v_ltTk_109_, lean_object* v_n_110_, lean_object* v_a_111_, lean_object* v_a_112_){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = l_Lean_Fmt_fmt(v_tk_108_, v_a_111_, v_a_112_);
if (lean_ptr_tag(v___x_113_) == 0)
{
lean_object* v_a_114_; lean_object* v_a_115_; lean_object* v___x_116_; 
v_a_114_ = lean_ctor_get(v___x_113_, 0);
lean_inc(v_a_114_);
v_a_115_ = lean_ctor_get(v___x_113_, 1);
lean_inc(v_a_115_);
lean_dec_ref_known(v___x_113_, 2);
v___x_116_ = l_Lean_Fmt_fmt(v_ltTk_109_, v_a_111_, v_a_115_);
if (lean_ptr_tag(v___x_116_) == 0)
{
lean_object* v_a_117_; lean_object* v_a_118_; lean_object* v___x_119_; 
v_a_117_ = lean_ctor_get(v___x_116_, 0);
lean_inc(v_a_117_);
v_a_118_ = lean_ctor_get(v___x_116_, 1);
lean_inc(v_a_118_);
lean_dec_ref_known(v___x_116_, 2);
v___x_119_ = l_Lean_Fmt_fmt(v_n_110_, v_a_111_, v_a_118_);
if (lean_ptr_tag(v___x_119_) == 0)
{
lean_object* v_a_120_; lean_object* v_a_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_135_; 
v_a_120_ = lean_ctor_get(v___x_119_, 0);
v_a_121_ = lean_ctor_get(v___x_119_, 1);
v_isSharedCheck_135_ = !lean_is_exclusive(v___x_119_);
if (v_isSharedCheck_135_ == 0)
{
v___x_123_ = v___x_119_;
v_isShared_124_ = v_isSharedCheck_135_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_a_121_);
lean_inc(v_a_120_);
lean_dec(v___x_119_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_135_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_133_; 
v___x_125_ = lean_unsigned_to_nat(3u);
v___x_126_ = lean_mk_empty_array_with_capacity(v___x_125_);
v___x_127_ = lean_array_push(v___x_126_, v_a_114_);
v___x_128_ = lean_array_push(v___x_127_, v_a_117_);
v___x_129_ = lean_array_push(v___x_128_, v_a_120_);
v___x_130_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg___closed__0));
v___x_131_ = l_Lean_Fmt_Layouts_infixOperator(v___x_129_, v___x_130_);
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 0, v___x_131_);
v___x_133_ = v___x_123_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_131_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_a_121_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
}
else
{
lean_dec(v_a_117_);
lean_dec(v_a_114_);
return v___x_119_;
}
}
else
{
lean_dec(v_a_114_);
lean_dec(v_n_110_);
return v___x_116_;
}
}
else
{
lean_dec(v_n_110_);
lean_dec(v_ltTk_109_);
return v___x_113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLtCnstr___redArg___boxed(lean_object* v_tk_136_, lean_object* v_ltTk_137_, lean_object* v_n_138_, lean_object* v_a_139_, lean_object* v_a_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = l_Lean_Fmt_fmtGrindLtCnstr___redArg(v_tk_136_, v_ltTk_137_, v_n_138_, v_a_139_, v_a_140_);
lean_dec_ref(v_a_139_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLtCnstr(lean_object* v_tk_142_, lean_object* v_ltTk_143_, lean_object* v_n_144_, lean_object* v___semiTk_x3f_145_, lean_object* v_a_146_, lean_object* v_a_147_){
_start:
{
lean_object* v___x_148_; 
v___x_148_ = l_Lean_Fmt_fmtGrindLtCnstr___redArg(v_tk_142_, v_ltTk_143_, v_n_144_, v_a_146_, v_a_147_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLtCnstr___boxed(lean_object* v_tk_149_, lean_object* v_ltTk_150_, lean_object* v_n_151_, lean_object* v___semiTk_x3f_152_, lean_object* v_a_153_, lean_object* v_a_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Lean_Fmt_fmtGrindLtCnstr(v_tk_149_, v_ltTk_150_, v_n_151_, v___semiTk_x3f_152_, v_a_153_, v_a_154_);
lean_dec_ref(v_a_153_);
lean_dec(v___semiTk_x3f_152_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTermCnstr___redArg(lean_object* v_tk_156_, lean_object* v_t_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = l_Lean_Fmt_fmt(v_tk_156_, v_a_158_, v_a_159_);
if (lean_ptr_tag(v___x_160_) == 0)
{
lean_object* v_a_161_; lean_object* v_a_162_; lean_object* v___x_163_; 
v_a_161_ = lean_ctor_get(v___x_160_, 0);
lean_inc(v_a_161_);
v_a_162_ = lean_ctor_get(v___x_160_, 1);
lean_inc(v_a_162_);
lean_dec_ref_known(v___x_160_, 2);
v___x_163_ = l_Lean_Fmt_fmt(v_t_157_, v_a_158_, v_a_162_);
if (lean_ptr_tag(v___x_163_) == 0)
{
lean_object* v_a_164_; lean_object* v_a_165_; lean_object* v___x_167_; uint8_t v_isShared_168_; uint8_t v_isSharedCheck_178_; 
v_a_164_ = lean_ctor_get(v___x_163_, 0);
v_a_165_ = lean_ctor_get(v___x_163_, 1);
v_isSharedCheck_178_ = !lean_is_exclusive(v___x_163_);
if (v_isSharedCheck_178_ == 0)
{
v___x_167_ = v___x_163_;
v_isShared_168_ = v_isSharedCheck_178_;
goto v_resetjp_166_;
}
else
{
lean_inc(v_a_165_);
lean_inc(v_a_164_);
lean_dec(v___x_163_);
v___x_167_ = lean_box(0);
v_isShared_168_ = v_isSharedCheck_178_;
goto v_resetjp_166_;
}
v_resetjp_166_:
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_169_ = lean_unsigned_to_nat(2u);
v___x_170_ = lean_mk_empty_array_with_capacity(v___x_169_);
v___x_171_ = lean_array_push(v___x_170_, v_a_161_);
v___x_172_ = lean_array_push(v___x_171_, v_a_164_);
v___x_173_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIdentCnstr___redArg___closed__0));
v___x_174_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_172_, v___x_173_);
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 0, v___x_174_);
v___x_176_ = v___x_167_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_177_, 1, v_a_165_);
v___x_176_ = v_reuseFailAlloc_177_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
return v___x_176_;
}
}
}
else
{
lean_dec(v_a_161_);
return v___x_163_;
}
}
else
{
lean_dec(v_t_157_);
return v___x_160_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTermCnstr___redArg___boxed(lean_object* v_tk_179_, lean_object* v_t_180_, lean_object* v_a_181_, lean_object* v_a_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = l_Lean_Fmt_fmtGrindTermCnstr___redArg(v_tk_179_, v_t_180_, v_a_181_, v_a_182_);
lean_dec_ref(v_a_181_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTermCnstr(lean_object* v_tk_184_, lean_object* v_t_185_, lean_object* v___semiTk_x3f_186_, lean_object* v_a_187_, lean_object* v_a_188_){
_start:
{
lean_object* v___x_189_; 
v___x_189_ = l_Lean_Fmt_fmtGrindTermCnstr___redArg(v_tk_184_, v_t_185_, v_a_187_, v_a_188_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTermCnstr___boxed(lean_object* v_tk_190_, lean_object* v_t_191_, lean_object* v___semiTk_x3f_192_, lean_object* v_a_193_, lean_object* v_a_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l_Lean_Fmt_fmtGrindTermCnstr(v_tk_190_, v_t_191_, v___semiTk_x3f_192_, v_a_193_, v_a_194_);
lean_dec_ref(v_a_193_);
lean_dec(v___semiTk_x3f_192_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqCnstr___redArg(lean_object* v_id_196_, lean_object* v_eqTk_197_, lean_object* v_rhs_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
lean_object* v___x_201_; 
v___x_201_ = l_Lean_Fmt_fmt(v_id_196_, v_a_199_, v_a_200_);
if (lean_ptr_tag(v___x_201_) == 0)
{
lean_object* v_a_202_; lean_object* v_a_203_; lean_object* v___x_204_; 
v_a_202_ = lean_ctor_get(v___x_201_, 0);
lean_inc(v_a_202_);
v_a_203_ = lean_ctor_get(v___x_201_, 1);
lean_inc(v_a_203_);
lean_dec_ref_known(v___x_201_, 2);
v___x_204_ = l_Lean_Fmt_fmt(v_eqTk_197_, v_a_199_, v_a_203_);
if (lean_ptr_tag(v___x_204_) == 0)
{
lean_object* v_a_205_; lean_object* v_a_206_; lean_object* v___x_207_; 
v_a_205_ = lean_ctor_get(v___x_204_, 0);
lean_inc(v_a_205_);
v_a_206_ = lean_ctor_get(v___x_204_, 1);
lean_inc(v_a_206_);
lean_dec_ref_known(v___x_204_, 2);
v___x_207_ = l_Lean_Fmt_fmt(v_rhs_198_, v_a_199_, v_a_206_);
if (lean_ptr_tag(v___x_207_) == 0)
{
lean_object* v_a_208_; lean_object* v_a_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_223_; 
v_a_208_ = lean_ctor_get(v___x_207_, 0);
v_a_209_ = lean_ctor_get(v___x_207_, 1);
v_isSharedCheck_223_ = !lean_is_exclusive(v___x_207_);
if (v_isSharedCheck_223_ == 0)
{
v___x_211_ = v___x_207_;
v_isShared_212_ = v_isSharedCheck_223_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_a_209_);
lean_inc(v_a_208_);
lean_dec(v___x_207_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_223_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_221_; 
v___x_213_ = lean_unsigned_to_nat(3u);
v___x_214_ = lean_mk_empty_array_with_capacity(v___x_213_);
v___x_215_ = lean_array_push(v___x_214_, v_a_202_);
v___x_216_ = lean_array_push(v___x_215_, v_a_205_);
v___x_217_ = lean_array_push(v___x_216_, v_a_208_);
v___x_218_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg___closed__0));
v___x_219_ = l_Lean_Fmt_Layouts_infixOperator(v___x_217_, v___x_218_);
if (v_isShared_212_ == 0)
{
lean_ctor_set(v___x_211_, 0, v___x_219_);
v___x_221_ = v___x_211_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_a_209_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
return v___x_221_;
}
}
}
else
{
lean_dec(v_a_205_);
lean_dec(v_a_202_);
return v___x_207_;
}
}
else
{
lean_dec(v_a_202_);
lean_dec(v_rhs_198_);
return v___x_204_;
}
}
else
{
lean_dec(v_rhs_198_);
lean_dec(v_eqTk_197_);
return v___x_201_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqCnstr___redArg___boxed(lean_object* v_id_224_, lean_object* v_eqTk_225_, lean_object* v_rhs_226_, lean_object* v_a_227_, lean_object* v_a_228_){
_start:
{
lean_object* v_res_229_; 
v_res_229_ = l_Lean_Fmt_fmtGrindEqCnstr___redArg(v_id_224_, v_eqTk_225_, v_rhs_226_, v_a_227_, v_a_228_);
lean_dec_ref(v_a_227_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqCnstr(lean_object* v_id_230_, lean_object* v_eqTk_231_, lean_object* v_rhs_232_, lean_object* v___semiTk_x3f_233_, lean_object* v_a_234_, lean_object* v_a_235_){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = l_Lean_Fmt_fmtGrindEqCnstr___redArg(v_id_230_, v_eqTk_231_, v_rhs_232_, v_a_234_, v_a_235_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindEqCnstr___boxed(lean_object* v_id_237_, lean_object* v_eqTk_238_, lean_object* v_rhs_239_, lean_object* v___semiTk_x3f_240_, lean_object* v_a_241_, lean_object* v_a_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l_Lean_Fmt_fmtGrindEqCnstr(v_id_237_, v_eqTk_238_, v_rhs_239_, v___semiTk_x3f_240_, v_a_241_, v_a_242_);
lean_dec_ref(v_a_241_);
lean_dec(v___semiTk_x3f_240_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsValue(lean_object* v_x_258_, lean_object* v_a_259_, lean_object* v_a_260_){
_start:
{
lean_object* v___x_261_; uint8_t v___x_262_; 
v___x_261_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__5));
lean_inc(v_x_258_);
v___x_262_ = l_Lean_Syntax_isOfKind(v_x_258_, v___x_261_);
if (v___x_262_ == 0)
{
lean_object* v___x_263_; lean_object* v___x_264_; 
lean_dec(v_x_258_);
v___x_263_ = l_Lean_Fmt_Error_partialFormatter;
v___x_264_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_264_, 0, v___x_263_);
lean_ctor_set(v___x_264_, 1, v_a_260_);
return v___x_264_;
}
else
{
lean_object* v___x_265_; lean_object* v_id_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_265_ = lean_unsigned_to_nat(1u);
v_id_266_ = l_Lean_Syntax_getArg(v_x_258_, v___x_265_);
v___x_267_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__7));
lean_inc(v_id_266_);
v___x_268_ = l_Lean_Syntax_isOfKind(v_id_266_, v___x_267_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; lean_object* v___x_270_; 
lean_dec(v_id_266_);
lean_dec(v_x_258_);
v___x_269_ = l_Lean_Fmt_Error_partialFormatter;
v___x_270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
lean_ctor_set(v___x_270_, 1, v_a_260_);
return v___x_270_;
}
else
{
lean_object* v___x_271_; lean_object* v_isValueTk_272_; lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v___x_275_; 
v___x_271_ = lean_unsigned_to_nat(0u);
v_isValueTk_272_ = l_Lean_Syntax_getArg(v_x_258_, v___x_271_);
v___x_273_ = lean_unsigned_to_nat(2u);
v___x_274_ = l_Lean_Syntax_getArg(v_x_258_, v___x_273_);
lean_dec(v_x_258_);
v___x_275_ = l_Lean_Syntax_isNone(v___x_274_);
if (v___x_275_ == 0)
{
uint8_t v___x_276_; 
v___x_276_ = l_Lean_Syntax_matchesNull(v___x_274_, v___x_265_);
if (v___x_276_ == 0)
{
lean_object* v___x_277_; lean_object* v___x_278_; 
lean_dec(v_isValueTk_272_);
lean_dec(v_id_266_);
v___x_277_ = l_Lean_Fmt_Error_partialFormatter;
v___x_278_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_278_, 0, v___x_277_);
lean_ctor_set(v___x_278_, 1, v_a_260_);
return v___x_278_;
}
else
{
lean_object* v___x_279_; 
v___x_279_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_isValueTk_272_, v_id_266_, v_a_259_, v_a_260_);
return v___x_279_;
}
}
else
{
lean_object* v___x_280_; 
lean_dec(v___x_274_);
v___x_280_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_isValueTk_272_, v_id_266_, v_a_259_, v_a_260_);
return v___x_280_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsValue___boxed(lean_object* v_x_281_, lean_object* v_a_282_, lean_object* v_a_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l_Lean_Fmt_fmtGrindIsValue(v_x_281_, v_a_282_, v_a_283_);
lean_dec_ref(v_a_282_);
return v_res_284_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1(){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_292_ = l_Lean_Fmt_fmtAttribute;
v___x_293_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__5));
v___x_294_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___closed__2));
v___x_295_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindIsValue___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_292_, v___x_293_, v___x_294_, v___x_295_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___boxed(lean_object* v_a_298_){
_start:
{
lean_object* v_res_299_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1();
v_res_299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_299_, 0, _res.v0);
}
return v_res_299_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsStrictValue(lean_object* v_x_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_310_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsStrictValue___closed__1));
lean_inc(v_x_307_);
v___x_311_ = l_Lean_Syntax_isOfKind(v_x_307_, v___x_310_);
if (v___x_311_ == 0)
{
lean_object* v___x_312_; lean_object* v___x_313_; 
lean_dec(v_x_307_);
v___x_312_ = l_Lean_Fmt_Error_partialFormatter;
v___x_313_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_313_, 0, v___x_312_);
lean_ctor_set(v___x_313_, 1, v_a_309_);
return v___x_313_;
}
else
{
lean_object* v___x_314_; lean_object* v_id_315_; lean_object* v___x_316_; uint8_t v___x_317_; 
v___x_314_ = lean_unsigned_to_nat(1u);
v_id_315_ = l_Lean_Syntax_getArg(v_x_307_, v___x_314_);
v___x_316_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__7));
lean_inc(v_id_315_);
v___x_317_ = l_Lean_Syntax_isOfKind(v_id_315_, v___x_316_);
if (v___x_317_ == 0)
{
lean_object* v___x_318_; lean_object* v___x_319_; 
lean_dec(v_id_315_);
lean_dec(v_x_307_);
v___x_318_ = l_Lean_Fmt_Error_partialFormatter;
v___x_319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_319_, 0, v___x_318_);
lean_ctor_set(v___x_319_, 1, v_a_309_);
return v___x_319_;
}
else
{
lean_object* v___x_320_; lean_object* v_isStrictValueTk_321_; lean_object* v___x_322_; lean_object* v___x_323_; uint8_t v___x_324_; 
v___x_320_ = lean_unsigned_to_nat(0u);
v_isStrictValueTk_321_ = l_Lean_Syntax_getArg(v_x_307_, v___x_320_);
v___x_322_ = lean_unsigned_to_nat(2u);
v___x_323_ = l_Lean_Syntax_getArg(v_x_307_, v___x_322_);
lean_dec(v_x_307_);
v___x_324_ = l_Lean_Syntax_isNone(v___x_323_);
if (v___x_324_ == 0)
{
uint8_t v___x_325_; 
v___x_325_ = l_Lean_Syntax_matchesNull(v___x_323_, v___x_314_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; lean_object* v___x_327_; 
lean_dec(v_isStrictValueTk_321_);
lean_dec(v_id_315_);
v___x_326_ = l_Lean_Fmt_Error_partialFormatter;
v___x_327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
lean_ctor_set(v___x_327_, 1, v_a_309_);
return v___x_327_;
}
else
{
lean_object* v___x_328_; 
v___x_328_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_isStrictValueTk_321_, v_id_315_, v_a_308_, v_a_309_);
return v___x_328_;
}
}
else
{
lean_object* v___x_329_; 
lean_dec(v___x_323_);
v___x_329_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_isStrictValueTk_321_, v_id_315_, v_a_308_, v_a_309_);
return v___x_329_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsStrictValue___boxed(lean_object* v_x_330_, lean_object* v_a_331_, lean_object* v_a_332_){
_start:
{
lean_object* v_res_333_; 
v_res_333_ = l_Lean_Fmt_fmtGrindIsStrictValue(v_x_330_, v_a_331_, v_a_332_);
lean_dec_ref(v_a_331_);
return v_res_333_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1(){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_340_ = l_Lean_Fmt_fmtAttribute;
v___x_341_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsStrictValue___closed__1));
v___x_342_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___closed__1));
v___x_343_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindIsStrictValue___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_340_, v___x_341_, v___x_342_, v___x_343_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___boxed(lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1();
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotValue(lean_object* v_x_355_, lean_object* v_a_356_, lean_object* v_a_357_){
_start:
{
lean_object* v___x_358_; uint8_t v___x_359_; 
v___x_358_ = ((lean_object*)(l_Lean_Fmt_fmtGrindNotValue___closed__1));
lean_inc(v_x_355_);
v___x_359_ = l_Lean_Syntax_isOfKind(v_x_355_, v___x_358_);
if (v___x_359_ == 0)
{
lean_object* v___x_360_; lean_object* v___x_361_; 
lean_dec(v_x_355_);
v___x_360_ = l_Lean_Fmt_Error_partialFormatter;
v___x_361_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_360_);
lean_ctor_set(v___x_361_, 1, v_a_357_);
return v___x_361_;
}
else
{
lean_object* v___x_362_; lean_object* v_id_363_; lean_object* v___x_364_; uint8_t v___x_365_; 
v___x_362_ = lean_unsigned_to_nat(1u);
v_id_363_ = l_Lean_Syntax_getArg(v_x_355_, v___x_362_);
v___x_364_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__7));
lean_inc(v_id_363_);
v___x_365_ = l_Lean_Syntax_isOfKind(v_id_363_, v___x_364_);
if (v___x_365_ == 0)
{
lean_object* v___x_366_; lean_object* v___x_367_; 
lean_dec(v_id_363_);
lean_dec(v_x_355_);
v___x_366_ = l_Lean_Fmt_Error_partialFormatter;
v___x_367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_367_, 0, v___x_366_);
lean_ctor_set(v___x_367_, 1, v_a_357_);
return v___x_367_;
}
else
{
lean_object* v___x_368_; lean_object* v_notValueTk_369_; lean_object* v___x_370_; lean_object* v___x_371_; uint8_t v___x_372_; 
v___x_368_ = lean_unsigned_to_nat(0u);
v_notValueTk_369_ = l_Lean_Syntax_getArg(v_x_355_, v___x_368_);
v___x_370_ = lean_unsigned_to_nat(2u);
v___x_371_ = l_Lean_Syntax_getArg(v_x_355_, v___x_370_);
lean_dec(v_x_355_);
v___x_372_ = l_Lean_Syntax_isNone(v___x_371_);
if (v___x_372_ == 0)
{
uint8_t v___x_373_; 
v___x_373_ = l_Lean_Syntax_matchesNull(v___x_371_, v___x_362_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; lean_object* v___x_375_; 
lean_dec(v_notValueTk_369_);
lean_dec(v_id_363_);
v___x_374_ = l_Lean_Fmt_Error_partialFormatter;
v___x_375_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
lean_ctor_set(v___x_375_, 1, v_a_357_);
return v___x_375_;
}
else
{
lean_object* v___x_376_; 
v___x_376_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_notValueTk_369_, v_id_363_, v_a_356_, v_a_357_);
return v___x_376_;
}
}
else
{
lean_object* v___x_377_; 
lean_dec(v___x_371_);
v___x_377_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_notValueTk_369_, v_id_363_, v_a_356_, v_a_357_);
return v___x_377_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotValue___boxed(lean_object* v_x_378_, lean_object* v_a_379_, lean_object* v_a_380_){
_start:
{
lean_object* v_res_381_; 
v_res_381_ = l_Lean_Fmt_fmtGrindNotValue(v_x_378_, v_a_379_, v_a_380_);
lean_dec_ref(v_a_379_);
return v_res_381_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1(){
_start:
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_388_ = l_Lean_Fmt_fmtAttribute;
v___x_389_ = ((lean_object*)(l_Lean_Fmt_fmtGrindNotValue___closed__1));
v___x_390_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___closed__1));
v___x_391_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindNotValue___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_388_, v___x_389_, v___x_390_, v___x_391_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___boxed(lean_object* v_a_394_){
_start:
{
lean_object* v_res_395_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1();
v_res_395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_395_, 0, _res.v0);
}
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotStrictValue(lean_object* v_x_403_, lean_object* v_a_404_, lean_object* v_a_405_){
_start:
{
lean_object* v___x_406_; uint8_t v___x_407_; 
v___x_406_ = ((lean_object*)(l_Lean_Fmt_fmtGrindNotStrictValue___closed__1));
lean_inc(v_x_403_);
v___x_407_ = l_Lean_Syntax_isOfKind(v_x_403_, v___x_406_);
if (v___x_407_ == 0)
{
lean_object* v___x_408_; lean_object* v___x_409_; 
lean_dec(v_x_403_);
v___x_408_ = l_Lean_Fmt_Error_partialFormatter;
v___x_409_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_409_, 0, v___x_408_);
lean_ctor_set(v___x_409_, 1, v_a_405_);
return v___x_409_;
}
else
{
lean_object* v___x_410_; lean_object* v_id_411_; lean_object* v___x_412_; uint8_t v___x_413_; 
v___x_410_ = lean_unsigned_to_nat(1u);
v_id_411_ = l_Lean_Syntax_getArg(v_x_403_, v___x_410_);
v___x_412_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__7));
lean_inc(v_id_411_);
v___x_413_ = l_Lean_Syntax_isOfKind(v_id_411_, v___x_412_);
if (v___x_413_ == 0)
{
lean_object* v___x_414_; lean_object* v___x_415_; 
lean_dec(v_id_411_);
lean_dec(v_x_403_);
v___x_414_ = l_Lean_Fmt_Error_partialFormatter;
v___x_415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
lean_ctor_set(v___x_415_, 1, v_a_405_);
return v___x_415_;
}
else
{
lean_object* v___x_416_; lean_object* v_notStrictValueTk_417_; lean_object* v___x_418_; lean_object* v___x_419_; uint8_t v___x_420_; 
v___x_416_ = lean_unsigned_to_nat(0u);
v_notStrictValueTk_417_ = l_Lean_Syntax_getArg(v_x_403_, v___x_416_);
v___x_418_ = lean_unsigned_to_nat(2u);
v___x_419_ = l_Lean_Syntax_getArg(v_x_403_, v___x_418_);
lean_dec(v_x_403_);
v___x_420_ = l_Lean_Syntax_isNone(v___x_419_);
if (v___x_420_ == 0)
{
uint8_t v___x_421_; 
v___x_421_ = l_Lean_Syntax_matchesNull(v___x_419_, v___x_410_);
if (v___x_421_ == 0)
{
lean_object* v___x_422_; lean_object* v___x_423_; 
lean_dec(v_notStrictValueTk_417_);
lean_dec(v_id_411_);
v___x_422_ = l_Lean_Fmt_Error_partialFormatter;
v___x_423_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
lean_ctor_set(v___x_423_, 1, v_a_405_);
return v___x_423_;
}
else
{
lean_object* v___x_424_; 
v___x_424_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_notStrictValueTk_417_, v_id_411_, v_a_404_, v_a_405_);
return v___x_424_;
}
}
else
{
lean_object* v___x_425_; 
lean_dec(v___x_419_);
v___x_425_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_notStrictValueTk_417_, v_id_411_, v_a_404_, v_a_405_);
return v___x_425_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotStrictValue___boxed(lean_object* v_x_426_, lean_object* v_a_427_, lean_object* v_a_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = l_Lean_Fmt_fmtGrindNotStrictValue(v_x_426_, v_a_427_, v_a_428_);
lean_dec_ref(v_a_427_);
return v_res_429_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1(){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_436_ = l_Lean_Fmt_fmtAttribute;
v___x_437_ = ((lean_object*)(l_Lean_Fmt_fmtGrindNotStrictValue___closed__1));
v___x_438_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___closed__1));
v___x_439_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindNotStrictValue___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_436_, v___x_437_, v___x_438_, v___x_439_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___boxed(lean_object* v_a_442_){
_start:
{
lean_object* v_res_443_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1();
v_res_443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_443_, 0, _res.v0);
}
return v_res_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsGround(lean_object* v_x_451_, lean_object* v_a_452_, lean_object* v_a_453_){
_start:
{
lean_object* v___x_454_; uint8_t v___x_455_; 
v___x_454_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsGround___closed__1));
lean_inc(v_x_451_);
v___x_455_ = l_Lean_Syntax_isOfKind(v_x_451_, v___x_454_);
if (v___x_455_ == 0)
{
lean_object* v___x_456_; lean_object* v___x_457_; 
lean_dec(v_x_451_);
v___x_456_ = l_Lean_Fmt_Error_partialFormatter;
v___x_457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_457_, 0, v___x_456_);
lean_ctor_set(v___x_457_, 1, v_a_453_);
return v___x_457_;
}
else
{
lean_object* v___x_458_; lean_object* v_id_459_; lean_object* v___x_460_; uint8_t v___x_461_; 
v___x_458_ = lean_unsigned_to_nat(1u);
v_id_459_ = l_Lean_Syntax_getArg(v_x_451_, v___x_458_);
v___x_460_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__7));
lean_inc(v_id_459_);
v___x_461_ = l_Lean_Syntax_isOfKind(v_id_459_, v___x_460_);
if (v___x_461_ == 0)
{
lean_object* v___x_462_; lean_object* v___x_463_; 
lean_dec(v_id_459_);
lean_dec(v_x_451_);
v___x_462_ = l_Lean_Fmt_Error_partialFormatter;
v___x_463_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_463_, 0, v___x_462_);
lean_ctor_set(v___x_463_, 1, v_a_453_);
return v___x_463_;
}
else
{
lean_object* v___x_464_; lean_object* v_isGroundTk_465_; lean_object* v___x_466_; lean_object* v___x_467_; uint8_t v___x_468_; 
v___x_464_ = lean_unsigned_to_nat(0u);
v_isGroundTk_465_ = l_Lean_Syntax_getArg(v_x_451_, v___x_464_);
v___x_466_ = lean_unsigned_to_nat(2u);
v___x_467_ = l_Lean_Syntax_getArg(v_x_451_, v___x_466_);
lean_dec(v_x_451_);
v___x_468_ = l_Lean_Syntax_isNone(v___x_467_);
if (v___x_468_ == 0)
{
uint8_t v___x_469_; 
v___x_469_ = l_Lean_Syntax_matchesNull(v___x_467_, v___x_458_);
if (v___x_469_ == 0)
{
lean_object* v___x_470_; lean_object* v___x_471_; 
lean_dec(v_isGroundTk_465_);
lean_dec(v_id_459_);
v___x_470_ = l_Lean_Fmt_Error_partialFormatter;
v___x_471_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_471_, 0, v___x_470_);
lean_ctor_set(v___x_471_, 1, v_a_453_);
return v___x_471_;
}
else
{
lean_object* v___x_472_; 
v___x_472_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_isGroundTk_465_, v_id_459_, v_a_452_, v_a_453_);
return v___x_472_;
}
}
else
{
lean_object* v___x_473_; 
lean_dec(v___x_467_);
v___x_473_ = l_Lean_Fmt_fmtGrindIdentCnstr___redArg(v_isGroundTk_465_, v_id_459_, v_a_452_, v_a_453_);
return v___x_473_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindIsGround___boxed(lean_object* v_x_474_, lean_object* v_a_475_, lean_object* v_a_476_){
_start:
{
lean_object* v_res_477_; 
v_res_477_ = l_Lean_Fmt_fmtGrindIsGround(v_x_474_, v_a_475_, v_a_476_);
lean_dec_ref(v_a_475_);
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1(){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_484_ = l_Lean_Fmt_fmtAttribute;
v___x_485_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsGround___closed__1));
v___x_486_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___closed__1));
v___x_487_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindIsGround___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_484_, v___x_485_, v___x_486_, v___x_487_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___boxed(lean_object* v_a_490_){
_start:
{
lean_object* v_res_491_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1();
v_res_491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_491_, 0, _res.v0);
}
return v_res_491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSizeLt(lean_object* v_x_502_, lean_object* v_a_503_, lean_object* v_a_504_){
_start:
{
lean_object* v___x_505_; uint8_t v___x_506_; 
v___x_505_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSizeLt___closed__1));
lean_inc(v_x_502_);
v___x_506_ = l_Lean_Syntax_isOfKind(v_x_502_, v___x_505_);
if (v___x_506_ == 0)
{
lean_object* v___x_507_; lean_object* v___x_508_; 
lean_dec(v_x_502_);
v___x_507_ = l_Lean_Fmt_Error_partialFormatter;
v___x_508_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_508_, 0, v___x_507_);
lean_ctor_set(v___x_508_, 1, v_a_504_);
return v___x_508_;
}
else
{
lean_object* v___x_509_; lean_object* v_id_510_; lean_object* v___x_511_; uint8_t v___x_512_; 
v___x_509_ = lean_unsigned_to_nat(1u);
v_id_510_ = l_Lean_Syntax_getArg(v_x_502_, v___x_509_);
v___x_511_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__7));
lean_inc(v_id_510_);
v___x_512_ = l_Lean_Syntax_isOfKind(v_id_510_, v___x_511_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; lean_object* v___x_514_; 
lean_dec(v_id_510_);
lean_dec(v_x_502_);
v___x_513_ = l_Lean_Fmt_Error_partialFormatter;
v___x_514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_514_, 0, v___x_513_);
lean_ctor_set(v___x_514_, 1, v_a_504_);
return v___x_514_;
}
else
{
lean_object* v___x_515_; lean_object* v_n_516_; lean_object* v___x_517_; uint8_t v___x_518_; 
v___x_515_ = lean_unsigned_to_nat(3u);
v_n_516_ = l_Lean_Syntax_getArg(v_x_502_, v___x_515_);
v___x_517_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSizeLt___closed__3));
lean_inc(v_n_516_);
v___x_518_ = l_Lean_Syntax_isOfKind(v_n_516_, v___x_517_);
if (v___x_518_ == 0)
{
lean_object* v___x_519_; lean_object* v___x_520_; 
lean_dec(v_n_516_);
lean_dec(v_id_510_);
lean_dec(v_x_502_);
v___x_519_ = l_Lean_Fmt_Error_partialFormatter;
v___x_520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_519_);
lean_ctor_set(v___x_520_, 1, v_a_504_);
return v___x_520_;
}
else
{
lean_object* v___x_521_; lean_object* v_sizeTk_522_; lean_object* v___x_523_; lean_object* v_ltTk_524_; lean_object* v___x_525_; lean_object* v___x_526_; uint8_t v___x_527_; 
v___x_521_ = lean_unsigned_to_nat(0u);
v_sizeTk_522_ = l_Lean_Syntax_getArg(v_x_502_, v___x_521_);
v___x_523_ = lean_unsigned_to_nat(2u);
v_ltTk_524_ = l_Lean_Syntax_getArg(v_x_502_, v___x_523_);
v___x_525_ = lean_unsigned_to_nat(4u);
v___x_526_ = l_Lean_Syntax_getArg(v_x_502_, v___x_525_);
lean_dec(v_x_502_);
v___x_527_ = l_Lean_Syntax_isNone(v___x_526_);
if (v___x_527_ == 0)
{
uint8_t v___x_528_; 
v___x_528_ = l_Lean_Syntax_matchesNull(v___x_526_, v___x_509_);
if (v___x_528_ == 0)
{
lean_object* v___x_529_; lean_object* v___x_530_; 
lean_dec(v_ltTk_524_);
lean_dec(v_sizeTk_522_);
lean_dec(v_n_516_);
lean_dec(v_id_510_);
v___x_529_ = l_Lean_Fmt_Error_partialFormatter;
v___x_530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
lean_ctor_set(v___x_530_, 1, v_a_504_);
return v___x_530_;
}
else
{
lean_object* v___x_531_; 
v___x_531_ = l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg(v_sizeTk_522_, v_id_510_, v_ltTk_524_, v_n_516_, v_a_503_, v_a_504_);
return v___x_531_;
}
}
else
{
lean_object* v___x_532_; 
lean_dec(v___x_526_);
v___x_532_ = l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg(v_sizeTk_522_, v_id_510_, v_ltTk_524_, v_n_516_, v_a_503_, v_a_504_);
return v___x_532_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSizeLt___boxed(lean_object* v_x_533_, lean_object* v_a_534_, lean_object* v_a_535_){
_start:
{
lean_object* v_res_536_; 
v_res_536_ = l_Lean_Fmt_fmtGrindSizeLt(v_x_533_, v_a_534_, v_a_535_);
lean_dec_ref(v_a_534_);
return v_res_536_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1(){
_start:
{
lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_543_ = l_Lean_Fmt_fmtAttribute;
v___x_544_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSizeLt___closed__1));
v___x_545_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___closed__1));
v___x_546_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSizeLt___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_543_, v___x_544_, v___x_545_, v___x_546_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___boxed(lean_object* v_a_549_){
_start:
{
lean_object* v_res_550_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1();
v_res_550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_550_, 0, _res.v0);
}
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDepthLt(lean_object* v_x_558_, lean_object* v_a_559_, lean_object* v_a_560_){
_start:
{
lean_object* v___x_561_; uint8_t v___x_562_; 
v___x_561_ = ((lean_object*)(l_Lean_Fmt_fmtGrindDepthLt___closed__1));
lean_inc(v_x_558_);
v___x_562_ = l_Lean_Syntax_isOfKind(v_x_558_, v___x_561_);
if (v___x_562_ == 0)
{
lean_object* v___x_563_; lean_object* v___x_564_; 
lean_dec(v_x_558_);
v___x_563_ = l_Lean_Fmt_Error_partialFormatter;
v___x_564_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_564_, 0, v___x_563_);
lean_ctor_set(v___x_564_, 1, v_a_560_);
return v___x_564_;
}
else
{
lean_object* v___x_565_; lean_object* v_id_566_; lean_object* v___x_567_; uint8_t v___x_568_; 
v___x_565_ = lean_unsigned_to_nat(1u);
v_id_566_ = l_Lean_Syntax_getArg(v_x_558_, v___x_565_);
v___x_567_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__7));
lean_inc(v_id_566_);
v___x_568_ = l_Lean_Syntax_isOfKind(v_id_566_, v___x_567_);
if (v___x_568_ == 0)
{
lean_object* v___x_569_; lean_object* v___x_570_; 
lean_dec(v_id_566_);
lean_dec(v_x_558_);
v___x_569_ = l_Lean_Fmt_Error_partialFormatter;
v___x_570_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
lean_ctor_set(v___x_570_, 1, v_a_560_);
return v___x_570_;
}
else
{
lean_object* v___x_571_; lean_object* v_n_572_; lean_object* v___x_573_; uint8_t v___x_574_; 
v___x_571_ = lean_unsigned_to_nat(3u);
v_n_572_ = l_Lean_Syntax_getArg(v_x_558_, v___x_571_);
v___x_573_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSizeLt___closed__3));
lean_inc(v_n_572_);
v___x_574_ = l_Lean_Syntax_isOfKind(v_n_572_, v___x_573_);
if (v___x_574_ == 0)
{
lean_object* v___x_575_; lean_object* v___x_576_; 
lean_dec(v_n_572_);
lean_dec(v_id_566_);
lean_dec(v_x_558_);
v___x_575_ = l_Lean_Fmt_Error_partialFormatter;
v___x_576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_576_, 0, v___x_575_);
lean_ctor_set(v___x_576_, 1, v_a_560_);
return v___x_576_;
}
else
{
lean_object* v___x_577_; lean_object* v_depthTk_578_; lean_object* v___x_579_; lean_object* v_ltTk_580_; lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_577_ = lean_unsigned_to_nat(0u);
v_depthTk_578_ = l_Lean_Syntax_getArg(v_x_558_, v___x_577_);
v___x_579_ = lean_unsigned_to_nat(2u);
v_ltTk_580_ = l_Lean_Syntax_getArg(v_x_558_, v___x_579_);
v___x_581_ = lean_unsigned_to_nat(4u);
v___x_582_ = l_Lean_Syntax_getArg(v_x_558_, v___x_581_);
lean_dec(v_x_558_);
v___x_583_ = l_Lean_Syntax_isNone(v___x_582_);
if (v___x_583_ == 0)
{
uint8_t v___x_584_; 
v___x_584_ = l_Lean_Syntax_matchesNull(v___x_582_, v___x_565_);
if (v___x_584_ == 0)
{
lean_object* v___x_585_; lean_object* v___x_586_; 
lean_dec(v_ltTk_580_);
lean_dec(v_depthTk_578_);
lean_dec(v_n_572_);
lean_dec(v_id_566_);
v___x_585_ = l_Lean_Fmt_Error_partialFormatter;
v___x_586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_586_, 0, v___x_585_);
lean_ctor_set(v___x_586_, 1, v_a_560_);
return v___x_586_;
}
else
{
lean_object* v___x_587_; 
v___x_587_ = l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg(v_depthTk_578_, v_id_566_, v_ltTk_580_, v_n_572_, v_a_559_, v_a_560_);
return v___x_587_;
}
}
else
{
lean_object* v___x_588_; 
lean_dec(v___x_582_);
v___x_588_ = l_Lean_Fmt_fmtGrindIdentLtCnstr___redArg(v_depthTk_578_, v_id_566_, v_ltTk_580_, v_n_572_, v_a_559_, v_a_560_);
return v___x_588_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDepthLt___boxed(lean_object* v_x_589_, lean_object* v_a_590_, lean_object* v_a_591_){
_start:
{
lean_object* v_res_592_; 
v_res_592_ = l_Lean_Fmt_fmtGrindDepthLt(v_x_589_, v_a_590_, v_a_591_);
lean_dec_ref(v_a_590_);
return v_res_592_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1(){
_start:
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_599_ = l_Lean_Fmt_fmtAttribute;
v___x_600_ = ((lean_object*)(l_Lean_Fmt_fmtGrindDepthLt___closed__1));
v___x_601_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___closed__1));
v___x_602_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindDepthLt___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_599_, v___x_600_, v___x_601_, v___x_602_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___boxed(lean_object* v_a_605_){
_start:
{
lean_object* v_res_606_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1();
v_res_606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_606_, 0, _res.v0);
}
return v_res_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindGenLt(lean_object* v_x_614_, lean_object* v_a_615_, lean_object* v_a_616_){
_start:
{
lean_object* v___x_617_; uint8_t v___x_618_; 
v___x_617_ = ((lean_object*)(l_Lean_Fmt_fmtGrindGenLt___closed__1));
lean_inc(v_x_614_);
v___x_618_ = l_Lean_Syntax_isOfKind(v_x_614_, v___x_617_);
if (v___x_618_ == 0)
{
lean_object* v___x_619_; lean_object* v___x_620_; 
lean_dec(v_x_614_);
v___x_619_ = l_Lean_Fmt_Error_partialFormatter;
v___x_620_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_620_, 0, v___x_619_);
lean_ctor_set(v___x_620_, 1, v_a_616_);
return v___x_620_;
}
else
{
lean_object* v___x_621_; lean_object* v_n_622_; lean_object* v___x_623_; uint8_t v___x_624_; 
v___x_621_ = lean_unsigned_to_nat(2u);
v_n_622_ = l_Lean_Syntax_getArg(v_x_614_, v___x_621_);
v___x_623_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSizeLt___closed__3));
lean_inc(v_n_622_);
v___x_624_ = l_Lean_Syntax_isOfKind(v_n_622_, v___x_623_);
if (v___x_624_ == 0)
{
lean_object* v___x_625_; lean_object* v___x_626_; 
lean_dec(v_n_622_);
lean_dec(v_x_614_);
v___x_625_ = l_Lean_Fmt_Error_partialFormatter;
v___x_626_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_626_, 0, v___x_625_);
lean_ctor_set(v___x_626_, 1, v_a_616_);
return v___x_626_;
}
else
{
lean_object* v___x_627_; lean_object* v_genTk_628_; lean_object* v___x_629_; lean_object* v_ltTk_630_; lean_object* v___x_631_; lean_object* v___x_632_; uint8_t v___x_633_; 
v___x_627_ = lean_unsigned_to_nat(0u);
v_genTk_628_ = l_Lean_Syntax_getArg(v_x_614_, v___x_627_);
v___x_629_ = lean_unsigned_to_nat(1u);
v_ltTk_630_ = l_Lean_Syntax_getArg(v_x_614_, v___x_629_);
v___x_631_ = lean_unsigned_to_nat(3u);
v___x_632_ = l_Lean_Syntax_getArg(v_x_614_, v___x_631_);
lean_dec(v_x_614_);
v___x_633_ = l_Lean_Syntax_isNone(v___x_632_);
if (v___x_633_ == 0)
{
uint8_t v___x_634_; 
v___x_634_ = l_Lean_Syntax_matchesNull(v___x_632_, v___x_629_);
if (v___x_634_ == 0)
{
lean_object* v___x_635_; lean_object* v___x_636_; 
lean_dec(v_ltTk_630_);
lean_dec(v_genTk_628_);
lean_dec(v_n_622_);
v___x_635_ = l_Lean_Fmt_Error_partialFormatter;
v___x_636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
lean_ctor_set(v___x_636_, 1, v_a_616_);
return v___x_636_;
}
else
{
lean_object* v___x_637_; 
v___x_637_ = l_Lean_Fmt_fmtGrindLtCnstr___redArg(v_genTk_628_, v_ltTk_630_, v_n_622_, v_a_615_, v_a_616_);
return v___x_637_;
}
}
else
{
lean_object* v___x_638_; 
lean_dec(v___x_632_);
v___x_638_ = l_Lean_Fmt_fmtGrindLtCnstr___redArg(v_genTk_628_, v_ltTk_630_, v_n_622_, v_a_615_, v_a_616_);
return v___x_638_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindGenLt___boxed(lean_object* v_x_639_, lean_object* v_a_640_, lean_object* v_a_641_){
_start:
{
lean_object* v_res_642_; 
v_res_642_ = l_Lean_Fmt_fmtGrindGenLt(v_x_639_, v_a_640_, v_a_641_);
lean_dec_ref(v_a_640_);
return v_res_642_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1(){
_start:
{
lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_649_ = l_Lean_Fmt_fmtAttribute;
v___x_650_ = ((lean_object*)(l_Lean_Fmt_fmtGrindGenLt___closed__1));
v___x_651_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___closed__1));
v___x_652_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindGenLt___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_649_, v___x_650_, v___x_651_, v___x_652_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___boxed(lean_object* v_a_655_){
_start:
{
lean_object* v_res_656_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1();
v_res_656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_656_, 0, _res.v0);
}
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindMaxInsts(lean_object* v_x_664_, lean_object* v_a_665_, lean_object* v_a_666_){
_start:
{
lean_object* v___x_667_; uint8_t v___x_668_; 
v___x_667_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMaxInsts___closed__1));
lean_inc(v_x_664_);
v___x_668_ = l_Lean_Syntax_isOfKind(v_x_664_, v___x_667_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; lean_object* v___x_670_; 
lean_dec(v_x_664_);
v___x_669_ = l_Lean_Fmt_Error_partialFormatter;
v___x_670_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_670_, 0, v___x_669_);
lean_ctor_set(v___x_670_, 1, v_a_666_);
return v___x_670_;
}
else
{
lean_object* v___x_671_; lean_object* v_n_672_; lean_object* v___x_673_; uint8_t v___x_674_; 
v___x_671_ = lean_unsigned_to_nat(2u);
v_n_672_ = l_Lean_Syntax_getArg(v_x_664_, v___x_671_);
v___x_673_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSizeLt___closed__3));
lean_inc(v_n_672_);
v___x_674_ = l_Lean_Syntax_isOfKind(v_n_672_, v___x_673_);
if (v___x_674_ == 0)
{
lean_object* v___x_675_; lean_object* v___x_676_; 
lean_dec(v_n_672_);
lean_dec(v_x_664_);
v___x_675_ = l_Lean_Fmt_Error_partialFormatter;
v___x_676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_676_, 0, v___x_675_);
lean_ctor_set(v___x_676_, 1, v_a_666_);
return v___x_676_;
}
else
{
lean_object* v___x_677_; lean_object* v_maxInstsTk_678_; lean_object* v___x_679_; lean_object* v_ltTk_680_; lean_object* v___x_681_; lean_object* v___x_682_; uint8_t v___x_683_; 
v___x_677_ = lean_unsigned_to_nat(0u);
v_maxInstsTk_678_ = l_Lean_Syntax_getArg(v_x_664_, v___x_677_);
v___x_679_ = lean_unsigned_to_nat(1u);
v_ltTk_680_ = l_Lean_Syntax_getArg(v_x_664_, v___x_679_);
v___x_681_ = lean_unsigned_to_nat(3u);
v___x_682_ = l_Lean_Syntax_getArg(v_x_664_, v___x_681_);
lean_dec(v_x_664_);
v___x_683_ = l_Lean_Syntax_isNone(v___x_682_);
if (v___x_683_ == 0)
{
uint8_t v___x_684_; 
v___x_684_ = l_Lean_Syntax_matchesNull(v___x_682_, v___x_679_);
if (v___x_684_ == 0)
{
lean_object* v___x_685_; lean_object* v___x_686_; 
lean_dec(v_ltTk_680_);
lean_dec(v_maxInstsTk_678_);
lean_dec(v_n_672_);
v___x_685_ = l_Lean_Fmt_Error_partialFormatter;
v___x_686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_686_, 0, v___x_685_);
lean_ctor_set(v___x_686_, 1, v_a_666_);
return v___x_686_;
}
else
{
lean_object* v___x_687_; 
v___x_687_ = l_Lean_Fmt_fmtGrindLtCnstr___redArg(v_maxInstsTk_678_, v_ltTk_680_, v_n_672_, v_a_665_, v_a_666_);
return v___x_687_;
}
}
else
{
lean_object* v___x_688_; 
lean_dec(v___x_682_);
v___x_688_ = l_Lean_Fmt_fmtGrindLtCnstr___redArg(v_maxInstsTk_678_, v_ltTk_680_, v_n_672_, v_a_665_, v_a_666_);
return v___x_688_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindMaxInsts___boxed(lean_object* v_x_689_, lean_object* v_a_690_, lean_object* v_a_691_){
_start:
{
lean_object* v_res_692_; 
v_res_692_ = l_Lean_Fmt_fmtGrindMaxInsts(v_x_689_, v_a_690_, v_a_691_);
lean_dec_ref(v_a_690_);
return v_res_692_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1(){
_start:
{
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_699_ = l_Lean_Fmt_fmtAttribute;
v___x_700_ = ((lean_object*)(l_Lean_Fmt_fmtGrindMaxInsts___closed__1));
v___x_701_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___closed__1));
v___x_702_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindMaxInsts___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_699_, v___x_700_, v___x_701_, v___x_702_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___boxed(lean_object* v_a_705_){
_start:
{
lean_object* v_res_706_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1();
v_res_706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_706_, 0, _res.v0);
}
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindGuard(lean_object* v_x_714_, lean_object* v_a_715_, lean_object* v_a_716_){
_start:
{
lean_object* v___x_717_; uint8_t v___x_718_; 
v___x_717_ = ((lean_object*)(l_Lean_Fmt_fmtGrindGuard___closed__1));
lean_inc(v_x_714_);
v___x_718_ = l_Lean_Syntax_isOfKind(v_x_714_, v___x_717_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; lean_object* v___x_720_; 
lean_dec(v_x_714_);
v___x_719_ = l_Lean_Fmt_Error_partialFormatter;
v___x_720_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_720_, 0, v___x_719_);
lean_ctor_set(v___x_720_, 1, v_a_716_);
return v___x_720_;
}
else
{
lean_object* v___x_721_; lean_object* v_guardTk_722_; lean_object* v___x_723_; lean_object* v_t_724_; lean_object* v___x_725_; lean_object* v___x_726_; uint8_t v___x_727_; 
v___x_721_ = lean_unsigned_to_nat(0u);
v_guardTk_722_ = l_Lean_Syntax_getArg(v_x_714_, v___x_721_);
v___x_723_ = lean_unsigned_to_nat(1u);
v_t_724_ = l_Lean_Syntax_getArg(v_x_714_, v___x_723_);
v___x_725_ = lean_unsigned_to_nat(2u);
v___x_726_ = l_Lean_Syntax_getArg(v_x_714_, v___x_725_);
lean_dec(v_x_714_);
v___x_727_ = l_Lean_Syntax_isNone(v___x_726_);
if (v___x_727_ == 0)
{
uint8_t v___x_728_; 
v___x_728_ = l_Lean_Syntax_matchesNull(v___x_726_, v___x_723_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; lean_object* v___x_730_; 
lean_dec(v_t_724_);
lean_dec(v_guardTk_722_);
v___x_729_ = l_Lean_Fmt_Error_partialFormatter;
v___x_730_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_730_, 0, v___x_729_);
lean_ctor_set(v___x_730_, 1, v_a_716_);
return v___x_730_;
}
else
{
lean_object* v___x_731_; 
v___x_731_ = l_Lean_Fmt_fmtGrindTermCnstr___redArg(v_guardTk_722_, v_t_724_, v_a_715_, v_a_716_);
return v___x_731_;
}
}
else
{
lean_object* v___x_732_; 
lean_dec(v___x_726_);
v___x_732_ = l_Lean_Fmt_fmtGrindTermCnstr___redArg(v_guardTk_722_, v_t_724_, v_a_715_, v_a_716_);
return v___x_732_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindGuard___boxed(lean_object* v_x_733_, lean_object* v_a_734_, lean_object* v_a_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l_Lean_Fmt_fmtGrindGuard(v_x_733_, v_a_734_, v_a_735_);
lean_dec_ref(v_a_734_);
return v_res_736_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1(){
_start:
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
v___x_743_ = l_Lean_Fmt_fmtAttribute;
v___x_744_ = ((lean_object*)(l_Lean_Fmt_fmtGrindGuard___closed__1));
v___x_745_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___closed__1));
v___x_746_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindGuard___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_743_, v___x_744_, v___x_745_, v___x_746_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___boxed(lean_object* v_a_749_){
_start:
{
lean_object* v_res_750_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1();
v_res_750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_750_, 0, _res.v0);
}
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCheck(lean_object* v_x_758_, lean_object* v_a_759_, lean_object* v_a_760_){
_start:
{
lean_object* v___x_761_; uint8_t v___x_762_; 
v___x_761_ = ((lean_object*)(l_Lean_Fmt_fmtGrindCheck___closed__1));
lean_inc(v_x_758_);
v___x_762_ = l_Lean_Syntax_isOfKind(v_x_758_, v___x_761_);
if (v___x_762_ == 0)
{
lean_object* v___x_763_; lean_object* v___x_764_; 
lean_dec(v_x_758_);
v___x_763_ = l_Lean_Fmt_Error_partialFormatter;
v___x_764_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_764_, 0, v___x_763_);
lean_ctor_set(v___x_764_, 1, v_a_760_);
return v___x_764_;
}
else
{
lean_object* v___x_765_; lean_object* v_checkTk_766_; lean_object* v___x_767_; lean_object* v_t_768_; lean_object* v___x_769_; lean_object* v___x_770_; uint8_t v___x_771_; 
v___x_765_ = lean_unsigned_to_nat(0u);
v_checkTk_766_ = l_Lean_Syntax_getArg(v_x_758_, v___x_765_);
v___x_767_ = lean_unsigned_to_nat(1u);
v_t_768_ = l_Lean_Syntax_getArg(v_x_758_, v___x_767_);
v___x_769_ = lean_unsigned_to_nat(2u);
v___x_770_ = l_Lean_Syntax_getArg(v_x_758_, v___x_769_);
lean_dec(v_x_758_);
v___x_771_ = l_Lean_Syntax_isNone(v___x_770_);
if (v___x_771_ == 0)
{
uint8_t v___x_772_; 
v___x_772_ = l_Lean_Syntax_matchesNull(v___x_770_, v___x_767_);
if (v___x_772_ == 0)
{
lean_object* v___x_773_; lean_object* v___x_774_; 
lean_dec(v_t_768_);
lean_dec(v_checkTk_766_);
v___x_773_ = l_Lean_Fmt_Error_partialFormatter;
v___x_774_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
lean_ctor_set(v___x_774_, 1, v_a_760_);
return v___x_774_;
}
else
{
lean_object* v___x_775_; 
v___x_775_ = l_Lean_Fmt_fmtGrindTermCnstr___redArg(v_checkTk_766_, v_t_768_, v_a_759_, v_a_760_);
return v___x_775_;
}
}
else
{
lean_object* v___x_776_; 
lean_dec(v___x_770_);
v___x_776_ = l_Lean_Fmt_fmtGrindTermCnstr___redArg(v_checkTk_766_, v_t_768_, v_a_759_, v_a_760_);
return v___x_776_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCheck___boxed(lean_object* v_x_777_, lean_object* v_a_778_, lean_object* v_a_779_){
_start:
{
lean_object* v_res_780_; 
v_res_780_ = l_Lean_Fmt_fmtGrindCheck(v_x_777_, v_a_778_, v_a_779_);
lean_dec_ref(v_a_778_);
return v_res_780_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1(){
_start:
{
lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; 
v___x_787_ = l_Lean_Fmt_fmtAttribute;
v___x_788_ = ((lean_object*)(l_Lean_Fmt_fmtGrindCheck___closed__1));
v___x_789_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___closed__1));
v___x_790_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindCheck___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_787_, v___x_788_, v___x_789_, v___x_790_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___boxed(lean_object* v_a_793_){
_start:
{
lean_object* v_res_794_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1();
v_res_794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_794_, 0, _res.v0);
}
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotDefEq(lean_object* v_x_802_, lean_object* v_a_803_, lean_object* v_a_804_){
_start:
{
lean_object* v___x_805_; uint8_t v___x_806_; 
v___x_805_ = ((lean_object*)(l_Lean_Fmt_fmtGrindNotDefEq___closed__1));
lean_inc(v_x_802_);
v___x_806_ = l_Lean_Syntax_isOfKind(v_x_802_, v___x_805_);
if (v___x_806_ == 0)
{
lean_object* v___x_807_; lean_object* v___x_808_; 
lean_dec(v_x_802_);
v___x_807_ = l_Lean_Fmt_Error_partialFormatter;
v___x_808_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_808_, 0, v___x_807_);
lean_ctor_set(v___x_808_, 1, v_a_804_);
return v___x_808_;
}
else
{
lean_object* v___x_809_; lean_object* v_id_810_; lean_object* v___x_811_; uint8_t v___x_812_; 
v___x_809_ = lean_unsigned_to_nat(0u);
v_id_810_ = l_Lean_Syntax_getArg(v_x_802_, v___x_809_);
v___x_811_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__7));
lean_inc(v_id_810_);
v___x_812_ = l_Lean_Syntax_isOfKind(v_id_810_, v___x_811_);
if (v___x_812_ == 0)
{
lean_object* v___x_813_; lean_object* v___x_814_; 
lean_dec(v_id_810_);
lean_dec(v_x_802_);
v___x_813_ = l_Lean_Fmt_Error_partialFormatter;
v___x_814_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_814_, 0, v___x_813_);
lean_ctor_set(v___x_814_, 1, v_a_804_);
return v___x_814_;
}
else
{
lean_object* v___x_815_; lean_object* v_eqTk_816_; lean_object* v___x_817_; lean_object* v_t_818_; lean_object* v___x_819_; lean_object* v___x_820_; uint8_t v___x_821_; 
v___x_815_ = lean_unsigned_to_nat(1u);
v_eqTk_816_ = l_Lean_Syntax_getArg(v_x_802_, v___x_815_);
v___x_817_ = lean_unsigned_to_nat(2u);
v_t_818_ = l_Lean_Syntax_getArg(v_x_802_, v___x_817_);
v___x_819_ = lean_unsigned_to_nat(3u);
v___x_820_ = l_Lean_Syntax_getArg(v_x_802_, v___x_819_);
lean_dec(v_x_802_);
v___x_821_ = l_Lean_Syntax_isNone(v___x_820_);
if (v___x_821_ == 0)
{
uint8_t v___x_822_; 
v___x_822_ = l_Lean_Syntax_matchesNull(v___x_820_, v___x_815_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; lean_object* v___x_824_; 
lean_dec(v_t_818_);
lean_dec(v_eqTk_816_);
lean_dec(v_id_810_);
v___x_823_ = l_Lean_Fmt_Error_partialFormatter;
v___x_824_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
lean_ctor_set(v___x_824_, 1, v_a_804_);
return v___x_824_;
}
else
{
lean_object* v___x_825_; 
v___x_825_ = l_Lean_Fmt_fmtGrindEqCnstr___redArg(v_id_810_, v_eqTk_816_, v_t_818_, v_a_803_, v_a_804_);
return v___x_825_;
}
}
else
{
lean_object* v___x_826_; 
lean_dec(v___x_820_);
v___x_826_ = l_Lean_Fmt_fmtGrindEqCnstr___redArg(v_id_810_, v_eqTk_816_, v_t_818_, v_a_803_, v_a_804_);
return v___x_826_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNotDefEq___boxed(lean_object* v_x_827_, lean_object* v_a_828_, lean_object* v_a_829_){
_start:
{
lean_object* v_res_830_; 
v_res_830_ = l_Lean_Fmt_fmtGrindNotDefEq(v_x_827_, v_a_828_, v_a_829_);
lean_dec_ref(v_a_828_);
return v_res_830_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1(){
_start:
{
lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_837_ = l_Lean_Fmt_fmtAttribute;
v___x_838_ = ((lean_object*)(l_Lean_Fmt_fmtGrindNotDefEq___closed__1));
v___x_839_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___closed__1));
v___x_840_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindNotDefEq___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_837_, v___x_838_, v___x_839_, v___x_840_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___boxed(lean_object* v_a_843_){
_start:
{
lean_object* v_res_844_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1();
v_res_844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_844_, 0, _res.v0);
}
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDefEq(lean_object* v_x_852_, lean_object* v_a_853_, lean_object* v_a_854_){
_start:
{
lean_object* v___x_855_; uint8_t v___x_856_; 
v___x_855_ = ((lean_object*)(l_Lean_Fmt_fmtGrindDefEq___closed__1));
lean_inc(v_x_852_);
v___x_856_ = l_Lean_Syntax_isOfKind(v_x_852_, v___x_855_);
if (v___x_856_ == 0)
{
lean_object* v___x_857_; lean_object* v___x_858_; 
lean_dec(v_x_852_);
v___x_857_ = l_Lean_Fmt_Error_partialFormatter;
v___x_858_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_858_, 0, v___x_857_);
lean_ctor_set(v___x_858_, 1, v_a_854_);
return v___x_858_;
}
else
{
lean_object* v___x_859_; lean_object* v_id_860_; lean_object* v___x_861_; uint8_t v___x_862_; 
v___x_859_ = lean_unsigned_to_nat(0u);
v_id_860_ = l_Lean_Syntax_getArg(v_x_852_, v___x_859_);
v___x_861_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__7));
lean_inc(v_id_860_);
v___x_862_ = l_Lean_Syntax_isOfKind(v_id_860_, v___x_861_);
if (v___x_862_ == 0)
{
lean_object* v___x_863_; lean_object* v___x_864_; 
lean_dec(v_id_860_);
lean_dec(v_x_852_);
v___x_863_ = l_Lean_Fmt_Error_partialFormatter;
v___x_864_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
lean_ctor_set(v___x_864_, 1, v_a_854_);
return v___x_864_;
}
else
{
lean_object* v___x_865_; lean_object* v_eqTk_866_; lean_object* v___x_867_; lean_object* v_t_868_; lean_object* v___x_869_; lean_object* v___x_870_; uint8_t v___x_871_; 
v___x_865_ = lean_unsigned_to_nat(1u);
v_eqTk_866_ = l_Lean_Syntax_getArg(v_x_852_, v___x_865_);
v___x_867_ = lean_unsigned_to_nat(2u);
v_t_868_ = l_Lean_Syntax_getArg(v_x_852_, v___x_867_);
v___x_869_ = lean_unsigned_to_nat(3u);
v___x_870_ = l_Lean_Syntax_getArg(v_x_852_, v___x_869_);
lean_dec(v_x_852_);
v___x_871_ = l_Lean_Syntax_isNone(v___x_870_);
if (v___x_871_ == 0)
{
uint8_t v___x_872_; 
v___x_872_ = l_Lean_Syntax_matchesNull(v___x_870_, v___x_865_);
if (v___x_872_ == 0)
{
lean_object* v___x_873_; lean_object* v___x_874_; 
lean_dec(v_t_868_);
lean_dec(v_eqTk_866_);
lean_dec(v_id_860_);
v___x_873_ = l_Lean_Fmt_Error_partialFormatter;
v___x_874_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_874_, 0, v___x_873_);
lean_ctor_set(v___x_874_, 1, v_a_854_);
return v___x_874_;
}
else
{
lean_object* v___x_875_; 
v___x_875_ = l_Lean_Fmt_fmtGrindEqCnstr___redArg(v_id_860_, v_eqTk_866_, v_t_868_, v_a_853_, v_a_854_);
return v___x_875_;
}
}
else
{
lean_object* v___x_876_; 
lean_dec(v___x_870_);
v___x_876_ = l_Lean_Fmt_fmtGrindEqCnstr___redArg(v_id_860_, v_eqTk_866_, v_t_868_, v_a_853_, v_a_854_);
return v___x_876_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDefEq___boxed(lean_object* v_x_877_, lean_object* v_a_878_, lean_object* v_a_879_){
_start:
{
lean_object* v_res_880_; 
v_res_880_ = l_Lean_Fmt_fmtGrindDefEq(v_x_877_, v_a_878_, v_a_879_);
lean_dec_ref(v_a_878_);
return v_res_880_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1(){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
v___x_887_ = l_Lean_Fmt_fmtAttribute;
v___x_888_ = ((lean_object*)(l_Lean_Fmt_fmtGrindDefEq___closed__1));
v___x_889_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___closed__1));
v___x_890_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindDefEq___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_887_, v___x_888_, v___x_889_, v___x_890_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___boxed(lean_object* v_a_893_){
_start:
{
lean_object* v_res_894_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1();
v_res_894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_894_, 0, _res.v0);
}
return v_res_894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPattern(lean_object* v_x_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
lean_object* v___x_920_; uint8_t v___x_921_; 
v___x_920_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPattern___closed__1));
lean_inc(v_x_917_);
v___x_921_ = l_Lean_Syntax_isOfKind(v_x_917_, v___x_920_);
if (v___x_921_ == 0)
{
lean_object* v___x_922_; lean_object* v___x_923_; 
lean_dec(v_x_917_);
v___x_922_ = l_Lean_Fmt_Error_partialFormatter;
v___x_923_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_922_);
lean_ctor_set(v___x_923_, 1, v_a_919_);
return v___x_923_;
}
else
{
lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; uint8_t v___x_927_; lean_object* v___y_929_; lean_object* v___y_930_; lean_object* v___y_931_; lean_object* v___y_932_; lean_object* v___y_933_; lean_object* v___y_934_; lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v___y_937_; lean_object* v___y_938_; lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v___y_988_; lean_object* v___y_989_; lean_object* v___y_990_; lean_object* v___y_991_; lean_object* v___y_992_; lean_object* v___y_993_; lean_object* v___y_994_; lean_object* v___y_995_; lean_object* v___y_996_; lean_object* v___y_997_; lean_object* v___y_998_; lean_object* v___y_999_; 
v___x_924_ = lean_unsigned_to_nat(0u);
v___x_925_ = l_Lean_Syntax_getArg(v_x_917_, v___x_924_);
v___x_926_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPattern___closed__4));
lean_inc(v___x_925_);
v___x_927_ = l_Lean_Syntax_isOfKind(v___x_925_, v___x_926_);
if (v___x_927_ == 0)
{
lean_object* v___x_1028_; lean_object* v___x_1029_; 
lean_dec(v___x_925_);
lean_dec(v_x_917_);
v___x_1028_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1029_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1028_);
lean_ctor_set(v___x_1029_, 1, v_a_919_);
return v___x_1029_;
}
else
{
lean_object* v___x_1030_; lean_object* v_grindPatternTk_1031_; lean_object* v___y_1033_; lean_object* v___y_1034_; lean_object* v___y_1035_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1039_; lean_object* v_whereTk_x3f_1040_; lean_object* v_cnstrs_x3f_1041_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v_lbTk_x3f_1065_; lean_object* v_patName_x3f_1066_; lean_object* v_rbTk_x3f_1067_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___x_1097_; lean_object* v___x_1098_; uint8_t v___x_1099_; 
v___x_1030_ = lean_unsigned_to_nat(1u);
v_grindPatternTk_1031_ = l_Lean_Syntax_getArg(v_x_917_, v___x_1030_);
v___x_1097_ = lean_unsigned_to_nat(2u);
v___x_1098_ = l_Lean_Syntax_getArg(v_x_917_, v___x_1097_);
v___x_1099_ = l_Lean_Syntax_isNone(v___x_1098_);
if (v___x_1099_ == 0)
{
lean_object* v___x_1100_; uint8_t v___x_1101_; 
v___x_1100_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_1098_);
v___x_1101_ = l_Lean_Syntax_matchesNull(v___x_1098_, v___x_1100_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1102_; lean_object* v___x_1103_; 
lean_dec(v___x_1098_);
lean_dec(v_grindPatternTk_1031_);
lean_dec(v___x_925_);
lean_dec(v_x_917_);
v___x_1102_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1103_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1103_, 0, v___x_1102_);
lean_ctor_set(v___x_1103_, 1, v_a_919_);
return v___x_1103_;
}
else
{
lean_object* v_patName_x3f_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v_patName_x3f_1104_ = l_Lean_Syntax_getArg(v___x_1098_, v___x_1030_);
v___x_1105_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__7));
lean_inc(v_patName_x3f_1104_);
v___x_1106_ = l_Lean_Syntax_isOfKind(v_patName_x3f_1104_, v___x_1105_);
if (v___x_1106_ == 0)
{
lean_object* v___x_1107_; lean_object* v___x_1108_; 
lean_dec(v_patName_x3f_1104_);
lean_dec(v___x_1098_);
lean_dec(v_grindPatternTk_1031_);
lean_dec(v___x_925_);
lean_dec(v_x_917_);
v___x_1107_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1107_);
lean_ctor_set(v___x_1108_, 1, v_a_919_);
return v___x_1108_;
}
else
{
lean_object* v_lbTk_x3f_1109_; lean_object* v_rbTk_x3f_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v_lbTk_x3f_1109_ = l_Lean_Syntax_getArg(v___x_1098_, v___x_924_);
v_rbTk_x3f_1110_ = l_Lean_Syntax_getArg(v___x_1098_, v___x_1097_);
lean_dec(v___x_1098_);
v___x_1111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1111_, 0, v_lbTk_x3f_1109_);
v___x_1112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1112_, 0, v_patName_x3f_1104_);
v___x_1113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1113_, 0, v_rbTk_x3f_1110_);
v_lbTk_x3f_1065_ = v___x_1111_;
v_patName_x3f_1066_ = v___x_1112_;
v_rbTk_x3f_1067_ = v___x_1113_;
v___y_1068_ = v_a_918_;
v___y_1069_ = v_a_919_;
goto v___jp_1064_;
}
}
}
else
{
lean_object* v___x_1114_; 
lean_dec(v___x_1098_);
v___x_1114_ = lean_box(0);
v_lbTk_x3f_1065_ = v___x_1114_;
v_patName_x3f_1066_ = v___x_1114_;
v_rbTk_x3f_1067_ = v___x_1114_;
v___y_1068_ = v_a_918_;
v___y_1069_ = v_a_919_;
goto v___jp_1064_;
}
v___jp_1032_:
{
lean_object* v___x_1044_; 
v___x_1044_ = l_Lean_Fmt_fmt(v___x_925_, v___y_1042_, v___y_1043_);
if (lean_ptr_tag(v___x_1044_) == 0)
{
lean_object* v_a_1045_; lean_object* v_a_1046_; lean_object* v___x_1047_; 
v_a_1045_ = lean_ctor_get(v___x_1044_, 0);
lean_inc(v_a_1045_);
v_a_1046_ = lean_ctor_get(v___x_1044_, 1);
lean_inc(v_a_1046_);
lean_dec_ref_known(v___x_1044_, 2);
v___x_1047_ = l_Lean_Fmt_fmt(v_grindPatternTk_1031_, v___y_1042_, v_a_1046_);
if (lean_ptr_tag(v___x_1047_) == 0)
{
lean_object* v_a_1048_; lean_object* v_a_1049_; lean_object* v___x_1050_; 
v_a_1048_ = lean_ctor_get(v___x_1047_, 0);
lean_inc(v_a_1048_);
v_a_1049_ = lean_ctor_get(v___x_1047_, 1);
lean_inc(v_a_1049_);
lean_dec_ref_known(v___x_1047_, 2);
v___x_1050_ = l_Lean_Fmt_fmt_x3f(v___y_1035_, v___y_1042_, v_a_1049_);
if (lean_ptr_tag(v___x_1050_) == 0)
{
lean_object* v_a_1051_; lean_object* v_a_1052_; lean_object* v___x_1053_; lean_object* v_patterns_1054_; 
v_a_1051_ = lean_ctor_get(v___x_1050_, 0);
lean_inc(v_a_1051_);
v_a_1052_ = lean_ctor_get(v___x_1050_, 1);
lean_inc(v_a_1052_);
lean_dec_ref_known(v___x_1050_, 2);
v___x_1053_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPattern___closed__6));
v_patterns_1054_ = l_Lean_Syntax_getArgs(v___y_1038_);
lean_dec(v___y_1038_);
if (!lean_is_scalar(v___y_1039_))
{
lean_object* v_val_1056_; lean_object* v___x_1058_; uint8_t v_isShared_1059_; uint8_t v_isSharedCheck_1063_; 
v_val_1056_ = lean_ctor_get(v___y_1039_, 0);
v_isSharedCheck_1063_ = !lean_is_exclusive(v___y_1039_);
if (v_isSharedCheck_1063_ == 0)
{
v___x_1058_ = v___y_1039_;
v_isShared_1059_ = v_isSharedCheck_1063_;
goto v_resetjp_1057_;
}
else
{
lean_inc(v_val_1056_);
lean_dec(v___y_1039_);
v___x_1058_ = lean_box(0);
v_isShared_1059_ = v_isSharedCheck_1063_;
goto v_resetjp_1057_;
}
v_resetjp_1057_:
{
lean_object* v___x_1061_; 
if (v_isShared_1059_ == 0)
{
v___x_1061_ = v___x_1058_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v_val_1056_);
v___x_1061_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
v___y_986_ = v___y_1033_;
v___y_987_ = v_a_1045_;
v___y_988_ = v_whereTk_x3f_1040_;
v___y_989_ = v_a_1052_;
v___y_990_ = v_a_1051_;
v___y_991_ = v___x_1053_;
v___y_992_ = v___y_1037_;
v___y_993_ = v___y_1036_;
v___y_994_ = v_patterns_1054_;
v___y_995_ = v_cnstrs_x3f_1041_;
v___y_996_ = v_a_1048_;
v___y_997_ = v___y_1042_;
v___y_998_ = v___y_1034_;
v___y_999_ = v___x_1061_;
goto v___jp_985_;
}
}
}
else
{
lean_object* v___x_1055_; 
v___x_1055_ = lean_box(0);
v___y_986_ = v___y_1033_;
v___y_987_ = v_a_1045_;
v___y_988_ = v_whereTk_x3f_1040_;
v___y_989_ = v_a_1052_;
v___y_990_ = v_a_1051_;
v___y_991_ = v___x_1053_;
v___y_992_ = v___y_1037_;
v___y_993_ = v___y_1036_;
v___y_994_ = v_patterns_1054_;
v___y_995_ = v_cnstrs_x3f_1041_;
v___y_996_ = v_a_1048_;
v___y_997_ = v___y_1042_;
v___y_998_ = v___y_1034_;
v___y_999_ = v___x_1055_;
goto v___jp_985_;
}
}
else
{
lean_dec(v_a_1048_);
lean_dec(v_a_1045_);
lean_dec(v_cnstrs_x3f_1041_);
lean_dec(v_whereTk_x3f_1040_);
lean_dec(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec(v___y_1034_);
return v___x_1050_;
}
}
else
{
lean_dec(v_a_1045_);
lean_dec(v_cnstrs_x3f_1041_);
lean_dec(v_whereTk_x3f_1040_);
lean_dec(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec(v___y_1035_);
lean_dec(v___y_1034_);
return v___x_1047_;
}
}
else
{
lean_dec(v_cnstrs_x3f_1041_);
lean_dec(v_whereTk_x3f_1040_);
lean_dec(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec(v___y_1035_);
lean_dec(v___y_1034_);
lean_dec(v_grindPatternTk_1031_);
return v___x_1044_;
}
}
v___jp_1064_:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; uint8_t v___x_1073_; 
v___x_1070_ = lean_unsigned_to_nat(3u);
v___x_1071_ = l_Lean_Syntax_getArg(v_x_917_, v___x_1070_);
v___x_1072_ = ((lean_object*)(l_Lean_Fmt_fmtGrindIsValue___closed__7));
lean_inc(v___x_1071_);
v___x_1073_ = l_Lean_Syntax_isOfKind(v___x_1071_, v___x_1072_);
if (v___x_1073_ == 0)
{
lean_object* v___x_1074_; lean_object* v___x_1075_; 
lean_dec(v___x_1071_);
lean_dec(v_rbTk_x3f_1067_);
lean_dec(v_patName_x3f_1066_);
lean_dec(v_lbTk_x3f_1065_);
lean_dec(v_grindPatternTk_1031_);
lean_dec(v___x_925_);
lean_dec(v_x_917_);
v___x_1074_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1075_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1074_);
lean_ctor_set(v___x_1075_, 1, v___y_1069_);
return v___x_1075_;
}
else
{
lean_object* v___x_1076_; lean_object* v_arrowTk_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; uint8_t v___x_1082_; 
v___x_1076_ = lean_unsigned_to_nat(4u);
v_arrowTk_1077_ = l_Lean_Syntax_getArg(v_x_917_, v___x_1076_);
v___x_1078_ = lean_unsigned_to_nat(5u);
v___x_1079_ = l_Lean_Syntax_getArg(v_x_917_, v___x_1078_);
v___x_1080_ = lean_unsigned_to_nat(6u);
v___x_1081_ = l_Lean_Syntax_getArg(v_x_917_, v___x_1080_);
lean_dec(v_x_917_);
v___x_1082_ = l_Lean_Syntax_isNone(v___x_1081_);
if (v___x_1082_ == 0)
{
uint8_t v___x_1083_; 
lean_inc(v___x_1081_);
v___x_1083_ = l_Lean_Syntax_matchesNull(v___x_1081_, v___x_1030_);
if (v___x_1083_ == 0)
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
lean_dec(v___x_1081_);
lean_dec(v___x_1079_);
lean_dec(v_arrowTk_1077_);
lean_dec(v___x_1071_);
lean_dec(v_rbTk_x3f_1067_);
lean_dec(v_patName_x3f_1066_);
lean_dec(v_lbTk_x3f_1065_);
lean_dec(v_grindPatternTk_1031_);
lean_dec(v___x_925_);
v___x_1084_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1085_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1085_, 0, v___x_1084_);
lean_ctor_set(v___x_1085_, 1, v___y_1069_);
return v___x_1085_;
}
else
{
lean_object* v___x_1086_; lean_object* v___x_1087_; uint8_t v___x_1088_; 
v___x_1086_ = l_Lean_Syntax_getArg(v___x_1081_, v___x_924_);
lean_dec(v___x_1081_);
v___x_1087_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPattern___closed__8));
lean_inc(v___x_1086_);
v___x_1088_ = l_Lean_Syntax_isOfKind(v___x_1086_, v___x_1087_);
if (v___x_1088_ == 0)
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
lean_dec(v___x_1086_);
lean_dec(v___x_1079_);
lean_dec(v_arrowTk_1077_);
lean_dec(v___x_1071_);
lean_dec(v_rbTk_x3f_1067_);
lean_dec(v_patName_x3f_1066_);
lean_dec(v_lbTk_x3f_1065_);
lean_dec(v_grindPatternTk_1031_);
lean_dec(v___x_925_);
v___x_1089_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1090_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1090_, 0, v___x_1089_);
lean_ctor_set(v___x_1090_, 1, v___y_1069_);
return v___x_1090_;
}
else
{
lean_object* v_whereTk_x3f_1091_; lean_object* v___x_1092_; lean_object* v_cnstrs_x3f_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; 
v_whereTk_x3f_1091_ = l_Lean_Syntax_getArg(v___x_1086_, v___x_924_);
v___x_1092_ = l_Lean_Syntax_getArg(v___x_1086_, v___x_1030_);
lean_dec(v___x_1086_);
v_cnstrs_x3f_1093_ = l_Lean_Syntax_getArgs(v___x_1092_);
lean_dec(v___x_1092_);
v___x_1094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1094_, 0, v_whereTk_x3f_1091_);
v___x_1095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1095_, 0, v_cnstrs_x3f_1093_);
v___y_1033_ = v___x_1070_;
v___y_1034_ = v___x_1071_;
v___y_1035_ = v_lbTk_x3f_1065_;
v___y_1036_ = v_arrowTk_1077_;
v___y_1037_ = v_rbTk_x3f_1067_;
v___y_1038_ = v___x_1079_;
v___y_1039_ = v_patName_x3f_1066_;
v_whereTk_x3f_1040_ = v___x_1094_;
v_cnstrs_x3f_1041_ = v___x_1095_;
v___y_1042_ = v___y_1068_;
v___y_1043_ = v___y_1069_;
goto v___jp_1032_;
}
}
}
else
{
lean_object* v___x_1096_; 
lean_dec(v___x_1081_);
v___x_1096_ = lean_box(0);
v___y_1033_ = v___x_1070_;
v___y_1034_ = v___x_1071_;
v___y_1035_ = v_lbTk_x3f_1065_;
v___y_1036_ = v_arrowTk_1077_;
v___y_1037_ = v_rbTk_x3f_1067_;
v___y_1038_ = v___x_1079_;
v___y_1039_ = v_patName_x3f_1066_;
v_whereTk_x3f_1040_ = v___x_1096_;
v_cnstrs_x3f_1041_ = v___x_1096_;
v___y_1042_ = v___y_1068_;
v___y_1043_ = v___y_1069_;
goto v___jp_1032_;
}
}
}
}
v___jp_928_:
{
lean_object* v___x_943_; 
v___x_943_ = l_Lean_Fmt_fmtArray___redArg(v___y_942_, v___y_940_, v___y_936_);
if (lean_ptr_tag(v___x_943_) == 0)
{
lean_object* v_a_944_; lean_object* v_a_945_; lean_object* v___x_946_; 
v_a_944_ = lean_ctor_get(v___x_943_, 0);
lean_inc(v_a_944_);
v_a_945_ = lean_ctor_get(v___x_943_, 1);
lean_inc(v_a_945_);
lean_dec_ref_known(v___x_943_, 2);
v___x_946_ = l_Lean_Fmt_fmt(v___y_941_, v___y_940_, v_a_945_);
if (lean_ptr_tag(v___x_946_) == 0)
{
lean_object* v_a_947_; lean_object* v_a_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_975_; 
v_a_947_ = lean_ctor_get(v___x_946_, 0);
v_a_948_ = lean_ctor_get(v___x_946_, 1);
v_isSharedCheck_975_ = !lean_is_exclusive(v___x_946_);
if (v_isSharedCheck_975_ == 0)
{
v___x_950_ = v___x_946_;
v_isShared_951_ = v_isSharedCheck_975_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_a_948_);
lean_inc(v_a_947_);
lean_dec(v___x_946_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_975_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; uint8_t v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_973_; 
v___x_952_ = lean_unsigned_to_nat(2u);
v___x_953_ = lean_mk_empty_array_with_capacity(v___x_952_);
v___x_954_ = lean_array_push(v___x_953_, v___y_931_);
v___x_955_ = lean_array_push(v___x_954_, v___y_938_);
v___x_956_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_955_);
lean_dec_ref(v___x_955_);
v___x_957_ = 0;
v___x_958_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_958_, 0, v___x_957_);
lean_ctor_set_uint8(v___x_958_, 1, v___x_927_);
v___x_959_ = l_Lean_Fmt_Layouts_bracketed(v___y_933_, v___y_939_, v___y_932_, v___x_958_);
v___x_960_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_960_, 0, v___x_956_);
lean_ctor_set_uint8(v___x_960_, sizeof(void*)*1, v___x_927_);
v___x_961_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_961_, 0, v___x_959_);
lean_ctor_set_uint8(v___x_961_, sizeof(void*)*1, v___x_927_);
v___x_962_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_962_, 0, v_a_947_);
lean_ctor_set_uint8(v___x_962_, sizeof(void*)*1, v___x_927_);
v___x_963_ = lean_mk_empty_array_with_capacity(v___y_929_);
v___x_964_ = lean_array_push(v___x_963_, v___x_960_);
v___x_965_ = lean_array_push(v___x_964_, v___x_961_);
v___x_966_ = lean_array_push(v___x_965_, v___x_962_);
v___x_967_ = l_Lean_Fmt_Layouts_blocks(v___x_966_, v___x_927_);
lean_dec_ref(v___x_966_);
lean_inc_ref(v___y_934_);
v___x_968_ = l_Lean_Fmt_Layouts_sepFill(v___y_934_, v___y_930_);
lean_dec_ref(v___y_930_);
v___x_969_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_967_, v___y_935_, v___x_968_, v___x_957_);
v___x_970_ = l_Lean_Fmt_Layouts_lines(v_a_944_);
lean_dec(v_a_944_);
v___x_971_ = l_Lean_Fmt_Layouts_whereDeclaration(v___x_969_, v___y_937_, v___x_970_);
if (v_isShared_951_ == 0)
{
lean_ctor_set(v___x_950_, 0, v___x_971_);
v___x_973_ = v___x_950_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_974_; 
v_reuseFailAlloc_974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_974_, 0, v___x_971_);
lean_ctor_set(v_reuseFailAlloc_974_, 1, v_a_948_);
v___x_973_ = v_reuseFailAlloc_974_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
return v___x_973_;
}
}
}
else
{
lean_dec(v_a_944_);
lean_dec_ref(v___y_939_);
lean_dec_ref(v___y_938_);
lean_dec_ref(v___y_937_);
lean_dec_ref(v___y_935_);
lean_dec_ref(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec_ref(v___y_931_);
lean_dec_ref(v___y_930_);
return v___x_946_;
}
}
else
{
lean_object* v_a_976_; lean_object* v_a_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_984_; 
lean_dec(v___y_941_);
lean_dec_ref(v___y_939_);
lean_dec_ref(v___y_938_);
lean_dec_ref(v___y_937_);
lean_dec_ref(v___y_935_);
lean_dec_ref(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec_ref(v___y_931_);
lean_dec_ref(v___y_930_);
v_a_976_ = lean_ctor_get(v___x_943_, 0);
v_a_977_ = lean_ctor_get(v___x_943_, 1);
v_isSharedCheck_984_ = !lean_is_exclusive(v___x_943_);
if (v_isSharedCheck_984_ == 0)
{
v___x_979_ = v___x_943_;
v_isShared_980_ = v_isSharedCheck_984_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_a_977_);
lean_inc(v_a_976_);
lean_dec(v___x_943_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_984_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v___x_982_; 
if (v_isShared_980_ == 0)
{
v___x_982_ = v___x_979_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_983_; 
v_reuseFailAlloc_983_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_983_, 0, v_a_976_);
lean_ctor_set(v_reuseFailAlloc_983_, 1, v_a_977_);
v___x_982_ = v_reuseFailAlloc_983_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
return v___x_982_;
}
}
}
}
v___jp_985_:
{
lean_object* v___x_1000_; 
v___x_1000_ = l_Lean_Fmt_fmt_x3f(v___y_999_, v___y_997_, v___y_989_);
if (lean_ptr_tag(v___x_1000_) == 0)
{
lean_object* v_a_1001_; lean_object* v_a_1002_; lean_object* v___x_1003_; 
v_a_1001_ = lean_ctor_get(v___x_1000_, 0);
lean_inc(v_a_1001_);
v_a_1002_ = lean_ctor_get(v___x_1000_, 1);
lean_inc(v_a_1002_);
lean_dec_ref_known(v___x_1000_, 2);
v___x_1003_ = l_Lean_Fmt_fmt_x3f(v___y_992_, v___y_997_, v_a_1002_);
if (lean_ptr_tag(v___x_1003_) == 0)
{
lean_object* v_a_1004_; lean_object* v_a_1005_; lean_object* v___x_1006_; 
v_a_1004_ = lean_ctor_get(v___x_1003_, 0);
lean_inc(v_a_1004_);
v_a_1005_ = lean_ctor_get(v___x_1003_, 1);
lean_inc(v_a_1005_);
lean_dec_ref_known(v___x_1003_, 2);
v___x_1006_ = l_Lean_Fmt_fmt(v___y_993_, v___y_997_, v_a_1005_);
if (lean_ptr_tag(v___x_1006_) == 0)
{
lean_object* v_a_1007_; lean_object* v_a_1008_; lean_object* v___x_1009_; 
v_a_1007_ = lean_ctor_get(v___x_1006_, 0);
lean_inc(v_a_1007_);
v_a_1008_ = lean_ctor_get(v___x_1006_, 1);
lean_inc(v_a_1008_);
lean_dec_ref_known(v___x_1006_, 2);
v___x_1009_ = l_Lean_Fmt_fmtTSepArray___redArg(v___y_994_, v___y_997_, v_a_1008_);
if (lean_ptr_tag(v___x_1009_) == 0)
{
lean_object* v_a_1010_; lean_object* v_a_1011_; lean_object* v___x_1012_; 
v_a_1010_ = lean_ctor_get(v___x_1009_, 0);
lean_inc(v_a_1010_);
v_a_1011_ = lean_ctor_get(v___x_1009_, 1);
lean_inc(v_a_1011_);
lean_dec_ref_known(v___x_1009_, 2);
v___x_1012_ = l_Lean_Fmt_fmt_x3f(v___y_988_, v___y_997_, v_a_1011_);
if (lean_ptr_tag(v___x_1012_) == 0)
{
if (!lean_is_scalar(v___y_995_))
{
lean_object* v_a_1016_; lean_object* v_a_1017_; lean_object* v_val_1018_; 
v_a_1016_ = lean_ctor_get(v___x_1012_, 0);
lean_inc(v_a_1016_);
v_a_1017_ = lean_ctor_get(v___x_1012_, 1);
lean_inc(v_a_1017_);
lean_dec_ref_known(v___x_1012_, 2);
v_val_1018_ = lean_ctor_get(v___y_995_, 0);
lean_inc(v_val_1018_);
lean_dec_ref_known(v___y_995_, 1);
v___y_929_ = v___y_986_;
v___y_930_ = v_a_1010_;
v___y_931_ = v___y_987_;
v___y_932_ = v_a_1004_;
v___y_933_ = v___y_990_;
v___y_934_ = v___y_991_;
v___y_935_ = v_a_1007_;
v___y_936_ = v_a_1017_;
v___y_937_ = v_a_1016_;
v___y_938_ = v___y_996_;
v___y_939_ = v_a_1001_;
v___y_940_ = v___y_997_;
v___y_941_ = v___y_998_;
v___y_942_ = v_val_1018_;
goto v___jp_928_;
}
else
{
lean_object* v_a_1013_; lean_object* v_a_1014_; lean_object* v___x_1015_; 
v_a_1013_ = lean_ctor_get(v___x_1012_, 0);
lean_inc(v_a_1013_);
v_a_1014_ = lean_ctor_get(v___x_1012_, 1);
lean_inc(v_a_1014_);
lean_dec_ref_known(v___x_1012_, 2);
v___x_1015_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPattern___closed__5));
v___y_929_ = v___y_986_;
v___y_930_ = v_a_1010_;
v___y_931_ = v___y_987_;
v___y_932_ = v_a_1004_;
v___y_933_ = v___y_990_;
v___y_934_ = v___y_991_;
v___y_935_ = v_a_1007_;
v___y_936_ = v_a_1014_;
v___y_937_ = v_a_1013_;
v___y_938_ = v___y_996_;
v___y_939_ = v_a_1001_;
v___y_940_ = v___y_997_;
v___y_941_ = v___y_998_;
v___y_942_ = v___x_1015_;
goto v___jp_928_;
}
}
else
{
lean_dec(v_a_1010_);
lean_dec(v_a_1007_);
lean_dec(v_a_1004_);
lean_dec(v_a_1001_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_990_);
lean_dec_ref(v___y_987_);
return v___x_1012_;
}
}
else
{
lean_object* v_a_1019_; lean_object* v_a_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1027_; 
lean_dec(v_a_1007_);
lean_dec(v_a_1004_);
lean_dec(v_a_1001_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_990_);
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
v_a_1019_ = lean_ctor_get(v___x_1009_, 0);
v_a_1020_ = lean_ctor_get(v___x_1009_, 1);
v_isSharedCheck_1027_ = !lean_is_exclusive(v___x_1009_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1022_ = v___x_1009_;
v_isShared_1023_ = v_isSharedCheck_1027_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_a_1020_);
lean_inc(v_a_1019_);
lean_dec(v___x_1009_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1027_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v___x_1025_; 
if (v_isShared_1023_ == 0)
{
v___x_1025_ = v___x_1022_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v_a_1019_);
lean_ctor_set(v_reuseFailAlloc_1026_, 1, v_a_1020_);
v___x_1025_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
return v___x_1025_;
}
}
}
}
else
{
lean_dec(v_a_1004_);
lean_dec(v_a_1001_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
lean_dec_ref(v___y_990_);
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
return v___x_1006_;
}
}
else
{
lean_dec(v_a_1001_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
lean_dec(v___y_993_);
lean_dec_ref(v___y_990_);
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
return v___x_1003_;
}
}
else
{
lean_dec(v___y_998_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
lean_dec(v___y_993_);
lean_dec(v___y_992_);
lean_dec_ref(v___y_990_);
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
return v___x_1000_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindPattern___boxed(lean_object* v_x_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_){
_start:
{
lean_object* v_res_1118_; 
v_res_1118_ = l_Lean_Fmt_fmtGrindPattern(v_x_1115_, v_a_1116_, v_a_1117_);
lean_dec_ref(v_a_1116_);
return v_res_1118_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1(){
_start:
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___x_1125_ = l_Lean_Fmt_fmtAttribute;
v___x_1126_ = ((lean_object*)(l_Lean_Fmt_fmtGrindPattern___closed__1));
v___x_1127_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___closed__1));
v___x_1128_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindPattern___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1125_, v___x_1126_, v___x_1127_, v___x_1128_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___boxed(lean_object* v_a_1131_){
_start:
{
lean_object* v_res_1132_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1();
v_res_1132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1132_, 0, _res.v0);
}
return v_res_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInitGrindNorm(lean_object* v_x_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_){
_start:
{
lean_object* v___x_1142_; uint8_t v___x_1143_; 
v___x_1142_ = ((lean_object*)(l_Lean_Fmt_fmtInitGrindNorm___closed__1));
lean_inc(v_x_1139_);
v___x_1143_ = l_Lean_Syntax_isOfKind(v_x_1139_, v___x_1142_);
if (v___x_1143_ == 0)
{
lean_object* v___x_1144_; lean_object* v___x_1145_; 
lean_dec(v_x_1139_);
v___x_1144_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1144_);
lean_ctor_set(v___x_1145_, 1, v_a_1141_);
return v___x_1145_;
}
else
{
lean_object* v___x_1146_; lean_object* v_initGrindNormTk_1147_; lean_object* v___x_1148_; 
v___x_1146_ = lean_unsigned_to_nat(0u);
v_initGrindNormTk_1147_ = l_Lean_Syntax_getArg(v_x_1139_, v___x_1146_);
v___x_1148_ = l_Lean_Fmt_fmt(v_initGrindNormTk_1147_, v_a_1140_, v_a_1141_);
if (lean_ptr_tag(v___x_1148_) == 0)
{
lean_object* v_a_1149_; lean_object* v_a_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v_preTheorems_1153_; lean_object* v___x_1154_; 
v_a_1149_ = lean_ctor_get(v___x_1148_, 0);
lean_inc(v_a_1149_);
v_a_1150_ = lean_ctor_get(v___x_1148_, 1);
lean_inc(v_a_1150_);
lean_dec_ref_known(v___x_1148_, 2);
v___x_1151_ = lean_unsigned_to_nat(1u);
v___x_1152_ = l_Lean_Syntax_getArg(v_x_1139_, v___x_1151_);
v_preTheorems_1153_ = l_Lean_Syntax_getArgs(v___x_1152_);
lean_dec(v___x_1152_);
v___x_1154_ = l_Lean_Fmt_fmtArray___redArg(v_preTheorems_1153_, v_a_1140_, v_a_1150_);
if (lean_ptr_tag(v___x_1154_) == 0)
{
lean_object* v_a_1155_; lean_object* v_a_1156_; lean_object* v___x_1157_; lean_object* v_pipeTk_1158_; lean_object* v___x_1159_; 
v_a_1155_ = lean_ctor_get(v___x_1154_, 0);
lean_inc(v_a_1155_);
v_a_1156_ = lean_ctor_get(v___x_1154_, 1);
lean_inc(v_a_1156_);
lean_dec_ref_known(v___x_1154_, 2);
v___x_1157_ = lean_unsigned_to_nat(2u);
v_pipeTk_1158_ = l_Lean_Syntax_getArg(v_x_1139_, v___x_1157_);
v___x_1159_ = l_Lean_Fmt_fmt(v_pipeTk_1158_, v_a_1140_, v_a_1156_);
if (lean_ptr_tag(v___x_1159_) == 0)
{
lean_object* v_a_1160_; lean_object* v_a_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v_postTheorems_1164_; lean_object* v___x_1165_; 
v_a_1160_ = lean_ctor_get(v___x_1159_, 0);
lean_inc(v_a_1160_);
v_a_1161_ = lean_ctor_get(v___x_1159_, 1);
lean_inc(v_a_1161_);
lean_dec_ref_known(v___x_1159_, 2);
v___x_1162_ = lean_unsigned_to_nat(3u);
v___x_1163_ = l_Lean_Syntax_getArg(v_x_1139_, v___x_1162_);
lean_dec(v_x_1139_);
v_postTheorems_1164_ = l_Lean_Syntax_getArgs(v___x_1163_);
lean_dec(v___x_1163_);
v___x_1165_ = l_Lean_Fmt_fmtArray___redArg(v_postTheorems_1164_, v_a_1140_, v_a_1161_);
if (lean_ptr_tag(v___x_1165_) == 0)
{
lean_object* v_a_1166_; lean_object* v_a_1167_; lean_object* v___x_1169_; uint8_t v_isShared_1170_; uint8_t v_isSharedCheck_1182_; 
v_a_1166_ = lean_ctor_get(v___x_1165_, 0);
v_a_1167_ = lean_ctor_get(v___x_1165_, 1);
v_isSharedCheck_1182_ = !lean_is_exclusive(v___x_1165_);
if (v_isSharedCheck_1182_ == 0)
{
v___x_1169_ = v___x_1165_;
v_isShared_1170_ = v_isSharedCheck_1182_;
goto v_resetjp_1168_;
}
else
{
lean_inc(v_a_1167_);
lean_inc(v_a_1166_);
lean_dec(v___x_1165_);
v___x_1169_ = lean_box(0);
v_isShared_1170_ = v_isSharedCheck_1182_;
goto v_resetjp_1168_;
}
v_resetjp_1168_:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1180_; 
v___x_1171_ = lean_mk_empty_array_with_capacity(v___x_1151_);
lean_inc_ref(v___x_1171_);
v___x_1172_ = lean_array_push(v___x_1171_, v_a_1149_);
v___x_1173_ = l_Array_append___redArg(v___x_1172_, v_a_1155_);
lean_dec(v_a_1155_);
v___x_1174_ = lean_array_push(v___x_1171_, v_a_1160_);
v___x_1175_ = l_Array_append___redArg(v___x_1173_, v___x_1174_);
lean_dec_ref(v___x_1174_);
v___x_1176_ = l_Array_append___redArg(v___x_1175_, v_a_1166_);
lean_dec(v_a_1166_);
v___x_1177_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_1176_, v___x_1143_);
lean_dec_ref(v___x_1176_);
v___x_1178_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1177_);
if (v_isShared_1170_ == 0)
{
lean_ctor_set(v___x_1169_, 0, v___x_1178_);
v___x_1180_ = v___x_1169_;
goto v_reusejp_1179_;
}
else
{
lean_object* v_reuseFailAlloc_1181_; 
v_reuseFailAlloc_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1181_, 0, v___x_1178_);
lean_ctor_set(v_reuseFailAlloc_1181_, 1, v_a_1167_);
v___x_1180_ = v_reuseFailAlloc_1181_;
goto v_reusejp_1179_;
}
v_reusejp_1179_:
{
return v___x_1180_;
}
}
}
else
{
lean_object* v_a_1183_; lean_object* v_a_1184_; lean_object* v___x_1186_; uint8_t v_isShared_1187_; uint8_t v_isSharedCheck_1191_; 
lean_dec(v_a_1160_);
lean_dec(v_a_1155_);
lean_dec(v_a_1149_);
v_a_1183_ = lean_ctor_get(v___x_1165_, 0);
v_a_1184_ = lean_ctor_get(v___x_1165_, 1);
v_isSharedCheck_1191_ = !lean_is_exclusive(v___x_1165_);
if (v_isSharedCheck_1191_ == 0)
{
v___x_1186_ = v___x_1165_;
v_isShared_1187_ = v_isSharedCheck_1191_;
goto v_resetjp_1185_;
}
else
{
lean_inc(v_a_1184_);
lean_inc(v_a_1183_);
lean_dec(v___x_1165_);
v___x_1186_ = lean_box(0);
v_isShared_1187_ = v_isSharedCheck_1191_;
goto v_resetjp_1185_;
}
v_resetjp_1185_:
{
lean_object* v___x_1189_; 
if (v_isShared_1187_ == 0)
{
v___x_1189_ = v___x_1186_;
goto v_reusejp_1188_;
}
else
{
lean_object* v_reuseFailAlloc_1190_; 
v_reuseFailAlloc_1190_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1190_, 0, v_a_1183_);
lean_ctor_set(v_reuseFailAlloc_1190_, 1, v_a_1184_);
v___x_1189_ = v_reuseFailAlloc_1190_;
goto v_reusejp_1188_;
}
v_reusejp_1188_:
{
return v___x_1189_;
}
}
}
}
else
{
lean_dec(v_a_1155_);
lean_dec(v_a_1149_);
lean_dec(v_x_1139_);
return v___x_1159_;
}
}
else
{
lean_object* v_a_1192_; lean_object* v_a_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1200_; 
lean_dec(v_a_1149_);
lean_dec(v_x_1139_);
v_a_1192_ = lean_ctor_get(v___x_1154_, 0);
v_a_1193_ = lean_ctor_get(v___x_1154_, 1);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1154_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1195_ = v___x_1154_;
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_a_1193_);
lean_inc(v_a_1192_);
lean_dec(v___x_1154_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1198_; 
if (v_isShared_1196_ == 0)
{
v___x_1198_ = v___x_1195_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_a_1192_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v_a_1193_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
else
{
lean_dec(v_x_1139_);
return v___x_1148_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInitGrindNorm___boxed(lean_object* v_x_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_){
_start:
{
lean_object* v_res_1204_; 
v_res_1204_ = l_Lean_Fmt_fmtInitGrindNorm(v_x_1201_, v_a_1202_, v_a_1203_);
lean_dec_ref(v_a_1202_);
return v_res_1204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1(){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; 
v___x_1211_ = l_Lean_Fmt_fmtAttribute;
v___x_1212_ = ((lean_object*)(l_Lean_Fmt_fmtInitGrindNorm___closed__1));
v___x_1213_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___closed__1));
v___x_1214_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtInitGrindNorm___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1211_, v___x_1212_, v___x_1213_, v___x_1214_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___boxed(lean_object* v_a_1217_){
_start:
{
lean_object* v_res_1218_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1();
v_res_1218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1218_, 0, _res.v0);
}
return v_res_1218_;
}
}
lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsValue___regBuiltin_Lean_Fmt_fmtGrindIsValue__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsStrictValue___regBuiltin_Lean_Fmt_fmtGrindIsStrictValue__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotValue___regBuiltin_Lean_Fmt_fmtGrindNotValue__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotStrictValue___regBuiltin_Lean_Fmt_fmtGrindNotStrictValue__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindIsGround___regBuiltin_Lean_Fmt_fmtGrindIsGround__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindSizeLt___regBuiltin_Lean_Fmt_fmtGrindSizeLt__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDepthLt___regBuiltin_Lean_Fmt_fmtGrindDepthLt__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGenLt___regBuiltin_Lean_Fmt_fmtGrindGenLt__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindMaxInsts___regBuiltin_Lean_Fmt_fmtGrindMaxInsts__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindGuard___regBuiltin_Lean_Fmt_fmtGrindGuard__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindCheck___regBuiltin_Lean_Fmt_fmtGrindCheck__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindNotDefEq___regBuiltin_Lean_Fmt_fmtGrindNotDefEq__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindDefEq___regBuiltin_Lean_Fmt_fmtGrindDefEq__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtGrindPattern___regBuiltin_Lean_Fmt_fmtGrindPattern__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser_0__Lean_Fmt_fmtInitGrindNorm___regBuiltin_Lean_Fmt_fmtInitGrindNorm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Parser(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Meta_Tactic_Grind_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Parser(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Meta_Tactic_Grind_Parser(builtin);
}
#ifdef __cplusplus
}
#endif
