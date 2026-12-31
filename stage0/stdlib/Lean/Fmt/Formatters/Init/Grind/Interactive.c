// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Grind.Interactive
// Imports: public import Lean.Fmt.FmtM.Basic public import Lean.Fmt.Formatters.Init.Tactics meta import Init.Grind.Interactive meta import Init.Grind.Attr import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtSeq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_blocks(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_tacticOptConfigItems___redArg(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_hardNl;
lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Syntax_isIdent(lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_softSpacedAtomic(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_nl;
lean_object* l_Lean_Fmt_TaggedDoc_Component_withSepAfter(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_combine(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_maybeFlattened(lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_collection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtSimpLikeWithGenericConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArrayWith___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
lean_object* l_Lean_Fmt_Layouts_parens(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtRwLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_localSignature(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
extern lean_object* l_Lean_Fmt_infixFmtAttribute;
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtCaseDeclaration___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_parenthesizedSeq(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtNextLike___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Fmt_Layouts_letDecl(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_keywordSeparated(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_pseudoDedented(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_horizontalOrVertical(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_atomicInfixOperator(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindAnchor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtGrindAnchor___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtGrindAnchor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtGrindAnchor___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindAnchor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtGrindAnchor___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtGrindAnchor___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "anchor"};
static const lean_object* l_Lean_Fmt_fmtGrindAnchor___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindAnchor___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAnchor___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAnchor___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAnchor___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__3_value),LEAN_SCALAR_PTR_LITERAL(168, 155, 228, 98, 168, 72, 115, 174)}};
static const lean_object* l_Lean_Fmt_fmtGrindAnchor___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtGrindAnchor___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "hexnum"};
static const lean_object* l_Lean_Fmt_fmtGrindAnchor___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindAnchor___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__5_value),LEAN_SCALAR_PTR_LITERAL(152, 252, 51, 178, 203, 245, 189, 159)}};
static const lean_object* l_Lean_Fmt_fmtGrindAnchor___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAnchor(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAnchor___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtGrindAnchor"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(173, 202, 114, 247, 168, 156, 159, 6)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindLemma___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grindLemma"};
static const lean_object* l_Lean_Fmt_fmtGrindLemma___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemma___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemma___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemma___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemma___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 180, 24, 243, 113, 54, 79, 133)}};
static const lean_object* l_Lean_Fmt_fmtGrindLemma___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindLemma___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Fmt_fmtGrindLemma___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtGrindLemma___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindMod"};
static const lean_object* l_Lean_Fmt_fmtGrindLemma___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemma___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemma___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemma___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemma___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__3_value),LEAN_SCALAR_PTR_LITERAL(166, 252, 83, 80, 136, 168, 19, 119)}};
static const lean_object* l_Lean_Fmt_fmtGrindLemma___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGrindLemma___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLemma(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLemma___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindLemma"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(55, 209, 142, 113, 249, 20, 124, 122)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindLemmaMin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "grindLemmaMin"};
static const lean_object* l_Lean_Fmt_fmtGrindLemmaMin___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindLemmaMin___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemmaMin___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemmaMin___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLemmaMin___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemmaMin___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLemmaMin___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLemmaMin___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLemmaMin___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindLemmaMin___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 124, 255, 191, 121, 182, 88, 219)}};
static const lean_object* l_Lean_Fmt_fmtGrindLemmaMin___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindLemmaMin___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLemmaMin(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLemmaMin___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindLemmaMin"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 97, 153, 94, 87, 52, 209, 102)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindErase___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grindErase"};
static const lean_object* l_Lean_Fmt_fmtGrindErase___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindErase___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindErase___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindErase___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindErase___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindErase___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindErase___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindErase___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindErase___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindErase___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 172, 113, 174, 15, 5, 26, 121)}};
static const lean_object* l_Lean_Fmt_fmtGrindErase___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindErase___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindErase___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtGrindErase___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindErase___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindErase___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindErase___closed__2_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtGrindErase___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindErase___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindErase(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindErase___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindErase"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(115, 135, 55, 144, 122, 132, 114, 108)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindParam(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindParam___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grindParam"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(16, 144, 208, 205, 52, 106, 220, 83)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindParam"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 209, 134, 178, 167, 181, 53, 86)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindThmNs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Fmt_fmtGrindThmNs___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtGrindThmNs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "thmNs"};
static const lean_object* l_Lean_Fmt_fmtGrindThmNs___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindThmNs___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindThmNs___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindThmNs___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindThmNs___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindThmNs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__2_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 18, 142, 106, 37, 179, 0, 161)}};
static const lean_object* l_Lean_Fmt_fmtGrindThmNs___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindThmNs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindThmNs___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindThmNs"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(57, 61, 15, 159, 232, 128, 145, 237)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindThm(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindThm___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "thm"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(235, 175, 92, 250, 215, 173, 92, 62)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtGrindThm"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(23, 189, 141, 229, 96, 182, 164, 166)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "grind_filter_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterIdent___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterIdent___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterIdent___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterIdent___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterIdent___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterIdent___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterIdent___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterIdent___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterIdent___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterIdent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterIdent___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterIdent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(42, 183, 54, 132, 193, 221, 83, 246)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterIdent___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterIdent___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterIdent(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterIdent___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindFilterIdent"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(60, 157, 94, 49, 252, 23, 45, 204)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenCmp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 1, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenCmp___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenCmp___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenCmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenCmp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterGenLt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "grind_filterGen<_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenLt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLt___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLt___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLt___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLt___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLt___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLt___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLt___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLt___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(86, 91, 104, 32, 61, 131, 243, 196)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenLt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLt___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindFilterGenLt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenLt___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLt___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLt___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenLt___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLt___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindFilterGenLt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(174, 196, 46, 16, 72, 39, 118, 93)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterGenEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "grind_filterGen=_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenEq___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenEq___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenEq___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenEq___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenEq___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenEq___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenEq___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenEq___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenEq___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenEq___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(46, 110, 208, 13, 150, 123, 60, 151)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenEq___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenEq___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenEq___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindFilterGenEq"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(228, 175, 238, 167, 64, 88, 201, 98)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterGenNe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "grind_filterGen!=_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenNe___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenNe___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenNe___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenNe___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenNe___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenNe___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenNe___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenNe___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenNe___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenNe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenNe___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenNe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(58, 149, 94, 94, 69, 234, 169, 170)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenNe___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenNe___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenNe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenNe___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindFilterGenNe"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 85, 120, 200, 11, 233, 255, 147)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterGenLe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 17, .m_data = "grind_filterGen≤_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenLe___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLe___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLe___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLe___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLe___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLe___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLe___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLe___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLe___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLe___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(160, 191, 11, 181, 243, 245, 215, 191)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenLe___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLe___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLe___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindFilterGenLe"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(200, 152, 159, 90, 150, 255, 83, 45)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "grind_filterGen<=_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__0_value),LEAN_SCALAR_PTR_LITERAL(126, 96, 49, 75, 137, 142, 109, 186)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLeAscii(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLeAscii___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtGrindFilterGenLeAscii"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 5, 231, 139, 22, 38, 99, 132)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterGenGt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "grind_filterGen>_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenGt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGt___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGt___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGt___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGt___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGt___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGt___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGt___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGt___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(139, 245, 163, 142, 72, 168, 216, 63)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenGt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGt___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindFilterGenGt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(55, 214, 229, 42, 118, 24, 65, 111)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterGenGe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 17, .m_data = "grind_filterGen≥_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenGe___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGe___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGe___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGe___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGe___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGe___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGe___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGe___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGe___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGe___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 138, 8, 224, 7, 211, 129, 34)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenGe___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGe___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGe___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindFilterGenGe"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 8, 124, 134, 244, 41, 245, 105)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "grind_filterGen>=_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__0_value),LEAN_SCALAR_PTR_LITERAL(197, 129, 153, 143, 173, 111, 170, 63)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGeAscii(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGeAscii___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtGrindFilterGenGeAscii"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 15, 67, 70, 179, 39, 185, 18)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "grind_filter(_)"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterParen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterParen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterParen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterParen___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterParen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterParen___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterParen___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterParen___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterParen___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 150, 229, 147, 17, 198, 129, 17)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterParen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindFilterParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 56, 41, 55, 233, 56, 70, 46)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterAnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "grind_filter_&&_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterAnd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterAnd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterAnd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterAnd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterAnd___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterAnd___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterAnd___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterAnd___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterAnd___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterAnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterAnd___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterAnd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 18, 222, 93, 166, 92, 88, 35)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterAnd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterAnd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterAnd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterAnd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtGrindFilterAnd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(77, 80, 223, 168, 91, 193, 161, 4)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterOr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "grind_filter_||_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterOr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterOr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterOr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterOr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterOr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterOr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterOr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterOr___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterOr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterOr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterOr___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterOr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(172, 127, 248, 101, 151, 207, 64, 193)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterOr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterOr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterOr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterOr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindFilterOr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(62, 2, 59, 33, 41, 20, 112, 139)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilterNot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "grind_filter!_"};
static const lean_object* l_Lean_Fmt_fmtGrindFilterNot___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterNot___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterNot___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterNot___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterNot___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterNot___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterNot___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterNot___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterNot___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilterNot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilterNot___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilterNot___closed__0_value),LEAN_SCALAR_PTR_LITERAL(191, 240, 71, 91, 236, 83, 171, 27)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilterNot___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilterNot___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterNot(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterNot___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtGrindFilterNot"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 88, 1, 154, 176, 126, 198, 95)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFilter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "grindFilter"};
static const lean_object* l_Lean_Fmt_fmtGrindFilter___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilter___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilter___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilter___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilter___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilter___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilter___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilter___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilter___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFilter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFilter___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFilter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(55, 133, 155, 61, 50, 240, 42, 169)}};
static const lean_object* l_Lean_Fmt_fmtGrindFilter___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFilter___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilter___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtGrindFilter"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 183, 157, 116, 1, 22, 239, 126)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindRefAnchor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grind_ref_"};
static const lean_object* l_Lean_Fmt_fmtGrindRefAnchor___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindRefAnchor___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefAnchor___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefAnchor___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefAnchor___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefAnchor___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefAnchor___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefAnchor___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefAnchor___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefAnchor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefAnchor___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindRefAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(236, 234, 46, 225, 9, 69, 165, 154)}};
static const lean_object* l_Lean_Fmt_fmtGrindRefAnchor___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindRefAnchor___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefAnchor(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefAnchor___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtGrindRefAnchor"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 116, 187, 200, 144, 1, 232, 139)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "grind_ref__/__"};
static const lean_object* l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(163, 78, 76, 1, 128, 192, 165, 233)}};
static const lean_object* l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefAnchordOrd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefAnchordOrd___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtGrindRefAnchordOrd"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 201, 80, 9, 10, 156, 195, 65)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindRefTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "grind_ref__1"};
static const lean_object* l_Lean_Fmt_fmtGrindRefTerm___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindRefTerm___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefTerm___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefTerm___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefTerm___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefTerm___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefTerm___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefTerm___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefTerm___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRefTerm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRefTerm___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindRefTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 215, 110, 75, 133, 130, 84, 131)}};
static const lean_object* l_Lean_Fmt_fmtGrindRefTerm___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindRefTerm___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefTerm(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefTerm___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGrindRefTerm"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(248, 64, 112, 168, 20, 40, 198, 208)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_fmtGrindStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_nested, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_fmtGrindStep___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindStep___closed__0_value;
static lean_once_cell_t l_Lean_Fmt_fmtGrindStep___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtGrindStep___closed__1;
static const lean_string_object l_Lean_Fmt_fmtGrindStep___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "grindStep"};
static const lean_object* l_Lean_Fmt_fmtGrindStep___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindStep___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindStep___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindStep___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindStep___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindStep___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindStep___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindStep___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindStep___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindStep___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindStep___closed__3_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindStep___closed__2_value),LEAN_SCALAR_PTR_LITERAL(197, 239, 5, 217, 230, 199, 187, 87)}};
static const lean_object* l_Lean_Fmt_fmtGrindStep___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindStep___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindStep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindStep___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtGrindStep"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 81, 29, 6, 89, 197, 200, 246)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSeq1Indented___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "grindSeq1Indented"};
static const lean_object* l_Lean_Fmt_fmtGrindSeq1Indented___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSeq1Indented___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeq1Indented___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeq1Indented___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeq1Indented___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeq1Indented___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeq1Indented___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeq1Indented___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeq1Indented___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeq1Indented___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeq1Indented___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindSeq1Indented___closed__0_value),LEAN_SCALAR_PTR_LITERAL(35, 114, 22, 139, 17, 175, 241, 184)}};
static const lean_object* l_Lean_Fmt_fmtGrindSeq1Indented___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSeq1Indented___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindSeq1Indented___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l_Lean_Fmt_fmtGrindSeq1Indented___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindSeq1Indented___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeq1Indented(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeq1Indented___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtGrindSeq1Indented"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 89, 60, 196, 23, 93, 54, 239)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSeqBracketed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "grindSeqBracketed"};
static const lean_object* l_Lean_Fmt_fmtGrindSeqBracketed___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSeqBracketed___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeqBracketed___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeqBracketed___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeqBracketed___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeqBracketed___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeqBracketed___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeqBracketed___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeqBracketed___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeqBracketed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeqBracketed___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindSeqBracketed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(218, 10, 37, 72, 63, 213, 137, 199)}};
static const lean_object* l_Lean_Fmt_fmtGrindSeqBracketed___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSeqBracketed___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeqBracketed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeqBracketed___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtGrindSeqBracketed"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(175, 182, 46, 148, 165, 145, 13, 33)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSeq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindSeq"};
static const lean_object* l_Lean_Fmt_fmtGrindSeq___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSeq___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeq___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeq___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeq___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeq___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeq___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeq___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeq___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeq___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindSeq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(158, 229, 98, 59, 247, 194, 34, 174)}};
static const lean_object* l_Lean_Fmt_fmtGrindSeq___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSeq___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeq___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtGrindSeq"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 232, 48, 107, 63, 0, 247, 39)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtGrindKeywordFilter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtGrindKeywordFilter___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindKeywordFilter___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindKeywordFilter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindKeywordFilter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindShowAsserted___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "showAsserted"};
static const lean_object* l_Lean_Fmt_fmtGrindShowAsserted___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowAsserted___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowAsserted___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowAsserted___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowAsserted___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowAsserted___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowAsserted___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowAsserted___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowAsserted___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowAsserted___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowAsserted___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindShowAsserted___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 9, 52, 210, 246, 83, 42, 129)}};
static const lean_object* l_Lean_Fmt_fmtGrindShowAsserted___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowAsserted___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowAsserted(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowAsserted___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtGrindShowAsserted"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 7, 184, 211, 25, 233, 115, 69)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindShowTrue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "showTrue"};
static const lean_object* l_Lean_Fmt_fmtGrindShowTrue___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowTrue___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowTrue___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowTrue___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowTrue___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowTrue___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowTrue___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowTrue___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowTrue___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowTrue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowTrue___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindShowTrue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(138, 221, 230, 107, 62, 158, 128, 182)}};
static const lean_object* l_Lean_Fmt_fmtGrindShowTrue___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowTrue___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowTrue(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowTrue___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindShowTrue"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 128, 118, 221, 113, 63, 222, 112)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindShowFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "showFalse"};
static const lean_object* l_Lean_Fmt_fmtGrindShowFalse___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowFalse___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowFalse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowFalse___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowFalse___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowFalse___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowFalse___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowFalse___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowFalse___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowFalse___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindShowFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 23, 10, 157, 249, 80, 147, 23)}};
static const lean_object* l_Lean_Fmt_fmtGrindShowFalse___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowFalse___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowFalse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowFalse___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtGrindShowFalse"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 235, 192, 182, 11, 222, 113, 169)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindShowEqcs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "showEqcs"};
static const lean_object* l_Lean_Fmt_fmtGrindShowEqcs___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowEqcs___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowEqcs___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowEqcs___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowEqcs___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowEqcs___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowEqcs___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowEqcs___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowEqcs___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowEqcs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowEqcs___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindShowEqcs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 148, 3, 250, 60, 240, 18, 216)}};
static const lean_object* l_Lean_Fmt_fmtGrindShowEqcs___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowEqcs___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowEqcs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowEqcs___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindShowEqcs"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(129, 74, 80, 37, 190, 153, 111, 83)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindShowCases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "showCases"};
static const lean_object* l_Lean_Fmt_fmtGrindShowCases___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowCases___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowCases___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowCases___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowCases___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowCases___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowCases___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowCases___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowCases___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowCases___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowCases___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindShowCases___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 129, 48, 5, 176, 175, 163, 129)}};
static const lean_object* l_Lean_Fmt_fmtGrindShowCases___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowCases___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowCases(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowCases___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtGrindShowCases"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(222, 234, 169, 239, 223, 213, 65, 72)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindShowState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "showState"};
static const lean_object* l_Lean_Fmt_fmtGrindShowState___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowState___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowState___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowState___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowState___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowState___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowState___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowState___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowState___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowState___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowState___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindShowState___closed__0_value),LEAN_SCALAR_PTR_LITERAL(200, 80, 82, 248, 223, 67, 174, 140)}};
static const lean_object* l_Lean_Fmt_fmtGrindShowState___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowState___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowState(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowState___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtGrindShowState"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 80, 216, 113, 136, 198, 224, 189)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindCasesTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "casesTrace"};
static const lean_object* l_Lean_Fmt_fmtGrindCasesTrace___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindCasesTrace___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindCasesTrace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCasesTrace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCasesTrace___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCasesTrace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCasesTrace___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCasesTrace___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCasesTrace___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCasesTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCasesTrace___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindCasesTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 50, 184, 173, 128, 245, 159, 246)}};
static const lean_object* l_Lean_Fmt_fmtGrindCasesTrace___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindCasesTrace___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCasesTrace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCasesTrace___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtGrindCasesTrace"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(44, 116, 148, 24, 99, 107, 176, 70)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindShowTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "showTerm"};
static const lean_object* l_Lean_Fmt_fmtGrindShowTerm___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowTerm___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowTerm___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowTerm___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowTerm___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowTerm___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowTerm___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowTerm___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowTerm___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindShowTerm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindShowTerm___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindShowTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(215, 150, 74, 14, 71, 142, 109, 156)}};
static const lean_object* l_Lean_Fmt_fmtGrindShowTerm___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindShowTerm___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowTerm(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowTerm___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindShowTerm"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(100, 67, 80, 76, 90, 73, 172, 250)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindTacticCases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "cases"};
static const lean_object* l_Lean_Fmt_fmtGrindTacticCases___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindTacticCases___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindTacticCases___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTacticCases___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTacticCases___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTacticCases___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTacticCases___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTacticCases___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTacticCases___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTacticCases___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTacticCases___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindTacticCases___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 233, 158, 17, 45, 135, 214, 137)}};
static const lean_object* l_Lean_Fmt_fmtGrindTacticCases___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindTacticCases___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTacticCases(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTacticCases___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindTacticCases"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(238, 116, 212, 160, 37, 58, 164, 216)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindWithAnnotateState(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindWithAnnotateState___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "withAnnotateState"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 242, 153, 188, 185, 49, 129, 186)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "fmtGrindWithAnnotateState"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(145, 187, 73, 103, 16, 95, 107, 7)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFail___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "fail"};
static const lean_object* l_Lean_Fmt_fmtGrindFail___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFail___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFail___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFail___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFail___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFail___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFail___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFail___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFail___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFail___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFail___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFail___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 42, 125, 152, 218, 230, 194, 180)}};
static const lean_object* l_Lean_Fmt_fmtGrindFail___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFail___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindFail___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Fmt_fmtGrindFail___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindFail___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFail___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindFail___closed__2_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Fmt_fmtGrindFail___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindFail___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFail(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFail___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtGrindFail"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(220, 7, 79, 114, 59, 36, 200, 145)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindRenameI___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "renameI"};
static const lean_object* l_Lean_Fmt_fmtGrindRenameI___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindRenameI___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindRenameI___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRenameI___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRenameI___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRenameI___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRenameI___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRenameI___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRenameI___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRenameI___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRenameI___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindRenameI___closed__0_value),LEAN_SCALAR_PTR_LITERAL(46, 25, 204, 129, 223, 148, 21, 212)}};
static const lean_object* l_Lean_Fmt_fmtGrindRenameI___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindRenameI___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRenameI(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRenameI___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGrindRenameI"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(240, 63, 62, 14, 147, 154, 151, 181)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindApply___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "symApply"};
static const lean_object* l_Lean_Fmt_fmtGrindApply___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindApply___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindApply___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindApply___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindApply___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindApply___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindApply___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindApply___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindApply___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindApply___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindApply___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindApply___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 244, 96, 104, 113, 83, 151, 74)}};
static const lean_object* l_Lean_Fmt_fmtGrindApply___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindApply___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindApply(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindApply___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindApply"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 221, 116, 230, 38, 223, 87, 251)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindInternalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "symInternalize"};
static const lean_object* l_Lean_Fmt_fmtGrindInternalize___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindInternalize___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindInternalize___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindInternalize___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindInternalize___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindInternalize___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindInternalize___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindInternalize___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindInternalize___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindInternalize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindInternalize___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindInternalize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 99, 88, 106, 108, 255, 121, 14)}};
static const lean_object* l_Lean_Fmt_fmtGrindInternalize___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindInternalize___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindInternalize(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindInternalize___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindInternalize"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(38, 115, 31, 138, 92, 42, 46, 23)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindExact___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "grindExact_"};
static const lean_object* l_Lean_Fmt_fmtGrindExact___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindExact___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindExact___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindExact___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindExact___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindExact___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindExact___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindExact___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindExact___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindExact___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindExact___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindExact___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 67, 233, 5, 161, 243, 203, 153)}};
static const lean_object* l_Lean_Fmt_fmtGrindExact___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindExact___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindExact(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindExact___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindExact"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 33, 70, 22, 67, 3, 137, 235)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindInstantiate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "instantiate"};
static const lean_object* l_Lean_Fmt_fmtGrindInstantiate___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindInstantiate___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindInstantiate___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindInstantiate___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindInstantiate___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindInstantiate___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindInstantiate___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindInstantiate___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindInstantiate___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindInstantiate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindInstantiate___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindInstantiate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(22, 223, 197, 126, 28, 51, 106, 179)}};
static const lean_object* l_Lean_Fmt_fmtGrindInstantiate___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindInstantiate___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindInstantiate___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtGrindInstantiate___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindInstantiate___closed__2_value;
static const lean_array_object l_Lean_Fmt_fmtGrindInstantiate___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtGrindInstantiate___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindInstantiate___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindInstantiate(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindInstantiate___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindInstantiate"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(60, 231, 108, 82, 163, 173, 245, 54)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindUse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "use"};
static const lean_object* l_Lean_Fmt_fmtGrindUse___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindUse___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindUse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindUse___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindUse___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindUse___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindUse___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindUse___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindUse___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindUse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindUse___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindUse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 64, 35, 249, 247, 52, 171, 66)}};
static const lean_object* l_Lean_Fmt_fmtGrindUse___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindUse___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindUse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindUse___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtGrindUse"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(237, 22, 247, 46, 21, 79, 1, 79)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFinish___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "finish"};
static const lean_object* l_Lean_Fmt_fmtGrindFinish___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFinish___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFinish___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFinish___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFinish___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFinish___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFinish___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFinish___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFinish___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFinish___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFinish___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFinish___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 141, 128, 132, 58, 161, 38, 215)}};
static const lean_object* l_Lean_Fmt_fmtGrindFinish___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFinish___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFinish(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFinish___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtGrindFinish"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 187, 123, 86, 201, 13, 255, 110)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFinishTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "finishTrace"};
static const lean_object* l_Lean_Fmt_fmtGrindFinishTrace___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFinishTrace___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFinishTrace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFinishTrace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFinishTrace___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFinishTrace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFinishTrace___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFinishTrace___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFinishTrace___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFinishTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFinishTrace___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFinishTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(128, 104, 221, 59, 99, 114, 168, 144)}};
static const lean_object* l_Lean_Fmt_fmtGrindFinishTrace___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFinishTrace___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFinishTrace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFinishTrace___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindFinishTrace"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(115, 218, 171, 168, 191, 209, 101, 179)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "have"};
static const lean_object* l_Lean_Fmt_fmtGrindHave___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindHave___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHave___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHave___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHave___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHave___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 36, 229, 233, 71, 216, 202, 183)}};
static const lean_object* l_Lean_Fmt_fmtGrindHave___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindHave___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Fmt_fmtGrindHave___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtGrindHave___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letDecl"};
static const lean_object* l_Lean_Fmt_fmtGrindHave___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindHave___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHave___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHave___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHave___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__3_value),LEAN_SCALAR_PTR_LITERAL(61, 47, 121, 206, 37, 68, 134, 111)}};
static const lean_object* l_Lean_Fmt_fmtGrindHave___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGrindHave___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHave(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHave___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtGrindHave"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(20, 130, 195, 137, 194, 134, 3, 189)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindHaveSilent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "haveSilent"};
static const lean_object* l_Lean_Fmt_fmtGrindHaveSilent___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindHaveSilent___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindHaveSilent___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHaveSilent___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHaveSilent___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHaveSilent___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHaveSilent___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHaveSilent___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHaveSilent___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindHaveSilent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindHaveSilent___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindHaveSilent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(186, 40, 33, 99, 54, 221, 176, 65)}};
static const lean_object* l_Lean_Fmt_fmtGrindHaveSilent___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindHaveSilent___closed__1_value;
static const lean_array_object l_Lean_Fmt_fmtGrindHaveSilent___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtGrindHaveSilent___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindHaveSilent___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHaveSilent(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHaveSilent___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtGrindHaveSilent"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(220, 191, 50, 201, 18, 135, 114, 155)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindNestedTacticCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "nestedTacticCore"};
static const lean_object* l_Lean_Fmt_fmtGrindNestedTacticCore___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(10, 148, 190, 235, 218, 2, 248, 160)}};
static const lean_object* l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindNestedTacticCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Fmt_fmtGrindNestedTacticCore___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindNestedTacticCore___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNestedTacticCore___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNestedTacticCore___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNestedTacticCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Fmt_fmtGrindNestedTacticCore___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindNestedTacticCore___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNestedTacticCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNestedTacticCore___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "fmtGrindNestedTacticCore"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 64, 131, 61, 36, 154, 74, 25)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindAllGoals___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "allGoals"};
static const lean_object* l_Lean_Fmt_fmtGrindAllGoals___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindAllGoals___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindAllGoals___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAllGoals___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAllGoals___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAllGoals___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAllGoals___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAllGoals___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAllGoals___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAllGoals___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAllGoals___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindAllGoals___closed__0_value),LEAN_SCALAR_PTR_LITERAL(131, 176, 42, 44, 172, 202, 38, 34)}};
static const lean_object* l_Lean_Fmt_fmtGrindAllGoals___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindAllGoals___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAllGoals(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAllGoals___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindAllGoals"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(188, 192, 85, 2, 123, 66, 197, 74)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindCase___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "case"};
static const lean_object* l_Lean_Fmt_fmtGrindCase___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindCase___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindCase___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCase___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCase___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCase___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCase___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCase___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCase___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindCase___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindCase___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindCase___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 173, 21, 189, 81, 211, 125, 169)}};
static const lean_object* l_Lean_Fmt_fmtGrindCase___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindCase___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCase(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCase___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtGrindCase"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(100, 154, 30, 244, 134, 142, 255, 127)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindAnyGoals___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "anyGoals"};
static const lean_object* l_Lean_Fmt_fmtGrindAnyGoals___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindAnyGoals___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindAnyGoals___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAnyGoals___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAnyGoals___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAnyGoals___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAnyGoals___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAnyGoals___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAnyGoals___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindAnyGoals___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindAnyGoals___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindAnyGoals___closed__0_value),LEAN_SCALAR_PTR_LITERAL(194, 3, 10, 44, 226, 136, 80, 42)}};
static const lean_object* l_Lean_Fmt_fmtGrindAnyGoals___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindAnyGoals___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAnyGoals(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAnyGoals___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindAnyGoals"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(215, 255, 18, 86, 113, 145, 133, 77)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFocus___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "focus"};
static const lean_object* l_Lean_Fmt_fmtGrindFocus___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFocus___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFocus___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFocus___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFocus___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFocus___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFocus___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFocus___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFocus___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFocus___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFocus___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFocus___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 68, 95, 128, 15, 244, 165, 139)}};
static const lean_object* l_Lean_Fmt_fmtGrindFocus___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFocus___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFocus(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFocus___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindFocus"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(180, 170, 133, 142, 98, 178, 85, 223)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFailIfSuccess___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "failIfSuccess"};
static const lean_object* l_Lean_Fmt_fmtGrindFailIfSuccess___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFailIfSuccess___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFailIfSuccess___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 235, 219, 147, 187, 132, 195, 48)}};
static const lean_object* l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFailIfSuccess(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFailIfSuccess___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtGrindFailIfSuccess"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(231, 170, 0, 63, 230, 119, 60, 174)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindTry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "grindTry_"};
static const lean_object* l_Lean_Fmt_fmtGrindTry___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindTry___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindTry___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTry___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTry___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTry___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTry___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTry___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTry___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTry___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTry___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindTry___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 12, 37, 83, 85, 34, 35, 178)}};
static const lean_object* l_Lean_Fmt_fmtGrindTry___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindTry___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTry___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtGrindTry"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 168, 197, 68, 204, 5, 67, 38)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindRepeat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "grindRepeat_"};
static const lean_object* l_Lean_Fmt_fmtGrindRepeat___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindRepeat___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindRepeat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRepeat___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRepeat___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRepeat___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRepeat___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRepeat___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRepeat___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRepeat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRepeat___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindRepeat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(163, 93, 145, 161, 123, 119, 39, 92)}};
static const lean_object* l_Lean_Fmt_fmtGrindRepeat___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindRepeat___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRepeat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRepeat___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtGrindRepeat"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(113, 71, 108, 113, 108, 59, 36, 233)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindNext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "next"};
static const lean_object* l_Lean_Fmt_fmtGrindNext___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindNext___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindNext___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNext___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNext___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNext___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNext___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNext___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNext___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindNext___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindNext___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindNext___closed__0_value),LEAN_SCALAR_PTR_LITERAL(122, 67, 127, 148, 132, 17, 131, 108)}};
static const lean_object* l_Lean_Fmt_fmtGrindNext___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindNext___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNext(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNext___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtGrindNext"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(239, 6, 0, 31, 126, 105, 160, 127)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindDot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 7, .m_data = "grind·_"};
static const lean_object* l_Lean_Fmt_fmtGrindDot___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindDot___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindDot___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDot___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDot___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDot___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDot___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDot___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDot___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDot___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindDot___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 208, 22, 131, 194, 122, 241, 171)}};
static const lean_object* l_Lean_Fmt_fmtGrindDot___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindDot___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDot(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDot___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtGrindDot"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 148, 160, 171, 239, 213, 235, 62)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeqFocus___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtGrindSeqFocus___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSeqFocus___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSeqFocus___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSeqFocus___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtGrindSeqFocus___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSeqFocus___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtGrindSeqFocus___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtGrindSeqFocus___closed__2;
static lean_once_cell_t l_Lean_Fmt_fmtGrindSeqFocus___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtGrindSeqFocus___closed__3;
static lean_once_cell_t l_Lean_Fmt_fmtGrindSeqFocus___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtGrindSeqFocus___closed__4;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeqFocus;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grind_<;>_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(104, 7, 229, 204, 205, 179, 221, 240)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindSeqFocus"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(147, 136, 231, 162, 17, 120, 200, 118)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__4(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindFirst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "first"};
static const lean_object* l_Lean_Fmt_fmtGrindFirst___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindFirst___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindFirst___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFirst___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFirst___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFirst___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFirst___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFirst___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFirst___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindFirst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindFirst___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindFirst___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 60, 110, 192, 46, 198, 252, 25)}};
static const lean_object* l_Lean_Fmt_fmtGrindFirst___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindFirst___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFirst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFirst___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindFirst"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(152, 13, 63, 12, 160, 99, 167, 129)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindParen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l_Lean_Fmt_fmtGrindParen___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindParen___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindParen___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindParen___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindParen___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindParen___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindParen___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindParen___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindParen___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindParen___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindParen___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindParen___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 134, 107, 245, 63, 193, 1, 88)}};
static const lean_object* l_Lean_Fmt_fmtGrindParen___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindParen___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindParen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindParen___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindParen"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(4, 31, 52, 187, 71, 239, 120, 146)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSetOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "setOption"};
static const lean_object* l_Lean_Fmt_fmtGrindSetOption___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSetOption___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSetOption___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSetOption___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSetOption___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSetOption___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSetOption___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSetOption___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSetOption___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSetOption___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSetOption___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindSetOption___closed__0_value),LEAN_SCALAR_PTR_LITERAL(62, 132, 183, 171, 34, 48, 139, 102)}};
static const lean_object* l_Lean_Fmt_fmtGrindSetOption___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSetOption___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSetOption___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtGrindSetOption___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindSetOption___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSetOption(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSetOption___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtGrindSetOption"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 152, 201, 146, 14, 228, 115, 81)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "setConfig"};
static const lean_object* l_Lean_Fmt_fmtGrindSetConfig___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSetConfig___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSetConfig___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSetConfig___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSetConfig___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSetConfig___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSetConfig___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSetConfig___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSetConfig___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSetConfig___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindSetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 24, 145, 44, 206, 52, 130, 57)}};
static const lean_object* l_Lean_Fmt_fmtGrindSetConfig___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSetConfig___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSetConfig(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSetConfig___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtGrindSetConfig"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 253, 83, 133, 14, 57, 16, 216)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSymIntro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "symIntro"};
static const lean_object* l_Lean_Fmt_fmtGrindSymIntro___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSymIntro___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntro___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntro___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntro___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntro___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntro___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntro___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntro___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntro___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntro___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindSymIntro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 177, 203, 220, 6, 189, 203, 250)}};
static const lean_object* l_Lean_Fmt_fmtGrindSymIntro___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSymIntro___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntro(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntro___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindSymIntro"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 200, 103, 159, 108, 231, 30, 72)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSymIntroLight___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "symIntroLight"};
static const lean_object* l_Lean_Fmt_fmtGrindSymIntroLight___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSymIntroLight___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntroLight___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntroLight___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntroLight___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntroLight___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntroLight___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntroLight___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntroLight___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntroLight___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntroLight___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindSymIntroLight___closed__0_value),LEAN_SCALAR_PTR_LITERAL(224, 188, 225, 186, 156, 62, 173, 87)}};
static const lean_object* l_Lean_Fmt_fmtGrindSymIntroLight___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSymIntroLight___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntroLight(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntroLight___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtGrindSymIntroLight"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 83, 27, 88, 28, 175, 38, 82)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSymIntros___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "symIntros"};
static const lean_object* l_Lean_Fmt_fmtGrindSymIntros___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSymIntros___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntros___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntros___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntros___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntros___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntros___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntros___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntros___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntros___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntros___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindSymIntros___closed__0_value),LEAN_SCALAR_PTR_LITERAL(51, 175, 114, 140, 112, 61, 143, 32)}};
static const lean_object* l_Lean_Fmt_fmtGrindSymIntros___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSymIntros___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntros(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntros___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtGrindSymIntros"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 223, 193, 85, 120, 206, 60, 50)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSymIntrosLight___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "symIntrosLight"};
static const lean_object* l_Lean_Fmt_fmtGrindSymIntrosLight___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSymIntrosLight___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindSymIntrosLight___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 124, 219, 142, 239, 75, 103, 85)}};
static const lean_object* l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntrosLight(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntrosLight___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtGrindSymIntrosLight"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(50, 74, 155, 54, 173, 250, 21, 87)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindSimp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "symSimp"};
static const lean_object* l_Lean_Fmt_fmtGrindSimp___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindSimp___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindSimp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSimp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSimp___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSimp___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSimp___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSimp___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSimp___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindSimp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindSimp___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindSimp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 109, 151, 25, 234, 136, 56, 252)}};
static const lean_object* l_Lean_Fmt_fmtGrindSimp___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindSimp___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSimp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSimp___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtGrindSimp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(172, 132, 84, 13, 221, 103, 163, 114)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDSimp___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDSimp___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindDSimp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "symDSimp"};
static const lean_object* l_Lean_Fmt_fmtGrindDSimp___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindDSimp___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindDSimp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDSimp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDSimp___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDSimp___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDSimp___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDSimp___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDSimp___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindDSimp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindDSimp___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindDSimp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 250, 158, 59, 57, 156, 255, 54)}};
static const lean_object* l_Lean_Fmt_fmtGrindDSimp___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindDSimp___closed__1_value;
static const lean_closure_object l_Lean_Fmt_fmtGrindDSimp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtGrindDSimp___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_fmtGrindDSimp___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindDSimp___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtGrindDSimp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtStarOrIdent"};
static const lean_object* l_Lean_Fmt_fmtGrindDSimp___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindDSimp___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindDSimp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindDSimp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(37, 254, 13, 119, 139, 216, 202, 237)}};
static const lean_object* l_Lean_Fmt_fmtGrindDSimp___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGrindDSimp___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDSimp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDSimp___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindDSimp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(133, 111, 70, 68, 158, 126, 115, 46)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindRw___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "symRw"};
static const lean_object* l_Lean_Fmt_fmtGrindRw___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindRw___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRw___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRw___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRw___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRw___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__0_value),LEAN_SCALAR_PTR_LITERAL(16, 41, 80, 24, 116, 161, 83, 223)}};
static const lean_object* l_Lean_Fmt_fmtGrindRw___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindRw___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rwRuleSeq"};
static const lean_object* l_Lean_Fmt_fmtGrindRw___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindRw___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRw___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRw___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindRw___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__2_value),LEAN_SCALAR_PTR_LITERAL(170, 212, 96, 120, 212, 17, 101, 100)}};
static const lean_object* l_Lean_Fmt_fmtGrindRw___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindRw___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRw(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRw___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtGrindRw"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(35, 1, 22, 103, 191, 65, 217, 129)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindBvNormalize_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindBvNormalize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindBvNormalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "bvNormalize"};
static const lean_object* l_Lean_Fmt_fmtGrindBvNormalize___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(42, 26, 136, 123, 235, 182, 158, 80)}};
static const lean_object* l_Lean_Fmt_fmtGrindBvNormalize___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindBvNormalize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Fmt_fmtGrindBvNormalize___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__2_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Fmt_fmtGrindBvNormalize___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtGrindBvNormalize___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "bvTypes"};
static const lean_object* l_Lean_Fmt_fmtGrindBvNormalize___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvNormalize___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__4_value),LEAN_SCALAR_PTR_LITERAL(133, 159, 97, 61, 240, 205, 127, 31)}};
static const lean_object* l_Lean_Fmt_fmtGrindBvNormalize___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvNormalize___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvNormalize(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvNormalize___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindBvNormalize"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(117, 155, 171, 134, 91, 156, 37, 140)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindBvDecide___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "bvDecide"};
static const lean_object* l_Lean_Fmt_fmtGrindBvDecide___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvDecide___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvDecide___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvDecide___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvDecide___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvDecide___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvDecide___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvDecide___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvDecide___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvDecide___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvDecide___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindBvDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(184, 150, 103, 35, 70, 25, 10, 148)}};
static const lean_object* l_Lean_Fmt_fmtGrindBvDecide___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvDecide___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvDecide(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvDecide___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindBvDecide"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(4, 29, 112, 14, 102, 146, 177, 37)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindBvTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "bvTrace"};
static const lean_object* l_Lean_Fmt_fmtGrindBvTrace___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvTrace___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvTrace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvTrace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvTrace___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvTrace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvTrace___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvTrace___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvTrace___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvTrace___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindBvTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 142, 92, 236, 193, 5, 157, 115)}};
static const lean_object* l_Lean_Fmt_fmtGrindBvTrace___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvTrace___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvTrace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvTrace___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGrindBvTrace"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(180, 201, 215, 72, 55, 64, 87, 52)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindBvCheck___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "bvCheck"};
static const lean_object* l_Lean_Fmt_fmtGrindBvCheck___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvCheck___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvCheck___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvCheck___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvCheck___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvCheck___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvCheck___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvCheck___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvCheck___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvCheck___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvCheck___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindBvCheck___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 89, 115, 113, 62, 113, 141, 105)}};
static const lean_object* l_Lean_Fmt_fmtGrindBvCheck___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvCheck___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvCheck(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvCheck___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGrindBvCheck"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(60, 98, 157, 25, 21, 203, 5, 46)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindBvDecidePush___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "bvDecidePush"};
static const lean_object* l_Lean_Fmt_fmtGrindBvDecidePush___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvDecidePush___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvDecidePush___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvDecidePush___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvDecidePush___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvDecidePush___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvDecidePush___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvDecidePush___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvDecidePush___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindThmNs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindBvDecidePush___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindBvDecidePush___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindBvDecidePush___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 198, 224, 172, 164, 17, 35, 6)}};
static const lean_object* l_Lean_Fmt_fmtGrindBvDecidePush___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindBvDecidePush___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvDecidePush(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvDecidePush___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "fmtGrindBvDecidePush"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindAnchor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 62, 143, 233, 177, 158, 198, 198)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAnchor(lean_object* v_x_13_, lean_object* v_a_14_, lean_object* v_a_15_){
_start:
{
lean_object* v___x_16_; uint8_t v___x_17_; 
v___x_16_ = ((lean_object*)(l_Lean_Fmt_fmtGrindAnchor___closed__4));
lean_inc(v_x_13_);
v___x_17_ = l_Lean_Syntax_isOfKind(v_x_13_, v___x_16_);
if (v___x_17_ == 0)
{
lean_object* v___x_18_; lean_object* v___x_19_; 
lean_dec(v_x_13_);
v___x_18_ = l_Lean_Fmt_Error_partialFormatter;
v___x_19_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
lean_ctor_set(v___x_19_, 1, v_a_15_);
return v___x_19_;
}
else
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; uint8_t v___x_23_; 
v___x_20_ = lean_unsigned_to_nat(1u);
v___x_21_ = l_Lean_Syntax_getArg(v_x_13_, v___x_20_);
v___x_22_ = ((lean_object*)(l_Lean_Fmt_fmtGrindAnchor___closed__6));
lean_inc(v___x_21_);
v___x_23_ = l_Lean_Syntax_isOfKind(v___x_21_, v___x_22_);
if (v___x_23_ == 0)
{
lean_object* v___x_24_; lean_object* v___x_25_; 
lean_dec(v___x_21_);
lean_dec(v_x_13_);
v___x_24_ = l_Lean_Fmt_Error_partialFormatter;
v___x_25_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_25_, 0, v___x_24_);
lean_ctor_set(v___x_25_, 1, v_a_15_);
return v___x_25_;
}
else
{
lean_object* v___x_26_; lean_object* v_hashTk_27_; lean_object* v___x_28_; 
v___x_26_ = lean_unsigned_to_nat(0u);
v_hashTk_27_ = l_Lean_Syntax_getArg(v_x_13_, v___x_26_);
lean_dec(v_x_13_);
v___x_28_ = l_Lean_Fmt_fmt(v_hashTk_27_, v_a_14_, v_a_15_);
if (lean_ptr_tag(v___x_28_) == 0)
{
lean_object* v_a_29_; lean_object* v_a_30_; lean_object* v___x_31_; 
v_a_29_ = lean_ctor_get(v___x_28_, 0);
lean_inc(v_a_29_);
v_a_30_ = lean_ctor_get(v___x_28_, 1);
lean_inc(v_a_30_);
lean_dec_ref_known(v___x_28_, 2);
v___x_31_ = l_Lean_Fmt_fmt(v___x_21_, v_a_14_, v_a_30_);
if (lean_ptr_tag(v___x_31_) == 0)
{
lean_object* v_a_32_; lean_object* v_a_33_; lean_object* v___x_35_; uint8_t v_isShared_36_; uint8_t v_isSharedCheck_45_; 
v_a_32_ = lean_ctor_get(v___x_31_, 0);
v_a_33_ = lean_ctor_get(v___x_31_, 1);
v_isSharedCheck_45_ = !lean_is_exclusive(v___x_31_);
if (v_isSharedCheck_45_ == 0)
{
v___x_35_ = v___x_31_;
v_isShared_36_ = v_isSharedCheck_45_;
goto v_resetjp_34_;
}
else
{
lean_inc(v_a_33_);
lean_inc(v_a_32_);
lean_dec(v___x_31_);
v___x_35_ = lean_box(0);
v_isShared_36_ = v_isSharedCheck_45_;
goto v_resetjp_34_;
}
v_resetjp_34_:
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_43_; 
v___x_37_ = lean_unsigned_to_nat(2u);
v___x_38_ = lean_mk_empty_array_with_capacity(v___x_37_);
v___x_39_ = lean_array_push(v___x_38_, v_a_29_);
v___x_40_ = lean_array_push(v___x_39_, v_a_32_);
v___x_41_ = l_Lean_Fmt_Layouts_atomic(v___x_40_);
lean_dec_ref(v___x_40_);
if (v_isShared_36_ == 0)
{
lean_ctor_set(v___x_35_, 0, v___x_41_);
v___x_43_ = v___x_35_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v___x_41_);
lean_ctor_set(v_reuseFailAlloc_44_, 1, v_a_33_);
v___x_43_ = v_reuseFailAlloc_44_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
return v___x_43_;
}
}
}
else
{
lean_dec(v_a_29_);
return v___x_31_;
}
}
else
{
lean_dec(v___x_21_);
return v___x_28_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAnchor___boxed(lean_object* v_x_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l_Lean_Fmt_fmtGrindAnchor(v_x_46_, v_a_47_, v_a_48_);
lean_dec_ref(v_a_47_);
return v_res_49_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1(){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_57_ = l_Lean_Fmt_fmtAttribute;
v___x_58_ = ((lean_object*)(l_Lean_Fmt_fmtGrindAnchor___closed__4));
v___x_59_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___closed__2));
v___x_60_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindAnchor___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_57_, v___x_58_, v___x_59_, v___x_60_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___boxed(lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1();
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
return v_res_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLemma(lean_object* v_x_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v___x_81_; uint8_t v___x_82_; lean_object* v___y_84_; lean_object* v___y_85_; lean_object* v___y_86_; lean_object* v___y_87_; lean_object* v_mod_x3f_109_; lean_object* v___y_110_; lean_object* v___y_111_; 
v___x_81_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLemma___closed__1));
lean_inc(v_x_78_);
v___x_82_ = l_Lean_Syntax_isOfKind(v_x_78_, v___x_81_);
if (v___x_82_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; 
lean_dec(v_x_78_);
v___x_123_ = l_Lean_Fmt_Error_partialFormatter;
v___x_124_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_124_, 0, v___x_123_);
lean_ctor_set(v___x_124_, 1, v_a_80_);
return v___x_124_;
}
else
{
lean_object* v___x_125_; lean_object* v___x_126_; uint8_t v___x_127_; 
v___x_125_ = lean_unsigned_to_nat(0u);
v___x_126_ = l_Lean_Syntax_getArg(v_x_78_, v___x_125_);
v___x_127_ = l_Lean_Syntax_isNone(v___x_126_);
if (v___x_127_ == 0)
{
lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_128_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_126_);
v___x_129_ = l_Lean_Syntax_matchesNull(v___x_126_, v___x_128_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; lean_object* v___x_131_; 
lean_dec(v___x_126_);
lean_dec(v_x_78_);
v___x_130_ = l_Lean_Fmt_Error_partialFormatter;
v___x_131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_131_, 0, v___x_130_);
lean_ctor_set(v___x_131_, 1, v_a_80_);
return v___x_131_;
}
else
{
lean_object* v_mod_x3f_132_; lean_object* v___x_133_; uint8_t v___x_134_; 
v_mod_x3f_132_ = l_Lean_Syntax_getArg(v___x_126_, v___x_125_);
lean_dec(v___x_126_);
v___x_133_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLemma___closed__4));
lean_inc(v_mod_x3f_132_);
v___x_134_ = l_Lean_Syntax_isOfKind(v_mod_x3f_132_, v___x_133_);
if (v___x_134_ == 0)
{
lean_object* v___x_135_; lean_object* v___x_136_; 
lean_dec(v_mod_x3f_132_);
lean_dec(v_x_78_);
v___x_135_ = l_Lean_Fmt_Error_partialFormatter;
v___x_136_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_136_, 0, v___x_135_);
lean_ctor_set(v___x_136_, 1, v_a_80_);
return v___x_136_;
}
else
{
lean_object* v___x_137_; 
v___x_137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_137_, 0, v_mod_x3f_132_);
v_mod_x3f_109_ = v___x_137_;
v___y_110_ = v_a_79_;
v___y_111_ = v_a_80_;
goto v___jp_108_;
}
}
}
else
{
lean_object* v___x_138_; 
lean_dec(v___x_126_);
v___x_138_ = lean_box(0);
v_mod_x3f_109_ = v___x_138_;
v___y_110_ = v_a_79_;
v___y_111_ = v_a_80_;
goto v___jp_108_;
}
}
v___jp_83_:
{
lean_object* v___x_88_; 
v___x_88_ = l_Lean_Fmt_fmt_x3f(v___y_87_, v___y_84_, v___y_85_);
if (lean_ptr_tag(v___x_88_) == 0)
{
lean_object* v_a_89_; lean_object* v_a_90_; lean_object* v___x_91_; 
v_a_89_ = lean_ctor_get(v___x_88_, 0);
lean_inc(v_a_89_);
v_a_90_ = lean_ctor_get(v___x_88_, 1);
lean_inc(v_a_90_);
lean_dec_ref_known(v___x_88_, 2);
v___x_91_ = l_Lean_Fmt_fmt(v___y_86_, v___y_84_, v_a_90_);
if (lean_ptr_tag(v___x_91_) == 0)
{
lean_object* v_a_92_; lean_object* v_a_93_; lean_object* v___x_95_; uint8_t v_isShared_96_; uint8_t v_isSharedCheck_107_; 
v_a_92_ = lean_ctor_get(v___x_91_, 0);
v_a_93_ = lean_ctor_get(v___x_91_, 1);
v_isSharedCheck_107_ = !lean_is_exclusive(v___x_91_);
if (v_isSharedCheck_107_ == 0)
{
v___x_95_ = v___x_91_;
v_isShared_96_ = v_isSharedCheck_107_;
goto v_resetjp_94_;
}
else
{
lean_inc(v_a_93_);
lean_inc(v_a_92_);
lean_dec(v___x_91_);
v___x_95_ = lean_box(0);
v_isShared_96_ = v_isSharedCheck_107_;
goto v_resetjp_94_;
}
v_resetjp_94_:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; uint8_t v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_105_; 
v___x_97_ = lean_unsigned_to_nat(2u);
v___x_98_ = lean_mk_empty_array_with_capacity(v___x_97_);
v___x_99_ = lean_array_push(v___x_98_, v_a_89_);
v___x_100_ = lean_array_push(v___x_99_, v_a_92_);
v___x_101_ = 0;
v___x_102_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_102_, 0, v___x_82_);
lean_ctor_set_uint8(v___x_102_, 1, v___x_101_);
lean_ctor_set_uint8(v___x_102_, 2, v___x_101_);
lean_ctor_set_uint8(v___x_102_, 3, v___x_101_);
v___x_103_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_100_, v___x_102_);
if (v_isShared_96_ == 0)
{
lean_ctor_set(v___x_95_, 0, v___x_103_);
v___x_105_ = v___x_95_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v___x_103_);
lean_ctor_set(v_reuseFailAlloc_106_, 1, v_a_93_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
return v___x_105_;
}
}
}
else
{
lean_dec(v_a_89_);
return v___x_91_;
}
}
else
{
lean_dec(v___y_86_);
return v___x_88_;
}
}
v___jp_108_:
{
lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_112_ = lean_unsigned_to_nat(1u);
v___x_113_ = l_Lean_Syntax_getArg(v_x_78_, v___x_112_);
lean_dec(v_x_78_);
if (!lean_is_scalar(v_mod_x3f_109_))
{
lean_object* v_val_115_; lean_object* v___x_117_; uint8_t v_isShared_118_; uint8_t v_isSharedCheck_122_; 
v_val_115_ = lean_ctor_get(v_mod_x3f_109_, 0);
v_isSharedCheck_122_ = !lean_is_exclusive(v_mod_x3f_109_);
if (v_isSharedCheck_122_ == 0)
{
v___x_117_ = v_mod_x3f_109_;
v_isShared_118_ = v_isSharedCheck_122_;
goto v_resetjp_116_;
}
else
{
lean_inc(v_val_115_);
lean_dec(v_mod_x3f_109_);
v___x_117_ = lean_box(0);
v_isShared_118_ = v_isSharedCheck_122_;
goto v_resetjp_116_;
}
v_resetjp_116_:
{
lean_object* v___x_120_; 
if (v_isShared_118_ == 0)
{
v___x_120_ = v___x_117_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_121_; 
v_reuseFailAlloc_121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_121_, 0, v_val_115_);
v___x_120_ = v_reuseFailAlloc_121_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
v___y_84_ = v___y_110_;
v___y_85_ = v___y_111_;
v___y_86_ = v___x_113_;
v___y_87_ = v___x_120_;
goto v___jp_83_;
}
}
}
else
{
lean_object* v___x_114_; 
v___x_114_ = lean_box(0);
v___y_84_ = v___y_110_;
v___y_85_ = v___y_111_;
v___y_86_ = v___x_113_;
v___y_87_ = v___x_114_;
goto v___jp_83_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLemma___boxed(lean_object* v_x_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l_Lean_Fmt_fmtGrindLemma(v_x_139_, v_a_140_, v_a_141_);
lean_dec_ref(v_a_140_);
return v_res_142_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1(){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_149_ = l_Lean_Fmt_fmtAttribute;
v___x_150_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLemma___closed__1));
v___x_151_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___closed__1));
v___x_152_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindLemma___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_149_, v___x_150_, v___x_151_, v___x_152_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___boxed(lean_object* v_a_155_){
_start:
{
lean_object* v_res_156_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1();
v_res_156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_156_, 0, _res.v0);
}
return v_res_156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLemmaMin(lean_object* v_x_163_, lean_object* v_a_164_, lean_object* v_a_165_){
_start:
{
lean_object* v___x_166_; uint8_t v___x_167_; lean_object* v___y_169_; lean_object* v___y_170_; lean_object* v___y_171_; lean_object* v___y_172_; lean_object* v___y_173_; lean_object* v___y_174_; 
v___x_166_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLemmaMin___closed__1));
lean_inc(v_x_163_);
v___x_167_ = l_Lean_Syntax_isOfKind(v_x_163_, v___x_166_);
if (v___x_167_ == 0)
{
lean_object* v___x_196_; lean_object* v___x_197_; 
lean_dec(v_x_163_);
v___x_196_ = l_Lean_Fmt_Error_partialFormatter;
v___x_197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
lean_ctor_set(v___x_197_, 1, v_a_165_);
return v___x_197_;
}
else
{
lean_object* v___x_198_; lean_object* v_bangTk_199_; lean_object* v_mod_x3f_201_; lean_object* v___y_202_; lean_object* v___y_203_; lean_object* v___x_218_; lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_198_ = lean_unsigned_to_nat(0u);
v_bangTk_199_ = l_Lean_Syntax_getArg(v_x_163_, v___x_198_);
v___x_218_ = lean_unsigned_to_nat(1u);
v___x_219_ = l_Lean_Syntax_getArg(v_x_163_, v___x_218_);
v___x_220_ = l_Lean_Syntax_isNone(v___x_219_);
if (v___x_220_ == 0)
{
uint8_t v___x_221_; 
lean_inc(v___x_219_);
v___x_221_ = l_Lean_Syntax_matchesNull(v___x_219_, v___x_218_);
if (v___x_221_ == 0)
{
lean_object* v___x_222_; lean_object* v___x_223_; 
lean_dec(v___x_219_);
lean_dec(v_bangTk_199_);
lean_dec(v_x_163_);
v___x_222_ = l_Lean_Fmt_Error_partialFormatter;
v___x_223_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
lean_ctor_set(v___x_223_, 1, v_a_165_);
return v___x_223_;
}
else
{
lean_object* v_mod_x3f_224_; lean_object* v___x_225_; uint8_t v___x_226_; 
v_mod_x3f_224_ = l_Lean_Syntax_getArg(v___x_219_, v___x_198_);
lean_dec(v___x_219_);
v___x_225_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLemma___closed__4));
lean_inc(v_mod_x3f_224_);
v___x_226_ = l_Lean_Syntax_isOfKind(v_mod_x3f_224_, v___x_225_);
if (v___x_226_ == 0)
{
lean_object* v___x_227_; lean_object* v___x_228_; 
lean_dec(v_mod_x3f_224_);
lean_dec(v_bangTk_199_);
lean_dec(v_x_163_);
v___x_227_ = l_Lean_Fmt_Error_partialFormatter;
v___x_228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_228_, 0, v___x_227_);
lean_ctor_set(v___x_228_, 1, v_a_165_);
return v___x_228_;
}
else
{
lean_object* v___x_229_; 
v___x_229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_229_, 0, v_mod_x3f_224_);
v_mod_x3f_201_ = v___x_229_;
v___y_202_ = v_a_164_;
v___y_203_ = v_a_165_;
goto v___jp_200_;
}
}
}
else
{
lean_object* v___x_230_; 
lean_dec(v___x_219_);
v___x_230_ = lean_box(0);
v_mod_x3f_201_ = v___x_230_;
v___y_202_ = v_a_164_;
v___y_203_ = v_a_165_;
goto v___jp_200_;
}
v___jp_200_:
{
lean_object* v___x_204_; 
v___x_204_ = l_Lean_Fmt_fmt(v_bangTk_199_, v___y_202_, v___y_203_);
if (lean_ptr_tag(v___x_204_) == 0)
{
lean_object* v_a_205_; lean_object* v_a_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v_a_205_ = lean_ctor_get(v___x_204_, 0);
lean_inc(v_a_205_);
v_a_206_ = lean_ctor_get(v___x_204_, 1);
lean_inc(v_a_206_);
lean_dec_ref_known(v___x_204_, 2);
v___x_207_ = lean_unsigned_to_nat(2u);
v___x_208_ = l_Lean_Syntax_getArg(v_x_163_, v___x_207_);
lean_dec(v_x_163_);
if (!lean_is_scalar(v_mod_x3f_201_))
{
lean_object* v_val_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_217_; 
v_val_210_ = lean_ctor_get(v_mod_x3f_201_, 0);
v_isSharedCheck_217_ = !lean_is_exclusive(v_mod_x3f_201_);
if (v_isSharedCheck_217_ == 0)
{
v___x_212_ = v_mod_x3f_201_;
v_isShared_213_ = v_isSharedCheck_217_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_val_210_);
lean_dec(v_mod_x3f_201_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_217_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_215_; 
if (v_isShared_213_ == 0)
{
v___x_215_ = v___x_212_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v_val_210_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
v___y_169_ = v___x_207_;
v___y_170_ = v___x_208_;
v___y_171_ = v_a_205_;
v___y_172_ = v___y_202_;
v___y_173_ = v_a_206_;
v___y_174_ = v___x_215_;
goto v___jp_168_;
}
}
}
else
{
lean_object* v___x_209_; 
v___x_209_ = lean_box(0);
v___y_169_ = v___x_207_;
v___y_170_ = v___x_208_;
v___y_171_ = v_a_205_;
v___y_172_ = v___y_202_;
v___y_173_ = v_a_206_;
v___y_174_ = v___x_209_;
goto v___jp_168_;
}
}
else
{
lean_dec(v_mod_x3f_201_);
lean_dec(v_x_163_);
return v___x_204_;
}
}
}
v___jp_168_:
{
lean_object* v___x_175_; 
v___x_175_ = l_Lean_Fmt_fmt_x3f(v___y_174_, v___y_172_, v___y_173_);
if (lean_ptr_tag(v___x_175_) == 0)
{
lean_object* v_a_176_; lean_object* v_a_177_; lean_object* v___x_178_; 
v_a_176_ = lean_ctor_get(v___x_175_, 0);
lean_inc(v_a_176_);
v_a_177_ = lean_ctor_get(v___x_175_, 1);
lean_inc(v_a_177_);
lean_dec_ref_known(v___x_175_, 2);
v___x_178_ = l_Lean_Fmt_fmt(v___y_170_, v___y_172_, v_a_177_);
if (lean_ptr_tag(v___x_178_) == 0)
{
lean_object* v_a_179_; lean_object* v_a_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_195_; 
v_a_179_ = lean_ctor_get(v___x_178_, 0);
v_a_180_ = lean_ctor_get(v___x_178_, 1);
v_isSharedCheck_195_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_195_ == 0)
{
v___x_182_ = v___x_178_;
v_isShared_183_ = v_isSharedCheck_195_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_a_180_);
lean_inc(v_a_179_);
lean_dec(v___x_178_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_195_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; uint8_t v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; uint8_t v___x_190_; lean_object* v___x_191_; lean_object* v___x_193_; 
v___x_184_ = lean_mk_empty_array_with_capacity(v___y_169_);
v___x_185_ = lean_array_push(v___x_184_, v_a_176_);
v___x_186_ = lean_array_push(v___x_185_, v_a_179_);
v___x_187_ = 0;
v___x_188_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_188_, 0, v___x_167_);
lean_ctor_set_uint8(v___x_188_, 1, v___x_187_);
lean_ctor_set_uint8(v___x_188_, 2, v___x_187_);
lean_ctor_set_uint8(v___x_188_, 3, v___x_187_);
v___x_189_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_186_, v___x_188_);
v___x_190_ = 1;
v___x_191_ = l_Lean_Fmt_Layouts_prefixOperator(v___y_171_, v___x_189_, v___x_190_);
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 0, v___x_191_);
v___x_193_ = v___x_182_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_191_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v_a_180_);
v___x_193_ = v_reuseFailAlloc_194_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
return v___x_193_;
}
}
}
else
{
lean_dec(v_a_176_);
lean_dec_ref(v___y_171_);
return v___x_178_;
}
}
else
{
lean_dec_ref(v___y_171_);
lean_dec(v___y_170_);
return v___x_175_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLemmaMin___boxed(lean_object* v_x_231_, lean_object* v_a_232_, lean_object* v_a_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l_Lean_Fmt_fmtGrindLemmaMin(v_x_231_, v_a_232_, v_a_233_);
lean_dec_ref(v_a_232_);
return v_res_234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1(){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_241_ = l_Lean_Fmt_fmtAttribute;
v___x_242_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLemmaMin___closed__1));
v___x_243_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___closed__1));
v___x_244_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindLemmaMin___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_241_, v___x_242_, v___x_243_, v___x_244_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___boxed(lean_object* v_a_247_){
_start:
{
lean_object* v_res_248_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1();
v_res_248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_248_, 0, _res.v0);
}
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindErase(lean_object* v_x_258_, lean_object* v_a_259_, lean_object* v_a_260_){
_start:
{
lean_object* v___x_261_; uint8_t v___x_262_; 
v___x_261_ = ((lean_object*)(l_Lean_Fmt_fmtGrindErase___closed__1));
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
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_265_ = lean_unsigned_to_nat(1u);
v___x_266_ = l_Lean_Syntax_getArg(v_x_258_, v___x_265_);
v___x_267_ = ((lean_object*)(l_Lean_Fmt_fmtGrindErase___closed__3));
lean_inc(v___x_266_);
v___x_268_ = l_Lean_Syntax_isOfKind(v___x_266_, v___x_267_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; lean_object* v___x_270_; 
lean_dec(v___x_266_);
lean_dec(v_x_258_);
v___x_269_ = l_Lean_Fmt_Error_partialFormatter;
v___x_270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
lean_ctor_set(v___x_270_, 1, v_a_260_);
return v___x_270_;
}
else
{
lean_object* v___x_271_; lean_object* v_minusTk_272_; lean_object* v___x_273_; 
v___x_271_ = lean_unsigned_to_nat(0u);
v_minusTk_272_ = l_Lean_Syntax_getArg(v_x_258_, v___x_271_);
lean_dec(v_x_258_);
v___x_273_ = l_Lean_Fmt_fmt(v_minusTk_272_, v_a_259_, v_a_260_);
if (lean_ptr_tag(v___x_273_) == 0)
{
lean_object* v_a_274_; lean_object* v_a_275_; lean_object* v___x_276_; 
v_a_274_ = lean_ctor_get(v___x_273_, 0);
lean_inc(v_a_274_);
v_a_275_ = lean_ctor_get(v___x_273_, 1);
lean_inc(v_a_275_);
lean_dec_ref_known(v___x_273_, 2);
v___x_276_ = l_Lean_Fmt_fmt(v___x_266_, v_a_259_, v_a_275_);
if (lean_ptr_tag(v___x_276_) == 0)
{
lean_object* v_a_277_; lean_object* v_a_278_; lean_object* v___x_280_; uint8_t v_isShared_281_; uint8_t v_isSharedCheck_290_; 
v_a_277_ = lean_ctor_get(v___x_276_, 0);
v_a_278_ = lean_ctor_get(v___x_276_, 1);
v_isSharedCheck_290_ = !lean_is_exclusive(v___x_276_);
if (v_isSharedCheck_290_ == 0)
{
v___x_280_ = v___x_276_;
v_isShared_281_ = v_isSharedCheck_290_;
goto v_resetjp_279_;
}
else
{
lean_inc(v_a_278_);
lean_inc(v_a_277_);
lean_dec(v___x_276_);
v___x_280_ = lean_box(0);
v_isShared_281_ = v_isSharedCheck_290_;
goto v_resetjp_279_;
}
v_resetjp_279_:
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_288_; 
v___x_282_ = lean_unsigned_to_nat(2u);
v___x_283_ = lean_mk_empty_array_with_capacity(v___x_282_);
v___x_284_ = lean_array_push(v___x_283_, v_a_274_);
v___x_285_ = lean_array_push(v___x_284_, v_a_277_);
v___x_286_ = l_Lean_Fmt_Layouts_atomic(v___x_285_);
lean_dec_ref(v___x_285_);
if (v_isShared_281_ == 0)
{
lean_ctor_set(v___x_280_, 0, v___x_286_);
v___x_288_ = v___x_280_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v___x_286_);
lean_ctor_set(v_reuseFailAlloc_289_, 1, v_a_278_);
v___x_288_ = v_reuseFailAlloc_289_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
return v___x_288_;
}
}
}
else
{
lean_dec(v_a_274_);
return v___x_276_;
}
}
else
{
lean_dec(v___x_266_);
return v___x_273_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindErase___boxed(lean_object* v_x_291_, lean_object* v_a_292_, lean_object* v_a_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l_Lean_Fmt_fmtGrindErase(v_x_291_, v_a_292_, v_a_293_);
lean_dec_ref(v_a_292_);
return v_res_294_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1(){
_start:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_301_ = l_Lean_Fmt_fmtAttribute;
v___x_302_ = ((lean_object*)(l_Lean_Fmt_fmtGrindErase___closed__1));
v___x_303_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___closed__1));
v___x_304_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindErase___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_301_, v___x_302_, v___x_303_, v___x_304_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___boxed(lean_object* v_a_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1();
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindParam(lean_object* v_stx_309_, lean_object* v_a_310_, lean_object* v_a_311_){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_312_ = lean_unsigned_to_nat(0u);
v___x_313_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_309_, v___x_312_, v_a_311_);
if (lean_ptr_tag(v___x_313_) == 0)
{
lean_object* v_a_314_; lean_object* v_a_315_; lean_object* v___x_316_; 
v_a_314_ = lean_ctor_get(v___x_313_, 0);
lean_inc(v_a_314_);
v_a_315_ = lean_ctor_get(v___x_313_, 1);
lean_inc(v_a_315_);
lean_dec_ref_known(v___x_313_, 2);
v___x_316_ = l_Lean_Fmt_fmt(v_a_314_, v_a_310_, v_a_315_);
return v___x_316_;
}
else
{
lean_object* v_a_317_; lean_object* v_a_318_; lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_325_; 
v_a_317_ = lean_ctor_get(v___x_313_, 0);
v_a_318_ = lean_ctor_get(v___x_313_, 1);
v_isSharedCheck_325_ = !lean_is_exclusive(v___x_313_);
if (v_isSharedCheck_325_ == 0)
{
v___x_320_ = v___x_313_;
v_isShared_321_ = v_isSharedCheck_325_;
goto v_resetjp_319_;
}
else
{
lean_inc(v_a_318_);
lean_inc(v_a_317_);
lean_dec(v___x_313_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_325_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___x_323_; 
if (v_isShared_321_ == 0)
{
v___x_323_ = v___x_320_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_a_317_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v_a_318_);
v___x_323_ = v_reuseFailAlloc_324_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
return v___x_323_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindParam___boxed(lean_object* v_stx_326_, lean_object* v_a_327_, lean_object* v_a_328_){
_start:
{
lean_object* v_res_329_; 
v_res_329_ = l_Lean_Fmt_fmtGrindParam(v_stx_326_, v_a_327_, v_a_328_);
lean_dec_ref(v_a_327_);
lean_dec(v_stx_326_);
return v_res_329_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1(){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_342_ = l_Lean_Fmt_fmtAttribute;
v___x_343_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__1));
v___x_344_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___closed__3));
v___x_345_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindParam___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_342_, v___x_343_, v___x_344_, v___x_345_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___boxed(lean_object* v_a_348_){
_start:
{
lean_object* v_res_349_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1();
v_res_349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_349_, 0, _res.v0);
}
return v_res_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindThmNs(lean_object* v_x_358_, lean_object* v_a_359_, lean_object* v_a_360_){
_start:
{
lean_object* v___x_361_; uint8_t v___x_362_; 
v___x_361_ = ((lean_object*)(l_Lean_Fmt_fmtGrindThmNs___closed__2));
lean_inc(v_x_358_);
v___x_362_ = l_Lean_Syntax_isOfKind(v_x_358_, v___x_361_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; lean_object* v___x_364_; 
lean_dec(v_x_358_);
v___x_363_ = l_Lean_Fmt_Error_partialFormatter;
v___x_364_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_364_, 0, v___x_363_);
lean_ctor_set(v___x_364_, 1, v_a_360_);
return v___x_364_;
}
else
{
lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; uint8_t v___x_368_; 
v___x_365_ = lean_unsigned_to_nat(1u);
v___x_366_ = l_Lean_Syntax_getArg(v_x_358_, v___x_365_);
v___x_367_ = ((lean_object*)(l_Lean_Fmt_fmtGrindErase___closed__3));
lean_inc(v___x_366_);
v___x_368_ = l_Lean_Syntax_isOfKind(v___x_366_, v___x_367_);
if (v___x_368_ == 0)
{
lean_object* v___x_369_; lean_object* v___x_370_; 
lean_dec(v___x_366_);
lean_dec(v_x_358_);
v___x_369_ = l_Lean_Fmt_Error_partialFormatter;
v___x_370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
lean_ctor_set(v___x_370_, 1, v_a_360_);
return v___x_370_;
}
else
{
lean_object* v___x_371_; lean_object* v_nsTk_372_; lean_object* v___x_373_; 
v___x_371_ = lean_unsigned_to_nat(0u);
v_nsTk_372_ = l_Lean_Syntax_getArg(v_x_358_, v___x_371_);
lean_dec(v_x_358_);
v___x_373_ = l_Lean_Fmt_fmt(v_nsTk_372_, v_a_359_, v_a_360_);
if (lean_ptr_tag(v___x_373_) == 0)
{
lean_object* v_a_374_; lean_object* v_a_375_; lean_object* v___x_376_; 
v_a_374_ = lean_ctor_get(v___x_373_, 0);
lean_inc(v_a_374_);
v_a_375_ = lean_ctor_get(v___x_373_, 1);
lean_inc(v_a_375_);
lean_dec_ref_known(v___x_373_, 2);
v___x_376_ = l_Lean_Fmt_fmt(v___x_366_, v_a_359_, v_a_375_);
if (lean_ptr_tag(v___x_376_) == 0)
{
lean_object* v_a_377_; lean_object* v_a_378_; lean_object* v___x_380_; uint8_t v_isShared_381_; uint8_t v_isSharedCheck_392_; 
v_a_377_ = lean_ctor_get(v___x_376_, 0);
v_a_378_ = lean_ctor_get(v___x_376_, 1);
v_isSharedCheck_392_ = !lean_is_exclusive(v___x_376_);
if (v_isSharedCheck_392_ == 0)
{
v___x_380_ = v___x_376_;
v_isShared_381_ = v_isSharedCheck_392_;
goto v_resetjp_379_;
}
else
{
lean_inc(v_a_378_);
lean_inc(v_a_377_);
lean_dec(v___x_376_);
v___x_380_ = lean_box(0);
v_isShared_381_ = v_isSharedCheck_392_;
goto v_resetjp_379_;
}
v_resetjp_379_:
{
lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; uint8_t v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_390_; 
v___x_382_ = lean_unsigned_to_nat(2u);
v___x_383_ = lean_mk_empty_array_with_capacity(v___x_382_);
v___x_384_ = lean_array_push(v___x_383_, v_a_374_);
v___x_385_ = lean_array_push(v___x_384_, v_a_377_);
v___x_386_ = 0;
v___x_387_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_387_, 0, v___x_368_);
lean_ctor_set_uint8(v___x_387_, 1, v___x_386_);
lean_ctor_set_uint8(v___x_387_, 2, v___x_386_);
lean_ctor_set_uint8(v___x_387_, 3, v___x_386_);
v___x_388_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_385_, v___x_387_);
if (v_isShared_381_ == 0)
{
lean_ctor_set(v___x_380_, 0, v___x_388_);
v___x_390_ = v___x_380_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_391_, 1, v_a_378_);
v___x_390_ = v_reuseFailAlloc_391_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
return v___x_390_;
}
}
}
else
{
lean_dec(v_a_374_);
return v___x_376_;
}
}
else
{
lean_dec(v___x_366_);
return v___x_373_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindThmNs___boxed(lean_object* v_x_393_, lean_object* v_a_394_, lean_object* v_a_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_Lean_Fmt_fmtGrindThmNs(v_x_393_, v_a_394_, v_a_395_);
lean_dec_ref(v_a_394_);
return v_res_396_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1(){
_start:
{
lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_403_ = l_Lean_Fmt_fmtAttribute;
v___x_404_ = ((lean_object*)(l_Lean_Fmt_fmtGrindThmNs___closed__2));
v___x_405_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___closed__1));
v___x_406_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindThmNs___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_403_, v___x_404_, v___x_405_, v___x_406_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___boxed(lean_object* v_a_409_){
_start:
{
lean_object* v_res_410_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1();
v_res_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_410_, 0, _res.v0);
}
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindThm(lean_object* v_stx_411_, lean_object* v_a_412_, lean_object* v_a_413_){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_414_ = lean_unsigned_to_nat(0u);
v___x_415_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_411_, v___x_414_, v_a_413_);
if (lean_ptr_tag(v___x_415_) == 0)
{
lean_object* v_a_416_; lean_object* v_a_417_; lean_object* v___x_418_; 
v_a_416_ = lean_ctor_get(v___x_415_, 0);
lean_inc(v_a_416_);
v_a_417_ = lean_ctor_get(v___x_415_, 1);
lean_inc(v_a_417_);
lean_dec_ref_known(v___x_415_, 2);
v___x_418_ = l_Lean_Fmt_fmt(v_a_416_, v_a_412_, v_a_417_);
return v___x_418_;
}
else
{
lean_object* v_a_419_; lean_object* v_a_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_427_; 
v_a_419_ = lean_ctor_get(v___x_415_, 0);
v_a_420_ = lean_ctor_get(v___x_415_, 1);
v_isSharedCheck_427_ = !lean_is_exclusive(v___x_415_);
if (v_isSharedCheck_427_ == 0)
{
v___x_422_ = v___x_415_;
v_isShared_423_ = v_isSharedCheck_427_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_a_420_);
lean_inc(v_a_419_);
lean_dec(v___x_415_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_427_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v___x_425_; 
if (v_isShared_423_ == 0)
{
v___x_425_ = v___x_422_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v_a_419_);
lean_ctor_set(v_reuseFailAlloc_426_, 1, v_a_420_);
v___x_425_ = v_reuseFailAlloc_426_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
return v___x_425_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindThm___boxed(lean_object* v_stx_428_, lean_object* v_a_429_, lean_object* v_a_430_){
_start:
{
lean_object* v_res_431_; 
v_res_431_ = l_Lean_Fmt_fmtGrindThm(v_stx_428_, v_a_429_, v_a_430_);
lean_dec_ref(v_a_429_);
lean_dec(v_stx_428_);
return v_res_431_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1(){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_445_ = l_Lean_Fmt_fmtAttribute;
v___x_446_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__1));
v___x_447_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___closed__3));
v___x_448_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindThm___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_445_, v___x_446_, v___x_447_, v___x_448_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___boxed(lean_object* v_a_451_){
_start:
{
lean_object* v_res_452_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1();
v_res_452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_452_, 0, _res.v0);
}
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterIdent(lean_object* v_x_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
lean_object* v___x_463_; uint8_t v___x_464_; 
v___x_463_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterIdent___closed__1));
lean_inc(v_x_460_);
v___x_464_ = l_Lean_Syntax_isOfKind(v_x_460_, v___x_463_);
if (v___x_464_ == 0)
{
lean_object* v___x_465_; lean_object* v___x_466_; 
lean_dec(v_x_460_);
v___x_465_ = l_Lean_Fmt_Error_partialFormatter;
v___x_466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_466_, 0, v___x_465_);
lean_ctor_set(v___x_466_, 1, v_a_462_);
return v___x_466_;
}
else
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v___x_470_; 
v___x_467_ = lean_unsigned_to_nat(0u);
v___x_468_ = l_Lean_Syntax_getArg(v_x_460_, v___x_467_);
lean_dec(v_x_460_);
v___x_469_ = ((lean_object*)(l_Lean_Fmt_fmtGrindErase___closed__3));
lean_inc(v___x_468_);
v___x_470_ = l_Lean_Syntax_isOfKind(v___x_468_, v___x_469_);
if (v___x_470_ == 0)
{
lean_object* v___x_471_; lean_object* v___x_472_; 
lean_dec(v___x_468_);
v___x_471_ = l_Lean_Fmt_Error_partialFormatter;
v___x_472_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
lean_ctor_set(v___x_472_, 1, v_a_462_);
return v___x_472_;
}
else
{
lean_object* v___x_473_; 
v___x_473_ = l_Lean_Fmt_fmt(v___x_468_, v_a_461_, v_a_462_);
return v___x_473_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterIdent___boxed(lean_object* v_x_474_, lean_object* v_a_475_, lean_object* v_a_476_){
_start:
{
lean_object* v_res_477_; 
v_res_477_ = l_Lean_Fmt_fmtGrindFilterIdent(v_x_474_, v_a_475_, v_a_476_);
lean_dec_ref(v_a_475_);
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1(){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_484_ = l_Lean_Fmt_fmtAttribute;
v___x_485_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterIdent___closed__1));
v___x_486_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___closed__1));
v___x_487_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterIdent___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_484_, v___x_485_, v___x_486_, v___x_487_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___boxed(lean_object* v_a_490_){
_start:
{
lean_object* v_res_491_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1();
v_res_491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_491_, 0, _res.v0);
}
return v_res_491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenCmp(lean_object* v_genTk_495_, lean_object* v_opTk_496_, lean_object* v_n_497_, lean_object* v_a_498_, lean_object* v_a_499_){
_start:
{
lean_object* v___x_500_; 
v___x_500_ = l_Lean_Fmt_fmt(v_genTk_495_, v_a_498_, v_a_499_);
if (lean_ptr_tag(v___x_500_) == 0)
{
lean_object* v_a_501_; lean_object* v_a_502_; lean_object* v___x_503_; 
v_a_501_ = lean_ctor_get(v___x_500_, 0);
lean_inc(v_a_501_);
v_a_502_ = lean_ctor_get(v___x_500_, 1);
lean_inc(v_a_502_);
lean_dec_ref_known(v___x_500_, 2);
v___x_503_ = l_Lean_Fmt_fmt(v_opTk_496_, v_a_498_, v_a_502_);
if (lean_ptr_tag(v___x_503_) == 0)
{
lean_object* v_a_504_; lean_object* v_a_505_; lean_object* v___x_506_; 
v_a_504_ = lean_ctor_get(v___x_503_, 0);
lean_inc(v_a_504_);
v_a_505_ = lean_ctor_get(v___x_503_, 1);
lean_inc(v_a_505_);
lean_dec_ref_known(v___x_503_, 2);
v___x_506_ = l_Lean_Fmt_fmt(v_n_497_, v_a_498_, v_a_505_);
if (lean_ptr_tag(v___x_506_) == 0)
{
lean_object* v_a_507_; lean_object* v_a_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_522_; 
v_a_507_ = lean_ctor_get(v___x_506_, 0);
v_a_508_ = lean_ctor_get(v___x_506_, 1);
v_isSharedCheck_522_ = !lean_is_exclusive(v___x_506_);
if (v_isSharedCheck_522_ == 0)
{
v___x_510_ = v___x_506_;
v_isShared_511_ = v_isSharedCheck_522_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_a_508_);
lean_inc(v_a_507_);
lean_dec(v___x_506_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_522_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_520_; 
v___x_512_ = lean_unsigned_to_nat(3u);
v___x_513_ = lean_mk_empty_array_with_capacity(v___x_512_);
v___x_514_ = lean_array_push(v___x_513_, v_a_501_);
v___x_515_ = lean_array_push(v___x_514_, v_a_504_);
v___x_516_ = lean_array_push(v___x_515_, v_a_507_);
v___x_517_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenCmp___closed__0));
v___x_518_ = l_Lean_Fmt_Layouts_infixOperator(v___x_516_, v___x_517_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 0, v___x_518_);
v___x_520_ = v___x_510_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_518_);
lean_ctor_set(v_reuseFailAlloc_521_, 1, v_a_508_);
v___x_520_ = v_reuseFailAlloc_521_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
return v___x_520_;
}
}
}
else
{
lean_dec(v_a_504_);
lean_dec(v_a_501_);
return v___x_506_;
}
}
else
{
lean_dec(v_a_501_);
lean_dec(v_n_497_);
return v___x_503_;
}
}
else
{
lean_dec(v_n_497_);
lean_dec(v_opTk_496_);
return v___x_500_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenCmp___boxed(lean_object* v_genTk_523_, lean_object* v_opTk_524_, lean_object* v_n_525_, lean_object* v_a_526_, lean_object* v_a_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l_Lean_Fmt_fmtGrindFilterGenCmp(v_genTk_523_, v_opTk_524_, v_n_525_, v_a_526_, v_a_527_);
lean_dec_ref(v_a_526_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLt(lean_object* v_x_539_, lean_object* v_a_540_, lean_object* v_a_541_){
_start:
{
lean_object* v___x_542_; uint8_t v___x_543_; 
v___x_542_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLt___closed__1));
lean_inc(v_x_539_);
v___x_543_ = l_Lean_Syntax_isOfKind(v_x_539_, v___x_542_);
if (v___x_543_ == 0)
{
lean_object* v___x_544_; lean_object* v___x_545_; 
lean_dec(v_x_539_);
v___x_544_ = l_Lean_Fmt_Error_partialFormatter;
v___x_545_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_545_, 0, v___x_544_);
lean_ctor_set(v___x_545_, 1, v_a_541_);
return v___x_545_;
}
else
{
lean_object* v___x_546_; lean_object* v_n_547_; lean_object* v___x_548_; uint8_t v___x_549_; 
v___x_546_ = lean_unsigned_to_nat(2u);
v_n_547_ = l_Lean_Syntax_getArg(v_x_539_, v___x_546_);
v___x_548_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLt___closed__3));
lean_inc(v_n_547_);
v___x_549_ = l_Lean_Syntax_isOfKind(v_n_547_, v___x_548_);
if (v___x_549_ == 0)
{
lean_object* v___x_550_; lean_object* v___x_551_; 
lean_dec(v_n_547_);
lean_dec(v_x_539_);
v___x_550_ = l_Lean_Fmt_Error_partialFormatter;
v___x_551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_551_, 0, v___x_550_);
lean_ctor_set(v___x_551_, 1, v_a_541_);
return v___x_551_;
}
else
{
lean_object* v___x_552_; lean_object* v_genTk_553_; lean_object* v___x_554_; lean_object* v_opTk_555_; lean_object* v___x_556_; 
v___x_552_ = lean_unsigned_to_nat(0u);
v_genTk_553_ = l_Lean_Syntax_getArg(v_x_539_, v___x_552_);
v___x_554_ = lean_unsigned_to_nat(1u);
v_opTk_555_ = l_Lean_Syntax_getArg(v_x_539_, v___x_554_);
lean_dec(v_x_539_);
v___x_556_ = l_Lean_Fmt_fmtGrindFilterGenCmp(v_genTk_553_, v_opTk_555_, v_n_547_, v_a_540_, v_a_541_);
return v___x_556_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLt___boxed(lean_object* v_x_557_, lean_object* v_a_558_, lean_object* v_a_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l_Lean_Fmt_fmtGrindFilterGenLt(v_x_557_, v_a_558_, v_a_559_);
lean_dec_ref(v_a_558_);
return v_res_560_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1(){
_start:
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_567_ = l_Lean_Fmt_fmtAttribute;
v___x_568_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLt___closed__1));
v___x_569_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___closed__1));
v___x_570_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterGenLt___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_567_, v___x_568_, v___x_569_, v___x_570_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___boxed(lean_object* v_a_573_){
_start:
{
lean_object* v_res_574_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1();
v_res_574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_574_, 0, _res.v0);
}
return v_res_574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenEq(lean_object* v_x_582_, lean_object* v_a_583_, lean_object* v_a_584_){
_start:
{
lean_object* v___x_585_; uint8_t v___x_586_; 
v___x_585_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenEq___closed__1));
lean_inc(v_x_582_);
v___x_586_ = l_Lean_Syntax_isOfKind(v_x_582_, v___x_585_);
if (v___x_586_ == 0)
{
lean_object* v___x_587_; lean_object* v___x_588_; 
lean_dec(v_x_582_);
v___x_587_ = l_Lean_Fmt_Error_partialFormatter;
v___x_588_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_588_, 0, v___x_587_);
lean_ctor_set(v___x_588_, 1, v_a_584_);
return v___x_588_;
}
else
{
lean_object* v___x_589_; lean_object* v_n_590_; lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_589_ = lean_unsigned_to_nat(2u);
v_n_590_ = l_Lean_Syntax_getArg(v_x_582_, v___x_589_);
v___x_591_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLt___closed__3));
lean_inc(v_n_590_);
v___x_592_ = l_Lean_Syntax_isOfKind(v_n_590_, v___x_591_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; lean_object* v___x_594_; 
lean_dec(v_n_590_);
lean_dec(v_x_582_);
v___x_593_ = l_Lean_Fmt_Error_partialFormatter;
v___x_594_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_593_);
lean_ctor_set(v___x_594_, 1, v_a_584_);
return v___x_594_;
}
else
{
lean_object* v___x_595_; lean_object* v_genTk_596_; lean_object* v___x_597_; lean_object* v_opTk_598_; lean_object* v___x_599_; 
v___x_595_ = lean_unsigned_to_nat(0u);
v_genTk_596_ = l_Lean_Syntax_getArg(v_x_582_, v___x_595_);
v___x_597_ = lean_unsigned_to_nat(1u);
v_opTk_598_ = l_Lean_Syntax_getArg(v_x_582_, v___x_597_);
lean_dec(v_x_582_);
v___x_599_ = l_Lean_Fmt_fmtGrindFilterGenCmp(v_genTk_596_, v_opTk_598_, v_n_590_, v_a_583_, v_a_584_);
return v___x_599_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenEq___boxed(lean_object* v_x_600_, lean_object* v_a_601_, lean_object* v_a_602_){
_start:
{
lean_object* v_res_603_; 
v_res_603_ = l_Lean_Fmt_fmtGrindFilterGenEq(v_x_600_, v_a_601_, v_a_602_);
lean_dec_ref(v_a_601_);
return v_res_603_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1(){
_start:
{
lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; 
v___x_610_ = l_Lean_Fmt_fmtAttribute;
v___x_611_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenEq___closed__1));
v___x_612_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___closed__1));
v___x_613_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterGenEq___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_610_, v___x_611_, v___x_612_, v___x_613_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___boxed(lean_object* v_a_616_){
_start:
{
lean_object* v_res_617_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1();
v_res_617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_617_, 0, _res.v0);
}
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenNe(lean_object* v_x_625_, lean_object* v_a_626_, lean_object* v_a_627_){
_start:
{
lean_object* v___x_628_; uint8_t v___x_629_; 
v___x_628_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenNe___closed__1));
lean_inc(v_x_625_);
v___x_629_ = l_Lean_Syntax_isOfKind(v_x_625_, v___x_628_);
if (v___x_629_ == 0)
{
lean_object* v___x_630_; lean_object* v___x_631_; 
lean_dec(v_x_625_);
v___x_630_ = l_Lean_Fmt_Error_partialFormatter;
v___x_631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_631_, 0, v___x_630_);
lean_ctor_set(v___x_631_, 1, v_a_627_);
return v___x_631_;
}
else
{
lean_object* v___x_632_; lean_object* v_n_633_; lean_object* v___x_634_; uint8_t v___x_635_; 
v___x_632_ = lean_unsigned_to_nat(2u);
v_n_633_ = l_Lean_Syntax_getArg(v_x_625_, v___x_632_);
v___x_634_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLt___closed__3));
lean_inc(v_n_633_);
v___x_635_ = l_Lean_Syntax_isOfKind(v_n_633_, v___x_634_);
if (v___x_635_ == 0)
{
lean_object* v___x_636_; lean_object* v___x_637_; 
lean_dec(v_n_633_);
lean_dec(v_x_625_);
v___x_636_ = l_Lean_Fmt_Error_partialFormatter;
v___x_637_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_637_, 0, v___x_636_);
lean_ctor_set(v___x_637_, 1, v_a_627_);
return v___x_637_;
}
else
{
lean_object* v___x_638_; lean_object* v_genTk_639_; lean_object* v___x_640_; lean_object* v_opTk_641_; lean_object* v___x_642_; 
v___x_638_ = lean_unsigned_to_nat(0u);
v_genTk_639_ = l_Lean_Syntax_getArg(v_x_625_, v___x_638_);
v___x_640_ = lean_unsigned_to_nat(1u);
v_opTk_641_ = l_Lean_Syntax_getArg(v_x_625_, v___x_640_);
lean_dec(v_x_625_);
v___x_642_ = l_Lean_Fmt_fmtGrindFilterGenCmp(v_genTk_639_, v_opTk_641_, v_n_633_, v_a_626_, v_a_627_);
return v___x_642_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenNe___boxed(lean_object* v_x_643_, lean_object* v_a_644_, lean_object* v_a_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_Lean_Fmt_fmtGrindFilterGenNe(v_x_643_, v_a_644_, v_a_645_);
lean_dec_ref(v_a_644_);
return v_res_646_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1(){
_start:
{
lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_653_ = l_Lean_Fmt_fmtAttribute;
v___x_654_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenNe___closed__1));
v___x_655_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___closed__1));
v___x_656_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterGenNe___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_653_, v___x_654_, v___x_655_, v___x_656_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___boxed(lean_object* v_a_659_){
_start:
{
lean_object* v_res_660_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1();
v_res_660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_660_, 0, _res.v0);
}
return v_res_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLe(lean_object* v_x_668_, lean_object* v_a_669_, lean_object* v_a_670_){
_start:
{
lean_object* v___x_671_; uint8_t v___x_672_; 
v___x_671_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLe___closed__1));
lean_inc(v_x_668_);
v___x_672_ = l_Lean_Syntax_isOfKind(v_x_668_, v___x_671_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; lean_object* v___x_674_; 
lean_dec(v_x_668_);
v___x_673_ = l_Lean_Fmt_Error_partialFormatter;
v___x_674_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_674_, 0, v___x_673_);
lean_ctor_set(v___x_674_, 1, v_a_670_);
return v___x_674_;
}
else
{
lean_object* v___x_675_; lean_object* v_n_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v___x_675_ = lean_unsigned_to_nat(2u);
v_n_676_ = l_Lean_Syntax_getArg(v_x_668_, v___x_675_);
v___x_677_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLt___closed__3));
lean_inc(v_n_676_);
v___x_678_ = l_Lean_Syntax_isOfKind(v_n_676_, v___x_677_);
if (v___x_678_ == 0)
{
lean_object* v___x_679_; lean_object* v___x_680_; 
lean_dec(v_n_676_);
lean_dec(v_x_668_);
v___x_679_ = l_Lean_Fmt_Error_partialFormatter;
v___x_680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_680_, 0, v___x_679_);
lean_ctor_set(v___x_680_, 1, v_a_670_);
return v___x_680_;
}
else
{
lean_object* v___x_681_; lean_object* v_genTk_682_; lean_object* v___x_683_; lean_object* v_opTk_684_; lean_object* v___x_685_; 
v___x_681_ = lean_unsigned_to_nat(0u);
v_genTk_682_ = l_Lean_Syntax_getArg(v_x_668_, v___x_681_);
v___x_683_ = lean_unsigned_to_nat(1u);
v_opTk_684_ = l_Lean_Syntax_getArg(v_x_668_, v___x_683_);
lean_dec(v_x_668_);
v___x_685_ = l_Lean_Fmt_fmtGrindFilterGenCmp(v_genTk_682_, v_opTk_684_, v_n_676_, v_a_669_, v_a_670_);
return v___x_685_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLe___boxed(lean_object* v_x_686_, lean_object* v_a_687_, lean_object* v_a_688_){
_start:
{
lean_object* v_res_689_; 
v_res_689_ = l_Lean_Fmt_fmtGrindFilterGenLe(v_x_686_, v_a_687_, v_a_688_);
lean_dec_ref(v_a_687_);
return v_res_689_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1(){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_696_ = l_Lean_Fmt_fmtAttribute;
v___x_697_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLe___closed__1));
v___x_698_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___closed__1));
v___x_699_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterGenLe___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_696_, v___x_697_, v___x_698_, v___x_699_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___boxed(lean_object* v_a_702_){
_start:
{
lean_object* v_res_703_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1();
v_res_703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_703_, 0, _res.v0);
}
return v_res_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLeAscii(lean_object* v_x_711_, lean_object* v_a_712_, lean_object* v_a_713_){
_start:
{
lean_object* v___x_714_; uint8_t v___x_715_; 
v___x_714_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1));
lean_inc(v_x_711_);
v___x_715_ = l_Lean_Syntax_isOfKind(v_x_711_, v___x_714_);
if (v___x_715_ == 0)
{
lean_object* v___x_716_; lean_object* v___x_717_; 
lean_dec(v_x_711_);
v___x_716_ = l_Lean_Fmt_Error_partialFormatter;
v___x_717_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_717_, 0, v___x_716_);
lean_ctor_set(v___x_717_, 1, v_a_713_);
return v___x_717_;
}
else
{
lean_object* v___x_718_; lean_object* v_n_719_; lean_object* v___x_720_; uint8_t v___x_721_; 
v___x_718_ = lean_unsigned_to_nat(2u);
v_n_719_ = l_Lean_Syntax_getArg(v_x_711_, v___x_718_);
v___x_720_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLt___closed__3));
lean_inc(v_n_719_);
v___x_721_ = l_Lean_Syntax_isOfKind(v_n_719_, v___x_720_);
if (v___x_721_ == 0)
{
lean_object* v___x_722_; lean_object* v___x_723_; 
lean_dec(v_n_719_);
lean_dec(v_x_711_);
v___x_722_ = l_Lean_Fmt_Error_partialFormatter;
v___x_723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_723_, 0, v___x_722_);
lean_ctor_set(v___x_723_, 1, v_a_713_);
return v___x_723_;
}
else
{
lean_object* v___x_724_; lean_object* v_genTk_725_; lean_object* v___x_726_; lean_object* v_opTk_727_; lean_object* v___x_728_; 
v___x_724_ = lean_unsigned_to_nat(0u);
v_genTk_725_ = l_Lean_Syntax_getArg(v_x_711_, v___x_724_);
v___x_726_ = lean_unsigned_to_nat(1u);
v_opTk_727_ = l_Lean_Syntax_getArg(v_x_711_, v___x_726_);
lean_dec(v_x_711_);
v___x_728_ = l_Lean_Fmt_fmtGrindFilterGenCmp(v_genTk_725_, v_opTk_727_, v_n_719_, v_a_712_, v_a_713_);
return v___x_728_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenLeAscii___boxed(lean_object* v_x_729_, lean_object* v_a_730_, lean_object* v_a_731_){
_start:
{
lean_object* v_res_732_; 
v_res_732_ = l_Lean_Fmt_fmtGrindFilterGenLeAscii(v_x_729_, v_a_730_, v_a_731_);
lean_dec_ref(v_a_730_);
return v_res_732_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1(){
_start:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_739_ = l_Lean_Fmt_fmtAttribute;
v___x_740_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLeAscii___closed__1));
v___x_741_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___closed__1));
v___x_742_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterGenLeAscii___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_739_, v___x_740_, v___x_741_, v___x_742_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___boxed(lean_object* v_a_745_){
_start:
{
lean_object* v_res_746_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1();
v_res_746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_746_, 0, _res.v0);
}
return v_res_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGt(lean_object* v_x_754_, lean_object* v_a_755_, lean_object* v_a_756_){
_start:
{
lean_object* v___x_757_; uint8_t v___x_758_; 
v___x_757_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenGt___closed__1));
lean_inc(v_x_754_);
v___x_758_ = l_Lean_Syntax_isOfKind(v_x_754_, v___x_757_);
if (v___x_758_ == 0)
{
lean_object* v___x_759_; lean_object* v___x_760_; 
lean_dec(v_x_754_);
v___x_759_ = l_Lean_Fmt_Error_partialFormatter;
v___x_760_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_760_, 0, v___x_759_);
lean_ctor_set(v___x_760_, 1, v_a_756_);
return v___x_760_;
}
else
{
lean_object* v___x_761_; lean_object* v_n_762_; lean_object* v___x_763_; uint8_t v___x_764_; 
v___x_761_ = lean_unsigned_to_nat(2u);
v_n_762_ = l_Lean_Syntax_getArg(v_x_754_, v___x_761_);
v___x_763_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLt___closed__3));
lean_inc(v_n_762_);
v___x_764_ = l_Lean_Syntax_isOfKind(v_n_762_, v___x_763_);
if (v___x_764_ == 0)
{
lean_object* v___x_765_; lean_object* v___x_766_; 
lean_dec(v_n_762_);
lean_dec(v_x_754_);
v___x_765_ = l_Lean_Fmt_Error_partialFormatter;
v___x_766_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_766_, 0, v___x_765_);
lean_ctor_set(v___x_766_, 1, v_a_756_);
return v___x_766_;
}
else
{
lean_object* v___x_767_; lean_object* v_genTk_768_; lean_object* v___x_769_; lean_object* v_opTk_770_; lean_object* v___x_771_; 
v___x_767_ = lean_unsigned_to_nat(0u);
v_genTk_768_ = l_Lean_Syntax_getArg(v_x_754_, v___x_767_);
v___x_769_ = lean_unsigned_to_nat(1u);
v_opTk_770_ = l_Lean_Syntax_getArg(v_x_754_, v___x_769_);
lean_dec(v_x_754_);
v___x_771_ = l_Lean_Fmt_fmtGrindFilterGenCmp(v_genTk_768_, v_opTk_770_, v_n_762_, v_a_755_, v_a_756_);
return v___x_771_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGt___boxed(lean_object* v_x_772_, lean_object* v_a_773_, lean_object* v_a_774_){
_start:
{
lean_object* v_res_775_; 
v_res_775_ = l_Lean_Fmt_fmtGrindFilterGenGt(v_x_772_, v_a_773_, v_a_774_);
lean_dec_ref(v_a_773_);
return v_res_775_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1(){
_start:
{
lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
v___x_782_ = l_Lean_Fmt_fmtAttribute;
v___x_783_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenGt___closed__1));
v___x_784_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___closed__1));
v___x_785_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterGenGt___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_782_, v___x_783_, v___x_784_, v___x_785_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___boxed(lean_object* v_a_788_){
_start:
{
lean_object* v_res_789_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1();
v_res_789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_789_, 0, _res.v0);
}
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGe(lean_object* v_x_797_, lean_object* v_a_798_, lean_object* v_a_799_){
_start:
{
lean_object* v___x_800_; uint8_t v___x_801_; 
v___x_800_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenGe___closed__1));
lean_inc(v_x_797_);
v___x_801_ = l_Lean_Syntax_isOfKind(v_x_797_, v___x_800_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; lean_object* v___x_803_; 
lean_dec(v_x_797_);
v___x_802_ = l_Lean_Fmt_Error_partialFormatter;
v___x_803_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_803_, 0, v___x_802_);
lean_ctor_set(v___x_803_, 1, v_a_799_);
return v___x_803_;
}
else
{
lean_object* v___x_804_; lean_object* v_n_805_; lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_804_ = lean_unsigned_to_nat(2u);
v_n_805_ = l_Lean_Syntax_getArg(v_x_797_, v___x_804_);
v___x_806_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLt___closed__3));
lean_inc(v_n_805_);
v___x_807_ = l_Lean_Syntax_isOfKind(v_n_805_, v___x_806_);
if (v___x_807_ == 0)
{
lean_object* v___x_808_; lean_object* v___x_809_; 
lean_dec(v_n_805_);
lean_dec(v_x_797_);
v___x_808_ = l_Lean_Fmt_Error_partialFormatter;
v___x_809_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_809_, 0, v___x_808_);
lean_ctor_set(v___x_809_, 1, v_a_799_);
return v___x_809_;
}
else
{
lean_object* v___x_810_; lean_object* v_genTk_811_; lean_object* v___x_812_; lean_object* v_opTk_813_; lean_object* v___x_814_; 
v___x_810_ = lean_unsigned_to_nat(0u);
v_genTk_811_ = l_Lean_Syntax_getArg(v_x_797_, v___x_810_);
v___x_812_ = lean_unsigned_to_nat(1u);
v_opTk_813_ = l_Lean_Syntax_getArg(v_x_797_, v___x_812_);
lean_dec(v_x_797_);
v___x_814_ = l_Lean_Fmt_fmtGrindFilterGenCmp(v_genTk_811_, v_opTk_813_, v_n_805_, v_a_798_, v_a_799_);
return v___x_814_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGe___boxed(lean_object* v_x_815_, lean_object* v_a_816_, lean_object* v_a_817_){
_start:
{
lean_object* v_res_818_; 
v_res_818_ = l_Lean_Fmt_fmtGrindFilterGenGe(v_x_815_, v_a_816_, v_a_817_);
lean_dec_ref(v_a_816_);
return v_res_818_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1(){
_start:
{
lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_825_ = l_Lean_Fmt_fmtAttribute;
v___x_826_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenGe___closed__1));
v___x_827_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___closed__1));
v___x_828_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterGenGe___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_825_, v___x_826_, v___x_827_, v___x_828_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___boxed(lean_object* v_a_831_){
_start:
{
lean_object* v_res_832_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1();
v_res_832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_832_, 0, _res.v0);
}
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGeAscii(lean_object* v_x_840_, lean_object* v_a_841_, lean_object* v_a_842_){
_start:
{
lean_object* v___x_843_; uint8_t v___x_844_; 
v___x_843_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1));
lean_inc(v_x_840_);
v___x_844_ = l_Lean_Syntax_isOfKind(v_x_840_, v___x_843_);
if (v___x_844_ == 0)
{
lean_object* v___x_845_; lean_object* v___x_846_; 
lean_dec(v_x_840_);
v___x_845_ = l_Lean_Fmt_Error_partialFormatter;
v___x_846_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_845_);
lean_ctor_set(v___x_846_, 1, v_a_842_);
return v___x_846_;
}
else
{
lean_object* v___x_847_; lean_object* v_n_848_; lean_object* v___x_849_; uint8_t v___x_850_; 
v___x_847_ = lean_unsigned_to_nat(2u);
v_n_848_ = l_Lean_Syntax_getArg(v_x_840_, v___x_847_);
v___x_849_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLt___closed__3));
lean_inc(v_n_848_);
v___x_850_ = l_Lean_Syntax_isOfKind(v_n_848_, v___x_849_);
if (v___x_850_ == 0)
{
lean_object* v___x_851_; lean_object* v___x_852_; 
lean_dec(v_n_848_);
lean_dec(v_x_840_);
v___x_851_ = l_Lean_Fmt_Error_partialFormatter;
v___x_852_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_852_, 0, v___x_851_);
lean_ctor_set(v___x_852_, 1, v_a_842_);
return v___x_852_;
}
else
{
lean_object* v___x_853_; lean_object* v_genTk_854_; lean_object* v___x_855_; lean_object* v_opTk_856_; lean_object* v___x_857_; 
v___x_853_ = lean_unsigned_to_nat(0u);
v_genTk_854_ = l_Lean_Syntax_getArg(v_x_840_, v___x_853_);
v___x_855_ = lean_unsigned_to_nat(1u);
v_opTk_856_ = l_Lean_Syntax_getArg(v_x_840_, v___x_855_);
lean_dec(v_x_840_);
v___x_857_ = l_Lean_Fmt_fmtGrindFilterGenCmp(v_genTk_854_, v_opTk_856_, v_n_848_, v_a_841_, v_a_842_);
return v___x_857_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterGenGeAscii___boxed(lean_object* v_x_858_, lean_object* v_a_859_, lean_object* v_a_860_){
_start:
{
lean_object* v_res_861_; 
v_res_861_ = l_Lean_Fmt_fmtGrindFilterGenGeAscii(v_x_858_, v_a_859_, v_a_860_);
lean_dec_ref(v_a_859_);
return v_res_861_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1(){
_start:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; 
v___x_868_ = l_Lean_Fmt_fmtAttribute;
v___x_869_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenGeAscii___closed__1));
v___x_870_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___closed__1));
v___x_871_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterGenGeAscii___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_868_, v___x_869_, v___x_870_, v___x_871_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___boxed(lean_object* v_a_874_){
_start:
{
lean_object* v_res_875_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1();
v_res_875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_875_, 0, _res.v0);
}
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterParen(lean_object* v_x_883_, lean_object* v_a_884_, lean_object* v_a_885_){
_start:
{
lean_object* v___x_886_; uint8_t v___x_887_; 
v___x_886_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterParen___closed__1));
lean_inc(v_x_883_);
v___x_887_ = l_Lean_Syntax_isOfKind(v_x_883_, v___x_886_);
if (v___x_887_ == 0)
{
lean_object* v___x_888_; lean_object* v___x_889_; 
lean_dec(v_x_883_);
v___x_888_ = l_Lean_Fmt_Error_partialFormatter;
v___x_889_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_889_, 0, v___x_888_);
lean_ctor_set(v___x_889_, 1, v_a_885_);
return v___x_889_;
}
else
{
lean_object* v___x_890_; lean_object* v_lbTk_891_; lean_object* v___x_892_; 
v___x_890_ = lean_unsigned_to_nat(0u);
v_lbTk_891_ = l_Lean_Syntax_getArg(v_x_883_, v___x_890_);
v___x_892_ = l_Lean_Fmt_fmt(v_lbTk_891_, v_a_884_, v_a_885_);
if (lean_ptr_tag(v___x_892_) == 0)
{
lean_object* v_a_893_; lean_object* v_a_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v_a_893_ = lean_ctor_get(v___x_892_, 0);
lean_inc(v_a_893_);
v_a_894_ = lean_ctor_get(v___x_892_, 1);
lean_inc(v_a_894_);
lean_dec_ref_known(v___x_892_, 2);
v___x_895_ = lean_unsigned_to_nat(1u);
v___x_896_ = l_Lean_Syntax_getArg(v_x_883_, v___x_895_);
v___x_897_ = l_Lean_Fmt_fmt(v___x_896_, v_a_884_, v_a_894_);
if (lean_ptr_tag(v___x_897_) == 0)
{
lean_object* v_a_898_; lean_object* v_a_899_; lean_object* v___x_900_; lean_object* v_rbTk_901_; lean_object* v___x_902_; 
v_a_898_ = lean_ctor_get(v___x_897_, 0);
lean_inc(v_a_898_);
v_a_899_ = lean_ctor_get(v___x_897_, 1);
lean_inc(v_a_899_);
lean_dec_ref_known(v___x_897_, 2);
v___x_900_ = lean_unsigned_to_nat(2u);
v_rbTk_901_ = l_Lean_Syntax_getArg(v_x_883_, v___x_900_);
lean_dec(v_x_883_);
v___x_902_ = l_Lean_Fmt_fmt(v_rbTk_901_, v_a_884_, v_a_899_);
if (lean_ptr_tag(v___x_902_) == 0)
{
lean_object* v_a_903_; lean_object* v_a_904_; lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_912_; 
v_a_903_ = lean_ctor_get(v___x_902_, 0);
v_a_904_ = lean_ctor_get(v___x_902_, 1);
v_isSharedCheck_912_ = !lean_is_exclusive(v___x_902_);
if (v_isSharedCheck_912_ == 0)
{
v___x_906_ = v___x_902_;
v_isShared_907_ = v_isSharedCheck_912_;
goto v_resetjp_905_;
}
else
{
lean_inc(v_a_904_);
lean_inc(v_a_903_);
lean_dec(v___x_902_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_912_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v___x_908_; lean_object* v___x_910_; 
v___x_908_ = l_Lean_Fmt_Layouts_parens(v_a_893_, v_a_898_, v_a_903_);
if (v_isShared_907_ == 0)
{
lean_ctor_set(v___x_906_, 0, v___x_908_);
v___x_910_ = v___x_906_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v___x_908_);
lean_ctor_set(v_reuseFailAlloc_911_, 1, v_a_904_);
v___x_910_ = v_reuseFailAlloc_911_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
return v___x_910_;
}
}
}
else
{
lean_dec(v_a_898_);
lean_dec(v_a_893_);
return v___x_902_;
}
}
else
{
lean_dec(v_a_893_);
lean_dec(v_x_883_);
return v___x_897_;
}
}
else
{
lean_dec(v_x_883_);
return v___x_892_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterParen___boxed(lean_object* v_x_913_, lean_object* v_a_914_, lean_object* v_a_915_){
_start:
{
lean_object* v_res_916_; 
v_res_916_ = l_Lean_Fmt_fmtGrindFilterParen(v_x_913_, v_a_914_, v_a_915_);
lean_dec_ref(v_a_914_);
return v_res_916_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1(){
_start:
{
lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; 
v___x_923_ = l_Lean_Fmt_fmtAttribute;
v___x_924_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterParen___closed__1));
v___x_925_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___closed__1));
v___x_926_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_923_, v___x_924_, v___x_925_, v___x_926_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___boxed(lean_object* v_a_929_){
_start:
{
lean_object* v_res_930_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1();
v_res_930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_930_, 0, _res.v0);
}
return v_res_930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterAnd(lean_object* v_x_938_, lean_object* v_a_939_, lean_object* v_a_940_){
_start:
{
lean_object* v___x_941_; uint8_t v___x_942_; 
v___x_941_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterAnd___closed__1));
lean_inc(v_x_938_);
v___x_942_ = l_Lean_Syntax_isOfKind(v_x_938_, v___x_941_);
if (v___x_942_ == 0)
{
lean_object* v___x_943_; lean_object* v___x_944_; 
lean_dec(v_x_938_);
v___x_943_ = l_Lean_Fmt_Error_partialFormatter;
v___x_944_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_944_, 0, v___x_943_);
lean_ctor_set(v___x_944_, 1, v_a_940_);
return v___x_944_;
}
else
{
lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; 
v___x_945_ = lean_unsigned_to_nat(0u);
v___x_946_ = l_Lean_Syntax_getArg(v_x_938_, v___x_945_);
v___x_947_ = l_Lean_Fmt_fmt(v___x_946_, v_a_939_, v_a_940_);
if (lean_ptr_tag(v___x_947_) == 0)
{
lean_object* v_a_948_; lean_object* v_a_949_; lean_object* v___x_950_; lean_object* v_opTk_951_; lean_object* v___x_952_; 
v_a_948_ = lean_ctor_get(v___x_947_, 0);
lean_inc(v_a_948_);
v_a_949_ = lean_ctor_get(v___x_947_, 1);
lean_inc(v_a_949_);
lean_dec_ref_known(v___x_947_, 2);
v___x_950_ = lean_unsigned_to_nat(1u);
v_opTk_951_ = l_Lean_Syntax_getArg(v_x_938_, v___x_950_);
v___x_952_ = l_Lean_Fmt_fmt(v_opTk_951_, v_a_939_, v_a_949_);
if (lean_ptr_tag(v___x_952_) == 0)
{
lean_object* v_a_953_; lean_object* v_a_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; 
v_a_953_ = lean_ctor_get(v___x_952_, 0);
lean_inc(v_a_953_);
v_a_954_ = lean_ctor_get(v___x_952_, 1);
lean_inc(v_a_954_);
lean_dec_ref_known(v___x_952_, 2);
v___x_955_ = lean_unsigned_to_nat(2u);
v___x_956_ = l_Lean_Syntax_getArg(v_x_938_, v___x_955_);
lean_dec(v_x_938_);
v___x_957_ = l_Lean_Fmt_fmt(v___x_956_, v_a_939_, v_a_954_);
if (lean_ptr_tag(v___x_957_) == 0)
{
lean_object* v_a_958_; lean_object* v_a_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_974_; 
v_a_958_ = lean_ctor_get(v___x_957_, 0);
v_a_959_ = lean_ctor_get(v___x_957_, 1);
v_isSharedCheck_974_ = !lean_is_exclusive(v___x_957_);
if (v_isSharedCheck_974_ == 0)
{
v___x_961_ = v___x_957_;
v_isShared_962_ = v_isSharedCheck_974_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_a_959_);
lean_inc(v_a_958_);
lean_dec(v___x_957_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_974_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; uint8_t v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_972_; 
v___x_963_ = lean_unsigned_to_nat(3u);
v___x_964_ = lean_mk_empty_array_with_capacity(v___x_963_);
v___x_965_ = lean_array_push(v___x_964_, v_a_948_);
v___x_966_ = lean_array_push(v___x_965_, v_a_953_);
v___x_967_ = lean_array_push(v___x_966_, v_a_958_);
v___x_968_ = 0;
v___x_969_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_969_, 0, v___x_942_);
lean_ctor_set_uint8(v___x_969_, 1, v___x_968_);
lean_ctor_set_uint8(v___x_969_, 2, v___x_942_);
lean_ctor_set_uint8(v___x_969_, 3, v___x_942_);
v___x_970_ = l_Lean_Fmt_Layouts_infixOperator(v___x_967_, v___x_969_);
lean_dec_ref_known(v___x_969_, 0);
if (v_isShared_962_ == 0)
{
lean_ctor_set(v___x_961_, 0, v___x_970_);
v___x_972_ = v___x_961_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v___x_970_);
lean_ctor_set(v_reuseFailAlloc_973_, 1, v_a_959_);
v___x_972_ = v_reuseFailAlloc_973_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
return v___x_972_;
}
}
}
else
{
lean_dec(v_a_953_);
lean_dec(v_a_948_);
return v___x_957_;
}
}
else
{
lean_dec(v_a_948_);
lean_dec(v_x_938_);
return v___x_952_;
}
}
else
{
lean_dec(v_x_938_);
return v___x_947_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterAnd___boxed(lean_object* v_x_975_, lean_object* v_a_976_, lean_object* v_a_977_){
_start:
{
lean_object* v_res_978_; 
v_res_978_ = l_Lean_Fmt_fmtGrindFilterAnd(v_x_975_, v_a_976_, v_a_977_);
lean_dec_ref(v_a_976_);
return v_res_978_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1(){
_start:
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; 
v___x_985_ = l_Lean_Fmt_fmtAttribute;
v___x_986_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterAnd___closed__1));
v___x_987_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___closed__1));
v___x_988_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterAnd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_985_, v___x_986_, v___x_987_, v___x_988_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___boxed(lean_object* v_a_991_){
_start:
{
lean_object* v_res_992_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1();
v_res_992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_992_, 0, _res.v0);
}
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterOr(lean_object* v_x_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_){
_start:
{
lean_object* v___x_1003_; uint8_t v___x_1004_; 
v___x_1003_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterOr___closed__1));
lean_inc(v_x_1000_);
v___x_1004_ = l_Lean_Syntax_isOfKind(v_x_1000_, v___x_1003_);
if (v___x_1004_ == 0)
{
lean_object* v___x_1005_; lean_object* v___x_1006_; 
lean_dec(v_x_1000_);
v___x_1005_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1006_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1006_, 0, v___x_1005_);
lean_ctor_set(v___x_1006_, 1, v_a_1002_);
return v___x_1006_;
}
else
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; 
v___x_1007_ = lean_unsigned_to_nat(0u);
v___x_1008_ = l_Lean_Syntax_getArg(v_x_1000_, v___x_1007_);
v___x_1009_ = l_Lean_Fmt_fmt(v___x_1008_, v_a_1001_, v_a_1002_);
if (lean_ptr_tag(v___x_1009_) == 0)
{
lean_object* v_a_1010_; lean_object* v_a_1011_; lean_object* v___x_1012_; lean_object* v_opTk_1013_; lean_object* v___x_1014_; 
v_a_1010_ = lean_ctor_get(v___x_1009_, 0);
lean_inc(v_a_1010_);
v_a_1011_ = lean_ctor_get(v___x_1009_, 1);
lean_inc(v_a_1011_);
lean_dec_ref_known(v___x_1009_, 2);
v___x_1012_ = lean_unsigned_to_nat(1u);
v_opTk_1013_ = l_Lean_Syntax_getArg(v_x_1000_, v___x_1012_);
v___x_1014_ = l_Lean_Fmt_fmt(v_opTk_1013_, v_a_1001_, v_a_1011_);
if (lean_ptr_tag(v___x_1014_) == 0)
{
lean_object* v_a_1015_; lean_object* v_a_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; 
v_a_1015_ = lean_ctor_get(v___x_1014_, 0);
lean_inc(v_a_1015_);
v_a_1016_ = lean_ctor_get(v___x_1014_, 1);
lean_inc(v_a_1016_);
lean_dec_ref_known(v___x_1014_, 2);
v___x_1017_ = lean_unsigned_to_nat(2u);
v___x_1018_ = l_Lean_Syntax_getArg(v_x_1000_, v___x_1017_);
lean_dec(v_x_1000_);
v___x_1019_ = l_Lean_Fmt_fmt(v___x_1018_, v_a_1001_, v_a_1016_);
if (lean_ptr_tag(v___x_1019_) == 0)
{
lean_object* v_a_1020_; lean_object* v_a_1021_; lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1036_; 
v_a_1020_ = lean_ctor_get(v___x_1019_, 0);
v_a_1021_ = lean_ctor_get(v___x_1019_, 1);
v_isSharedCheck_1036_ = !lean_is_exclusive(v___x_1019_);
if (v_isSharedCheck_1036_ == 0)
{
v___x_1023_ = v___x_1019_;
v_isShared_1024_ = v_isSharedCheck_1036_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_a_1021_);
lean_inc(v_a_1020_);
lean_dec(v___x_1019_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1036_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; uint8_t v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1034_; 
v___x_1025_ = lean_unsigned_to_nat(3u);
v___x_1026_ = lean_mk_empty_array_with_capacity(v___x_1025_);
v___x_1027_ = lean_array_push(v___x_1026_, v_a_1010_);
v___x_1028_ = lean_array_push(v___x_1027_, v_a_1015_);
v___x_1029_ = lean_array_push(v___x_1028_, v_a_1020_);
v___x_1030_ = 0;
v___x_1031_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1031_, 0, v___x_1004_);
lean_ctor_set_uint8(v___x_1031_, 1, v___x_1030_);
lean_ctor_set_uint8(v___x_1031_, 2, v___x_1004_);
lean_ctor_set_uint8(v___x_1031_, 3, v___x_1004_);
v___x_1032_ = l_Lean_Fmt_Layouts_infixOperator(v___x_1029_, v___x_1031_);
lean_dec_ref_known(v___x_1031_, 0);
if (v_isShared_1024_ == 0)
{
lean_ctor_set(v___x_1023_, 0, v___x_1032_);
v___x_1034_ = v___x_1023_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v___x_1032_);
lean_ctor_set(v_reuseFailAlloc_1035_, 1, v_a_1021_);
v___x_1034_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
return v___x_1034_;
}
}
}
else
{
lean_dec(v_a_1015_);
lean_dec(v_a_1010_);
return v___x_1019_;
}
}
else
{
lean_dec(v_a_1010_);
lean_dec(v_x_1000_);
return v___x_1014_;
}
}
else
{
lean_dec(v_x_1000_);
return v___x_1009_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterOr___boxed(lean_object* v_x_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_){
_start:
{
lean_object* v_res_1040_; 
v_res_1040_ = l_Lean_Fmt_fmtGrindFilterOr(v_x_1037_, v_a_1038_, v_a_1039_);
lean_dec_ref(v_a_1038_);
return v_res_1040_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1(){
_start:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1047_ = l_Lean_Fmt_fmtAttribute;
v___x_1048_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterOr___closed__1));
v___x_1049_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___closed__1));
v___x_1050_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterOr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1047_, v___x_1048_, v___x_1049_, v___x_1050_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___boxed(lean_object* v_a_1053_){
_start:
{
lean_object* v_res_1054_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1();
v_res_1054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1054_, 0, _res.v0);
}
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterNot(lean_object* v_x_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_){
_start:
{
lean_object* v___x_1065_; uint8_t v___x_1066_; 
v___x_1065_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterNot___closed__1));
lean_inc(v_x_1062_);
v___x_1066_ = l_Lean_Syntax_isOfKind(v_x_1062_, v___x_1065_);
if (v___x_1066_ == 0)
{
lean_object* v___x_1067_; lean_object* v___x_1068_; 
lean_dec(v_x_1062_);
v___x_1067_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1068_, 0, v___x_1067_);
lean_ctor_set(v___x_1068_, 1, v_a_1064_);
return v___x_1068_;
}
else
{
lean_object* v___x_1069_; lean_object* v_bangTk_1070_; lean_object* v___x_1071_; 
v___x_1069_ = lean_unsigned_to_nat(0u);
v_bangTk_1070_ = l_Lean_Syntax_getArg(v_x_1062_, v___x_1069_);
v___x_1071_ = l_Lean_Fmt_fmt(v_bangTk_1070_, v_a_1063_, v_a_1064_);
if (lean_ptr_tag(v___x_1071_) == 0)
{
lean_object* v_a_1072_; lean_object* v_a_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v_a_1072_ = lean_ctor_get(v___x_1071_, 0);
lean_inc(v_a_1072_);
v_a_1073_ = lean_ctor_get(v___x_1071_, 1);
lean_inc(v_a_1073_);
lean_dec_ref_known(v___x_1071_, 2);
v___x_1074_ = lean_unsigned_to_nat(1u);
v___x_1075_ = l_Lean_Syntax_getArg(v_x_1062_, v___x_1074_);
lean_dec(v_x_1062_);
v___x_1076_ = l_Lean_Fmt_fmt(v___x_1075_, v_a_1063_, v_a_1073_);
if (lean_ptr_tag(v___x_1076_) == 0)
{
lean_object* v_a_1077_; lean_object* v_a_1078_; lean_object* v___x_1080_; uint8_t v_isShared_1081_; uint8_t v_isSharedCheck_1087_; 
v_a_1077_ = lean_ctor_get(v___x_1076_, 0);
v_a_1078_ = lean_ctor_get(v___x_1076_, 1);
v_isSharedCheck_1087_ = !lean_is_exclusive(v___x_1076_);
if (v_isSharedCheck_1087_ == 0)
{
v___x_1080_ = v___x_1076_;
v_isShared_1081_ = v_isSharedCheck_1087_;
goto v_resetjp_1079_;
}
else
{
lean_inc(v_a_1078_);
lean_inc(v_a_1077_);
lean_dec(v___x_1076_);
v___x_1080_ = lean_box(0);
v_isShared_1081_ = v_isSharedCheck_1087_;
goto v_resetjp_1079_;
}
v_resetjp_1079_:
{
uint8_t v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1085_; 
v___x_1082_ = 1;
v___x_1083_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_1072_, v_a_1077_, v___x_1082_);
if (v_isShared_1081_ == 0)
{
lean_ctor_set(v___x_1080_, 0, v___x_1083_);
v___x_1085_ = v___x_1080_;
goto v_reusejp_1084_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v___x_1083_);
lean_ctor_set(v_reuseFailAlloc_1086_, 1, v_a_1078_);
v___x_1085_ = v_reuseFailAlloc_1086_;
goto v_reusejp_1084_;
}
v_reusejp_1084_:
{
return v___x_1085_;
}
}
}
else
{
lean_dec(v_a_1072_);
return v___x_1076_;
}
}
else
{
lean_dec(v_x_1062_);
return v___x_1071_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilterNot___boxed(lean_object* v_x_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_){
_start:
{
lean_object* v_res_1091_; 
v_res_1091_ = l_Lean_Fmt_fmtGrindFilterNot(v_x_1088_, v_a_1089_, v_a_1090_);
lean_dec_ref(v_a_1089_);
return v_res_1091_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1(){
_start:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1098_ = l_Lean_Fmt_fmtAttribute;
v___x_1099_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterNot___closed__1));
v___x_1100_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___closed__1));
v___x_1101_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilterNot___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1098_, v___x_1099_, v___x_1100_, v___x_1101_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___boxed(lean_object* v_a_1104_){
_start:
{
lean_object* v_res_1105_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1();
v_res_1105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1105_, 0, _res.v0);
}
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilter(lean_object* v_x_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_){
_start:
{
lean_object* v___x_1116_; uint8_t v___x_1117_; 
v___x_1116_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilter___closed__1));
lean_inc(v_x_1113_);
v___x_1117_ = l_Lean_Syntax_isOfKind(v_x_1113_, v___x_1116_);
if (v___x_1117_ == 0)
{
lean_object* v___x_1118_; lean_object* v___x_1119_; 
lean_dec(v_x_1113_);
v___x_1118_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1118_);
lean_ctor_set(v___x_1119_, 1, v_a_1115_);
return v___x_1119_;
}
else
{
lean_object* v___x_1120_; lean_object* v___x_1121_; uint8_t v___x_1122_; 
v___x_1120_ = lean_unsigned_to_nat(0u);
v___x_1121_ = l_Lean_Syntax_getArg(v_x_1113_, v___x_1120_);
lean_dec(v_x_1113_);
v___x_1122_ = l_Lean_Syntax_isNone(v___x_1121_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; uint8_t v___x_1124_; 
v___x_1123_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1121_);
v___x_1124_ = l_Lean_Syntax_matchesNull(v___x_1121_, v___x_1123_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; lean_object* v___x_1126_; 
lean_dec(v___x_1121_);
v___x_1125_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1126_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1126_, 0, v___x_1125_);
lean_ctor_set(v___x_1126_, 1, v_a_1115_);
return v___x_1126_;
}
else
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1127_ = l_Lean_Syntax_getArg(v___x_1121_, v___x_1120_);
lean_dec(v___x_1121_);
v___x_1128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1128_, 0, v___x_1127_);
v___x_1129_ = l_Lean_Fmt_fmt_x3f(v___x_1128_, v_a_1114_, v_a_1115_);
return v___x_1129_;
}
}
else
{
lean_object* v___x_1130_; lean_object* v___x_1131_; 
lean_dec(v___x_1121_);
v___x_1130_ = lean_box(0);
v___x_1131_ = l_Lean_Fmt_fmt_x3f(v___x_1130_, v_a_1114_, v_a_1115_);
return v___x_1131_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFilter___boxed(lean_object* v_x_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_Lean_Fmt_fmtGrindFilter(v_x_1132_, v_a_1133_, v_a_1134_);
lean_dec_ref(v_a_1133_);
return v_res_1135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1(){
_start:
{
lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1142_ = l_Lean_Fmt_fmtAttribute;
v___x_1143_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilter___closed__1));
v___x_1144_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___closed__1));
v___x_1145_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFilter___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1142_, v___x_1143_, v___x_1144_, v___x_1145_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___boxed(lean_object* v_a_1148_){
_start:
{
lean_object* v_res_1149_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1();
v_res_1149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1149_, 0, _res.v0);
}
return v_res_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefAnchor(lean_object* v_x_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_){
_start:
{
lean_object* v___x_1160_; uint8_t v___x_1161_; 
v___x_1160_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRefAnchor___closed__1));
lean_inc(v_x_1157_);
v___x_1161_ = l_Lean_Syntax_isOfKind(v_x_1157_, v___x_1160_);
if (v___x_1161_ == 0)
{
lean_object* v___x_1162_; lean_object* v___x_1163_; 
lean_dec(v_x_1157_);
v___x_1162_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1163_, 0, v___x_1162_);
lean_ctor_set(v___x_1163_, 1, v_a_1159_);
return v___x_1163_;
}
else
{
lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; uint8_t v___x_1167_; 
v___x_1164_ = lean_unsigned_to_nat(0u);
v___x_1165_ = l_Lean_Syntax_getArg(v_x_1157_, v___x_1164_);
lean_dec(v_x_1157_);
v___x_1166_ = ((lean_object*)(l_Lean_Fmt_fmtGrindAnchor___closed__4));
lean_inc(v___x_1165_);
v___x_1167_ = l_Lean_Syntax_isOfKind(v___x_1165_, v___x_1166_);
if (v___x_1167_ == 0)
{
lean_object* v___x_1168_; lean_object* v___x_1169_; 
lean_dec(v___x_1165_);
v___x_1168_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1169_, 0, v___x_1168_);
lean_ctor_set(v___x_1169_, 1, v_a_1159_);
return v___x_1169_;
}
else
{
lean_object* v___x_1170_; 
v___x_1170_ = l_Lean_Fmt_fmt(v___x_1165_, v_a_1158_, v_a_1159_);
return v___x_1170_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefAnchor___boxed(lean_object* v_x_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_){
_start:
{
lean_object* v_res_1174_; 
v_res_1174_ = l_Lean_Fmt_fmtGrindRefAnchor(v_x_1171_, v_a_1172_, v_a_1173_);
lean_dec_ref(v_a_1172_);
return v_res_1174_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1(){
_start:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
v___x_1181_ = l_Lean_Fmt_fmtAttribute;
v___x_1182_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRefAnchor___closed__1));
v___x_1183_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___closed__1));
v___x_1184_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindRefAnchor___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1181_, v___x_1182_, v___x_1183_, v___x_1184_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___boxed(lean_object* v_a_1187_){
_start:
{
lean_object* v_res_1188_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1();
v_res_1188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1188_, 0, _res.v0);
}
return v_res_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefAnchordOrd(lean_object* v_x_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_){
_start:
{
lean_object* v___x_1199_; uint8_t v___x_1200_; 
v___x_1199_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1));
lean_inc(v_x_1196_);
v___x_1200_ = l_Lean_Syntax_isOfKind(v_x_1196_, v___x_1199_);
if (v___x_1200_ == 0)
{
lean_object* v___x_1201_; lean_object* v___x_1202_; 
lean_dec(v_x_1196_);
v___x_1201_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1201_);
lean_ctor_set(v___x_1202_, 1, v_a_1198_);
return v___x_1202_;
}
else
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___x_1203_ = lean_unsigned_to_nat(0u);
v___x_1204_ = l_Lean_Syntax_getArg(v_x_1196_, v___x_1203_);
v___x_1205_ = l_Lean_Fmt_fmt(v___x_1204_, v_a_1197_, v_a_1198_);
if (lean_ptr_tag(v___x_1205_) == 0)
{
lean_object* v_a_1206_; lean_object* v_a_1207_; lean_object* v___x_1208_; lean_object* v_slashTk_1209_; lean_object* v___x_1210_; 
v_a_1206_ = lean_ctor_get(v___x_1205_, 0);
lean_inc(v_a_1206_);
v_a_1207_ = lean_ctor_get(v___x_1205_, 1);
lean_inc(v_a_1207_);
lean_dec_ref_known(v___x_1205_, 2);
v___x_1208_ = lean_unsigned_to_nat(1u);
v_slashTk_1209_ = l_Lean_Syntax_getArg(v_x_1196_, v___x_1208_);
v___x_1210_ = l_Lean_Fmt_fmt(v_slashTk_1209_, v_a_1197_, v_a_1207_);
if (lean_ptr_tag(v___x_1210_) == 0)
{
lean_object* v_a_1211_; lean_object* v_a_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v_a_1211_ = lean_ctor_get(v___x_1210_, 0);
lean_inc(v_a_1211_);
v_a_1212_ = lean_ctor_get(v___x_1210_, 1);
lean_inc(v_a_1212_);
lean_dec_ref_known(v___x_1210_, 2);
v___x_1213_ = lean_unsigned_to_nat(2u);
v___x_1214_ = l_Lean_Syntax_getArg(v_x_1196_, v___x_1213_);
lean_dec(v_x_1196_);
v___x_1215_ = l_Lean_Fmt_fmt(v___x_1214_, v_a_1197_, v_a_1212_);
if (lean_ptr_tag(v___x_1215_) == 0)
{
lean_object* v_a_1216_; lean_object* v_a_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1230_; 
v_a_1216_ = lean_ctor_get(v___x_1215_, 0);
v_a_1217_ = lean_ctor_get(v___x_1215_, 1);
v_isSharedCheck_1230_ = !lean_is_exclusive(v___x_1215_);
if (v_isSharedCheck_1230_ == 0)
{
v___x_1219_ = v___x_1215_;
v_isShared_1220_ = v_isSharedCheck_1230_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_a_1217_);
lean_inc(v_a_1216_);
lean_dec(v___x_1215_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1230_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1228_; 
v___x_1221_ = lean_unsigned_to_nat(3u);
v___x_1222_ = lean_mk_empty_array_with_capacity(v___x_1221_);
v___x_1223_ = lean_array_push(v___x_1222_, v_a_1206_);
v___x_1224_ = lean_array_push(v___x_1223_, v_a_1211_);
v___x_1225_ = lean_array_push(v___x_1224_, v_a_1216_);
v___x_1226_ = l_Lean_Fmt_Layouts_atomicInfixOperator(v___x_1225_);
lean_dec_ref(v___x_1225_);
if (v_isShared_1220_ == 0)
{
lean_ctor_set(v___x_1219_, 0, v___x_1226_);
v___x_1228_ = v___x_1219_;
goto v_reusejp_1227_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v___x_1226_);
lean_ctor_set(v_reuseFailAlloc_1229_, 1, v_a_1217_);
v___x_1228_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1227_;
}
v_reusejp_1227_:
{
return v___x_1228_;
}
}
}
else
{
lean_dec(v_a_1211_);
lean_dec(v_a_1206_);
return v___x_1215_;
}
}
else
{
lean_dec(v_a_1206_);
lean_dec(v_x_1196_);
return v___x_1210_;
}
}
else
{
lean_dec(v_x_1196_);
return v___x_1205_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefAnchordOrd___boxed(lean_object* v_x_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_){
_start:
{
lean_object* v_res_1234_; 
v_res_1234_ = l_Lean_Fmt_fmtGrindRefAnchordOrd(v_x_1231_, v_a_1232_, v_a_1233_);
lean_dec_ref(v_a_1232_);
return v_res_1234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1(){
_start:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; 
v___x_1241_ = l_Lean_Fmt_fmtAttribute;
v___x_1242_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRefAnchordOrd___closed__1));
v___x_1243_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___closed__1));
v___x_1244_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindRefAnchordOrd___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1241_, v___x_1242_, v___x_1243_, v___x_1244_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___boxed(lean_object* v_a_1247_){
_start:
{
lean_object* v_res_1248_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1();
v_res_1248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1248_, 0, _res.v0);
}
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefTerm(lean_object* v_x_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_){
_start:
{
lean_object* v___x_1259_; uint8_t v___x_1260_; 
v___x_1259_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRefTerm___closed__1));
lean_inc(v_x_1256_);
v___x_1260_ = l_Lean_Syntax_isOfKind(v_x_1256_, v___x_1259_);
if (v___x_1260_ == 0)
{
lean_object* v___x_1261_; lean_object* v___x_1262_; 
lean_dec(v_x_1256_);
v___x_1261_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1261_);
lean_ctor_set(v___x_1262_, 1, v_a_1258_);
return v___x_1262_;
}
else
{
lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1263_ = lean_unsigned_to_nat(0u);
v___x_1264_ = l_Lean_Syntax_getArg(v_x_1256_, v___x_1263_);
lean_dec(v_x_1256_);
v___x_1265_ = l_Lean_Fmt_fmt(v___x_1264_, v_a_1257_, v_a_1258_);
return v___x_1265_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRefTerm___boxed(lean_object* v_x_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_){
_start:
{
lean_object* v_res_1269_; 
v_res_1269_ = l_Lean_Fmt_fmtGrindRefTerm(v_x_1266_, v_a_1267_, v_a_1268_);
lean_dec_ref(v_a_1267_);
return v_res_1269_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1(){
_start:
{
lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; 
v___x_1276_ = l_Lean_Fmt_fmtAttribute;
v___x_1277_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRefTerm___closed__1));
v___x_1278_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___closed__1));
v___x_1279_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindRefTerm___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1276_, v___x_1277_, v___x_1278_, v___x_1279_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___boxed(lean_object* v_a_1282_){
_start:
{
lean_object* v_res_1283_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1();
v_res_1283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1283_, 0, _res.v0);
}
return v_res_1283_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtGrindStep___closed__1(void){
_start:
{
lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1285_ = ((lean_object*)(l_Lean_Fmt_fmtGrindStep___closed__0));
v___x_1286_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_1287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1286_);
lean_ctor_set(v___x_1287_, 1, v___x_1285_);
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindStep(lean_object* v_x_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_){
_start:
{
lean_object* v___y_1299_; lean_object* v___y_1300_; lean_object* v___y_1301_; lean_object* v___y_1302_; lean_object* v___y_1303_; lean_object* v___y_1331_; lean_object* v___y_1332_; lean_object* v___y_1333_; lean_object* v___y_1334_; lean_object* v___x_1336_; uint8_t v___x_1337_; 
v___x_1336_ = ((lean_object*)(l_Lean_Fmt_fmtGrindStep___closed__3));
lean_inc(v_x_1295_);
v___x_1337_ = l_Lean_Syntax_isOfKind(v_x_1295_, v___x_1336_);
if (v___x_1337_ == 0)
{
lean_object* v___x_1338_; lean_object* v___x_1339_; 
lean_dec(v_x_1295_);
v___x_1338_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
lean_ctor_set(v___x_1339_, 1, v_a_1297_);
return v___x_1339_;
}
else
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v_pipeTk_x3f_1343_; lean_object* v_f_x3f_1344_; lean_object* v___y_1345_; lean_object* v___y_1346_; lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; 
v___x_1340_ = lean_unsigned_to_nat(0u);
v___x_1341_ = l_Lean_Syntax_getArg(v_x_1295_, v___x_1340_);
v___x_1366_ = lean_unsigned_to_nat(1u);
v___x_1367_ = l_Lean_Syntax_getArg(v_x_1295_, v___x_1366_);
lean_dec(v_x_1295_);
v___x_1368_ = l_Lean_Syntax_isNone(v___x_1367_);
if (v___x_1368_ == 0)
{
lean_object* v___x_1369_; uint8_t v___x_1370_; 
v___x_1369_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1367_);
v___x_1370_ = l_Lean_Syntax_matchesNull(v___x_1367_, v___x_1369_);
if (v___x_1370_ == 0)
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
lean_dec(v___x_1367_);
lean_dec(v___x_1341_);
v___x_1371_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1372_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1371_);
lean_ctor_set(v___x_1372_, 1, v_a_1297_);
return v___x_1372_;
}
else
{
lean_object* v_pipeTk_x3f_1373_; lean_object* v_f_x3f_1375_; lean_object* v___y_1376_; lean_object* v___y_1377_; lean_object* v___x_1380_; uint8_t v___x_1381_; 
v_pipeTk_x3f_1373_ = l_Lean_Syntax_getArg(v___x_1367_, v___x_1340_);
v___x_1380_ = l_Lean_Syntax_getArg(v___x_1367_, v___x_1366_);
lean_dec(v___x_1367_);
v___x_1381_ = l_Lean_Syntax_isNone(v___x_1380_);
if (v___x_1381_ == 0)
{
uint8_t v___x_1382_; 
lean_inc(v___x_1380_);
v___x_1382_ = l_Lean_Syntax_matchesNull(v___x_1380_, v___x_1366_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
lean_dec(v___x_1380_);
lean_dec(v_pipeTk_x3f_1373_);
lean_dec(v___x_1341_);
v___x_1383_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1383_);
lean_ctor_set(v___x_1384_, 1, v_a_1297_);
return v___x_1384_;
}
else
{
lean_object* v_f_x3f_1385_; lean_object* v___x_1386_; 
v_f_x3f_1385_ = l_Lean_Syntax_getArg(v___x_1380_, v___x_1340_);
lean_dec(v___x_1380_);
v___x_1386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1386_, 0, v_f_x3f_1385_);
v_f_x3f_1375_ = v___x_1386_;
v___y_1376_ = v_a_1296_;
v___y_1377_ = v_a_1297_;
goto v___jp_1374_;
}
}
else
{
lean_object* v___x_1387_; 
lean_dec(v___x_1380_);
v___x_1387_ = lean_box(0);
v_f_x3f_1375_ = v___x_1387_;
v___y_1376_ = v_a_1296_;
v___y_1377_ = v_a_1297_;
goto v___jp_1374_;
}
v___jp_1374_:
{
lean_object* v___x_1378_; lean_object* v___x_1379_; 
v___x_1378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1378_, 0, v_pipeTk_x3f_1373_);
v___x_1379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1379_, 0, v_f_x3f_1375_);
v_pipeTk_x3f_1343_ = v___x_1378_;
v_f_x3f_1344_ = v___x_1379_;
v___y_1345_ = v___y_1376_;
v___y_1346_ = v___y_1377_;
goto v___jp_1342_;
}
}
}
else
{
lean_object* v___x_1388_; 
lean_dec(v___x_1367_);
v___x_1388_ = lean_box(0);
v_pipeTk_x3f_1343_ = v___x_1388_;
v_f_x3f_1344_ = v___x_1388_;
v___y_1345_ = v_a_1296_;
v___y_1346_ = v_a_1297_;
goto v___jp_1342_;
}
v___jp_1342_:
{
lean_object* v___x_1347_; 
v___x_1347_ = l_Lean_Fmt_fmt(v___x_1341_, v___y_1345_, v___y_1346_);
if (lean_ptr_tag(v___x_1347_) == 0)
{
lean_object* v_a_1348_; lean_object* v_a_1349_; lean_object* v___x_1350_; 
v_a_1348_ = lean_ctor_get(v___x_1347_, 0);
lean_inc(v_a_1348_);
v_a_1349_ = lean_ctor_get(v___x_1347_, 1);
lean_inc(v_a_1349_);
lean_dec_ref_known(v___x_1347_, 2);
v___x_1350_ = l_Lean_Fmt_fmt_x3f(v_pipeTk_x3f_1343_, v___y_1345_, v_a_1349_);
if (lean_ptr_tag(v___x_1350_) == 0)
{
if (!lean_is_scalar(v_f_x3f_1344_))
{
lean_object* v_val_1353_; 
v_val_1353_ = lean_ctor_get(v_f_x3f_1344_, 0);
lean_inc(v_val_1353_);
lean_dec_ref_known(v_f_x3f_1344_, 1);
if (!lean_is_scalar(v_val_1353_))
{
lean_object* v_a_1356_; lean_object* v_a_1357_; lean_object* v_val_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1365_; 
v_a_1356_ = lean_ctor_get(v___x_1350_, 0);
lean_inc(v_a_1356_);
v_a_1357_ = lean_ctor_get(v___x_1350_, 1);
lean_inc(v_a_1357_);
lean_dec_ref_known(v___x_1350_, 2);
v_val_1358_ = lean_ctor_get(v_val_1353_, 0);
v_isSharedCheck_1365_ = !lean_is_exclusive(v_val_1353_);
if (v_isSharedCheck_1365_ == 0)
{
v___x_1360_ = v_val_1353_;
v_isShared_1361_ = v_isSharedCheck_1365_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_val_1358_);
lean_dec(v_val_1353_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1365_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v___x_1363_; 
if (v_isShared_1361_ == 0)
{
v___x_1363_ = v___x_1360_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v_val_1358_);
v___x_1363_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
v___y_1299_ = v_a_1356_;
v___y_1300_ = v___y_1345_;
v___y_1301_ = v_a_1348_;
v___y_1302_ = v_a_1357_;
v___y_1303_ = v___x_1363_;
goto v___jp_1298_;
}
}
}
else
{
lean_object* v_a_1354_; lean_object* v_a_1355_; 
v_a_1354_ = lean_ctor_get(v___x_1350_, 0);
lean_inc(v_a_1354_);
v_a_1355_ = lean_ctor_get(v___x_1350_, 1);
lean_inc(v_a_1355_);
lean_dec_ref_known(v___x_1350_, 2);
v___y_1331_ = v___y_1345_;
v___y_1332_ = v_a_1354_;
v___y_1333_ = v_a_1348_;
v___y_1334_ = v_a_1355_;
goto v___jp_1330_;
}
}
else
{
lean_object* v_a_1351_; lean_object* v_a_1352_; 
v_a_1351_ = lean_ctor_get(v___x_1350_, 0);
lean_inc(v_a_1351_);
v_a_1352_ = lean_ctor_get(v___x_1350_, 1);
lean_inc(v_a_1352_);
lean_dec_ref_known(v___x_1350_, 2);
v___y_1331_ = v___y_1345_;
v___y_1332_ = v_a_1351_;
v___y_1333_ = v_a_1348_;
v___y_1334_ = v_a_1352_;
goto v___jp_1330_;
}
}
else
{
lean_dec(v_a_1348_);
lean_dec(v_f_x3f_1344_);
return v___x_1350_;
}
}
else
{
lean_dec(v_f_x3f_1344_);
lean_dec(v_pipeTk_x3f_1343_);
return v___x_1347_;
}
}
}
v___jp_1298_:
{
lean_object* v___x_1304_; 
v___x_1304_ = l_Lean_Fmt_fmt_x3f(v___y_1303_, v___y_1300_, v___y_1302_);
if (lean_ptr_tag(v___x_1304_) == 0)
{
lean_object* v_a_1305_; lean_object* v_a_1306_; lean_object* v___x_1308_; uint8_t v_isShared_1309_; uint8_t v_isSharedCheck_1329_; 
v_a_1305_ = lean_ctor_get(v___x_1304_, 0);
v_a_1306_ = lean_ctor_get(v___x_1304_, 1);
v_isSharedCheck_1329_ = !lean_is_exclusive(v___x_1304_);
if (v_isSharedCheck_1329_ == 0)
{
v___x_1308_ = v___x_1304_;
v_isShared_1309_ = v_isSharedCheck_1329_;
goto v_resetjp_1307_;
}
else
{
lean_inc(v_a_1306_);
lean_inc(v_a_1305_);
lean_dec(v___x_1304_);
v___x_1308_ = lean_box(0);
v_isShared_1309_ = v_isSharedCheck_1329_;
goto v_resetjp_1307_;
}
v_resetjp_1307_:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1327_; 
v___x_1310_ = lean_unsigned_to_nat(2u);
v___x_1311_ = lean_mk_empty_array_with_capacity(v___x_1310_);
lean_inc_ref(v___x_1311_);
v___x_1312_ = lean_array_push(v___x_1311_, v___y_1299_);
v___x_1313_ = lean_array_push(v___x_1312_, v_a_1305_);
v___x_1314_ = l_Lean_Fmt_Layouts_softSpacedAtomic(v___x_1313_);
lean_dec_ref(v___x_1313_);
v___x_1315_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1314_);
v___x_1316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1316_, 0, v___y_1301_);
v___x_1317_ = lean_obj_once(&l_Lean_Fmt_fmtGrindStep___closed__1, &l_Lean_Fmt_fmtGrindStep___closed__1_once, _init_l_Lean_Fmt_fmtGrindStep___closed__1);
v___x_1318_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_1316_, v___x_1317_);
v___x_1319_ = lean_box(0);
v___x_1320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1315_);
v___x_1321_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1319_);
lean_ctor_set(v___x_1321_, 1, v___x_1320_);
lean_ctor_set(v___x_1321_, 2, v___x_1319_);
v___x_1322_ = lean_array_push(v___x_1311_, v___x_1318_);
v___x_1323_ = lean_array_push(v___x_1322_, v___x_1321_);
v___x_1324_ = l_Lean_Fmt_TaggedDoc_combine(v___x_1323_);
lean_dec_ref(v___x_1323_);
v___x_1325_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_1324_);
if (v_isShared_1309_ == 0)
{
lean_ctor_set(v___x_1308_, 0, v___x_1325_);
v___x_1327_ = v___x_1308_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v___x_1325_);
lean_ctor_set(v_reuseFailAlloc_1328_, 1, v_a_1306_);
v___x_1327_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
return v___x_1327_;
}
}
}
else
{
lean_dec_ref(v___y_1301_);
lean_dec_ref(v___y_1299_);
return v___x_1304_;
}
}
v___jp_1330_:
{
lean_object* v___x_1335_; 
v___x_1335_ = lean_box(0);
v___y_1299_ = v___y_1332_;
v___y_1300_ = v___y_1331_;
v___y_1301_ = v___y_1333_;
v___y_1302_ = v___y_1334_;
v___y_1303_ = v___x_1335_;
goto v___jp_1298_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindStep___boxed(lean_object* v_x_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_){
_start:
{
lean_object* v_res_1392_; 
v_res_1392_ = l_Lean_Fmt_fmtGrindStep(v_x_1389_, v_a_1390_, v_a_1391_);
lean_dec_ref(v_a_1390_);
return v_res_1392_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1(){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; 
v___x_1399_ = l_Lean_Fmt_fmtAttribute;
v___x_1400_ = ((lean_object*)(l_Lean_Fmt_fmtGrindStep___closed__3));
v___x_1401_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___closed__1));
v___x_1402_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindStep___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1399_, v___x_1400_, v___x_1401_, v___x_1402_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___boxed(lean_object* v_a_1405_){
_start:
{
lean_object* v_res_1406_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1();
v_res_1406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1406_, 0, _res.v0);
}
return v_res_1406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeq1Indented(lean_object* v_x_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_){
_start:
{
lean_object* v___x_1418_; uint8_t v___x_1419_; 
v___x_1418_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq1Indented___closed__1));
lean_inc(v_x_1415_);
v___x_1419_ = l_Lean_Syntax_isOfKind(v_x_1415_, v___x_1418_);
if (v___x_1419_ == 0)
{
lean_object* v___x_1420_; lean_object* v___x_1421_; 
lean_dec(v_x_1415_);
v___x_1420_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1420_);
lean_ctor_set(v___x_1421_, 1, v_a_1417_);
return v___x_1421_;
}
else
{
lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v_steps_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1422_ = lean_unsigned_to_nat(0u);
v___x_1423_ = l_Lean_Syntax_getArg(v_x_1415_, v___x_1422_);
lean_dec(v_x_1415_);
v___x_1424_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq1Indented___closed__2));
v_steps_1425_ = l_Lean_Syntax_getArgs(v___x_1423_);
lean_dec(v___x_1423_);
v___x_1426_ = lean_box(0);
v___x_1427_ = l_Lean_Fmt_fmtSeq___redArg(v___x_1424_, v_steps_1425_, v___x_1426_, v_a_1416_, v_a_1417_);
lean_dec_ref(v_steps_1425_);
return v___x_1427_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeq1Indented___boxed(lean_object* v_x_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_){
_start:
{
lean_object* v_res_1431_; 
v_res_1431_ = l_Lean_Fmt_fmtGrindSeq1Indented(v_x_1428_, v_a_1429_, v_a_1430_);
lean_dec_ref(v_a_1429_);
return v_res_1431_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1(){
_start:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; 
v___x_1438_ = l_Lean_Fmt_fmtAttribute;
v___x_1439_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq1Indented___closed__1));
v___x_1440_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___closed__1));
v___x_1441_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSeq1Indented___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1438_, v___x_1439_, v___x_1440_, v___x_1441_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___boxed(lean_object* v_a_1444_){
_start:
{
lean_object* v_res_1445_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1();
v_res_1445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1445_, 0, _res.v0);
}
return v_res_1445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeqBracketed(lean_object* v_x_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_){
_start:
{
lean_object* v___x_1456_; uint8_t v___x_1457_; 
v___x_1456_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeqBracketed___closed__1));
lean_inc(v_x_1453_);
v___x_1457_ = l_Lean_Syntax_isOfKind(v_x_1453_, v___x_1456_);
if (v___x_1457_ == 0)
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
lean_dec(v_x_1453_);
v___x_1458_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1459_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1459_, 0, v___x_1458_);
lean_ctor_set(v___x_1459_, 1, v_a_1455_);
return v___x_1459_;
}
else
{
lean_object* v___x_1460_; lean_object* v_lbTk_1461_; lean_object* v___x_1462_; 
v___x_1460_ = lean_unsigned_to_nat(0u);
v_lbTk_1461_ = l_Lean_Syntax_getArg(v_x_1453_, v___x_1460_);
v___x_1462_ = l_Lean_Fmt_fmt(v_lbTk_1461_, v_a_1454_, v_a_1455_);
if (lean_ptr_tag(v___x_1462_) == 0)
{
lean_object* v_a_1463_; lean_object* v_a_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v_steps_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; 
v_a_1463_ = lean_ctor_get(v___x_1462_, 0);
lean_inc(v_a_1463_);
v_a_1464_ = lean_ctor_get(v___x_1462_, 1);
lean_inc(v_a_1464_);
lean_dec_ref_known(v___x_1462_, 2);
v___x_1465_ = lean_unsigned_to_nat(1u);
v___x_1466_ = l_Lean_Syntax_getArg(v_x_1453_, v___x_1465_);
v___x_1467_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq1Indented___closed__2));
v_steps_1468_ = l_Lean_Syntax_getArgs(v___x_1466_);
lean_dec(v___x_1466_);
v___x_1469_ = lean_box(0);
v___x_1470_ = l_Lean_Fmt_fmtSeq___redArg(v___x_1467_, v_steps_1468_, v___x_1469_, v_a_1454_, v_a_1464_);
lean_dec_ref(v_steps_1468_);
if (lean_ptr_tag(v___x_1470_) == 0)
{
lean_object* v_a_1471_; lean_object* v_a_1472_; lean_object* v___x_1473_; lean_object* v_rbTk_1474_; lean_object* v___x_1475_; 
v_a_1471_ = lean_ctor_get(v___x_1470_, 0);
lean_inc(v_a_1471_);
v_a_1472_ = lean_ctor_get(v___x_1470_, 1);
lean_inc(v_a_1472_);
lean_dec_ref_known(v___x_1470_, 2);
v___x_1473_ = lean_unsigned_to_nat(2u);
v_rbTk_1474_ = l_Lean_Syntax_getArg(v_x_1453_, v___x_1473_);
lean_dec(v_x_1453_);
v___x_1475_ = l_Lean_Fmt_fmt(v_rbTk_1474_, v_a_1454_, v_a_1472_);
if (lean_ptr_tag(v___x_1475_) == 0)
{
lean_object* v_a_1476_; lean_object* v_a_1477_; lean_object* v___x_1479_; uint8_t v_isShared_1480_; uint8_t v_isSharedCheck_1488_; 
v_a_1476_ = lean_ctor_get(v___x_1475_, 0);
v_a_1477_ = lean_ctor_get(v___x_1475_, 1);
v_isSharedCheck_1488_ = !lean_is_exclusive(v___x_1475_);
if (v_isSharedCheck_1488_ == 0)
{
v___x_1479_ = v___x_1475_;
v_isShared_1480_ = v_isSharedCheck_1488_;
goto v_resetjp_1478_;
}
else
{
lean_inc(v_a_1477_);
lean_inc(v_a_1476_);
lean_dec(v___x_1475_);
v___x_1479_ = lean_box(0);
v_isShared_1480_ = v_isSharedCheck_1488_;
goto v_resetjp_1478_;
}
v_resetjp_1478_:
{
lean_object* v___x_1481_; uint8_t v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1486_; 
v___x_1481_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_1482_ = 1;
v___x_1483_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_1483_, 0, v___x_1481_);
lean_ctor_set_uint8(v___x_1483_, sizeof(void*)*1, v___x_1457_);
lean_ctor_set_uint8(v___x_1483_, sizeof(void*)*1 + 1, v___x_1482_);
v___x_1484_ = l_Lean_Fmt_Layouts_bracketed(v_a_1463_, v_a_1471_, v_a_1476_, v___x_1483_);
if (v_isShared_1480_ == 0)
{
lean_ctor_set(v___x_1479_, 0, v___x_1484_);
v___x_1486_ = v___x_1479_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v___x_1484_);
lean_ctor_set(v_reuseFailAlloc_1487_, 1, v_a_1477_);
v___x_1486_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
return v___x_1486_;
}
}
}
else
{
lean_dec(v_a_1471_);
lean_dec(v_a_1463_);
return v___x_1475_;
}
}
else
{
lean_dec(v_a_1463_);
lean_dec(v_x_1453_);
return v___x_1470_;
}
}
else
{
lean_dec(v_x_1453_);
return v___x_1462_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeqBracketed___boxed(lean_object* v_x_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_){
_start:
{
lean_object* v_res_1492_; 
v_res_1492_ = l_Lean_Fmt_fmtGrindSeqBracketed(v_x_1489_, v_a_1490_, v_a_1491_);
lean_dec_ref(v_a_1490_);
return v_res_1492_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1(){
_start:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1499_ = l_Lean_Fmt_fmtAttribute;
v___x_1500_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeqBracketed___closed__1));
v___x_1501_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___closed__1));
v___x_1502_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSeqBracketed___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1499_, v___x_1500_, v___x_1501_, v___x_1502_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___boxed(lean_object* v_a_1505_){
_start:
{
lean_object* v_res_1506_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1();
v_res_1506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1506_, 0, _res.v0);
}
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeq(lean_object* v_x_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_){
_start:
{
lean_object* v___x_1517_; uint8_t v___x_1518_; 
v___x_1517_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v_x_1514_);
v___x_1518_ = l_Lean_Syntax_isOfKind(v_x_1514_, v___x_1517_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; lean_object* v___x_1520_; 
lean_dec(v_x_1514_);
v___x_1519_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1520_, 0, v___x_1519_);
lean_ctor_set(v___x_1520_, 1, v_a_1516_);
return v___x_1520_;
}
else
{
lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; uint8_t v___x_1524_; 
v___x_1521_ = lean_unsigned_to_nat(0u);
v___x_1522_ = l_Lean_Syntax_getArg(v_x_1514_, v___x_1521_);
lean_dec(v_x_1514_);
v___x_1523_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq1Indented___closed__1));
lean_inc(v___x_1522_);
v___x_1524_ = l_Lean_Syntax_isOfKind(v___x_1522_, v___x_1523_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; uint8_t v___x_1526_; 
v___x_1525_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeqBracketed___closed__1));
lean_inc(v___x_1522_);
v___x_1526_ = l_Lean_Syntax_isOfKind(v___x_1522_, v___x_1525_);
if (v___x_1526_ == 0)
{
lean_object* v___x_1527_; lean_object* v___x_1528_; 
lean_dec(v___x_1522_);
v___x_1527_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1528_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1527_);
lean_ctor_set(v___x_1528_, 1, v_a_1516_);
return v___x_1528_;
}
else
{
lean_object* v___x_1529_; 
v___x_1529_ = l_Lean_Fmt_fmt(v___x_1522_, v_a_1515_, v_a_1516_);
return v___x_1529_;
}
}
else
{
lean_object* v___x_1530_; 
v___x_1530_ = l_Lean_Fmt_fmt(v___x_1522_, v_a_1515_, v_a_1516_);
return v___x_1530_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSeq___boxed(lean_object* v_x_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_){
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l_Lean_Fmt_fmtGrindSeq(v_x_1531_, v_a_1532_, v_a_1533_);
lean_dec_ref(v_a_1532_);
return v_res_1534_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1(){
_start:
{
lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; 
v___x_1541_ = l_Lean_Fmt_fmtAttribute;
v___x_1542_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
v___x_1543_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___closed__1));
v___x_1544_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSeq___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1541_, v___x_1542_, v___x_1543_, v___x_1544_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___boxed(lean_object* v_a_1547_){
_start:
{
lean_object* v_res_1548_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1();
v_res_1548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1548_, 0, _res.v0);
}
return v_res_1548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindKeywordFilter(lean_object* v_tk_1552_, lean_object* v_f_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = l_Lean_Fmt_fmt(v_tk_1552_, v_a_1554_, v_a_1555_);
if (lean_ptr_tag(v___x_1556_) == 0)
{
lean_object* v_a_1557_; lean_object* v_a_1558_; lean_object* v___x_1559_; 
v_a_1557_ = lean_ctor_get(v___x_1556_, 0);
lean_inc(v_a_1557_);
v_a_1558_ = lean_ctor_get(v___x_1556_, 1);
lean_inc(v_a_1558_);
lean_dec_ref_known(v___x_1556_, 2);
v___x_1559_ = l_Lean_Fmt_fmt(v_f_1553_, v_a_1554_, v_a_1558_);
if (lean_ptr_tag(v___x_1559_) == 0)
{
lean_object* v_a_1560_; lean_object* v_a_1561_; lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1574_; 
v_a_1560_ = lean_ctor_get(v___x_1559_, 0);
v_a_1561_ = lean_ctor_get(v___x_1559_, 1);
v_isSharedCheck_1574_ = !lean_is_exclusive(v___x_1559_);
if (v_isSharedCheck_1574_ == 0)
{
v___x_1563_ = v___x_1559_;
v_isShared_1564_ = v_isSharedCheck_1574_;
goto v_resetjp_1562_;
}
else
{
lean_inc(v_a_1561_);
lean_inc(v_a_1560_);
lean_dec(v___x_1559_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1574_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1572_; 
v___x_1565_ = lean_unsigned_to_nat(2u);
v___x_1566_ = lean_mk_empty_array_with_capacity(v___x_1565_);
v___x_1567_ = lean_array_push(v___x_1566_, v_a_1557_);
v___x_1568_ = lean_array_push(v___x_1567_, v_a_1560_);
v___x_1569_ = ((lean_object*)(l_Lean_Fmt_fmtGrindKeywordFilter___closed__0));
v___x_1570_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1568_, v___x_1569_);
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 0, v___x_1570_);
v___x_1572_ = v___x_1563_;
goto v_reusejp_1571_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v___x_1570_);
lean_ctor_set(v_reuseFailAlloc_1573_, 1, v_a_1561_);
v___x_1572_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1571_;
}
v_reusejp_1571_:
{
return v___x_1572_;
}
}
}
else
{
lean_dec(v_a_1557_);
return v___x_1559_;
}
}
else
{
lean_dec(v_f_1553_);
return v___x_1556_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindKeywordFilter___boxed(lean_object* v_tk_1575_, lean_object* v_f_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_){
_start:
{
lean_object* v_res_1579_; 
v_res_1579_ = l_Lean_Fmt_fmtGrindKeywordFilter(v_tk_1575_, v_f_1576_, v_a_1577_, v_a_1578_);
lean_dec_ref(v_a_1577_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowAsserted(lean_object* v_x_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_){
_start:
{
lean_object* v___x_1590_; uint8_t v___x_1591_; 
v___x_1590_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowAsserted___closed__1));
lean_inc(v_x_1587_);
v___x_1591_ = l_Lean_Syntax_isOfKind(v_x_1587_, v___x_1590_);
if (v___x_1591_ == 0)
{
lean_object* v___x_1592_; lean_object* v___x_1593_; 
lean_dec(v_x_1587_);
v___x_1592_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1593_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1592_);
lean_ctor_set(v___x_1593_, 1, v_a_1589_);
return v___x_1593_;
}
else
{
lean_object* v___x_1594_; lean_object* v_f_1595_; lean_object* v___x_1596_; uint8_t v___x_1597_; 
v___x_1594_ = lean_unsigned_to_nat(1u);
v_f_1595_ = l_Lean_Syntax_getArg(v_x_1587_, v___x_1594_);
v___x_1596_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilter___closed__1));
lean_inc(v_f_1595_);
v___x_1597_ = l_Lean_Syntax_isOfKind(v_f_1595_, v___x_1596_);
if (v___x_1597_ == 0)
{
lean_object* v___x_1598_; lean_object* v___x_1599_; 
lean_dec(v_f_1595_);
lean_dec(v_x_1587_);
v___x_1598_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1599_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1599_, 0, v___x_1598_);
lean_ctor_set(v___x_1599_, 1, v_a_1589_);
return v___x_1599_;
}
else
{
lean_object* v___x_1600_; lean_object* v_tk_1601_; lean_object* v___x_1602_; 
v___x_1600_ = lean_unsigned_to_nat(0u);
v_tk_1601_ = l_Lean_Syntax_getArg(v_x_1587_, v___x_1600_);
lean_dec(v_x_1587_);
v___x_1602_ = l_Lean_Fmt_fmtGrindKeywordFilter(v_tk_1601_, v_f_1595_, v_a_1588_, v_a_1589_);
return v___x_1602_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowAsserted___boxed(lean_object* v_x_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l_Lean_Fmt_fmtGrindShowAsserted(v_x_1603_, v_a_1604_, v_a_1605_);
lean_dec_ref(v_a_1604_);
return v_res_1606_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1(){
_start:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1613_ = l_Lean_Fmt_fmtAttribute;
v___x_1614_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowAsserted___closed__1));
v___x_1615_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___closed__1));
v___x_1616_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindShowAsserted___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1613_, v___x_1614_, v___x_1615_, v___x_1616_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___boxed(lean_object* v_a_1619_){
_start:
{
lean_object* v_res_1620_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1();
v_res_1620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1620_, 0, _res.v0);
}
return v_res_1620_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowTrue(lean_object* v_x_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_){
_start:
{
lean_object* v___x_1631_; uint8_t v___x_1632_; 
v___x_1631_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowTrue___closed__1));
lean_inc(v_x_1628_);
v___x_1632_ = l_Lean_Syntax_isOfKind(v_x_1628_, v___x_1631_);
if (v___x_1632_ == 0)
{
lean_object* v___x_1633_; lean_object* v___x_1634_; 
lean_dec(v_x_1628_);
v___x_1633_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1634_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1634_, 0, v___x_1633_);
lean_ctor_set(v___x_1634_, 1, v_a_1630_);
return v___x_1634_;
}
else
{
lean_object* v___x_1635_; lean_object* v_f_1636_; lean_object* v___x_1637_; uint8_t v___x_1638_; 
v___x_1635_ = lean_unsigned_to_nat(1u);
v_f_1636_ = l_Lean_Syntax_getArg(v_x_1628_, v___x_1635_);
v___x_1637_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilter___closed__1));
lean_inc(v_f_1636_);
v___x_1638_ = l_Lean_Syntax_isOfKind(v_f_1636_, v___x_1637_);
if (v___x_1638_ == 0)
{
lean_object* v___x_1639_; lean_object* v___x_1640_; 
lean_dec(v_f_1636_);
lean_dec(v_x_1628_);
v___x_1639_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1640_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1639_);
lean_ctor_set(v___x_1640_, 1, v_a_1630_);
return v___x_1640_;
}
else
{
lean_object* v___x_1641_; lean_object* v_tk_1642_; lean_object* v___x_1643_; 
v___x_1641_ = lean_unsigned_to_nat(0u);
v_tk_1642_ = l_Lean_Syntax_getArg(v_x_1628_, v___x_1641_);
lean_dec(v_x_1628_);
v___x_1643_ = l_Lean_Fmt_fmtGrindKeywordFilter(v_tk_1642_, v_f_1636_, v_a_1629_, v_a_1630_);
return v___x_1643_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowTrue___boxed(lean_object* v_x_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_){
_start:
{
lean_object* v_res_1647_; 
v_res_1647_ = l_Lean_Fmt_fmtGrindShowTrue(v_x_1644_, v_a_1645_, v_a_1646_);
lean_dec_ref(v_a_1645_);
return v_res_1647_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1(){
_start:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; 
v___x_1654_ = l_Lean_Fmt_fmtAttribute;
v___x_1655_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowTrue___closed__1));
v___x_1656_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___closed__1));
v___x_1657_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindShowTrue___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1654_, v___x_1655_, v___x_1656_, v___x_1657_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___boxed(lean_object* v_a_1660_){
_start:
{
lean_object* v_res_1661_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1();
v_res_1661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1661_, 0, _res.v0);
}
return v_res_1661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowFalse(lean_object* v_x_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_){
_start:
{
lean_object* v___x_1672_; uint8_t v___x_1673_; 
v___x_1672_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowFalse___closed__1));
lean_inc(v_x_1669_);
v___x_1673_ = l_Lean_Syntax_isOfKind(v_x_1669_, v___x_1672_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1674_; lean_object* v___x_1675_; 
lean_dec(v_x_1669_);
v___x_1674_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1675_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1675_, 0, v___x_1674_);
lean_ctor_set(v___x_1675_, 1, v_a_1671_);
return v___x_1675_;
}
else
{
lean_object* v___x_1676_; lean_object* v_f_1677_; lean_object* v___x_1678_; uint8_t v___x_1679_; 
v___x_1676_ = lean_unsigned_to_nat(1u);
v_f_1677_ = l_Lean_Syntax_getArg(v_x_1669_, v___x_1676_);
v___x_1678_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilter___closed__1));
lean_inc(v_f_1677_);
v___x_1679_ = l_Lean_Syntax_isOfKind(v_f_1677_, v___x_1678_);
if (v___x_1679_ == 0)
{
lean_object* v___x_1680_; lean_object* v___x_1681_; 
lean_dec(v_f_1677_);
lean_dec(v_x_1669_);
v___x_1680_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1681_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1681_, 0, v___x_1680_);
lean_ctor_set(v___x_1681_, 1, v_a_1671_);
return v___x_1681_;
}
else
{
lean_object* v___x_1682_; lean_object* v_tk_1683_; lean_object* v___x_1684_; 
v___x_1682_ = lean_unsigned_to_nat(0u);
v_tk_1683_ = l_Lean_Syntax_getArg(v_x_1669_, v___x_1682_);
lean_dec(v_x_1669_);
v___x_1684_ = l_Lean_Fmt_fmtGrindKeywordFilter(v_tk_1683_, v_f_1677_, v_a_1670_, v_a_1671_);
return v___x_1684_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowFalse___boxed(lean_object* v_x_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_){
_start:
{
lean_object* v_res_1688_; 
v_res_1688_ = l_Lean_Fmt_fmtGrindShowFalse(v_x_1685_, v_a_1686_, v_a_1687_);
lean_dec_ref(v_a_1686_);
return v_res_1688_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1(){
_start:
{
lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1695_ = l_Lean_Fmt_fmtAttribute;
v___x_1696_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowFalse___closed__1));
v___x_1697_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___closed__1));
v___x_1698_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindShowFalse___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1695_, v___x_1696_, v___x_1697_, v___x_1698_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___boxed(lean_object* v_a_1701_){
_start:
{
lean_object* v_res_1702_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1();
v_res_1702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1702_, 0, _res.v0);
}
return v_res_1702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowEqcs(lean_object* v_x_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_){
_start:
{
lean_object* v___x_1713_; uint8_t v___x_1714_; 
v___x_1713_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowEqcs___closed__1));
lean_inc(v_x_1710_);
v___x_1714_ = l_Lean_Syntax_isOfKind(v_x_1710_, v___x_1713_);
if (v___x_1714_ == 0)
{
lean_object* v___x_1715_; lean_object* v___x_1716_; 
lean_dec(v_x_1710_);
v___x_1715_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1716_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1716_, 0, v___x_1715_);
lean_ctor_set(v___x_1716_, 1, v_a_1712_);
return v___x_1716_;
}
else
{
lean_object* v___x_1717_; lean_object* v_f_1718_; lean_object* v___x_1719_; uint8_t v___x_1720_; 
v___x_1717_ = lean_unsigned_to_nat(1u);
v_f_1718_ = l_Lean_Syntax_getArg(v_x_1710_, v___x_1717_);
v___x_1719_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilter___closed__1));
lean_inc(v_f_1718_);
v___x_1720_ = l_Lean_Syntax_isOfKind(v_f_1718_, v___x_1719_);
if (v___x_1720_ == 0)
{
lean_object* v___x_1721_; lean_object* v___x_1722_; 
lean_dec(v_f_1718_);
lean_dec(v_x_1710_);
v___x_1721_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1722_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1722_, 0, v___x_1721_);
lean_ctor_set(v___x_1722_, 1, v_a_1712_);
return v___x_1722_;
}
else
{
lean_object* v___x_1723_; lean_object* v_tk_1724_; lean_object* v___x_1725_; 
v___x_1723_ = lean_unsigned_to_nat(0u);
v_tk_1724_ = l_Lean_Syntax_getArg(v_x_1710_, v___x_1723_);
lean_dec(v_x_1710_);
v___x_1725_ = l_Lean_Fmt_fmtGrindKeywordFilter(v_tk_1724_, v_f_1718_, v_a_1711_, v_a_1712_);
return v___x_1725_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowEqcs___boxed(lean_object* v_x_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_){
_start:
{
lean_object* v_res_1729_; 
v_res_1729_ = l_Lean_Fmt_fmtGrindShowEqcs(v_x_1726_, v_a_1727_, v_a_1728_);
lean_dec_ref(v_a_1727_);
return v_res_1729_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1(){
_start:
{
lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; 
v___x_1736_ = l_Lean_Fmt_fmtAttribute;
v___x_1737_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowEqcs___closed__1));
v___x_1738_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___closed__1));
v___x_1739_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindShowEqcs___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1736_, v___x_1737_, v___x_1738_, v___x_1739_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___boxed(lean_object* v_a_1742_){
_start:
{
lean_object* v_res_1743_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1();
v_res_1743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1743_, 0, _res.v0);
}
return v_res_1743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowCases(lean_object* v_x_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_){
_start:
{
lean_object* v___x_1754_; uint8_t v___x_1755_; 
v___x_1754_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowCases___closed__1));
lean_inc(v_x_1751_);
v___x_1755_ = l_Lean_Syntax_isOfKind(v_x_1751_, v___x_1754_);
if (v___x_1755_ == 0)
{
lean_object* v___x_1756_; lean_object* v___x_1757_; 
lean_dec(v_x_1751_);
v___x_1756_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1757_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1757_, 0, v___x_1756_);
lean_ctor_set(v___x_1757_, 1, v_a_1753_);
return v___x_1757_;
}
else
{
lean_object* v___x_1758_; lean_object* v_f_1759_; lean_object* v___x_1760_; uint8_t v___x_1761_; 
v___x_1758_ = lean_unsigned_to_nat(1u);
v_f_1759_ = l_Lean_Syntax_getArg(v_x_1751_, v___x_1758_);
v___x_1760_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilter___closed__1));
lean_inc(v_f_1759_);
v___x_1761_ = l_Lean_Syntax_isOfKind(v_f_1759_, v___x_1760_);
if (v___x_1761_ == 0)
{
lean_object* v___x_1762_; lean_object* v___x_1763_; 
lean_dec(v_f_1759_);
lean_dec(v_x_1751_);
v___x_1762_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1763_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1763_, 0, v___x_1762_);
lean_ctor_set(v___x_1763_, 1, v_a_1753_);
return v___x_1763_;
}
else
{
lean_object* v___x_1764_; lean_object* v_tk_1765_; lean_object* v___x_1766_; 
v___x_1764_ = lean_unsigned_to_nat(0u);
v_tk_1765_ = l_Lean_Syntax_getArg(v_x_1751_, v___x_1764_);
lean_dec(v_x_1751_);
v___x_1766_ = l_Lean_Fmt_fmtGrindKeywordFilter(v_tk_1765_, v_f_1759_, v_a_1752_, v_a_1753_);
return v___x_1766_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowCases___boxed(lean_object* v_x_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_){
_start:
{
lean_object* v_res_1770_; 
v_res_1770_ = l_Lean_Fmt_fmtGrindShowCases(v_x_1767_, v_a_1768_, v_a_1769_);
lean_dec_ref(v_a_1768_);
return v_res_1770_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1(){
_start:
{
lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; 
v___x_1777_ = l_Lean_Fmt_fmtAttribute;
v___x_1778_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowCases___closed__1));
v___x_1779_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___closed__1));
v___x_1780_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindShowCases___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1777_, v___x_1778_, v___x_1779_, v___x_1780_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___boxed(lean_object* v_a_1783_){
_start:
{
lean_object* v_res_1784_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1();
v_res_1784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1784_, 0, _res.v0);
}
return v_res_1784_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowState(lean_object* v_x_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_){
_start:
{
lean_object* v___x_1795_; uint8_t v___x_1796_; 
v___x_1795_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowState___closed__1));
lean_inc(v_x_1792_);
v___x_1796_ = l_Lean_Syntax_isOfKind(v_x_1792_, v___x_1795_);
if (v___x_1796_ == 0)
{
lean_object* v___x_1797_; lean_object* v___x_1798_; 
lean_dec(v_x_1792_);
v___x_1797_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1798_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1798_, 0, v___x_1797_);
lean_ctor_set(v___x_1798_, 1, v_a_1794_);
return v___x_1798_;
}
else
{
lean_object* v___x_1799_; lean_object* v_f_1800_; lean_object* v___x_1801_; uint8_t v___x_1802_; 
v___x_1799_ = lean_unsigned_to_nat(1u);
v_f_1800_ = l_Lean_Syntax_getArg(v_x_1792_, v___x_1799_);
v___x_1801_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilter___closed__1));
lean_inc(v_f_1800_);
v___x_1802_ = l_Lean_Syntax_isOfKind(v_f_1800_, v___x_1801_);
if (v___x_1802_ == 0)
{
lean_object* v___x_1803_; lean_object* v___x_1804_; 
lean_dec(v_f_1800_);
lean_dec(v_x_1792_);
v___x_1803_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1804_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1804_, 0, v___x_1803_);
lean_ctor_set(v___x_1804_, 1, v_a_1794_);
return v___x_1804_;
}
else
{
lean_object* v___x_1805_; lean_object* v_tk_1806_; lean_object* v___x_1807_; 
v___x_1805_ = lean_unsigned_to_nat(0u);
v_tk_1806_ = l_Lean_Syntax_getArg(v_x_1792_, v___x_1805_);
lean_dec(v_x_1792_);
v___x_1807_ = l_Lean_Fmt_fmtGrindKeywordFilter(v_tk_1806_, v_f_1800_, v_a_1793_, v_a_1794_);
return v___x_1807_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowState___boxed(lean_object* v_x_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_){
_start:
{
lean_object* v_res_1811_; 
v_res_1811_ = l_Lean_Fmt_fmtGrindShowState(v_x_1808_, v_a_1809_, v_a_1810_);
lean_dec_ref(v_a_1809_);
return v_res_1811_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1(){
_start:
{
lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1818_ = l_Lean_Fmt_fmtAttribute;
v___x_1819_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowState___closed__1));
v___x_1820_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___closed__1));
v___x_1821_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindShowState___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1818_, v___x_1819_, v___x_1820_, v___x_1821_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___boxed(lean_object* v_a_1824_){
_start:
{
lean_object* v_res_1825_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1();
v_res_1825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1825_, 0, _res.v0);
}
return v_res_1825_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCasesTrace(lean_object* v_x_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_){
_start:
{
lean_object* v___x_1836_; uint8_t v___x_1837_; 
v___x_1836_ = ((lean_object*)(l_Lean_Fmt_fmtGrindCasesTrace___closed__1));
lean_inc(v_x_1833_);
v___x_1837_ = l_Lean_Syntax_isOfKind(v_x_1833_, v___x_1836_);
if (v___x_1837_ == 0)
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
lean_dec(v_x_1833_);
v___x_1838_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1839_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1839_, 0, v___x_1838_);
lean_ctor_set(v___x_1839_, 1, v_a_1835_);
return v___x_1839_;
}
else
{
lean_object* v___x_1840_; lean_object* v_f_1841_; lean_object* v___x_1842_; uint8_t v___x_1843_; 
v___x_1840_ = lean_unsigned_to_nat(1u);
v_f_1841_ = l_Lean_Syntax_getArg(v_x_1833_, v___x_1840_);
v___x_1842_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilter___closed__1));
lean_inc(v_f_1841_);
v___x_1843_ = l_Lean_Syntax_isOfKind(v_f_1841_, v___x_1842_);
if (v___x_1843_ == 0)
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
lean_dec(v_f_1841_);
lean_dec(v_x_1833_);
v___x_1844_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1845_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1845_, 0, v___x_1844_);
lean_ctor_set(v___x_1845_, 1, v_a_1835_);
return v___x_1845_;
}
else
{
lean_object* v___x_1846_; lean_object* v_tk_1847_; lean_object* v___x_1848_; 
v___x_1846_ = lean_unsigned_to_nat(0u);
v_tk_1847_ = l_Lean_Syntax_getArg(v_x_1833_, v___x_1846_);
lean_dec(v_x_1833_);
v___x_1848_ = l_Lean_Fmt_fmtGrindKeywordFilter(v_tk_1847_, v_f_1841_, v_a_1834_, v_a_1835_);
return v___x_1848_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCasesTrace___boxed(lean_object* v_x_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l_Lean_Fmt_fmtGrindCasesTrace(v_x_1849_, v_a_1850_, v_a_1851_);
lean_dec_ref(v_a_1850_);
return v_res_1852_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1(){
_start:
{
lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; 
v___x_1859_ = l_Lean_Fmt_fmtAttribute;
v___x_1860_ = ((lean_object*)(l_Lean_Fmt_fmtGrindCasesTrace___closed__1));
v___x_1861_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___closed__1));
v___x_1862_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindCasesTrace___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1859_, v___x_1860_, v___x_1861_, v___x_1862_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___boxed(lean_object* v_a_1865_){
_start:
{
lean_object* v_res_1866_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1();
v_res_1866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1866_, 0, _res.v0);
}
return v_res_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowTerm(lean_object* v_x_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_){
_start:
{
lean_object* v___x_1877_; uint8_t v___x_1878_; 
v___x_1877_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowTerm___closed__1));
lean_inc(v_x_1874_);
v___x_1878_ = l_Lean_Syntax_isOfKind(v_x_1874_, v___x_1877_);
if (v___x_1878_ == 0)
{
lean_object* v___x_1879_; lean_object* v___x_1880_; 
lean_dec(v_x_1874_);
v___x_1879_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1880_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1879_);
lean_ctor_set(v___x_1880_, 1, v_a_1876_);
return v___x_1880_;
}
else
{
lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; uint8_t v___x_1884_; 
v___x_1881_ = lean_unsigned_to_nat(1u);
v___x_1882_ = l_Lean_Syntax_getArg(v_x_1874_, v___x_1881_);
v___x_1883_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_1882_);
v___x_1884_ = l_Lean_Syntax_isOfKind(v___x_1882_, v___x_1883_);
if (v___x_1884_ == 0)
{
lean_object* v___x_1885_; lean_object* v___x_1886_; 
lean_dec(v___x_1882_);
lean_dec(v_x_1874_);
v___x_1885_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1886_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1886_, 0, v___x_1885_);
lean_ctor_set(v___x_1886_, 1, v_a_1876_);
return v___x_1886_;
}
else
{
lean_object* v___x_1887_; lean_object* v_tk_1888_; lean_object* v___x_1889_; 
v___x_1887_ = lean_unsigned_to_nat(0u);
v_tk_1888_ = l_Lean_Syntax_getArg(v_x_1874_, v___x_1887_);
lean_dec(v_x_1874_);
v___x_1889_ = l_Lean_Fmt_fmt(v_tk_1888_, v_a_1875_, v_a_1876_);
if (lean_ptr_tag(v___x_1889_) == 0)
{
lean_object* v_a_1890_; lean_object* v_a_1891_; lean_object* v___x_1892_; 
v_a_1890_ = lean_ctor_get(v___x_1889_, 0);
lean_inc(v_a_1890_);
v_a_1891_ = lean_ctor_get(v___x_1889_, 1);
lean_inc(v_a_1891_);
lean_dec_ref_known(v___x_1889_, 2);
v___x_1892_ = l_Lean_Fmt_fmt(v___x_1882_, v_a_1875_, v_a_1891_);
if (lean_ptr_tag(v___x_1892_) == 0)
{
lean_object* v_a_1893_; lean_object* v_a_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1903_; 
v_a_1893_ = lean_ctor_get(v___x_1892_, 0);
v_a_1894_ = lean_ctor_get(v___x_1892_, 1);
v_isSharedCheck_1903_ = !lean_is_exclusive(v___x_1892_);
if (v_isSharedCheck_1903_ == 0)
{
v___x_1896_ = v___x_1892_;
v_isShared_1897_ = v_isSharedCheck_1903_;
goto v_resetjp_1895_;
}
else
{
lean_inc(v_a_1894_);
lean_inc(v_a_1893_);
lean_dec(v___x_1892_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1903_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
uint8_t v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1901_; 
v___x_1898_ = 1;
v___x_1899_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_1890_, v_a_1893_, v___x_1898_);
if (v_isShared_1897_ == 0)
{
lean_ctor_set(v___x_1896_, 0, v___x_1899_);
v___x_1901_ = v___x_1896_;
goto v_reusejp_1900_;
}
else
{
lean_object* v_reuseFailAlloc_1902_; 
v_reuseFailAlloc_1902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1902_, 0, v___x_1899_);
lean_ctor_set(v_reuseFailAlloc_1902_, 1, v_a_1894_);
v___x_1901_ = v_reuseFailAlloc_1902_;
goto v_reusejp_1900_;
}
v_reusejp_1900_:
{
return v___x_1901_;
}
}
}
else
{
lean_dec(v_a_1890_);
return v___x_1892_;
}
}
else
{
lean_dec(v___x_1882_);
return v___x_1889_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindShowTerm___boxed(lean_object* v_x_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_){
_start:
{
lean_object* v_res_1907_; 
v_res_1907_ = l_Lean_Fmt_fmtGrindShowTerm(v_x_1904_, v_a_1905_, v_a_1906_);
lean_dec_ref(v_a_1905_);
return v_res_1907_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1(){
_start:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1914_ = l_Lean_Fmt_fmtAttribute;
v___x_1915_ = ((lean_object*)(l_Lean_Fmt_fmtGrindShowTerm___closed__1));
v___x_1916_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___closed__1));
v___x_1917_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindShowTerm___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1914_, v___x_1915_, v___x_1916_, v___x_1917_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___boxed(lean_object* v_a_1920_){
_start:
{
lean_object* v_res_1921_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1();
v_res_1921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1921_, 0, _res.v0);
}
return v_res_1921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTacticCases(lean_object* v_x_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_){
_start:
{
lean_object* v___x_1932_; uint8_t v___x_1933_; 
v___x_1932_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTacticCases___closed__1));
lean_inc(v_x_1929_);
v___x_1933_ = l_Lean_Syntax_isOfKind(v_x_1929_, v___x_1932_);
if (v___x_1933_ == 0)
{
lean_object* v___x_1934_; lean_object* v___x_1935_; 
lean_dec(v_x_1929_);
v___x_1934_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1934_);
lean_ctor_set(v___x_1935_, 1, v_a_1931_);
return v___x_1935_;
}
else
{
lean_object* v___x_1936_; lean_object* v_tk_1937_; lean_object* v___x_1938_; 
v___x_1936_ = lean_unsigned_to_nat(0u);
v_tk_1937_ = l_Lean_Syntax_getArg(v_x_1929_, v___x_1936_);
v___x_1938_ = l_Lean_Fmt_fmt(v_tk_1937_, v_a_1930_, v_a_1931_);
if (lean_ptr_tag(v___x_1938_) == 0)
{
lean_object* v_a_1939_; lean_object* v_a_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; 
v_a_1939_ = lean_ctor_get(v___x_1938_, 0);
lean_inc(v_a_1939_);
v_a_1940_ = lean_ctor_get(v___x_1938_, 1);
lean_inc(v_a_1940_);
lean_dec_ref_known(v___x_1938_, 2);
v___x_1941_ = lean_unsigned_to_nat(1u);
v___x_1942_ = l_Lean_Syntax_getArg(v_x_1929_, v___x_1941_);
lean_dec(v_x_1929_);
v___x_1943_ = l_Lean_Fmt_fmt(v___x_1942_, v_a_1930_, v_a_1940_);
if (lean_ptr_tag(v___x_1943_) == 0)
{
lean_object* v_a_1944_; lean_object* v_a_1945_; lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1959_; 
v_a_1944_ = lean_ctor_get(v___x_1943_, 0);
v_a_1945_ = lean_ctor_get(v___x_1943_, 1);
v_isSharedCheck_1959_ = !lean_is_exclusive(v___x_1943_);
if (v_isSharedCheck_1959_ == 0)
{
v___x_1947_ = v___x_1943_;
v_isShared_1948_ = v_isSharedCheck_1959_;
goto v_resetjp_1946_;
}
else
{
lean_inc(v_a_1945_);
lean_inc(v_a_1944_);
lean_dec(v___x_1943_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1959_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; uint8_t v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1957_; 
v___x_1949_ = lean_unsigned_to_nat(2u);
v___x_1950_ = lean_mk_empty_array_with_capacity(v___x_1949_);
v___x_1951_ = lean_array_push(v___x_1950_, v_a_1939_);
v___x_1952_ = lean_array_push(v___x_1951_, v_a_1944_);
v___x_1953_ = 0;
v___x_1954_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1954_, 0, v___x_1933_);
lean_ctor_set_uint8(v___x_1954_, 1, v___x_1953_);
lean_ctor_set_uint8(v___x_1954_, 2, v___x_1953_);
lean_ctor_set_uint8(v___x_1954_, 3, v___x_1953_);
v___x_1955_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1952_, v___x_1954_);
if (v_isShared_1948_ == 0)
{
lean_ctor_set(v___x_1947_, 0, v___x_1955_);
v___x_1957_ = v___x_1947_;
goto v_reusejp_1956_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v___x_1955_);
lean_ctor_set(v_reuseFailAlloc_1958_, 1, v_a_1945_);
v___x_1957_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1956_;
}
v_reusejp_1956_:
{
return v___x_1957_;
}
}
}
else
{
lean_dec(v_a_1939_);
return v___x_1943_;
}
}
else
{
lean_dec(v_x_1929_);
return v___x_1938_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTacticCases___boxed(lean_object* v_x_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_){
_start:
{
lean_object* v_res_1963_; 
v_res_1963_ = l_Lean_Fmt_fmtGrindTacticCases(v_x_1960_, v_a_1961_, v_a_1962_);
lean_dec_ref(v_a_1961_);
return v_res_1963_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1(){
_start:
{
lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; 
v___x_1970_ = l_Lean_Fmt_fmtAttribute;
v___x_1971_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTacticCases___closed__1));
v___x_1972_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___closed__1));
v___x_1973_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindTacticCases___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1970_, v___x_1971_, v___x_1972_, v___x_1973_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___boxed(lean_object* v_a_1976_){
_start:
{
lean_object* v_res_1977_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1();
v_res_1977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1977_, 0, _res.v0);
}
return v_res_1977_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindWithAnnotateState(lean_object* v_stx_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_){
_start:
{
lean_object* v___x_1981_; lean_object* v___x_1982_; 
v___x_1981_ = lean_unsigned_to_nat(0u);
v___x_1982_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_1978_, v___x_1981_, v_a_1980_);
if (lean_ptr_tag(v___x_1982_) == 0)
{
lean_object* v_a_1983_; lean_object* v_a_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; 
v_a_1983_ = lean_ctor_get(v___x_1982_, 0);
lean_inc(v_a_1983_);
v_a_1984_ = lean_ctor_get(v___x_1982_, 1);
lean_inc(v_a_1984_);
lean_dec_ref_known(v___x_1982_, 2);
v___x_1985_ = lean_unsigned_to_nat(1u);
v___x_1986_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_1978_, v___x_1985_, v_a_1984_);
if (lean_ptr_tag(v___x_1986_) == 0)
{
lean_object* v_a_1987_; lean_object* v_a_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; 
v_a_1987_ = lean_ctor_get(v___x_1986_, 0);
lean_inc(v_a_1987_);
v_a_1988_ = lean_ctor_get(v___x_1986_, 1);
lean_inc(v_a_1988_);
lean_dec_ref_known(v___x_1986_, 2);
v___x_1989_ = lean_unsigned_to_nat(2u);
v___x_1990_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_1978_, v___x_1989_, v_a_1988_);
if (lean_ptr_tag(v___x_1990_) == 0)
{
lean_object* v_a_1991_; lean_object* v_a_1992_; lean_object* v___x_1993_; 
v_a_1991_ = lean_ctor_get(v___x_1990_, 0);
lean_inc(v_a_1991_);
v_a_1992_ = lean_ctor_get(v___x_1990_, 1);
lean_inc(v_a_1992_);
lean_dec_ref_known(v___x_1990_, 2);
v___x_1993_ = l_Lean_Fmt_fmt(v_a_1983_, v_a_1979_, v_a_1992_);
if (lean_ptr_tag(v___x_1993_) == 0)
{
lean_object* v_a_1994_; lean_object* v_a_1995_; lean_object* v___x_1996_; 
v_a_1994_ = lean_ctor_get(v___x_1993_, 0);
lean_inc(v_a_1994_);
v_a_1995_ = lean_ctor_get(v___x_1993_, 1);
lean_inc(v_a_1995_);
lean_dec_ref_known(v___x_1993_, 2);
v___x_1996_ = l_Lean_Fmt_fmt(v_a_1987_, v_a_1979_, v_a_1995_);
if (lean_ptr_tag(v___x_1996_) == 0)
{
lean_object* v_a_1997_; lean_object* v_a_1998_; lean_object* v___x_1999_; 
v_a_1997_ = lean_ctor_get(v___x_1996_, 0);
lean_inc(v_a_1997_);
v_a_1998_ = lean_ctor_get(v___x_1996_, 1);
lean_inc(v_a_1998_);
lean_dec_ref_known(v___x_1996_, 2);
v___x_1999_ = l_Lean_Fmt_fmt(v_a_1991_, v_a_1979_, v_a_1998_);
if (lean_ptr_tag(v___x_1999_) == 0)
{
lean_object* v_a_2000_; lean_object* v_a_2001_; lean_object* v___x_2003_; uint8_t v_isShared_2004_; uint8_t v_isSharedCheck_2015_; 
v_a_2000_ = lean_ctor_get(v___x_1999_, 0);
v_a_2001_ = lean_ctor_get(v___x_1999_, 1);
v_isSharedCheck_2015_ = !lean_is_exclusive(v___x_1999_);
if (v_isSharedCheck_2015_ == 0)
{
v___x_2003_ = v___x_1999_;
v_isShared_2004_ = v_isSharedCheck_2015_;
goto v_resetjp_2002_;
}
else
{
lean_inc(v_a_2001_);
lean_inc(v_a_2000_);
lean_dec(v___x_1999_);
v___x_2003_ = lean_box(0);
v_isShared_2004_ = v_isSharedCheck_2015_;
goto v_resetjp_2002_;
}
v_resetjp_2002_:
{
lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2013_; 
v___x_2005_ = lean_unsigned_to_nat(3u);
v___x_2006_ = lean_mk_empty_array_with_capacity(v___x_2005_);
v___x_2007_ = lean_array_push(v___x_2006_, v_a_1994_);
v___x_2008_ = lean_array_push(v___x_2007_, v_a_1997_);
v___x_2009_ = lean_array_push(v___x_2008_, v_a_2000_);
v___x_2010_ = ((lean_object*)(l_Lean_Fmt_fmtGrindKeywordFilter___closed__0));
v___x_2011_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2009_, v___x_2010_);
if (v_isShared_2004_ == 0)
{
lean_ctor_set(v___x_2003_, 0, v___x_2011_);
v___x_2013_ = v___x_2003_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v___x_2011_);
lean_ctor_set(v_reuseFailAlloc_2014_, 1, v_a_2001_);
v___x_2013_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
return v___x_2013_;
}
}
}
else
{
lean_dec(v_a_1997_);
lean_dec(v_a_1994_);
return v___x_1999_;
}
}
else
{
lean_dec(v_a_1994_);
lean_dec(v_a_1991_);
return v___x_1996_;
}
}
else
{
lean_dec(v_a_1991_);
lean_dec(v_a_1987_);
return v___x_1993_;
}
}
else
{
lean_object* v_a_2016_; lean_object* v_a_2017_; lean_object* v___x_2019_; uint8_t v_isShared_2020_; uint8_t v_isSharedCheck_2024_; 
lean_dec(v_a_1987_);
lean_dec(v_a_1983_);
v_a_2016_ = lean_ctor_get(v___x_1990_, 0);
v_a_2017_ = lean_ctor_get(v___x_1990_, 1);
v_isSharedCheck_2024_ = !lean_is_exclusive(v___x_1990_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2019_ = v___x_1990_;
v_isShared_2020_ = v_isSharedCheck_2024_;
goto v_resetjp_2018_;
}
else
{
lean_inc(v_a_2017_);
lean_inc(v_a_2016_);
lean_dec(v___x_1990_);
v___x_2019_ = lean_box(0);
v_isShared_2020_ = v_isSharedCheck_2024_;
goto v_resetjp_2018_;
}
v_resetjp_2018_:
{
lean_object* v___x_2022_; 
if (v_isShared_2020_ == 0)
{
v___x_2022_ = v___x_2019_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v_a_2016_);
lean_ctor_set(v_reuseFailAlloc_2023_, 1, v_a_2017_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
}
}
else
{
lean_object* v_a_2025_; lean_object* v_a_2026_; lean_object* v___x_2028_; uint8_t v_isShared_2029_; uint8_t v_isSharedCheck_2033_; 
lean_dec(v_a_1983_);
v_a_2025_ = lean_ctor_get(v___x_1986_, 0);
v_a_2026_ = lean_ctor_get(v___x_1986_, 1);
v_isSharedCheck_2033_ = !lean_is_exclusive(v___x_1986_);
if (v_isSharedCheck_2033_ == 0)
{
v___x_2028_ = v___x_1986_;
v_isShared_2029_ = v_isSharedCheck_2033_;
goto v_resetjp_2027_;
}
else
{
lean_inc(v_a_2026_);
lean_inc(v_a_2025_);
lean_dec(v___x_1986_);
v___x_2028_ = lean_box(0);
v_isShared_2029_ = v_isSharedCheck_2033_;
goto v_resetjp_2027_;
}
v_resetjp_2027_:
{
lean_object* v___x_2031_; 
if (v_isShared_2029_ == 0)
{
v___x_2031_ = v___x_2028_;
goto v_reusejp_2030_;
}
else
{
lean_object* v_reuseFailAlloc_2032_; 
v_reuseFailAlloc_2032_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2032_, 0, v_a_2025_);
lean_ctor_set(v_reuseFailAlloc_2032_, 1, v_a_2026_);
v___x_2031_ = v_reuseFailAlloc_2032_;
goto v_reusejp_2030_;
}
v_reusejp_2030_:
{
return v___x_2031_;
}
}
}
}
else
{
lean_object* v_a_2034_; lean_object* v_a_2035_; lean_object* v___x_2037_; uint8_t v_isShared_2038_; uint8_t v_isSharedCheck_2042_; 
v_a_2034_ = lean_ctor_get(v___x_1982_, 0);
v_a_2035_ = lean_ctor_get(v___x_1982_, 1);
v_isSharedCheck_2042_ = !lean_is_exclusive(v___x_1982_);
if (v_isSharedCheck_2042_ == 0)
{
v___x_2037_ = v___x_1982_;
v_isShared_2038_ = v_isSharedCheck_2042_;
goto v_resetjp_2036_;
}
else
{
lean_inc(v_a_2035_);
lean_inc(v_a_2034_);
lean_dec(v___x_1982_);
v___x_2037_ = lean_box(0);
v_isShared_2038_ = v_isSharedCheck_2042_;
goto v_resetjp_2036_;
}
v_resetjp_2036_:
{
lean_object* v___x_2040_; 
if (v_isShared_2038_ == 0)
{
v___x_2040_ = v___x_2037_;
goto v_reusejp_2039_;
}
else
{
lean_object* v_reuseFailAlloc_2041_; 
v_reuseFailAlloc_2041_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2041_, 0, v_a_2034_);
lean_ctor_set(v_reuseFailAlloc_2041_, 1, v_a_2035_);
v___x_2040_ = v_reuseFailAlloc_2041_;
goto v_reusejp_2039_;
}
v_reusejp_2039_:
{
return v___x_2040_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindWithAnnotateState___boxed(lean_object* v_stx_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_){
_start:
{
lean_object* v_res_2046_; 
v_res_2046_ = l_Lean_Fmt_fmtGrindWithAnnotateState(v_stx_2043_, v_a_2044_, v_a_2045_);
lean_dec_ref(v_a_2044_);
lean_dec(v_stx_2043_);
return v_res_2046_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1(){
_start:
{
lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2060_ = l_Lean_Fmt_fmtAttribute;
v___x_2061_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__1));
v___x_2062_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___closed__3));
v___x_2063_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindWithAnnotateState___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2060_, v___x_2061_, v___x_2062_, v___x_2063_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___boxed(lean_object* v_a_2066_){
_start:
{
lean_object* v_res_2067_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1();
v_res_2067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2067_, 0, _res.v0);
}
return v_res_2067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFail(lean_object* v_x_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_){
_start:
{
lean_object* v___x_2081_; uint8_t v___x_2082_; lean_object* v___y_2084_; lean_object* v___y_2085_; lean_object* v___y_2086_; lean_object* v___y_2087_; 
v___x_2081_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFail___closed__1));
lean_inc(v_x_2078_);
v___x_2082_ = l_Lean_Syntax_isOfKind(v_x_2078_, v___x_2081_);
if (v___x_2082_ == 0)
{
lean_object* v___x_2105_; lean_object* v___x_2106_; 
lean_dec(v_x_2078_);
v___x_2105_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2105_);
lean_ctor_set(v___x_2106_, 1, v_a_2080_);
return v___x_2106_;
}
else
{
lean_object* v___x_2107_; lean_object* v_tk_2108_; lean_object* v_msg_x3f_2110_; lean_object* v___y_2111_; lean_object* v___y_2112_; lean_object* v___x_2127_; lean_object* v___x_2128_; uint8_t v___x_2129_; 
v___x_2107_ = lean_unsigned_to_nat(0u);
v_tk_2108_ = l_Lean_Syntax_getArg(v_x_2078_, v___x_2107_);
v___x_2127_ = lean_unsigned_to_nat(1u);
v___x_2128_ = l_Lean_Syntax_getArg(v_x_2078_, v___x_2127_);
lean_dec(v_x_2078_);
v___x_2129_ = l_Lean_Syntax_isNone(v___x_2128_);
if (v___x_2129_ == 0)
{
uint8_t v___x_2130_; 
lean_inc(v___x_2128_);
v___x_2130_ = l_Lean_Syntax_matchesNull(v___x_2128_, v___x_2127_);
if (v___x_2130_ == 0)
{
lean_object* v___x_2131_; lean_object* v___x_2132_; 
lean_dec(v___x_2128_);
lean_dec(v_tk_2108_);
v___x_2131_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2132_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2132_, 0, v___x_2131_);
lean_ctor_set(v___x_2132_, 1, v_a_2080_);
return v___x_2132_;
}
else
{
lean_object* v_msg_x3f_2133_; lean_object* v___x_2134_; uint8_t v___x_2135_; 
v_msg_x3f_2133_ = l_Lean_Syntax_getArg(v___x_2128_, v___x_2107_);
lean_dec(v___x_2128_);
v___x_2134_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFail___closed__3));
lean_inc(v_msg_x3f_2133_);
v___x_2135_ = l_Lean_Syntax_isOfKind(v_msg_x3f_2133_, v___x_2134_);
if (v___x_2135_ == 0)
{
lean_object* v___x_2136_; lean_object* v___x_2137_; 
lean_dec(v_msg_x3f_2133_);
lean_dec(v_tk_2108_);
v___x_2136_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2137_, 0, v___x_2136_);
lean_ctor_set(v___x_2137_, 1, v_a_2080_);
return v___x_2137_;
}
else
{
lean_object* v___x_2138_; 
v___x_2138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2138_, 0, v_msg_x3f_2133_);
v_msg_x3f_2110_ = v___x_2138_;
v___y_2111_ = v_a_2079_;
v___y_2112_ = v_a_2080_;
goto v___jp_2109_;
}
}
}
else
{
lean_object* v___x_2139_; 
lean_dec(v___x_2128_);
v___x_2139_ = lean_box(0);
v_msg_x3f_2110_ = v___x_2139_;
v___y_2111_ = v_a_2079_;
v___y_2112_ = v_a_2080_;
goto v___jp_2109_;
}
v___jp_2109_:
{
lean_object* v___x_2113_; 
v___x_2113_ = l_Lean_Fmt_fmt(v_tk_2108_, v___y_2111_, v___y_2112_);
if (lean_ptr_tag(v___x_2113_) == 0)
{
if (!lean_is_scalar(v_msg_x3f_2110_))
{
lean_object* v_a_2117_; lean_object* v_a_2118_; lean_object* v_val_2119_; lean_object* v___x_2121_; uint8_t v_isShared_2122_; uint8_t v_isSharedCheck_2126_; 
v_a_2117_ = lean_ctor_get(v___x_2113_, 0);
lean_inc(v_a_2117_);
v_a_2118_ = lean_ctor_get(v___x_2113_, 1);
lean_inc(v_a_2118_);
lean_dec_ref_known(v___x_2113_, 2);
v_val_2119_ = lean_ctor_get(v_msg_x3f_2110_, 0);
v_isSharedCheck_2126_ = !lean_is_exclusive(v_msg_x3f_2110_);
if (v_isSharedCheck_2126_ == 0)
{
v___x_2121_ = v_msg_x3f_2110_;
v_isShared_2122_ = v_isSharedCheck_2126_;
goto v_resetjp_2120_;
}
else
{
lean_inc(v_val_2119_);
lean_dec(v_msg_x3f_2110_);
v___x_2121_ = lean_box(0);
v_isShared_2122_ = v_isSharedCheck_2126_;
goto v_resetjp_2120_;
}
v_resetjp_2120_:
{
lean_object* v___x_2124_; 
if (v_isShared_2122_ == 0)
{
v___x_2124_ = v___x_2121_;
goto v_reusejp_2123_;
}
else
{
lean_object* v_reuseFailAlloc_2125_; 
v_reuseFailAlloc_2125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2125_, 0, v_val_2119_);
v___x_2124_ = v_reuseFailAlloc_2125_;
goto v_reusejp_2123_;
}
v_reusejp_2123_:
{
v___y_2084_ = v___y_2111_;
v___y_2085_ = v_a_2118_;
v___y_2086_ = v_a_2117_;
v___y_2087_ = v___x_2124_;
goto v___jp_2083_;
}
}
}
else
{
lean_object* v_a_2114_; lean_object* v_a_2115_; lean_object* v___x_2116_; 
v_a_2114_ = lean_ctor_get(v___x_2113_, 0);
lean_inc(v_a_2114_);
v_a_2115_ = lean_ctor_get(v___x_2113_, 1);
lean_inc(v_a_2115_);
lean_dec_ref_known(v___x_2113_, 2);
v___x_2116_ = lean_box(0);
v___y_2084_ = v___y_2111_;
v___y_2085_ = v_a_2115_;
v___y_2086_ = v_a_2114_;
v___y_2087_ = v___x_2116_;
goto v___jp_2083_;
}
}
else
{
lean_dec(v_msg_x3f_2110_);
return v___x_2113_;
}
}
}
v___jp_2083_:
{
lean_object* v___x_2088_; 
v___x_2088_ = l_Lean_Fmt_fmt_x3f(v___y_2087_, v___y_2084_, v___y_2085_);
if (lean_ptr_tag(v___x_2088_) == 0)
{
lean_object* v_a_2089_; lean_object* v_a_2090_; lean_object* v___x_2092_; uint8_t v_isShared_2093_; uint8_t v_isSharedCheck_2104_; 
v_a_2089_ = lean_ctor_get(v___x_2088_, 0);
v_a_2090_ = lean_ctor_get(v___x_2088_, 1);
v_isSharedCheck_2104_ = !lean_is_exclusive(v___x_2088_);
if (v_isSharedCheck_2104_ == 0)
{
v___x_2092_ = v___x_2088_;
v_isShared_2093_ = v_isSharedCheck_2104_;
goto v_resetjp_2091_;
}
else
{
lean_inc(v_a_2090_);
lean_inc(v_a_2089_);
lean_dec(v___x_2088_);
v___x_2092_ = lean_box(0);
v_isShared_2093_ = v_isSharedCheck_2104_;
goto v_resetjp_2091_;
}
v_resetjp_2091_:
{
lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; uint8_t v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2102_; 
v___x_2094_ = lean_unsigned_to_nat(2u);
v___x_2095_ = lean_mk_empty_array_with_capacity(v___x_2094_);
v___x_2096_ = lean_array_push(v___x_2095_, v___y_2086_);
v___x_2097_ = lean_array_push(v___x_2096_, v_a_2089_);
v___x_2098_ = 0;
v___x_2099_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2099_, 0, v___x_2082_);
lean_ctor_set_uint8(v___x_2099_, 1, v___x_2098_);
lean_ctor_set_uint8(v___x_2099_, 2, v___x_2098_);
lean_ctor_set_uint8(v___x_2099_, 3, v___x_2098_);
v___x_2100_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2097_, v___x_2099_);
if (v_isShared_2093_ == 0)
{
lean_ctor_set(v___x_2092_, 0, v___x_2100_);
v___x_2102_ = v___x_2092_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v___x_2100_);
lean_ctor_set(v_reuseFailAlloc_2103_, 1, v_a_2090_);
v___x_2102_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
return v___x_2102_;
}
}
}
else
{
lean_dec_ref(v___y_2086_);
return v___x_2088_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFail___boxed(lean_object* v_x_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_){
_start:
{
lean_object* v_res_2143_; 
v_res_2143_ = l_Lean_Fmt_fmtGrindFail(v_x_2140_, v_a_2141_, v_a_2142_);
lean_dec_ref(v_a_2141_);
return v_res_2143_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1(){
_start:
{
lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
v___x_2150_ = l_Lean_Fmt_fmtAttribute;
v___x_2151_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFail___closed__1));
v___x_2152_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___closed__1));
v___x_2153_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFail___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2150_, v___x_2151_, v___x_2152_, v___x_2153_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___boxed(lean_object* v_a_2156_){
_start:
{
lean_object* v_res_2157_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1();
v_res_2157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2157_, 0, _res.v0);
}
return v_res_2157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRenameI(lean_object* v_x_2165_, lean_object* v_a_2166_, lean_object* v_a_2167_){
_start:
{
lean_object* v___x_2168_; uint8_t v___x_2169_; 
v___x_2168_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRenameI___closed__1));
lean_inc(v_x_2165_);
v___x_2169_ = l_Lean_Syntax_isOfKind(v_x_2165_, v___x_2168_);
if (v___x_2169_ == 0)
{
lean_object* v___x_2170_; lean_object* v___x_2171_; 
lean_dec(v_x_2165_);
v___x_2170_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2171_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2171_, 0, v___x_2170_);
lean_ctor_set(v___x_2171_, 1, v_a_2167_);
return v___x_2171_;
}
else
{
lean_object* v___x_2172_; lean_object* v_tk_2173_; lean_object* v___x_2174_; 
v___x_2172_ = lean_unsigned_to_nat(0u);
v_tk_2173_ = l_Lean_Syntax_getArg(v_x_2165_, v___x_2172_);
v___x_2174_ = l_Lean_Fmt_fmt(v_tk_2173_, v_a_2166_, v_a_2167_);
if (lean_ptr_tag(v___x_2174_) == 0)
{
lean_object* v_a_2175_; lean_object* v_a_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v_args_2179_; lean_object* v___x_2180_; 
v_a_2175_ = lean_ctor_get(v___x_2174_, 0);
lean_inc(v_a_2175_);
v_a_2176_ = lean_ctor_get(v___x_2174_, 1);
lean_inc(v_a_2176_);
lean_dec_ref_known(v___x_2174_, 2);
v___x_2177_ = lean_unsigned_to_nat(1u);
v___x_2178_ = l_Lean_Syntax_getArg(v_x_2165_, v___x_2177_);
lean_dec(v_x_2165_);
v_args_2179_ = l_Lean_Syntax_getArgs(v___x_2178_);
lean_dec(v___x_2178_);
v___x_2180_ = l_Lean_Fmt_fmtArray___redArg(v_args_2179_, v_a_2166_, v_a_2176_);
if (lean_ptr_tag(v___x_2180_) == 0)
{
lean_object* v_a_2181_; lean_object* v_a_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2195_; 
v_a_2181_ = lean_ctor_get(v___x_2180_, 0);
v_a_2182_ = lean_ctor_get(v___x_2180_, 1);
v_isSharedCheck_2195_ = !lean_is_exclusive(v___x_2180_);
if (v_isSharedCheck_2195_ == 0)
{
v___x_2184_ = v___x_2180_;
v_isShared_2185_ = v_isSharedCheck_2195_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_a_2182_);
lean_inc(v_a_2181_);
lean_dec(v___x_2180_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2195_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; uint8_t v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2193_; 
v___x_2186_ = lean_mk_empty_array_with_capacity(v___x_2177_);
v___x_2187_ = lean_array_push(v___x_2186_, v_a_2175_);
v___x_2188_ = l_Array_append___redArg(v___x_2187_, v_a_2181_);
lean_dec(v_a_2181_);
v___x_2189_ = 0;
v___x_2190_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2190_, 0, v___x_2169_);
lean_ctor_set_uint8(v___x_2190_, 1, v___x_2189_);
lean_ctor_set_uint8(v___x_2190_, 2, v___x_2189_);
lean_ctor_set_uint8(v___x_2190_, 3, v___x_2189_);
v___x_2191_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2188_, v___x_2190_);
if (v_isShared_2185_ == 0)
{
lean_ctor_set(v___x_2184_, 0, v___x_2191_);
v___x_2193_ = v___x_2184_;
goto v_reusejp_2192_;
}
else
{
lean_object* v_reuseFailAlloc_2194_; 
v_reuseFailAlloc_2194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2194_, 0, v___x_2191_);
lean_ctor_set(v_reuseFailAlloc_2194_, 1, v_a_2182_);
v___x_2193_ = v_reuseFailAlloc_2194_;
goto v_reusejp_2192_;
}
v_reusejp_2192_:
{
return v___x_2193_;
}
}
}
else
{
lean_object* v_a_2196_; lean_object* v_a_2197_; lean_object* v___x_2199_; uint8_t v_isShared_2200_; uint8_t v_isSharedCheck_2204_; 
lean_dec(v_a_2175_);
v_a_2196_ = lean_ctor_get(v___x_2180_, 0);
v_a_2197_ = lean_ctor_get(v___x_2180_, 1);
v_isSharedCheck_2204_ = !lean_is_exclusive(v___x_2180_);
if (v_isSharedCheck_2204_ == 0)
{
v___x_2199_ = v___x_2180_;
v_isShared_2200_ = v_isSharedCheck_2204_;
goto v_resetjp_2198_;
}
else
{
lean_inc(v_a_2197_);
lean_inc(v_a_2196_);
lean_dec(v___x_2180_);
v___x_2199_ = lean_box(0);
v_isShared_2200_ = v_isSharedCheck_2204_;
goto v_resetjp_2198_;
}
v_resetjp_2198_:
{
lean_object* v___x_2202_; 
if (v_isShared_2200_ == 0)
{
v___x_2202_ = v___x_2199_;
goto v_reusejp_2201_;
}
else
{
lean_object* v_reuseFailAlloc_2203_; 
v_reuseFailAlloc_2203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2203_, 0, v_a_2196_);
lean_ctor_set(v_reuseFailAlloc_2203_, 1, v_a_2197_);
v___x_2202_ = v_reuseFailAlloc_2203_;
goto v_reusejp_2201_;
}
v_reusejp_2201_:
{
return v___x_2202_;
}
}
}
}
else
{
lean_dec(v_x_2165_);
return v___x_2174_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRenameI___boxed(lean_object* v_x_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_){
_start:
{
lean_object* v_res_2208_; 
v_res_2208_ = l_Lean_Fmt_fmtGrindRenameI(v_x_2205_, v_a_2206_, v_a_2207_);
lean_dec_ref(v_a_2206_);
return v_res_2208_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1(){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; 
v___x_2215_ = l_Lean_Fmt_fmtAttribute;
v___x_2216_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRenameI___closed__1));
v___x_2217_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___closed__1));
v___x_2218_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindRenameI___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2215_, v___x_2216_, v___x_2217_, v___x_2218_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___boxed(lean_object* v_a_2221_){
_start:
{
lean_object* v_res_2222_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1();
v_res_2222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2222_, 0, _res.v0);
}
return v_res_2222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindApply(lean_object* v_x_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_){
_start:
{
lean_object* v___x_2233_; uint8_t v___x_2234_; 
v___x_2233_ = ((lean_object*)(l_Lean_Fmt_fmtGrindApply___closed__1));
lean_inc(v_x_2230_);
v___x_2234_ = l_Lean_Syntax_isOfKind(v_x_2230_, v___x_2233_);
if (v___x_2234_ == 0)
{
lean_object* v___x_2235_; lean_object* v___x_2236_; 
lean_dec(v_x_2230_);
v___x_2235_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2235_);
lean_ctor_set(v___x_2236_, 1, v_a_2232_);
return v___x_2236_;
}
else
{
lean_object* v___x_2237_; lean_object* v_tk_2238_; lean_object* v___x_2239_; 
v___x_2237_ = lean_unsigned_to_nat(0u);
v_tk_2238_ = l_Lean_Syntax_getArg(v_x_2230_, v___x_2237_);
v___x_2239_ = l_Lean_Fmt_fmt(v_tk_2238_, v_a_2231_, v_a_2232_);
if (lean_ptr_tag(v___x_2239_) == 0)
{
lean_object* v_a_2240_; lean_object* v_a_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
v_a_2240_ = lean_ctor_get(v___x_2239_, 0);
lean_inc(v_a_2240_);
v_a_2241_ = lean_ctor_get(v___x_2239_, 1);
lean_inc(v_a_2241_);
lean_dec_ref_known(v___x_2239_, 2);
v___x_2242_ = lean_unsigned_to_nat(1u);
v___x_2243_ = l_Lean_Syntax_getArg(v_x_2230_, v___x_2242_);
lean_dec(v_x_2230_);
v___x_2244_ = l_Lean_Fmt_fmt(v___x_2243_, v_a_2231_, v_a_2241_);
if (lean_ptr_tag(v___x_2244_) == 0)
{
lean_object* v_a_2245_; lean_object* v_a_2246_; lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2260_; 
v_a_2245_ = lean_ctor_get(v___x_2244_, 0);
v_a_2246_ = lean_ctor_get(v___x_2244_, 1);
v_isSharedCheck_2260_ = !lean_is_exclusive(v___x_2244_);
if (v_isSharedCheck_2260_ == 0)
{
v___x_2248_ = v___x_2244_;
v_isShared_2249_ = v_isSharedCheck_2260_;
goto v_resetjp_2247_;
}
else
{
lean_inc(v_a_2246_);
lean_inc(v_a_2245_);
lean_dec(v___x_2244_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2260_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; uint8_t v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2258_; 
v___x_2250_ = lean_unsigned_to_nat(2u);
v___x_2251_ = lean_mk_empty_array_with_capacity(v___x_2250_);
v___x_2252_ = lean_array_push(v___x_2251_, v_a_2240_);
v___x_2253_ = lean_array_push(v___x_2252_, v_a_2245_);
v___x_2254_ = 0;
v___x_2255_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2255_, 0, v___x_2234_);
lean_ctor_set_uint8(v___x_2255_, 1, v___x_2254_);
lean_ctor_set_uint8(v___x_2255_, 2, v___x_2254_);
lean_ctor_set_uint8(v___x_2255_, 3, v___x_2254_);
v___x_2256_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2253_, v___x_2255_);
if (v_isShared_2249_ == 0)
{
lean_ctor_set(v___x_2248_, 0, v___x_2256_);
v___x_2258_ = v___x_2248_;
goto v_reusejp_2257_;
}
else
{
lean_object* v_reuseFailAlloc_2259_; 
v_reuseFailAlloc_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2259_, 0, v___x_2256_);
lean_ctor_set(v_reuseFailAlloc_2259_, 1, v_a_2246_);
v___x_2258_ = v_reuseFailAlloc_2259_;
goto v_reusejp_2257_;
}
v_reusejp_2257_:
{
return v___x_2258_;
}
}
}
else
{
lean_dec(v_a_2240_);
return v___x_2244_;
}
}
else
{
lean_dec(v_x_2230_);
return v___x_2239_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindApply___boxed(lean_object* v_x_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_){
_start:
{
lean_object* v_res_2264_; 
v_res_2264_ = l_Lean_Fmt_fmtGrindApply(v_x_2261_, v_a_2262_, v_a_2263_);
lean_dec_ref(v_a_2262_);
return v_res_2264_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1(){
_start:
{
lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2271_ = l_Lean_Fmt_fmtAttribute;
v___x_2272_ = ((lean_object*)(l_Lean_Fmt_fmtGrindApply___closed__1));
v___x_2273_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___closed__1));
v___x_2274_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindApply___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2271_, v___x_2272_, v___x_2273_, v___x_2274_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___boxed(lean_object* v_a_2277_){
_start:
{
lean_object* v_res_2278_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1();
v_res_2278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2278_, 0, _res.v0);
}
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindInternalize(lean_object* v_x_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_){
_start:
{
lean_object* v___x_2289_; uint8_t v___x_2290_; lean_object* v___y_2292_; lean_object* v___y_2293_; lean_object* v___y_2294_; lean_object* v___y_2295_; 
v___x_2289_ = ((lean_object*)(l_Lean_Fmt_fmtGrindInternalize___closed__1));
lean_inc(v_x_2286_);
v___x_2290_ = l_Lean_Syntax_isOfKind(v_x_2286_, v___x_2289_);
if (v___x_2290_ == 0)
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
lean_dec(v_x_2286_);
v___x_2313_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2314_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2313_);
lean_ctor_set(v___x_2314_, 1, v_a_2288_);
return v___x_2314_;
}
else
{
lean_object* v___x_2315_; lean_object* v_tk_2316_; lean_object* v_n_x3f_2318_; lean_object* v___y_2319_; lean_object* v___y_2320_; lean_object* v___x_2335_; lean_object* v___x_2336_; uint8_t v___x_2337_; 
v___x_2315_ = lean_unsigned_to_nat(0u);
v_tk_2316_ = l_Lean_Syntax_getArg(v_x_2286_, v___x_2315_);
v___x_2335_ = lean_unsigned_to_nat(1u);
v___x_2336_ = l_Lean_Syntax_getArg(v_x_2286_, v___x_2335_);
lean_dec(v_x_2286_);
v___x_2337_ = l_Lean_Syntax_isNone(v___x_2336_);
if (v___x_2337_ == 0)
{
uint8_t v___x_2338_; 
lean_inc(v___x_2336_);
v___x_2338_ = l_Lean_Syntax_matchesNull(v___x_2336_, v___x_2335_);
if (v___x_2338_ == 0)
{
lean_object* v___x_2339_; lean_object* v___x_2340_; 
lean_dec(v___x_2336_);
lean_dec(v_tk_2316_);
v___x_2339_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2340_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2339_);
lean_ctor_set(v___x_2340_, 1, v_a_2288_);
return v___x_2340_;
}
else
{
lean_object* v_n_x3f_2341_; lean_object* v___x_2342_; uint8_t v___x_2343_; 
v_n_x3f_2341_ = l_Lean_Syntax_getArg(v___x_2336_, v___x_2315_);
lean_dec(v___x_2336_);
v___x_2342_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFilterGenLt___closed__3));
lean_inc(v_n_x3f_2341_);
v___x_2343_ = l_Lean_Syntax_isOfKind(v_n_x3f_2341_, v___x_2342_);
if (v___x_2343_ == 0)
{
lean_object* v___x_2344_; lean_object* v___x_2345_; 
lean_dec(v_n_x3f_2341_);
lean_dec(v_tk_2316_);
v___x_2344_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2345_, 0, v___x_2344_);
lean_ctor_set(v___x_2345_, 1, v_a_2288_);
return v___x_2345_;
}
else
{
lean_object* v___x_2346_; 
v___x_2346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2346_, 0, v_n_x3f_2341_);
v_n_x3f_2318_ = v___x_2346_;
v___y_2319_ = v_a_2287_;
v___y_2320_ = v_a_2288_;
goto v___jp_2317_;
}
}
}
else
{
lean_object* v___x_2347_; 
lean_dec(v___x_2336_);
v___x_2347_ = lean_box(0);
v_n_x3f_2318_ = v___x_2347_;
v___y_2319_ = v_a_2287_;
v___y_2320_ = v_a_2288_;
goto v___jp_2317_;
}
v___jp_2317_:
{
lean_object* v___x_2321_; 
v___x_2321_ = l_Lean_Fmt_fmt(v_tk_2316_, v___y_2319_, v___y_2320_);
if (lean_ptr_tag(v___x_2321_) == 0)
{
if (!lean_is_scalar(v_n_x3f_2318_))
{
lean_object* v_a_2325_; lean_object* v_a_2326_; lean_object* v_val_2327_; lean_object* v___x_2329_; uint8_t v_isShared_2330_; uint8_t v_isSharedCheck_2334_; 
v_a_2325_ = lean_ctor_get(v___x_2321_, 0);
lean_inc(v_a_2325_);
v_a_2326_ = lean_ctor_get(v___x_2321_, 1);
lean_inc(v_a_2326_);
lean_dec_ref_known(v___x_2321_, 2);
v_val_2327_ = lean_ctor_get(v_n_x3f_2318_, 0);
v_isSharedCheck_2334_ = !lean_is_exclusive(v_n_x3f_2318_);
if (v_isSharedCheck_2334_ == 0)
{
v___x_2329_ = v_n_x3f_2318_;
v_isShared_2330_ = v_isSharedCheck_2334_;
goto v_resetjp_2328_;
}
else
{
lean_inc(v_val_2327_);
lean_dec(v_n_x3f_2318_);
v___x_2329_ = lean_box(0);
v_isShared_2330_ = v_isSharedCheck_2334_;
goto v_resetjp_2328_;
}
v_resetjp_2328_:
{
lean_object* v___x_2332_; 
if (v_isShared_2330_ == 0)
{
v___x_2332_ = v___x_2329_;
goto v_reusejp_2331_;
}
else
{
lean_object* v_reuseFailAlloc_2333_; 
v_reuseFailAlloc_2333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2333_, 0, v_val_2327_);
v___x_2332_ = v_reuseFailAlloc_2333_;
goto v_reusejp_2331_;
}
v_reusejp_2331_:
{
v___y_2292_ = v_a_2326_;
v___y_2293_ = v___y_2319_;
v___y_2294_ = v_a_2325_;
v___y_2295_ = v___x_2332_;
goto v___jp_2291_;
}
}
}
else
{
lean_object* v_a_2322_; lean_object* v_a_2323_; lean_object* v___x_2324_; 
v_a_2322_ = lean_ctor_get(v___x_2321_, 0);
lean_inc(v_a_2322_);
v_a_2323_ = lean_ctor_get(v___x_2321_, 1);
lean_inc(v_a_2323_);
lean_dec_ref_known(v___x_2321_, 2);
v___x_2324_ = lean_box(0);
v___y_2292_ = v_a_2323_;
v___y_2293_ = v___y_2319_;
v___y_2294_ = v_a_2322_;
v___y_2295_ = v___x_2324_;
goto v___jp_2291_;
}
}
else
{
lean_dec(v_n_x3f_2318_);
return v___x_2321_;
}
}
}
v___jp_2291_:
{
lean_object* v___x_2296_; 
v___x_2296_ = l_Lean_Fmt_fmt_x3f(v___y_2295_, v___y_2293_, v___y_2292_);
if (lean_ptr_tag(v___x_2296_) == 0)
{
lean_object* v_a_2297_; lean_object* v_a_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2312_; 
v_a_2297_ = lean_ctor_get(v___x_2296_, 0);
v_a_2298_ = lean_ctor_get(v___x_2296_, 1);
v_isSharedCheck_2312_ = !lean_is_exclusive(v___x_2296_);
if (v_isSharedCheck_2312_ == 0)
{
v___x_2300_ = v___x_2296_;
v_isShared_2301_ = v_isSharedCheck_2312_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_a_2298_);
lean_inc(v_a_2297_);
lean_dec(v___x_2296_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2312_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; uint8_t v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2310_; 
v___x_2302_ = lean_unsigned_to_nat(2u);
v___x_2303_ = lean_mk_empty_array_with_capacity(v___x_2302_);
v___x_2304_ = lean_array_push(v___x_2303_, v___y_2294_);
v___x_2305_ = lean_array_push(v___x_2304_, v_a_2297_);
v___x_2306_ = 0;
v___x_2307_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2307_, 0, v___x_2290_);
lean_ctor_set_uint8(v___x_2307_, 1, v___x_2306_);
lean_ctor_set_uint8(v___x_2307_, 2, v___x_2306_);
lean_ctor_set_uint8(v___x_2307_, 3, v___x_2306_);
v___x_2308_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2305_, v___x_2307_);
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 0, v___x_2308_);
v___x_2310_ = v___x_2300_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v___x_2308_);
lean_ctor_set(v_reuseFailAlloc_2311_, 1, v_a_2298_);
v___x_2310_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2309_;
}
v_reusejp_2309_:
{
return v___x_2310_;
}
}
}
else
{
lean_dec_ref(v___y_2294_);
return v___x_2296_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindInternalize___boxed(lean_object* v_x_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_){
_start:
{
lean_object* v_res_2351_; 
v_res_2351_ = l_Lean_Fmt_fmtGrindInternalize(v_x_2348_, v_a_2349_, v_a_2350_);
lean_dec_ref(v_a_2349_);
return v_res_2351_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1(){
_start:
{
lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; 
v___x_2358_ = l_Lean_Fmt_fmtAttribute;
v___x_2359_ = ((lean_object*)(l_Lean_Fmt_fmtGrindInternalize___closed__1));
v___x_2360_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___closed__1));
v___x_2361_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindInternalize___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2358_, v___x_2359_, v___x_2360_, v___x_2361_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___boxed(lean_object* v_a_2364_){
_start:
{
lean_object* v_res_2365_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1();
v_res_2365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2365_, 0, _res.v0);
}
return v_res_2365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindExact(lean_object* v_x_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_){
_start:
{
lean_object* v___x_2376_; uint8_t v___x_2377_; 
v___x_2376_ = ((lean_object*)(l_Lean_Fmt_fmtGrindExact___closed__1));
lean_inc(v_x_2373_);
v___x_2377_ = l_Lean_Syntax_isOfKind(v_x_2373_, v___x_2376_);
if (v___x_2377_ == 0)
{
lean_object* v___x_2378_; lean_object* v___x_2379_; 
lean_dec(v_x_2373_);
v___x_2378_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2379_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2379_, 0, v___x_2378_);
lean_ctor_set(v___x_2379_, 1, v_a_2375_);
return v___x_2379_;
}
else
{
lean_object* v___x_2380_; lean_object* v_tk_2381_; lean_object* v___x_2382_; 
v___x_2380_ = lean_unsigned_to_nat(0u);
v_tk_2381_ = l_Lean_Syntax_getArg(v_x_2373_, v___x_2380_);
v___x_2382_ = l_Lean_Fmt_fmt(v_tk_2381_, v_a_2374_, v_a_2375_);
if (lean_ptr_tag(v___x_2382_) == 0)
{
lean_object* v_a_2383_; lean_object* v_a_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; 
v_a_2383_ = lean_ctor_get(v___x_2382_, 0);
lean_inc(v_a_2383_);
v_a_2384_ = lean_ctor_get(v___x_2382_, 1);
lean_inc(v_a_2384_);
lean_dec_ref_known(v___x_2382_, 2);
v___x_2385_ = lean_unsigned_to_nat(1u);
v___x_2386_ = l_Lean_Syntax_getArg(v_x_2373_, v___x_2385_);
lean_dec(v_x_2373_);
v___x_2387_ = l_Lean_Fmt_fmt(v___x_2386_, v_a_2374_, v_a_2384_);
if (lean_ptr_tag(v___x_2387_) == 0)
{
lean_object* v_a_2388_; lean_object* v_a_2389_; lean_object* v___x_2391_; uint8_t v_isShared_2392_; uint8_t v_isSharedCheck_2403_; 
v_a_2388_ = lean_ctor_get(v___x_2387_, 0);
v_a_2389_ = lean_ctor_get(v___x_2387_, 1);
v_isSharedCheck_2403_ = !lean_is_exclusive(v___x_2387_);
if (v_isSharedCheck_2403_ == 0)
{
v___x_2391_ = v___x_2387_;
v_isShared_2392_ = v_isSharedCheck_2403_;
goto v_resetjp_2390_;
}
else
{
lean_inc(v_a_2389_);
lean_inc(v_a_2388_);
lean_dec(v___x_2387_);
v___x_2391_ = lean_box(0);
v_isShared_2392_ = v_isSharedCheck_2403_;
goto v_resetjp_2390_;
}
v_resetjp_2390_:
{
lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; uint8_t v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2401_; 
v___x_2393_ = lean_unsigned_to_nat(2u);
v___x_2394_ = lean_mk_empty_array_with_capacity(v___x_2393_);
v___x_2395_ = lean_array_push(v___x_2394_, v_a_2383_);
v___x_2396_ = lean_array_push(v___x_2395_, v_a_2388_);
v___x_2397_ = 0;
v___x_2398_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2398_, 0, v___x_2377_);
lean_ctor_set_uint8(v___x_2398_, 1, v___x_2397_);
lean_ctor_set_uint8(v___x_2398_, 2, v___x_2397_);
lean_ctor_set_uint8(v___x_2398_, 3, v___x_2397_);
v___x_2399_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2396_, v___x_2398_);
if (v_isShared_2392_ == 0)
{
lean_ctor_set(v___x_2391_, 0, v___x_2399_);
v___x_2401_ = v___x_2391_;
goto v_reusejp_2400_;
}
else
{
lean_object* v_reuseFailAlloc_2402_; 
v_reuseFailAlloc_2402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2402_, 0, v___x_2399_);
lean_ctor_set(v_reuseFailAlloc_2402_, 1, v_a_2389_);
v___x_2401_ = v_reuseFailAlloc_2402_;
goto v_reusejp_2400_;
}
v_reusejp_2400_:
{
return v___x_2401_;
}
}
}
else
{
lean_dec(v_a_2383_);
return v___x_2387_;
}
}
else
{
lean_dec(v_x_2373_);
return v___x_2382_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindExact___boxed(lean_object* v_x_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_){
_start:
{
lean_object* v_res_2407_; 
v_res_2407_ = l_Lean_Fmt_fmtGrindExact(v_x_2404_, v_a_2405_, v_a_2406_);
lean_dec_ref(v_a_2405_);
return v_res_2407_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1(){
_start:
{
lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2414_ = l_Lean_Fmt_fmtAttribute;
v___x_2415_ = ((lean_object*)(l_Lean_Fmt_fmtGrindExact___closed__1));
v___x_2416_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___closed__1));
v___x_2417_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindExact___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2414_, v___x_2415_, v___x_2416_, v___x_2417_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___boxed(lean_object* v_a_2420_){
_start:
{
lean_object* v_res_2421_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1();
v_res_2421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2421_, 0, _res.v0);
}
return v_res_2421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindInstantiate(lean_object* v_x_2432_, lean_object* v_a_2433_, lean_object* v_a_2434_){
_start:
{
lean_object* v___x_2435_; uint8_t v___x_2436_; lean_object* v___y_2438_; lean_object* v___y_2439_; lean_object* v___y_2440_; lean_object* v___y_2441_; lean_object* v___y_2442_; lean_object* v___y_2443_; lean_object* v___y_2444_; lean_object* v___y_2445_; lean_object* v___y_2446_; lean_object* v___y_2447_; 
v___x_2435_ = ((lean_object*)(l_Lean_Fmt_fmtGrindInstantiate___closed__1));
lean_inc(v_x_2432_);
v___x_2436_ = l_Lean_Syntax_isOfKind(v_x_2432_, v___x_2435_);
if (v___x_2436_ == 0)
{
lean_object* v___x_2484_; lean_object* v___x_2485_; 
lean_dec(v_x_2432_);
v___x_2484_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2485_, 0, v___x_2484_);
lean_ctor_set(v___x_2485_, 1, v_a_2434_);
return v___x_2485_;
}
else
{
lean_object* v___x_2486_; lean_object* v_tk_2487_; lean_object* v___y_2489_; lean_object* v___y_2490_; lean_object* v___y_2491_; lean_object* v_lbTk_x3f_2492_; lean_object* v_thms_x3f_2493_; lean_object* v_rbTk_x3f_2494_; lean_object* v___y_2495_; lean_object* v___y_2496_; lean_object* v___x_2512_; lean_object* v___y_2514_; lean_object* v___y_2515_; lean_object* v_approx_x3f_2516_; lean_object* v___y_2517_; lean_object* v___y_2518_; lean_object* v_only_x3f_2534_; lean_object* v___y_2535_; lean_object* v___y_2536_; lean_object* v___x_2546_; uint8_t v___x_2547_; 
v___x_2486_ = lean_unsigned_to_nat(0u);
v_tk_2487_ = l_Lean_Syntax_getArg(v_x_2432_, v___x_2486_);
v___x_2512_ = lean_unsigned_to_nat(1u);
v___x_2546_ = l_Lean_Syntax_getArg(v_x_2432_, v___x_2512_);
v___x_2547_ = l_Lean_Syntax_isNone(v___x_2546_);
if (v___x_2547_ == 0)
{
uint8_t v___x_2548_; 
lean_inc(v___x_2546_);
v___x_2548_ = l_Lean_Syntax_matchesNull(v___x_2546_, v___x_2512_);
if (v___x_2548_ == 0)
{
lean_object* v___x_2549_; lean_object* v___x_2550_; 
lean_dec(v___x_2546_);
lean_dec(v_tk_2487_);
lean_dec(v_x_2432_);
v___x_2549_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2550_, 0, v___x_2549_);
lean_ctor_set(v___x_2550_, 1, v_a_2434_);
return v___x_2550_;
}
else
{
lean_object* v_only_x3f_2551_; lean_object* v___x_2552_; 
v_only_x3f_2551_ = l_Lean_Syntax_getArg(v___x_2546_, v___x_2486_);
lean_dec(v___x_2546_);
v___x_2552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2552_, 0, v_only_x3f_2551_);
v_only_x3f_2534_ = v___x_2552_;
v___y_2535_ = v_a_2433_;
v___y_2536_ = v_a_2434_;
goto v___jp_2533_;
}
}
else
{
lean_object* v___x_2553_; 
lean_dec(v___x_2546_);
v___x_2553_ = lean_box(0);
v_only_x3f_2534_ = v___x_2553_;
v___y_2535_ = v_a_2433_;
v___y_2536_ = v_a_2434_;
goto v___jp_2533_;
}
v___jp_2488_:
{
lean_object* v___x_2497_; 
v___x_2497_ = l_Lean_Fmt_fmt(v_tk_2487_, v___y_2495_, v___y_2496_);
if (lean_ptr_tag(v___x_2497_) == 0)
{
lean_object* v_a_2498_; lean_object* v_a_2499_; lean_object* v___x_2500_; 
v_a_2498_ = lean_ctor_get(v___x_2497_, 0);
lean_inc(v_a_2498_);
v_a_2499_ = lean_ctor_get(v___x_2497_, 1);
lean_inc(v_a_2499_);
lean_dec_ref_known(v___x_2497_, 2);
v___x_2500_ = l_Lean_Fmt_fmt_x3f(v___y_2490_, v___y_2495_, v_a_2499_);
if (lean_ptr_tag(v___x_2500_) == 0)
{
lean_object* v_a_2501_; lean_object* v_a_2502_; lean_object* v___x_2503_; 
v_a_2501_ = lean_ctor_get(v___x_2500_, 0);
lean_inc(v_a_2501_);
v_a_2502_ = lean_ctor_get(v___x_2500_, 1);
lean_inc(v_a_2502_);
lean_dec_ref_known(v___x_2500_, 2);
v___x_2503_ = l_Lean_Fmt_fmt_x3f(v___y_2489_, v___y_2495_, v_a_2502_);
if (lean_ptr_tag(v___x_2503_) == 0)
{
lean_object* v_a_2504_; lean_object* v_a_2505_; lean_object* v___x_2506_; 
v_a_2504_ = lean_ctor_get(v___x_2503_, 0);
lean_inc(v_a_2504_);
v_a_2505_ = lean_ctor_get(v___x_2503_, 1);
lean_inc(v_a_2505_);
lean_dec_ref_known(v___x_2503_, 2);
v___x_2506_ = l_Lean_Fmt_fmt_x3f(v_lbTk_x3f_2492_, v___y_2495_, v_a_2505_);
if (lean_ptr_tag(v___x_2506_) == 0)
{
lean_object* v_a_2507_; lean_object* v_a_2508_; lean_object* v___x_2509_; 
v_a_2507_ = lean_ctor_get(v___x_2506_, 0);
lean_inc(v_a_2507_);
v_a_2508_ = lean_ctor_get(v___x_2506_, 1);
lean_inc(v_a_2508_);
lean_dec_ref_known(v___x_2506_, 2);
v___x_2509_ = ((lean_object*)(l_Lean_Fmt_fmtGrindInstantiate___closed__2));
if (!lean_is_scalar(v_thms_x3f_2493_))
{
lean_object* v_val_2511_; 
v_val_2511_ = lean_ctor_get(v_thms_x3f_2493_, 0);
lean_inc(v_val_2511_);
lean_dec_ref_known(v_thms_x3f_2493_, 1);
v___y_2438_ = v___x_2509_;
v___y_2439_ = v_a_2501_;
v___y_2440_ = v___y_2495_;
v___y_2441_ = v___y_2491_;
v___y_2442_ = v_a_2507_;
v___y_2443_ = v_a_2508_;
v___y_2444_ = v_a_2504_;
v___y_2445_ = v_a_2498_;
v___y_2446_ = v_rbTk_x3f_2494_;
v___y_2447_ = v_val_2511_;
goto v___jp_2437_;
}
else
{
lean_object* v___x_2510_; 
v___x_2510_ = ((lean_object*)(l_Lean_Fmt_fmtGrindInstantiate___closed__3));
v___y_2438_ = v___x_2509_;
v___y_2439_ = v_a_2501_;
v___y_2440_ = v___y_2495_;
v___y_2441_ = v___y_2491_;
v___y_2442_ = v_a_2507_;
v___y_2443_ = v_a_2508_;
v___y_2444_ = v_a_2504_;
v___y_2445_ = v_a_2498_;
v___y_2446_ = v_rbTk_x3f_2494_;
v___y_2447_ = v___x_2510_;
goto v___jp_2437_;
}
}
else
{
lean_dec(v_a_2504_);
lean_dec(v_a_2501_);
lean_dec(v_a_2498_);
lean_dec(v_rbTk_x3f_2494_);
lean_dec(v_thms_x3f_2493_);
return v___x_2506_;
}
}
else
{
lean_dec(v_a_2501_);
lean_dec(v_a_2498_);
lean_dec(v_rbTk_x3f_2494_);
lean_dec(v_thms_x3f_2493_);
lean_dec(v_lbTk_x3f_2492_);
return v___x_2503_;
}
}
else
{
lean_dec(v_a_2498_);
lean_dec(v_rbTk_x3f_2494_);
lean_dec(v_thms_x3f_2493_);
lean_dec(v_lbTk_x3f_2492_);
lean_dec(v___y_2489_);
return v___x_2500_;
}
}
else
{
lean_dec(v_rbTk_x3f_2494_);
lean_dec(v_thms_x3f_2493_);
lean_dec(v_lbTk_x3f_2492_);
lean_dec(v___y_2490_);
lean_dec(v___y_2489_);
return v___x_2497_;
}
}
v___jp_2513_:
{
lean_object* v___x_2519_; lean_object* v___x_2520_; uint8_t v___x_2521_; 
v___x_2519_ = lean_unsigned_to_nat(3u);
v___x_2520_ = l_Lean_Syntax_getArg(v_x_2432_, v___x_2519_);
lean_dec(v_x_2432_);
v___x_2521_ = l_Lean_Syntax_isNone(v___x_2520_);
if (v___x_2521_ == 0)
{
uint8_t v___x_2522_; 
lean_inc(v___x_2520_);
v___x_2522_ = l_Lean_Syntax_matchesNull(v___x_2520_, v___x_2519_);
if (v___x_2522_ == 0)
{
lean_object* v___x_2523_; lean_object* v___x_2524_; 
lean_dec(v___x_2520_);
lean_dec(v_approx_x3f_2516_);
lean_dec(v___y_2514_);
lean_dec(v_tk_2487_);
v___x_2523_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2524_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2524_, 0, v___x_2523_);
lean_ctor_set(v___x_2524_, 1, v___y_2518_);
return v___x_2524_;
}
else
{
lean_object* v_lbTk_x3f_2525_; lean_object* v___x_2526_; lean_object* v_rbTk_x3f_2527_; lean_object* v_thms_x3f_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; 
v_lbTk_x3f_2525_ = l_Lean_Syntax_getArg(v___x_2520_, v___x_2486_);
v___x_2526_ = l_Lean_Syntax_getArg(v___x_2520_, v___x_2512_);
v_rbTk_x3f_2527_ = l_Lean_Syntax_getArg(v___x_2520_, v___y_2515_);
lean_dec(v___x_2520_);
v_thms_x3f_2528_ = l_Lean_Syntax_getArgs(v___x_2526_);
lean_dec(v___x_2526_);
v___x_2529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2529_, 0, v_lbTk_x3f_2525_);
v___x_2530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2530_, 0, v_thms_x3f_2528_);
v___x_2531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2531_, 0, v_rbTk_x3f_2527_);
v___y_2489_ = v_approx_x3f_2516_;
v___y_2490_ = v___y_2514_;
v___y_2491_ = v___y_2515_;
v_lbTk_x3f_2492_ = v___x_2529_;
v_thms_x3f_2493_ = v___x_2530_;
v_rbTk_x3f_2494_ = v___x_2531_;
v___y_2495_ = v___y_2517_;
v___y_2496_ = v___y_2518_;
goto v___jp_2488_;
}
}
else
{
lean_object* v___x_2532_; 
lean_dec(v___x_2520_);
v___x_2532_ = lean_box(0);
v___y_2489_ = v_approx_x3f_2516_;
v___y_2490_ = v___y_2514_;
v___y_2491_ = v___y_2515_;
v_lbTk_x3f_2492_ = v___x_2532_;
v_thms_x3f_2493_ = v___x_2532_;
v_rbTk_x3f_2494_ = v___x_2532_;
v___y_2495_ = v___y_2517_;
v___y_2496_ = v___y_2518_;
goto v___jp_2488_;
}
}
v___jp_2533_:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; uint8_t v___x_2539_; 
v___x_2537_ = lean_unsigned_to_nat(2u);
v___x_2538_ = l_Lean_Syntax_getArg(v_x_2432_, v___x_2537_);
v___x_2539_ = l_Lean_Syntax_isNone(v___x_2538_);
if (v___x_2539_ == 0)
{
uint8_t v___x_2540_; 
lean_inc(v___x_2538_);
v___x_2540_ = l_Lean_Syntax_matchesNull(v___x_2538_, v___x_2512_);
if (v___x_2540_ == 0)
{
lean_object* v___x_2541_; lean_object* v___x_2542_; 
lean_dec(v___x_2538_);
lean_dec(v_only_x3f_2534_);
lean_dec(v_tk_2487_);
lean_dec(v_x_2432_);
v___x_2541_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2542_, 0, v___x_2541_);
lean_ctor_set(v___x_2542_, 1, v___y_2536_);
return v___x_2542_;
}
else
{
lean_object* v_approx_x3f_2543_; lean_object* v___x_2544_; 
v_approx_x3f_2543_ = l_Lean_Syntax_getArg(v___x_2538_, v___x_2486_);
lean_dec(v___x_2538_);
v___x_2544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2544_, 0, v_approx_x3f_2543_);
v___y_2514_ = v_only_x3f_2534_;
v___y_2515_ = v___x_2537_;
v_approx_x3f_2516_ = v___x_2544_;
v___y_2517_ = v___y_2535_;
v___y_2518_ = v___y_2536_;
goto v___jp_2513_;
}
}
else
{
lean_object* v___x_2545_; 
lean_dec(v___x_2538_);
v___x_2545_ = lean_box(0);
v___y_2514_ = v_only_x3f_2534_;
v___y_2515_ = v___x_2537_;
v_approx_x3f_2516_ = v___x_2545_;
v___y_2517_ = v___y_2535_;
v___y_2518_ = v___y_2536_;
goto v___jp_2513_;
}
}
}
v___jp_2437_:
{
lean_object* v___x_2448_; 
v___x_2448_ = l_Lean_Fmt_fmtTSepArray___redArg(v___y_2447_, v___y_2440_, v___y_2443_);
if (lean_ptr_tag(v___x_2448_) == 0)
{
lean_object* v_a_2449_; lean_object* v_a_2450_; lean_object* v___x_2451_; 
v_a_2449_ = lean_ctor_get(v___x_2448_, 0);
lean_inc(v_a_2449_);
v_a_2450_ = lean_ctor_get(v___x_2448_, 1);
lean_inc(v_a_2450_);
lean_dec_ref_known(v___x_2448_, 2);
v___x_2451_ = l_Lean_Fmt_fmt_x3f(v___y_2446_, v___y_2440_, v_a_2450_);
if (lean_ptr_tag(v___x_2451_) == 0)
{
lean_object* v_a_2452_; lean_object* v_a_2453_; lean_object* v___x_2455_; uint8_t v_isShared_2456_; uint8_t v_isSharedCheck_2474_; 
v_a_2452_ = lean_ctor_get(v___x_2451_, 0);
v_a_2453_ = lean_ctor_get(v___x_2451_, 1);
v_isSharedCheck_2474_ = !lean_is_exclusive(v___x_2451_);
if (v_isSharedCheck_2474_ == 0)
{
v___x_2455_ = v___x_2451_;
v_isShared_2456_ = v_isSharedCheck_2474_;
goto v_resetjp_2454_;
}
else
{
lean_inc(v_a_2453_);
lean_inc(v_a_2452_);
lean_dec(v___x_2451_);
v___x_2455_ = lean_box(0);
v_isShared_2456_ = v_isSharedCheck_2474_;
goto v_resetjp_2454_;
}
v_resetjp_2454_:
{
lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; uint8_t v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2472_; 
v___x_2457_ = lean_unsigned_to_nat(3u);
v___x_2458_ = lean_mk_empty_array_with_capacity(v___x_2457_);
v___x_2459_ = lean_array_push(v___x_2458_, v___y_2445_);
v___x_2460_ = lean_array_push(v___x_2459_, v___y_2439_);
v___x_2461_ = lean_array_push(v___x_2460_, v___y_2444_);
v___x_2462_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_2461_);
lean_dec_ref(v___x_2461_);
v___x_2463_ = 0;
v___x_2464_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2464_, 0, v___x_2463_);
lean_ctor_set_uint8(v___x_2464_, 1, v___x_2436_);
lean_inc_ref(v___y_2438_);
v___x_2465_ = l_Lean_Fmt_Layouts_collection(v___y_2438_, v___y_2442_, v_a_2449_, v_a_2452_, v___x_2464_);
lean_dec(v_a_2449_);
v___x_2466_ = lean_mk_empty_array_with_capacity(v___y_2441_);
v___x_2467_ = lean_array_push(v___x_2466_, v___x_2462_);
v___x_2468_ = lean_array_push(v___x_2467_, v___x_2465_);
v___x_2469_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2469_, 0, v___x_2436_);
lean_ctor_set_uint8(v___x_2469_, 1, v___x_2463_);
lean_ctor_set_uint8(v___x_2469_, 2, v___x_2463_);
lean_ctor_set_uint8(v___x_2469_, 3, v___x_2463_);
v___x_2470_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2468_, v___x_2469_);
if (v_isShared_2456_ == 0)
{
lean_ctor_set(v___x_2455_, 0, v___x_2470_);
v___x_2472_ = v___x_2455_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2473_; 
v_reuseFailAlloc_2473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2473_, 0, v___x_2470_);
lean_ctor_set(v_reuseFailAlloc_2473_, 1, v_a_2453_);
v___x_2472_ = v_reuseFailAlloc_2473_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
return v___x_2472_;
}
}
}
else
{
lean_dec(v_a_2449_);
lean_dec_ref(v___y_2445_);
lean_dec_ref(v___y_2444_);
lean_dec_ref(v___y_2442_);
lean_dec_ref(v___y_2439_);
return v___x_2451_;
}
}
else
{
lean_object* v_a_2475_; lean_object* v_a_2476_; lean_object* v___x_2478_; uint8_t v_isShared_2479_; uint8_t v_isSharedCheck_2483_; 
lean_dec(v___y_2446_);
lean_dec_ref(v___y_2445_);
lean_dec_ref(v___y_2444_);
lean_dec_ref(v___y_2442_);
lean_dec_ref(v___y_2439_);
v_a_2475_ = lean_ctor_get(v___x_2448_, 0);
v_a_2476_ = lean_ctor_get(v___x_2448_, 1);
v_isSharedCheck_2483_ = !lean_is_exclusive(v___x_2448_);
if (v_isSharedCheck_2483_ == 0)
{
v___x_2478_ = v___x_2448_;
v_isShared_2479_ = v_isSharedCheck_2483_;
goto v_resetjp_2477_;
}
else
{
lean_inc(v_a_2476_);
lean_inc(v_a_2475_);
lean_dec(v___x_2448_);
v___x_2478_ = lean_box(0);
v_isShared_2479_ = v_isSharedCheck_2483_;
goto v_resetjp_2477_;
}
v_resetjp_2477_:
{
lean_object* v___x_2481_; 
if (v_isShared_2479_ == 0)
{
v___x_2481_ = v___x_2478_;
goto v_reusejp_2480_;
}
else
{
lean_object* v_reuseFailAlloc_2482_; 
v_reuseFailAlloc_2482_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2482_, 0, v_a_2475_);
lean_ctor_set(v_reuseFailAlloc_2482_, 1, v_a_2476_);
v___x_2481_ = v_reuseFailAlloc_2482_;
goto v_reusejp_2480_;
}
v_reusejp_2480_:
{
return v___x_2481_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindInstantiate___boxed(lean_object* v_x_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_){
_start:
{
lean_object* v_res_2557_; 
v_res_2557_ = l_Lean_Fmt_fmtGrindInstantiate(v_x_2554_, v_a_2555_, v_a_2556_);
lean_dec_ref(v_a_2555_);
return v_res_2557_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1(){
_start:
{
lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; 
v___x_2564_ = l_Lean_Fmt_fmtAttribute;
v___x_2565_ = ((lean_object*)(l_Lean_Fmt_fmtGrindInstantiate___closed__1));
v___x_2566_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___closed__1));
v___x_2567_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindInstantiate___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2564_, v___x_2565_, v___x_2566_, v___x_2567_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___boxed(lean_object* v_a_2570_){
_start:
{
lean_object* v_res_2571_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1();
v_res_2571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2571_, 0, _res.v0);
}
return v_res_2571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindUse(lean_object* v_x_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_){
_start:
{
lean_object* v___x_2582_; uint8_t v___x_2583_; 
v___x_2582_ = ((lean_object*)(l_Lean_Fmt_fmtGrindUse___closed__1));
lean_inc(v_x_2579_);
v___x_2583_ = l_Lean_Syntax_isOfKind(v_x_2579_, v___x_2582_);
if (v___x_2583_ == 0)
{
lean_object* v___x_2584_; lean_object* v___x_2585_; 
lean_dec(v_x_2579_);
v___x_2584_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2585_, 0, v___x_2584_);
lean_ctor_set(v___x_2585_, 1, v_a_2581_);
return v___x_2585_;
}
else
{
lean_object* v___x_2586_; lean_object* v_tk_2587_; lean_object* v___x_2588_; 
v___x_2586_ = lean_unsigned_to_nat(0u);
v_tk_2587_ = l_Lean_Syntax_getArg(v_x_2579_, v___x_2586_);
v___x_2588_ = l_Lean_Fmt_fmt(v_tk_2587_, v_a_2580_, v_a_2581_);
if (lean_ptr_tag(v___x_2588_) == 0)
{
lean_object* v_a_2589_; lean_object* v_a_2590_; lean_object* v___x_2591_; lean_object* v_lbTk_2592_; lean_object* v___x_2593_; 
v_a_2589_ = lean_ctor_get(v___x_2588_, 0);
lean_inc(v_a_2589_);
v_a_2590_ = lean_ctor_get(v___x_2588_, 1);
lean_inc(v_a_2590_);
lean_dec_ref_known(v___x_2588_, 2);
v___x_2591_ = lean_unsigned_to_nat(1u);
v_lbTk_2592_ = l_Lean_Syntax_getArg(v_x_2579_, v___x_2591_);
v___x_2593_ = l_Lean_Fmt_fmt(v_lbTk_2592_, v_a_2580_, v_a_2590_);
if (lean_ptr_tag(v___x_2593_) == 0)
{
lean_object* v_a_2594_; lean_object* v_a_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v_thms_2598_; lean_object* v___x_2599_; 
v_a_2594_ = lean_ctor_get(v___x_2593_, 0);
lean_inc(v_a_2594_);
v_a_2595_ = lean_ctor_get(v___x_2593_, 1);
lean_inc(v_a_2595_);
lean_dec_ref_known(v___x_2593_, 2);
v___x_2596_ = lean_unsigned_to_nat(2u);
v___x_2597_ = l_Lean_Syntax_getArg(v_x_2579_, v___x_2596_);
v_thms_2598_ = l_Lean_Syntax_getArgs(v___x_2597_);
lean_dec(v___x_2597_);
v___x_2599_ = l_Lean_Fmt_fmtTSepArray___redArg(v_thms_2598_, v_a_2580_, v_a_2595_);
if (lean_ptr_tag(v___x_2599_) == 0)
{
lean_object* v_a_2600_; lean_object* v_a_2601_; lean_object* v___x_2602_; lean_object* v_rbTk_2603_; lean_object* v___x_2604_; 
v_a_2600_ = lean_ctor_get(v___x_2599_, 0);
lean_inc(v_a_2600_);
v_a_2601_ = lean_ctor_get(v___x_2599_, 1);
lean_inc(v_a_2601_);
lean_dec_ref_known(v___x_2599_, 2);
v___x_2602_ = lean_unsigned_to_nat(3u);
v_rbTk_2603_ = l_Lean_Syntax_getArg(v_x_2579_, v___x_2602_);
lean_dec(v_x_2579_);
v___x_2604_ = l_Lean_Fmt_fmt(v_rbTk_2603_, v_a_2580_, v_a_2601_);
if (lean_ptr_tag(v___x_2604_) == 0)
{
lean_object* v_a_2605_; lean_object* v_a_2606_; lean_object* v___x_2608_; uint8_t v_isShared_2609_; uint8_t v_isSharedCheck_2622_; 
v_a_2605_ = lean_ctor_get(v___x_2604_, 0);
v_a_2606_ = lean_ctor_get(v___x_2604_, 1);
v_isSharedCheck_2622_ = !lean_is_exclusive(v___x_2604_);
if (v_isSharedCheck_2622_ == 0)
{
v___x_2608_ = v___x_2604_;
v_isShared_2609_ = v_isSharedCheck_2622_;
goto v_resetjp_2607_;
}
else
{
lean_inc(v_a_2606_);
lean_inc(v_a_2605_);
lean_dec(v___x_2604_);
v___x_2608_ = lean_box(0);
v_isShared_2609_ = v_isSharedCheck_2622_;
goto v_resetjp_2607_;
}
v_resetjp_2607_:
{
lean_object* v___x_2610_; uint8_t v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2620_; 
v___x_2610_ = ((lean_object*)(l_Lean_Fmt_fmtGrindInstantiate___closed__2));
v___x_2611_ = 0;
v___x_2612_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2612_, 0, v___x_2611_);
lean_ctor_set_uint8(v___x_2612_, 1, v___x_2583_);
v___x_2613_ = l_Lean_Fmt_Layouts_collection(v___x_2610_, v_a_2594_, v_a_2600_, v_a_2605_, v___x_2612_);
lean_dec(v_a_2600_);
v___x_2614_ = lean_mk_empty_array_with_capacity(v___x_2596_);
v___x_2615_ = lean_array_push(v___x_2614_, v_a_2589_);
v___x_2616_ = lean_array_push(v___x_2615_, v___x_2613_);
v___x_2617_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2617_, 0, v___x_2583_);
lean_ctor_set_uint8(v___x_2617_, 1, v___x_2611_);
lean_ctor_set_uint8(v___x_2617_, 2, v___x_2611_);
lean_ctor_set_uint8(v___x_2617_, 3, v___x_2611_);
v___x_2618_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2616_, v___x_2617_);
if (v_isShared_2609_ == 0)
{
lean_ctor_set(v___x_2608_, 0, v___x_2618_);
v___x_2620_ = v___x_2608_;
goto v_reusejp_2619_;
}
else
{
lean_object* v_reuseFailAlloc_2621_; 
v_reuseFailAlloc_2621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2621_, 0, v___x_2618_);
lean_ctor_set(v_reuseFailAlloc_2621_, 1, v_a_2606_);
v___x_2620_ = v_reuseFailAlloc_2621_;
goto v_reusejp_2619_;
}
v_reusejp_2619_:
{
return v___x_2620_;
}
}
}
else
{
lean_dec(v_a_2600_);
lean_dec(v_a_2594_);
lean_dec(v_a_2589_);
return v___x_2604_;
}
}
else
{
lean_object* v_a_2623_; lean_object* v_a_2624_; lean_object* v___x_2626_; uint8_t v_isShared_2627_; uint8_t v_isSharedCheck_2631_; 
lean_dec(v_a_2594_);
lean_dec(v_a_2589_);
lean_dec(v_x_2579_);
v_a_2623_ = lean_ctor_get(v___x_2599_, 0);
v_a_2624_ = lean_ctor_get(v___x_2599_, 1);
v_isSharedCheck_2631_ = !lean_is_exclusive(v___x_2599_);
if (v_isSharedCheck_2631_ == 0)
{
v___x_2626_ = v___x_2599_;
v_isShared_2627_ = v_isSharedCheck_2631_;
goto v_resetjp_2625_;
}
else
{
lean_inc(v_a_2624_);
lean_inc(v_a_2623_);
lean_dec(v___x_2599_);
v___x_2626_ = lean_box(0);
v_isShared_2627_ = v_isSharedCheck_2631_;
goto v_resetjp_2625_;
}
v_resetjp_2625_:
{
lean_object* v___x_2629_; 
if (v_isShared_2627_ == 0)
{
v___x_2629_ = v___x_2626_;
goto v_reusejp_2628_;
}
else
{
lean_object* v_reuseFailAlloc_2630_; 
v_reuseFailAlloc_2630_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2630_, 0, v_a_2623_);
lean_ctor_set(v_reuseFailAlloc_2630_, 1, v_a_2624_);
v___x_2629_ = v_reuseFailAlloc_2630_;
goto v_reusejp_2628_;
}
v_reusejp_2628_:
{
return v___x_2629_;
}
}
}
}
else
{
lean_dec(v_a_2589_);
lean_dec(v_x_2579_);
return v___x_2593_;
}
}
else
{
lean_dec(v_x_2579_);
return v___x_2588_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindUse___boxed(lean_object* v_x_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_){
_start:
{
lean_object* v_res_2635_; 
v_res_2635_ = l_Lean_Fmt_fmtGrindUse(v_x_2632_, v_a_2633_, v_a_2634_);
lean_dec_ref(v_a_2633_);
return v_res_2635_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1(){
_start:
{
lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
v___x_2642_ = l_Lean_Fmt_fmtAttribute;
v___x_2643_ = ((lean_object*)(l_Lean_Fmt_fmtGrindUse___closed__1));
v___x_2644_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___closed__1));
v___x_2645_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindUse___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2642_, v___x_2643_, v___x_2644_, v___x_2645_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___boxed(lean_object* v_a_2648_){
_start:
{
lean_object* v_res_2649_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1();
v_res_2649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2649_, 0, _res.v0);
}
return v_res_2649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFinish(lean_object* v_x_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_){
_start:
{
lean_object* v___x_2660_; uint8_t v___x_2661_; 
v___x_2660_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFinish___closed__1));
lean_inc(v_x_2657_);
v___x_2661_ = l_Lean_Syntax_isOfKind(v_x_2657_, v___x_2660_);
if (v___x_2661_ == 0)
{
lean_object* v___x_2662_; lean_object* v___x_2663_; 
lean_dec(v_x_2657_);
v___x_2662_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2663_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2663_, 0, v___x_2662_);
lean_ctor_set(v___x_2663_, 1, v_a_2659_);
return v___x_2663_;
}
else
{
lean_object* v___x_2664_; lean_object* v_tk_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___y_2669_; lean_object* v_lbTk_x3f_2670_; lean_object* v_args_x3f_2671_; lean_object* v_rbTk_x3f_2672_; lean_object* v___y_2673_; lean_object* v___y_2674_; lean_object* v___x_2689_; lean_object* v_only_x3f_2691_; lean_object* v___y_2692_; lean_object* v___y_2693_; lean_object* v___x_2708_; uint8_t v___x_2709_; 
v___x_2664_ = lean_unsigned_to_nat(0u);
v_tk_2665_ = l_Lean_Syntax_getArg(v_x_2657_, v___x_2664_);
v___x_2666_ = lean_unsigned_to_nat(1u);
v___x_2667_ = l_Lean_Syntax_getArg(v_x_2657_, v___x_2666_);
v___x_2689_ = lean_unsigned_to_nat(2u);
v___x_2708_ = l_Lean_Syntax_getArg(v_x_2657_, v___x_2689_);
v___x_2709_ = l_Lean_Syntax_isNone(v___x_2708_);
if (v___x_2709_ == 0)
{
uint8_t v___x_2710_; 
lean_inc(v___x_2708_);
v___x_2710_ = l_Lean_Syntax_matchesNull(v___x_2708_, v___x_2666_);
if (v___x_2710_ == 0)
{
lean_object* v___x_2711_; lean_object* v___x_2712_; 
lean_dec(v___x_2708_);
lean_dec(v___x_2667_);
lean_dec(v_tk_2665_);
lean_dec(v_x_2657_);
v___x_2711_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2712_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2712_, 0, v___x_2711_);
lean_ctor_set(v___x_2712_, 1, v_a_2659_);
return v___x_2712_;
}
else
{
lean_object* v_only_x3f_2713_; lean_object* v___x_2714_; 
v_only_x3f_2713_ = l_Lean_Syntax_getArg(v___x_2708_, v___x_2664_);
lean_dec(v___x_2708_);
v___x_2714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2714_, 0, v_only_x3f_2713_);
v_only_x3f_2691_ = v___x_2714_;
v___y_2692_ = v_a_2658_;
v___y_2693_ = v_a_2659_;
goto v___jp_2690_;
}
}
else
{
lean_object* v___x_2715_; 
lean_dec(v___x_2708_);
v___x_2715_ = lean_box(0);
v_only_x3f_2691_ = v___x_2715_;
v___y_2692_ = v_a_2658_;
v___y_2693_ = v_a_2659_;
goto v___jp_2690_;
}
v___jp_2668_:
{
lean_object* v_cfgItems_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; 
v_cfgItems_2675_ = l_Lean_Syntax_getArgs(v___x_2667_);
lean_dec(v___x_2667_);
v___x_2676_ = lean_mk_empty_array_with_capacity(v___x_2666_);
v___x_2677_ = lean_array_push(v___x_2676_, v_tk_2665_);
v___x_2678_ = lean_box(0);
if (!lean_is_scalar(v_args_x3f_2671_))
{
lean_object* v_val_2680_; lean_object* v___x_2682_; uint8_t v_isShared_2683_; uint8_t v_isSharedCheck_2688_; 
v_val_2680_ = lean_ctor_get(v_args_x3f_2671_, 0);
v_isSharedCheck_2688_ = !lean_is_exclusive(v_args_x3f_2671_);
if (v_isSharedCheck_2688_ == 0)
{
v___x_2682_ = v_args_x3f_2671_;
v_isShared_2683_ = v_isSharedCheck_2688_;
goto v_resetjp_2681_;
}
else
{
lean_inc(v_val_2680_);
lean_dec(v_args_x3f_2671_);
v___x_2682_ = lean_box(0);
v_isShared_2683_ = v_isSharedCheck_2688_;
goto v_resetjp_2681_;
}
v_resetjp_2681_:
{
lean_object* v___x_2685_; 
if (v_isShared_2683_ == 0)
{
v___x_2685_ = v___x_2682_;
goto v_reusejp_2684_;
}
else
{
lean_object* v_reuseFailAlloc_2687_; 
v_reuseFailAlloc_2687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2687_, 0, v_val_2680_);
v___x_2685_ = v_reuseFailAlloc_2687_;
goto v_reusejp_2684_;
}
v_reusejp_2684_:
{
lean_object* v___x_2686_; 
v___x_2686_ = l_Lean_Fmt_fmtSimpLikeWithGenericConfig(v___x_2677_, v_cfgItems_2675_, v___x_2678_, v___y_2669_, v_lbTk_x3f_2670_, v___x_2685_, v_rbTk_x3f_2672_, v___x_2678_, v___y_2673_, v___y_2674_);
return v___x_2686_;
}
}
}
else
{
lean_object* v___x_2679_; 
v___x_2679_ = l_Lean_Fmt_fmtSimpLikeWithGenericConfig(v___x_2677_, v_cfgItems_2675_, v___x_2678_, v___y_2669_, v_lbTk_x3f_2670_, v___x_2678_, v_rbTk_x3f_2672_, v___x_2678_, v___y_2673_, v___y_2674_);
return v___x_2679_;
}
}
v___jp_2690_:
{
lean_object* v___x_2694_; lean_object* v___x_2695_; uint8_t v___x_2696_; 
v___x_2694_ = lean_unsigned_to_nat(3u);
v___x_2695_ = l_Lean_Syntax_getArg(v_x_2657_, v___x_2694_);
lean_dec(v_x_2657_);
v___x_2696_ = l_Lean_Syntax_isNone(v___x_2695_);
if (v___x_2696_ == 0)
{
uint8_t v___x_2697_; 
lean_inc(v___x_2695_);
v___x_2697_ = l_Lean_Syntax_matchesNull(v___x_2695_, v___x_2694_);
if (v___x_2697_ == 0)
{
lean_object* v___x_2698_; lean_object* v___x_2699_; 
lean_dec(v___x_2695_);
lean_dec(v_only_x3f_2691_);
lean_dec(v___x_2667_);
lean_dec(v_tk_2665_);
v___x_2698_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2699_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2699_, 0, v___x_2698_);
lean_ctor_set(v___x_2699_, 1, v___y_2693_);
return v___x_2699_;
}
else
{
lean_object* v_lbTk_x3f_2700_; lean_object* v___x_2701_; lean_object* v_rbTk_x3f_2702_; lean_object* v_args_x3f_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; 
v_lbTk_x3f_2700_ = l_Lean_Syntax_getArg(v___x_2695_, v___x_2664_);
v___x_2701_ = l_Lean_Syntax_getArg(v___x_2695_, v___x_2666_);
v_rbTk_x3f_2702_ = l_Lean_Syntax_getArg(v___x_2695_, v___x_2689_);
lean_dec(v___x_2695_);
v_args_x3f_2703_ = l_Lean_Syntax_getArgs(v___x_2701_);
lean_dec(v___x_2701_);
v___x_2704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2704_, 0, v_lbTk_x3f_2700_);
v___x_2705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2705_, 0, v_args_x3f_2703_);
v___x_2706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2706_, 0, v_rbTk_x3f_2702_);
v___y_2669_ = v_only_x3f_2691_;
v_lbTk_x3f_2670_ = v___x_2704_;
v_args_x3f_2671_ = v___x_2705_;
v_rbTk_x3f_2672_ = v___x_2706_;
v___y_2673_ = v___y_2692_;
v___y_2674_ = v___y_2693_;
goto v___jp_2668_;
}
}
else
{
lean_object* v___x_2707_; 
lean_dec(v___x_2695_);
v___x_2707_ = lean_box(0);
v___y_2669_ = v_only_x3f_2691_;
v_lbTk_x3f_2670_ = v___x_2707_;
v_args_x3f_2671_ = v___x_2707_;
v_rbTk_x3f_2672_ = v___x_2707_;
v___y_2673_ = v___y_2692_;
v___y_2674_ = v___y_2693_;
goto v___jp_2668_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFinish___boxed(lean_object* v_x_2716_, lean_object* v_a_2717_, lean_object* v_a_2718_){
_start:
{
lean_object* v_res_2719_; 
v_res_2719_ = l_Lean_Fmt_fmtGrindFinish(v_x_2716_, v_a_2717_, v_a_2718_);
lean_dec_ref(v_a_2717_);
return v_res_2719_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1(){
_start:
{
lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; 
v___x_2726_ = l_Lean_Fmt_fmtAttribute;
v___x_2727_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFinish___closed__1));
v___x_2728_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___closed__1));
v___x_2729_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFinish___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2726_, v___x_2727_, v___x_2728_, v___x_2729_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___boxed(lean_object* v_a_2732_){
_start:
{
lean_object* v_res_2733_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1();
v_res_2733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2733_, 0, _res.v0);
}
return v_res_2733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFinishTrace(lean_object* v_x_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_){
_start:
{
lean_object* v___x_2744_; uint8_t v___x_2745_; 
v___x_2744_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFinishTrace___closed__1));
lean_inc(v_x_2741_);
v___x_2745_ = l_Lean_Syntax_isOfKind(v_x_2741_, v___x_2744_);
if (v___x_2745_ == 0)
{
lean_object* v___x_2746_; lean_object* v___x_2747_; 
lean_dec(v_x_2741_);
v___x_2746_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2747_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2747_, 0, v___x_2746_);
lean_ctor_set(v___x_2747_, 1, v_a_2743_);
return v___x_2747_;
}
else
{
lean_object* v___x_2748_; lean_object* v_tk_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___y_2753_; lean_object* v_lbTk_x3f_2754_; lean_object* v_args_x3f_2755_; lean_object* v_rbTk_x3f_2756_; lean_object* v___y_2757_; lean_object* v___y_2758_; lean_object* v___x_2773_; lean_object* v_only_x3f_2775_; lean_object* v___y_2776_; lean_object* v___y_2777_; lean_object* v___x_2792_; uint8_t v___x_2793_; 
v___x_2748_ = lean_unsigned_to_nat(0u);
v_tk_2749_ = l_Lean_Syntax_getArg(v_x_2741_, v___x_2748_);
v___x_2750_ = lean_unsigned_to_nat(1u);
v___x_2751_ = l_Lean_Syntax_getArg(v_x_2741_, v___x_2750_);
v___x_2773_ = lean_unsigned_to_nat(2u);
v___x_2792_ = l_Lean_Syntax_getArg(v_x_2741_, v___x_2773_);
v___x_2793_ = l_Lean_Syntax_isNone(v___x_2792_);
if (v___x_2793_ == 0)
{
uint8_t v___x_2794_; 
lean_inc(v___x_2792_);
v___x_2794_ = l_Lean_Syntax_matchesNull(v___x_2792_, v___x_2750_);
if (v___x_2794_ == 0)
{
lean_object* v___x_2795_; lean_object* v___x_2796_; 
lean_dec(v___x_2792_);
lean_dec(v___x_2751_);
lean_dec(v_tk_2749_);
lean_dec(v_x_2741_);
v___x_2795_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2795_);
lean_ctor_set(v___x_2796_, 1, v_a_2743_);
return v___x_2796_;
}
else
{
lean_object* v_only_x3f_2797_; lean_object* v___x_2798_; 
v_only_x3f_2797_ = l_Lean_Syntax_getArg(v___x_2792_, v___x_2748_);
lean_dec(v___x_2792_);
v___x_2798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2798_, 0, v_only_x3f_2797_);
v_only_x3f_2775_ = v___x_2798_;
v___y_2776_ = v_a_2742_;
v___y_2777_ = v_a_2743_;
goto v___jp_2774_;
}
}
else
{
lean_object* v___x_2799_; 
lean_dec(v___x_2792_);
v___x_2799_ = lean_box(0);
v_only_x3f_2775_ = v___x_2799_;
v___y_2776_ = v_a_2742_;
v___y_2777_ = v_a_2743_;
goto v___jp_2774_;
}
v___jp_2752_:
{
lean_object* v_cfgItems_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; 
v_cfgItems_2759_ = l_Lean_Syntax_getArgs(v___x_2751_);
lean_dec(v___x_2751_);
v___x_2760_ = lean_mk_empty_array_with_capacity(v___x_2750_);
v___x_2761_ = lean_array_push(v___x_2760_, v_tk_2749_);
v___x_2762_ = lean_box(0);
if (!lean_is_scalar(v_args_x3f_2755_))
{
lean_object* v_val_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2772_; 
v_val_2764_ = lean_ctor_get(v_args_x3f_2755_, 0);
v_isSharedCheck_2772_ = !lean_is_exclusive(v_args_x3f_2755_);
if (v_isSharedCheck_2772_ == 0)
{
v___x_2766_ = v_args_x3f_2755_;
v_isShared_2767_ = v_isSharedCheck_2772_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_val_2764_);
lean_dec(v_args_x3f_2755_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2772_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v___x_2769_; 
if (v_isShared_2767_ == 0)
{
v___x_2769_ = v___x_2766_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2771_; 
v_reuseFailAlloc_2771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2771_, 0, v_val_2764_);
v___x_2769_ = v_reuseFailAlloc_2771_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
lean_object* v___x_2770_; 
v___x_2770_ = l_Lean_Fmt_fmtSimpLikeWithGenericConfig(v___x_2761_, v_cfgItems_2759_, v___x_2762_, v___y_2753_, v_lbTk_x3f_2754_, v___x_2769_, v_rbTk_x3f_2756_, v___x_2762_, v___y_2757_, v___y_2758_);
return v___x_2770_;
}
}
}
else
{
lean_object* v___x_2763_; 
v___x_2763_ = l_Lean_Fmt_fmtSimpLikeWithGenericConfig(v___x_2761_, v_cfgItems_2759_, v___x_2762_, v___y_2753_, v_lbTk_x3f_2754_, v___x_2762_, v_rbTk_x3f_2756_, v___x_2762_, v___y_2757_, v___y_2758_);
return v___x_2763_;
}
}
v___jp_2774_:
{
lean_object* v___x_2778_; lean_object* v___x_2779_; uint8_t v___x_2780_; 
v___x_2778_ = lean_unsigned_to_nat(3u);
v___x_2779_ = l_Lean_Syntax_getArg(v_x_2741_, v___x_2778_);
lean_dec(v_x_2741_);
v___x_2780_ = l_Lean_Syntax_isNone(v___x_2779_);
if (v___x_2780_ == 0)
{
uint8_t v___x_2781_; 
lean_inc(v___x_2779_);
v___x_2781_ = l_Lean_Syntax_matchesNull(v___x_2779_, v___x_2778_);
if (v___x_2781_ == 0)
{
lean_object* v___x_2782_; lean_object* v___x_2783_; 
lean_dec(v___x_2779_);
lean_dec(v_only_x3f_2775_);
lean_dec(v___x_2751_);
lean_dec(v_tk_2749_);
v___x_2782_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2783_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2783_, 0, v___x_2782_);
lean_ctor_set(v___x_2783_, 1, v___y_2777_);
return v___x_2783_;
}
else
{
lean_object* v_lbTk_x3f_2784_; lean_object* v___x_2785_; lean_object* v_rbTk_x3f_2786_; lean_object* v_args_x3f_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; 
v_lbTk_x3f_2784_ = l_Lean_Syntax_getArg(v___x_2779_, v___x_2748_);
v___x_2785_ = l_Lean_Syntax_getArg(v___x_2779_, v___x_2750_);
v_rbTk_x3f_2786_ = l_Lean_Syntax_getArg(v___x_2779_, v___x_2773_);
lean_dec(v___x_2779_);
v_args_x3f_2787_ = l_Lean_Syntax_getArgs(v___x_2785_);
lean_dec(v___x_2785_);
v___x_2788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2788_, 0, v_lbTk_x3f_2784_);
v___x_2789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2789_, 0, v_args_x3f_2787_);
v___x_2790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2790_, 0, v_rbTk_x3f_2786_);
v___y_2753_ = v_only_x3f_2775_;
v_lbTk_x3f_2754_ = v___x_2788_;
v_args_x3f_2755_ = v___x_2789_;
v_rbTk_x3f_2756_ = v___x_2790_;
v___y_2757_ = v___y_2776_;
v___y_2758_ = v___y_2777_;
goto v___jp_2752_;
}
}
else
{
lean_object* v___x_2791_; 
lean_dec(v___x_2779_);
v___x_2791_ = lean_box(0);
v___y_2753_ = v_only_x3f_2775_;
v_lbTk_x3f_2754_ = v___x_2791_;
v_args_x3f_2755_ = v___x_2791_;
v_rbTk_x3f_2756_ = v___x_2791_;
v___y_2757_ = v___y_2776_;
v___y_2758_ = v___y_2777_;
goto v___jp_2752_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFinishTrace___boxed(lean_object* v_x_2800_, lean_object* v_a_2801_, lean_object* v_a_2802_){
_start:
{
lean_object* v_res_2803_; 
v_res_2803_ = l_Lean_Fmt_fmtGrindFinishTrace(v_x_2800_, v_a_2801_, v_a_2802_);
lean_dec_ref(v_a_2801_);
return v_res_2803_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1(){
_start:
{
lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; 
v___x_2810_ = l_Lean_Fmt_fmtAttribute;
v___x_2811_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFinishTrace___closed__1));
v___x_2812_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___closed__1));
v___x_2813_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFinishTrace___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2810_, v___x_2811_, v___x_2812_, v___x_2813_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___boxed(lean_object* v_a_2816_){
_start:
{
lean_object* v_res_2817_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1();
v_res_2817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2817_, 0, _res.v0);
}
return v_res_2817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHave(lean_object* v_x_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_){
_start:
{
lean_object* v___x_2835_; uint8_t v___x_2836_; 
v___x_2835_ = ((lean_object*)(l_Lean_Fmt_fmtGrindHave___closed__1));
lean_inc(v_x_2832_);
v___x_2836_ = l_Lean_Syntax_isOfKind(v_x_2832_, v___x_2835_);
if (v___x_2836_ == 0)
{
lean_object* v___x_2837_; lean_object* v___x_2838_; 
lean_dec(v_x_2832_);
v___x_2837_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2838_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2838_, 0, v___x_2837_);
lean_ctor_set(v___x_2838_, 1, v_a_2834_);
return v___x_2838_;
}
else
{
lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; uint8_t v___x_2842_; 
v___x_2839_ = lean_unsigned_to_nat(1u);
v___x_2840_ = l_Lean_Syntax_getArg(v_x_2832_, v___x_2839_);
v___x_2841_ = ((lean_object*)(l_Lean_Fmt_fmtGrindHave___closed__4));
lean_inc(v___x_2840_);
v___x_2842_ = l_Lean_Syntax_isOfKind(v___x_2840_, v___x_2841_);
if (v___x_2842_ == 0)
{
lean_object* v___x_2843_; lean_object* v___x_2844_; 
lean_dec(v___x_2840_);
lean_dec(v_x_2832_);
v___x_2843_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2844_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2844_, 0, v___x_2843_);
lean_ctor_set(v___x_2844_, 1, v_a_2834_);
return v___x_2844_;
}
else
{
lean_object* v___x_2845_; lean_object* v_haveTk_2846_; lean_object* v___x_2847_; 
v___x_2845_ = lean_unsigned_to_nat(0u);
v_haveTk_2846_ = l_Lean_Syntax_getArg(v_x_2832_, v___x_2845_);
lean_dec(v_x_2832_);
v___x_2847_ = l_Lean_Fmt_fmt(v_haveTk_2846_, v_a_2833_, v_a_2834_);
if (lean_ptr_tag(v___x_2847_) == 0)
{
lean_object* v_a_2848_; lean_object* v_a_2849_; lean_object* v___x_2850_; 
v_a_2848_ = lean_ctor_get(v___x_2847_, 0);
lean_inc(v_a_2848_);
v_a_2849_ = lean_ctor_get(v___x_2847_, 1);
lean_inc(v_a_2849_);
lean_dec_ref_known(v___x_2847_, 2);
v___x_2850_ = l_Lean_Fmt_fmt(v___x_2840_, v_a_2833_, v_a_2849_);
if (lean_ptr_tag(v___x_2850_) == 0)
{
lean_object* v_a_2851_; lean_object* v_a_2852_; lean_object* v___x_2854_; uint8_t v_isShared_2855_; uint8_t v_isSharedCheck_2862_; 
v_a_2851_ = lean_ctor_get(v___x_2850_, 0);
v_a_2852_ = lean_ctor_get(v___x_2850_, 1);
v_isSharedCheck_2862_ = !lean_is_exclusive(v___x_2850_);
if (v_isSharedCheck_2862_ == 0)
{
v___x_2854_ = v___x_2850_;
v_isShared_2855_ = v_isSharedCheck_2862_;
goto v_resetjp_2853_;
}
else
{
lean_inc(v_a_2852_);
lean_inc(v_a_2851_);
lean_dec(v___x_2850_);
v___x_2854_ = lean_box(0);
v_isShared_2855_ = v_isSharedCheck_2862_;
goto v_resetjp_2853_;
}
v_resetjp_2853_:
{
lean_object* v___x_2856_; uint8_t v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2860_; 
v___x_2856_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_2857_ = 0;
v___x_2858_ = l_Lean_Fmt_Layouts_letDecl(v_a_2848_, v___x_2856_, v_a_2851_, v___x_2857_);
if (v_isShared_2855_ == 0)
{
lean_ctor_set(v___x_2854_, 0, v___x_2858_);
v___x_2860_ = v___x_2854_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v___x_2858_);
lean_ctor_set(v_reuseFailAlloc_2861_, 1, v_a_2852_);
v___x_2860_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
return v___x_2860_;
}
}
}
else
{
lean_dec(v_a_2848_);
return v___x_2850_;
}
}
else
{
lean_dec(v___x_2840_);
return v___x_2847_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHave___boxed(lean_object* v_x_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_){
_start:
{
lean_object* v_res_2866_; 
v_res_2866_ = l_Lean_Fmt_fmtGrindHave(v_x_2863_, v_a_2864_, v_a_2865_);
lean_dec_ref(v_a_2864_);
return v_res_2866_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1(){
_start:
{
lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; 
v___x_2873_ = l_Lean_Fmt_fmtAttribute;
v___x_2874_ = ((lean_object*)(l_Lean_Fmt_fmtGrindHave___closed__1));
v___x_2875_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___closed__1));
v___x_2876_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindHave___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2873_, v___x_2874_, v___x_2875_, v___x_2876_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___boxed(lean_object* v_a_2879_){
_start:
{
lean_object* v_res_2880_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1();
v_res_2880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2880_, 0, _res.v0);
}
return v_res_2880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHaveSilent(lean_object* v_x_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_){
_start:
{
lean_object* v___x_2893_; uint8_t v___x_2894_; 
v___x_2893_ = ((lean_object*)(l_Lean_Fmt_fmtGrindHaveSilent___closed__1));
lean_inc(v_x_2890_);
v___x_2894_ = l_Lean_Syntax_isOfKind(v_x_2890_, v___x_2893_);
if (v___x_2894_ == 0)
{
lean_object* v___x_2895_; lean_object* v___x_2896_; 
lean_dec(v_x_2890_);
v___x_2895_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2896_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2896_, 0, v___x_2895_);
lean_ctor_set(v___x_2896_, 1, v_a_2892_);
return v___x_2896_;
}
else
{
lean_object* v___x_2897_; lean_object* v___y_2899_; lean_object* v___y_2900_; lean_object* v___y_2901_; lean_object* v___y_2902_; lean_object* v___y_2903_; lean_object* v___y_2904_; lean_object* v___y_2905_; lean_object* v_haveTk_2927_; lean_object* v_id_x3f_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___x_2948_; lean_object* v___x_2949_; uint8_t v___x_2950_; 
v___x_2897_ = lean_unsigned_to_nat(0u);
v_haveTk_2927_ = l_Lean_Syntax_getArg(v_x_2890_, v___x_2897_);
v___x_2948_ = lean_unsigned_to_nat(1u);
v___x_2949_ = l_Lean_Syntax_getArg(v_x_2890_, v___x_2948_);
v___x_2950_ = l_Lean_Syntax_isNone(v___x_2949_);
if (v___x_2950_ == 0)
{
uint8_t v___x_2951_; 
lean_inc(v___x_2949_);
v___x_2951_ = l_Lean_Syntax_matchesNull(v___x_2949_, v___x_2948_);
if (v___x_2951_ == 0)
{
lean_object* v___x_2952_; lean_object* v___x_2953_; 
lean_dec(v___x_2949_);
lean_dec(v_haveTk_2927_);
lean_dec(v_x_2890_);
v___x_2952_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2953_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2953_, 0, v___x_2952_);
lean_ctor_set(v___x_2953_, 1, v_a_2892_);
return v___x_2953_;
}
else
{
lean_object* v_id_x3f_2954_; lean_object* v___x_2955_; uint8_t v___x_2956_; 
v_id_x3f_2954_ = l_Lean_Syntax_getArg(v___x_2949_, v___x_2897_);
lean_dec(v___x_2949_);
v___x_2955_ = ((lean_object*)(l_Lean_Fmt_fmtGrindErase___closed__3));
lean_inc(v_id_x3f_2954_);
v___x_2956_ = l_Lean_Syntax_isOfKind(v_id_x3f_2954_, v___x_2955_);
if (v___x_2956_ == 0)
{
lean_object* v___x_2957_; lean_object* v___x_2958_; 
lean_dec(v_id_x3f_2954_);
lean_dec(v_haveTk_2927_);
lean_dec(v_x_2890_);
v___x_2957_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2958_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2957_);
lean_ctor_set(v___x_2958_, 1, v_a_2892_);
return v___x_2958_;
}
else
{
lean_object* v___x_2959_; 
v___x_2959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2959_, 0, v_id_x3f_2954_);
v_id_x3f_2929_ = v___x_2959_;
v___y_2930_ = v_a_2891_;
v___y_2931_ = v_a_2892_;
goto v___jp_2928_;
}
}
}
else
{
lean_object* v___x_2960_; 
lean_dec(v___x_2949_);
v___x_2960_ = lean_box(0);
v_id_x3f_2929_ = v___x_2960_;
v___y_2930_ = v_a_2891_;
v___y_2931_ = v_a_2892_;
goto v___jp_2928_;
}
v___jp_2898_:
{
lean_object* v___x_2906_; 
v___x_2906_ = l_Lean_Fmt_fmt_x3f(v___y_2905_, v___y_2904_, v___y_2903_);
if (lean_ptr_tag(v___x_2906_) == 0)
{
lean_object* v_a_2907_; lean_object* v_a_2908_; lean_object* v___x_2909_; 
v_a_2907_ = lean_ctor_get(v___x_2906_, 0);
lean_inc(v_a_2907_);
v_a_2908_ = lean_ctor_get(v___x_2906_, 1);
lean_inc(v_a_2908_);
lean_dec_ref_known(v___x_2906_, 2);
v___x_2909_ = l_Lean_Fmt_fmt(v___y_2902_, v___y_2904_, v_a_2908_);
if (lean_ptr_tag(v___x_2909_) == 0)
{
lean_object* v_a_2910_; lean_object* v_a_2911_; lean_object* v___x_2912_; 
v_a_2910_ = lean_ctor_get(v___x_2909_, 0);
lean_inc(v_a_2910_);
v_a_2911_ = lean_ctor_get(v___x_2909_, 1);
lean_inc(v_a_2911_);
lean_dec_ref_known(v___x_2909_, 2);
v___x_2912_ = l_Lean_Fmt_fmt(v___y_2899_, v___y_2904_, v_a_2911_);
if (lean_ptr_tag(v___x_2912_) == 0)
{
lean_object* v_a_2913_; lean_object* v_a_2914_; lean_object* v___x_2916_; uint8_t v_isShared_2917_; uint8_t v_isSharedCheck_2926_; 
v_a_2913_ = lean_ctor_get(v___x_2912_, 0);
v_a_2914_ = lean_ctor_get(v___x_2912_, 1);
v_isSharedCheck_2926_ = !lean_is_exclusive(v___x_2912_);
if (v_isSharedCheck_2926_ == 0)
{
v___x_2916_ = v___x_2912_;
v_isShared_2917_ = v_isSharedCheck_2926_;
goto v_resetjp_2915_;
}
else
{
lean_inc(v_a_2914_);
lean_inc(v_a_2913_);
lean_dec(v___x_2912_);
v___x_2916_ = lean_box(0);
v_isShared_2917_ = v_isSharedCheck_2926_;
goto v_resetjp_2915_;
}
v_resetjp_2915_:
{
lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2924_; 
v___x_2918_ = lean_mk_empty_array_with_capacity(v___y_2901_);
v___x_2919_ = lean_array_push(v___x_2918_, v___y_2900_);
v___x_2920_ = lean_array_push(v___x_2919_, v_a_2907_);
v___x_2921_ = ((lean_object*)(l_Lean_Fmt_fmtGrindHaveSilent___closed__2));
v___x_2922_ = l_Lean_Fmt_Layouts_localSignature(v___x_2920_, v___x_2921_, v_a_2910_, v_a_2913_);
lean_dec_ref(v___x_2920_);
if (v_isShared_2917_ == 0)
{
lean_ctor_set(v___x_2916_, 0, v___x_2922_);
v___x_2924_ = v___x_2916_;
goto v_reusejp_2923_;
}
else
{
lean_object* v_reuseFailAlloc_2925_; 
v_reuseFailAlloc_2925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2925_, 0, v___x_2922_);
lean_ctor_set(v_reuseFailAlloc_2925_, 1, v_a_2914_);
v___x_2924_ = v_reuseFailAlloc_2925_;
goto v_reusejp_2923_;
}
v_reusejp_2923_:
{
return v___x_2924_;
}
}
}
else
{
lean_dec(v_a_2910_);
lean_dec(v_a_2907_);
lean_dec_ref(v___y_2900_);
return v___x_2912_;
}
}
else
{
lean_dec(v_a_2907_);
lean_dec_ref(v___y_2900_);
lean_dec(v___y_2899_);
return v___x_2909_;
}
}
else
{
lean_dec(v___y_2902_);
lean_dec_ref(v___y_2900_);
lean_dec(v___y_2899_);
return v___x_2906_;
}
}
v___jp_2928_:
{
lean_object* v___x_2932_; 
v___x_2932_ = l_Lean_Fmt_fmt(v_haveTk_2927_, v___y_2930_, v___y_2931_);
if (lean_ptr_tag(v___x_2932_) == 0)
{
lean_object* v_a_2933_; lean_object* v_a_2934_; lean_object* v___x_2935_; lean_object* v_colonTk_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; 
v_a_2933_ = lean_ctor_get(v___x_2932_, 0);
lean_inc(v_a_2933_);
v_a_2934_ = lean_ctor_get(v___x_2932_, 1);
lean_inc(v_a_2934_);
lean_dec_ref_known(v___x_2932_, 2);
v___x_2935_ = lean_unsigned_to_nat(2u);
v_colonTk_2936_ = l_Lean_Syntax_getArg(v_x_2890_, v___x_2935_);
v___x_2937_ = lean_unsigned_to_nat(3u);
v___x_2938_ = l_Lean_Syntax_getArg(v_x_2890_, v___x_2937_);
lean_dec(v_x_2890_);
if (!lean_is_scalar(v_id_x3f_2929_))
{
lean_object* v_val_2940_; lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_2947_; 
v_val_2940_ = lean_ctor_get(v_id_x3f_2929_, 0);
v_isSharedCheck_2947_ = !lean_is_exclusive(v_id_x3f_2929_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2942_ = v_id_x3f_2929_;
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
else
{
lean_inc(v_val_2940_);
lean_dec(v_id_x3f_2929_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
lean_object* v___x_2945_; 
if (v_isShared_2943_ == 0)
{
v___x_2945_ = v___x_2942_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v_val_2940_);
v___x_2945_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
v___y_2899_ = v___x_2938_;
v___y_2900_ = v_a_2933_;
v___y_2901_ = v___x_2935_;
v___y_2902_ = v_colonTk_2936_;
v___y_2903_ = v_a_2934_;
v___y_2904_ = v___y_2930_;
v___y_2905_ = v___x_2945_;
goto v___jp_2898_;
}
}
}
else
{
lean_object* v___x_2939_; 
v___x_2939_ = lean_box(0);
v___y_2899_ = v___x_2938_;
v___y_2900_ = v_a_2933_;
v___y_2901_ = v___x_2935_;
v___y_2902_ = v_colonTk_2936_;
v___y_2903_ = v_a_2934_;
v___y_2904_ = v___y_2930_;
v___y_2905_ = v___x_2939_;
goto v___jp_2898_;
}
}
else
{
lean_dec(v_id_x3f_2929_);
lean_dec(v_x_2890_);
return v___x_2932_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindHaveSilent___boxed(lean_object* v_x_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_){
_start:
{
lean_object* v_res_2964_; 
v_res_2964_ = l_Lean_Fmt_fmtGrindHaveSilent(v_x_2961_, v_a_2962_, v_a_2963_);
lean_dec_ref(v_a_2962_);
return v_res_2964_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1(){
_start:
{
lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; 
v___x_2971_ = l_Lean_Fmt_fmtAttribute;
v___x_2972_ = ((lean_object*)(l_Lean_Fmt_fmtGrindHaveSilent___closed__1));
v___x_2973_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___closed__1));
v___x_2974_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindHaveSilent___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2971_, v___x_2972_, v___x_2973_, v___x_2974_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___boxed(lean_object* v_a_2977_){
_start:
{
lean_object* v_res_2978_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1();
v_res_2978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2978_, 0, _res.v0);
}
return v_res_2978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNestedTacticCore(lean_object* v_x_2992_, lean_object* v_a_2993_, lean_object* v_a_2994_){
_start:
{
lean_object* v___x_2995_; uint8_t v___x_2996_; 
v___x_2995_ = ((lean_object*)(l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1));
lean_inc(v_x_2992_);
v___x_2996_ = l_Lean_Syntax_isOfKind(v_x_2992_, v___x_2995_);
if (v___x_2996_ == 0)
{
lean_object* v___x_2997_; lean_object* v___x_2998_; 
lean_dec(v_x_2992_);
v___x_2997_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2998_, 0, v___x_2997_);
lean_ctor_set(v___x_2998_, 1, v_a_2994_);
return v___x_2998_;
}
else
{
lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; uint8_t v___x_3002_; 
v___x_2999_ = lean_unsigned_to_nat(2u);
v___x_3000_ = l_Lean_Syntax_getArg(v_x_2992_, v___x_2999_);
v___x_3001_ = ((lean_object*)(l_Lean_Fmt_fmtGrindNestedTacticCore___closed__3));
lean_inc(v___x_3000_);
v___x_3002_ = l_Lean_Syntax_isOfKind(v___x_3000_, v___x_3001_);
if (v___x_3002_ == 0)
{
lean_object* v___x_3003_; lean_object* v___x_3004_; 
lean_dec(v___x_3000_);
lean_dec(v_x_2992_);
v___x_3003_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3004_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3004_, 0, v___x_3003_);
lean_ctor_set(v___x_3004_, 1, v_a_2994_);
return v___x_3004_;
}
else
{
lean_object* v___x_3005_; lean_object* v_tacticTk_3006_; lean_object* v___x_3007_; 
v___x_3005_ = lean_unsigned_to_nat(0u);
v_tacticTk_3006_ = l_Lean_Syntax_getArg(v_x_2992_, v___x_3005_);
v___x_3007_ = l_Lean_Fmt_fmt(v_tacticTk_3006_, v_a_2993_, v_a_2994_);
if (lean_ptr_tag(v___x_3007_) == 0)
{
lean_object* v_a_3008_; lean_object* v_a_3009_; lean_object* v___x_3010_; lean_object* v_arrowTk_3011_; lean_object* v___x_3012_; 
v_a_3008_ = lean_ctor_get(v___x_3007_, 0);
lean_inc(v_a_3008_);
v_a_3009_ = lean_ctor_get(v___x_3007_, 1);
lean_inc(v_a_3009_);
lean_dec_ref_known(v___x_3007_, 2);
v___x_3010_ = lean_unsigned_to_nat(1u);
v_arrowTk_3011_ = l_Lean_Syntax_getArg(v_x_2992_, v___x_3010_);
lean_dec(v_x_2992_);
v___x_3012_ = l_Lean_Fmt_fmt(v_arrowTk_3011_, v_a_2993_, v_a_3009_);
if (lean_ptr_tag(v___x_3012_) == 0)
{
lean_object* v_a_3013_; lean_object* v_a_3014_; lean_object* v___x_3015_; 
v_a_3013_ = lean_ctor_get(v___x_3012_, 0);
lean_inc(v_a_3013_);
v_a_3014_ = lean_ctor_get(v___x_3012_, 1);
lean_inc(v_a_3014_);
lean_dec_ref_known(v___x_3012_, 2);
v___x_3015_ = l_Lean_Fmt_fmt(v___x_3000_, v_a_2993_, v_a_3014_);
if (lean_ptr_tag(v___x_3015_) == 0)
{
lean_object* v_a_3016_; lean_object* v_a_3017_; lean_object* v___x_3019_; uint8_t v_isShared_3020_; uint8_t v_isSharedCheck_3026_; 
v_a_3016_ = lean_ctor_get(v___x_3015_, 0);
v_a_3017_ = lean_ctor_get(v___x_3015_, 1);
v_isSharedCheck_3026_ = !lean_is_exclusive(v___x_3015_);
if (v_isSharedCheck_3026_ == 0)
{
v___x_3019_ = v___x_3015_;
v_isShared_3020_ = v_isSharedCheck_3026_;
goto v_resetjp_3018_;
}
else
{
lean_inc(v_a_3017_);
lean_inc(v_a_3016_);
lean_dec(v___x_3015_);
v___x_3019_ = lean_box(0);
v_isShared_3020_ = v_isSharedCheck_3026_;
goto v_resetjp_3018_;
}
v_resetjp_3018_:
{
uint8_t v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3024_; 
v___x_3021_ = 0;
v___x_3022_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_3008_, v_a_3013_, v_a_3016_, v___x_3021_);
if (v_isShared_3020_ == 0)
{
lean_ctor_set(v___x_3019_, 0, v___x_3022_);
v___x_3024_ = v___x_3019_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v___x_3022_);
lean_ctor_set(v_reuseFailAlloc_3025_, 1, v_a_3017_);
v___x_3024_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
return v___x_3024_;
}
}
}
else
{
lean_dec(v_a_3013_);
lean_dec(v_a_3008_);
return v___x_3015_;
}
}
else
{
lean_dec(v_a_3008_);
lean_dec(v___x_3000_);
return v___x_3012_;
}
}
else
{
lean_dec(v___x_3000_);
lean_dec(v_x_2992_);
return v___x_3007_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNestedTacticCore___boxed(lean_object* v_x_3027_, lean_object* v_a_3028_, lean_object* v_a_3029_){
_start:
{
lean_object* v_res_3030_; 
v_res_3030_ = l_Lean_Fmt_fmtGrindNestedTacticCore(v_x_3027_, v_a_3028_, v_a_3029_);
lean_dec_ref(v_a_3028_);
return v_res_3030_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1(){
_start:
{
lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; 
v___x_3037_ = l_Lean_Fmt_fmtAttribute;
v___x_3038_ = ((lean_object*)(l_Lean_Fmt_fmtGrindNestedTacticCore___closed__1));
v___x_3039_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___closed__1));
v___x_3040_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindNestedTacticCore___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3037_, v___x_3038_, v___x_3039_, v___x_3040_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___boxed(lean_object* v_a_3043_){
_start:
{
lean_object* v_res_3044_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1();
v_res_3044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3044_, 0, _res.v0);
}
return v_res_3044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAllGoals(lean_object* v_x_3052_, lean_object* v_a_3053_, lean_object* v_a_3054_){
_start:
{
lean_object* v___x_3055_; uint8_t v___x_3056_; 
v___x_3055_ = ((lean_object*)(l_Lean_Fmt_fmtGrindAllGoals___closed__1));
lean_inc(v_x_3052_);
v___x_3056_ = l_Lean_Syntax_isOfKind(v_x_3052_, v___x_3055_);
if (v___x_3056_ == 0)
{
lean_object* v___x_3057_; lean_object* v___x_3058_; 
lean_dec(v_x_3052_);
v___x_3057_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3058_, 0, v___x_3057_);
lean_ctor_set(v___x_3058_, 1, v_a_3054_);
return v___x_3058_;
}
else
{
lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; uint8_t v___x_3062_; 
v___x_3059_ = lean_unsigned_to_nat(1u);
v___x_3060_ = l_Lean_Syntax_getArg(v_x_3052_, v___x_3059_);
v___x_3061_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_3060_);
v___x_3062_ = l_Lean_Syntax_isOfKind(v___x_3060_, v___x_3061_);
if (v___x_3062_ == 0)
{
lean_object* v___x_3063_; lean_object* v___x_3064_; 
lean_dec(v___x_3060_);
lean_dec(v_x_3052_);
v___x_3063_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3064_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3064_, 0, v___x_3063_);
lean_ctor_set(v___x_3064_, 1, v_a_3054_);
return v___x_3064_;
}
else
{
lean_object* v___x_3065_; lean_object* v_tk_3066_; lean_object* v___x_3067_; 
v___x_3065_ = lean_unsigned_to_nat(0u);
v_tk_3066_ = l_Lean_Syntax_getArg(v_x_3052_, v___x_3065_);
lean_dec(v_x_3052_);
v___x_3067_ = l_Lean_Fmt_fmt(v_tk_3066_, v_a_3053_, v_a_3054_);
if (lean_ptr_tag(v___x_3067_) == 0)
{
lean_object* v_a_3068_; lean_object* v_a_3069_; lean_object* v___x_3070_; 
v_a_3068_ = lean_ctor_get(v___x_3067_, 0);
lean_inc(v_a_3068_);
v_a_3069_ = lean_ctor_get(v___x_3067_, 1);
lean_inc(v_a_3069_);
lean_dec_ref_known(v___x_3067_, 2);
v___x_3070_ = l_Lean_Fmt_fmt(v___x_3060_, v_a_3053_, v_a_3069_);
if (lean_ptr_tag(v___x_3070_) == 0)
{
lean_object* v_a_3071_; lean_object* v_a_3072_; lean_object* v___x_3074_; uint8_t v_isShared_3075_; uint8_t v_isSharedCheck_3081_; 
v_a_3071_ = lean_ctor_get(v___x_3070_, 0);
v_a_3072_ = lean_ctor_get(v___x_3070_, 1);
v_isSharedCheck_3081_ = !lean_is_exclusive(v___x_3070_);
if (v_isSharedCheck_3081_ == 0)
{
v___x_3074_ = v___x_3070_;
v_isShared_3075_ = v_isSharedCheck_3081_;
goto v_resetjp_3073_;
}
else
{
lean_inc(v_a_3072_);
lean_inc(v_a_3071_);
lean_dec(v___x_3070_);
v___x_3074_ = lean_box(0);
v_isShared_3075_ = v_isSharedCheck_3081_;
goto v_resetjp_3073_;
}
v_resetjp_3073_:
{
uint8_t v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3079_; 
v___x_3076_ = 1;
v___x_3077_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_3068_, v_a_3071_, v___x_3076_);
if (v_isShared_3075_ == 0)
{
lean_ctor_set(v___x_3074_, 0, v___x_3077_);
v___x_3079_ = v___x_3074_;
goto v_reusejp_3078_;
}
else
{
lean_object* v_reuseFailAlloc_3080_; 
v_reuseFailAlloc_3080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3080_, 0, v___x_3077_);
lean_ctor_set(v_reuseFailAlloc_3080_, 1, v_a_3072_);
v___x_3079_ = v_reuseFailAlloc_3080_;
goto v_reusejp_3078_;
}
v_reusejp_3078_:
{
return v___x_3079_;
}
}
}
else
{
lean_dec(v_a_3068_);
return v___x_3070_;
}
}
else
{
lean_dec(v___x_3060_);
return v___x_3067_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAllGoals___boxed(lean_object* v_x_3082_, lean_object* v_a_3083_, lean_object* v_a_3084_){
_start:
{
lean_object* v_res_3085_; 
v_res_3085_ = l_Lean_Fmt_fmtGrindAllGoals(v_x_3082_, v_a_3083_, v_a_3084_);
lean_dec_ref(v_a_3083_);
return v_res_3085_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1(){
_start:
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; 
v___x_3092_ = l_Lean_Fmt_fmtAttribute;
v___x_3093_ = ((lean_object*)(l_Lean_Fmt_fmtGrindAllGoals___closed__1));
v___x_3094_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___closed__1));
v___x_3095_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindAllGoals___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3092_, v___x_3093_, v___x_3094_, v___x_3095_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___boxed(lean_object* v_a_3098_){
_start:
{
lean_object* v_res_3099_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1();
v_res_3099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3099_, 0, _res.v0);
}
return v_res_3099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCase(lean_object* v_x_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_){
_start:
{
lean_object* v___x_3110_; uint8_t v___x_3111_; 
v___x_3110_ = ((lean_object*)(l_Lean_Fmt_fmtGrindCase___closed__1));
lean_inc(v_x_3107_);
v___x_3111_ = l_Lean_Syntax_isOfKind(v_x_3107_, v___x_3110_);
if (v___x_3111_ == 0)
{
lean_object* v___x_3112_; lean_object* v___x_3113_; 
lean_dec(v_x_3107_);
v___x_3112_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3113_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3113_, 0, v___x_3112_);
lean_ctor_set(v___x_3113_, 1, v_a_3109_);
return v___x_3113_;
}
else
{
lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; uint8_t v___x_3117_; 
v___x_3114_ = lean_unsigned_to_nat(3u);
v___x_3115_ = l_Lean_Syntax_getArg(v_x_3107_, v___x_3114_);
v___x_3116_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_3115_);
v___x_3117_ = l_Lean_Syntax_isOfKind(v___x_3115_, v___x_3116_);
if (v___x_3117_ == 0)
{
lean_object* v___x_3118_; lean_object* v___x_3119_; 
lean_dec(v___x_3115_);
lean_dec(v_x_3107_);
v___x_3118_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3119_, 0, v___x_3118_);
lean_ctor_set(v___x_3119_, 1, v_a_3109_);
return v___x_3119_;
}
else
{
lean_object* v___x_3120_; lean_object* v_caseTk_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v_arrowTk_3125_; lean_object* v_args_3126_; lean_object* v___x_3127_; 
v___x_3120_ = lean_unsigned_to_nat(0u);
v_caseTk_3121_ = l_Lean_Syntax_getArg(v_x_3107_, v___x_3120_);
v___x_3122_ = lean_unsigned_to_nat(1u);
v___x_3123_ = l_Lean_Syntax_getArg(v_x_3107_, v___x_3122_);
v___x_3124_ = lean_unsigned_to_nat(2u);
v_arrowTk_3125_ = l_Lean_Syntax_getArg(v_x_3107_, v___x_3124_);
lean_dec(v_x_3107_);
v_args_3126_ = l_Lean_Syntax_getArgs(v___x_3123_);
lean_dec(v___x_3123_);
v___x_3127_ = l_Lean_Fmt_fmtCaseDeclaration___redArg(v_caseTk_3121_, v_args_3126_, v_arrowTk_3125_, v___x_3115_, v_a_3108_, v_a_3109_);
return v___x_3127_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindCase___boxed(lean_object* v_x_3128_, lean_object* v_a_3129_, lean_object* v_a_3130_){
_start:
{
lean_object* v_res_3131_; 
v_res_3131_ = l_Lean_Fmt_fmtGrindCase(v_x_3128_, v_a_3129_, v_a_3130_);
lean_dec_ref(v_a_3129_);
return v_res_3131_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1(){
_start:
{
lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; 
v___x_3138_ = l_Lean_Fmt_fmtAttribute;
v___x_3139_ = ((lean_object*)(l_Lean_Fmt_fmtGrindCase___closed__1));
v___x_3140_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___closed__1));
v___x_3141_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindCase___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3138_, v___x_3139_, v___x_3140_, v___x_3141_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___boxed(lean_object* v_a_3144_){
_start:
{
lean_object* v_res_3145_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1();
v_res_3145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3145_, 0, _res.v0);
}
return v_res_3145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAnyGoals(lean_object* v_x_3153_, lean_object* v_a_3154_, lean_object* v_a_3155_){
_start:
{
lean_object* v___x_3156_; uint8_t v___x_3157_; 
v___x_3156_ = ((lean_object*)(l_Lean_Fmt_fmtGrindAnyGoals___closed__1));
lean_inc(v_x_3153_);
v___x_3157_ = l_Lean_Syntax_isOfKind(v_x_3153_, v___x_3156_);
if (v___x_3157_ == 0)
{
lean_object* v___x_3158_; lean_object* v___x_3159_; 
lean_dec(v_x_3153_);
v___x_3158_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3159_, 0, v___x_3158_);
lean_ctor_set(v___x_3159_, 1, v_a_3155_);
return v___x_3159_;
}
else
{
lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; uint8_t v___x_3163_; 
v___x_3160_ = lean_unsigned_to_nat(1u);
v___x_3161_ = l_Lean_Syntax_getArg(v_x_3153_, v___x_3160_);
v___x_3162_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_3161_);
v___x_3163_ = l_Lean_Syntax_isOfKind(v___x_3161_, v___x_3162_);
if (v___x_3163_ == 0)
{
lean_object* v___x_3164_; lean_object* v___x_3165_; 
lean_dec(v___x_3161_);
lean_dec(v_x_3153_);
v___x_3164_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3165_, 0, v___x_3164_);
lean_ctor_set(v___x_3165_, 1, v_a_3155_);
return v___x_3165_;
}
else
{
lean_object* v___x_3166_; lean_object* v_tk_3167_; lean_object* v___x_3168_; 
v___x_3166_ = lean_unsigned_to_nat(0u);
v_tk_3167_ = l_Lean_Syntax_getArg(v_x_3153_, v___x_3166_);
lean_dec(v_x_3153_);
v___x_3168_ = l_Lean_Fmt_fmt(v_tk_3167_, v_a_3154_, v_a_3155_);
if (lean_ptr_tag(v___x_3168_) == 0)
{
lean_object* v_a_3169_; lean_object* v_a_3170_; lean_object* v___x_3171_; 
v_a_3169_ = lean_ctor_get(v___x_3168_, 0);
lean_inc(v_a_3169_);
v_a_3170_ = lean_ctor_get(v___x_3168_, 1);
lean_inc(v_a_3170_);
lean_dec_ref_known(v___x_3168_, 2);
v___x_3171_ = l_Lean_Fmt_fmt(v___x_3161_, v_a_3154_, v_a_3170_);
if (lean_ptr_tag(v___x_3171_) == 0)
{
lean_object* v_a_3172_; lean_object* v_a_3173_; lean_object* v___x_3175_; uint8_t v_isShared_3176_; uint8_t v_isSharedCheck_3182_; 
v_a_3172_ = lean_ctor_get(v___x_3171_, 0);
v_a_3173_ = lean_ctor_get(v___x_3171_, 1);
v_isSharedCheck_3182_ = !lean_is_exclusive(v___x_3171_);
if (v_isSharedCheck_3182_ == 0)
{
v___x_3175_ = v___x_3171_;
v_isShared_3176_ = v_isSharedCheck_3182_;
goto v_resetjp_3174_;
}
else
{
lean_inc(v_a_3173_);
lean_inc(v_a_3172_);
lean_dec(v___x_3171_);
v___x_3175_ = lean_box(0);
v_isShared_3176_ = v_isSharedCheck_3182_;
goto v_resetjp_3174_;
}
v_resetjp_3174_:
{
uint8_t v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3180_; 
v___x_3177_ = 1;
v___x_3178_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_3169_, v_a_3172_, v___x_3177_);
if (v_isShared_3176_ == 0)
{
lean_ctor_set(v___x_3175_, 0, v___x_3178_);
v___x_3180_ = v___x_3175_;
goto v_reusejp_3179_;
}
else
{
lean_object* v_reuseFailAlloc_3181_; 
v_reuseFailAlloc_3181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3181_, 0, v___x_3178_);
lean_ctor_set(v_reuseFailAlloc_3181_, 1, v_a_3173_);
v___x_3180_ = v_reuseFailAlloc_3181_;
goto v_reusejp_3179_;
}
v_reusejp_3179_:
{
return v___x_3180_;
}
}
}
else
{
lean_dec(v_a_3169_);
return v___x_3171_;
}
}
else
{
lean_dec(v___x_3161_);
return v___x_3168_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindAnyGoals___boxed(lean_object* v_x_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_){
_start:
{
lean_object* v_res_3186_; 
v_res_3186_ = l_Lean_Fmt_fmtGrindAnyGoals(v_x_3183_, v_a_3184_, v_a_3185_);
lean_dec_ref(v_a_3184_);
return v_res_3186_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1(){
_start:
{
lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; 
v___x_3193_ = l_Lean_Fmt_fmtAttribute;
v___x_3194_ = ((lean_object*)(l_Lean_Fmt_fmtGrindAnyGoals___closed__1));
v___x_3195_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___closed__1));
v___x_3196_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindAnyGoals___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3193_, v___x_3194_, v___x_3195_, v___x_3196_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___boxed(lean_object* v_a_3199_){
_start:
{
lean_object* v_res_3200_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1();
v_res_3200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3200_, 0, _res.v0);
}
return v_res_3200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFocus(lean_object* v_x_3208_, lean_object* v_a_3209_, lean_object* v_a_3210_){
_start:
{
lean_object* v___x_3211_; uint8_t v___x_3212_; 
v___x_3211_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFocus___closed__1));
lean_inc(v_x_3208_);
v___x_3212_ = l_Lean_Syntax_isOfKind(v_x_3208_, v___x_3211_);
if (v___x_3212_ == 0)
{
lean_object* v___x_3213_; lean_object* v___x_3214_; 
lean_dec(v_x_3208_);
v___x_3213_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3214_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3214_, 0, v___x_3213_);
lean_ctor_set(v___x_3214_, 1, v_a_3210_);
return v___x_3214_;
}
else
{
lean_object* v___x_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; uint8_t v___x_3218_; 
v___x_3215_ = lean_unsigned_to_nat(1u);
v___x_3216_ = l_Lean_Syntax_getArg(v_x_3208_, v___x_3215_);
v___x_3217_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_3216_);
v___x_3218_ = l_Lean_Syntax_isOfKind(v___x_3216_, v___x_3217_);
if (v___x_3218_ == 0)
{
lean_object* v___x_3219_; lean_object* v___x_3220_; 
lean_dec(v___x_3216_);
lean_dec(v_x_3208_);
v___x_3219_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3220_, 0, v___x_3219_);
lean_ctor_set(v___x_3220_, 1, v_a_3210_);
return v___x_3220_;
}
else
{
lean_object* v___x_3221_; lean_object* v_tk_3222_; lean_object* v___x_3223_; 
v___x_3221_ = lean_unsigned_to_nat(0u);
v_tk_3222_ = l_Lean_Syntax_getArg(v_x_3208_, v___x_3221_);
lean_dec(v_x_3208_);
v___x_3223_ = l_Lean_Fmt_fmt(v_tk_3222_, v_a_3209_, v_a_3210_);
if (lean_ptr_tag(v___x_3223_) == 0)
{
lean_object* v_a_3224_; lean_object* v_a_3225_; lean_object* v___x_3226_; 
v_a_3224_ = lean_ctor_get(v___x_3223_, 0);
lean_inc(v_a_3224_);
v_a_3225_ = lean_ctor_get(v___x_3223_, 1);
lean_inc(v_a_3225_);
lean_dec_ref_known(v___x_3223_, 2);
v___x_3226_ = l_Lean_Fmt_fmt(v___x_3216_, v_a_3209_, v_a_3225_);
if (lean_ptr_tag(v___x_3226_) == 0)
{
lean_object* v_a_3227_; lean_object* v_a_3228_; lean_object* v___x_3230_; uint8_t v_isShared_3231_; uint8_t v_isSharedCheck_3237_; 
v_a_3227_ = lean_ctor_get(v___x_3226_, 0);
v_a_3228_ = lean_ctor_get(v___x_3226_, 1);
v_isSharedCheck_3237_ = !lean_is_exclusive(v___x_3226_);
if (v_isSharedCheck_3237_ == 0)
{
v___x_3230_ = v___x_3226_;
v_isShared_3231_ = v_isSharedCheck_3237_;
goto v_resetjp_3229_;
}
else
{
lean_inc(v_a_3228_);
lean_inc(v_a_3227_);
lean_dec(v___x_3226_);
v___x_3230_ = lean_box(0);
v_isShared_3231_ = v_isSharedCheck_3237_;
goto v_resetjp_3229_;
}
v_resetjp_3229_:
{
uint8_t v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3235_; 
v___x_3232_ = 1;
v___x_3233_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_3224_, v_a_3227_, v___x_3232_);
if (v_isShared_3231_ == 0)
{
lean_ctor_set(v___x_3230_, 0, v___x_3233_);
v___x_3235_ = v___x_3230_;
goto v_reusejp_3234_;
}
else
{
lean_object* v_reuseFailAlloc_3236_; 
v_reuseFailAlloc_3236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3236_, 0, v___x_3233_);
lean_ctor_set(v_reuseFailAlloc_3236_, 1, v_a_3228_);
v___x_3235_ = v_reuseFailAlloc_3236_;
goto v_reusejp_3234_;
}
v_reusejp_3234_:
{
return v___x_3235_;
}
}
}
else
{
lean_dec(v_a_3224_);
return v___x_3226_;
}
}
else
{
lean_dec(v___x_3216_);
return v___x_3223_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFocus___boxed(lean_object* v_x_3238_, lean_object* v_a_3239_, lean_object* v_a_3240_){
_start:
{
lean_object* v_res_3241_; 
v_res_3241_ = l_Lean_Fmt_fmtGrindFocus(v_x_3238_, v_a_3239_, v_a_3240_);
lean_dec_ref(v_a_3239_);
return v_res_3241_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1(){
_start:
{
lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; 
v___x_3248_ = l_Lean_Fmt_fmtAttribute;
v___x_3249_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFocus___closed__1));
v___x_3250_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___closed__1));
v___x_3251_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFocus___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3248_, v___x_3249_, v___x_3250_, v___x_3251_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___boxed(lean_object* v_a_3254_){
_start:
{
lean_object* v_res_3255_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1();
v_res_3255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3255_, 0, _res.v0);
}
return v_res_3255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFailIfSuccess(lean_object* v_x_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_){
_start:
{
lean_object* v___x_3266_; uint8_t v___x_3267_; 
v___x_3266_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1));
lean_inc(v_x_3263_);
v___x_3267_ = l_Lean_Syntax_isOfKind(v_x_3263_, v___x_3266_);
if (v___x_3267_ == 0)
{
lean_object* v___x_3268_; lean_object* v___x_3269_; 
lean_dec(v_x_3263_);
v___x_3268_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3269_, 0, v___x_3268_);
lean_ctor_set(v___x_3269_, 1, v_a_3265_);
return v___x_3269_;
}
else
{
lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; uint8_t v___x_3273_; 
v___x_3270_ = lean_unsigned_to_nat(1u);
v___x_3271_ = l_Lean_Syntax_getArg(v_x_3263_, v___x_3270_);
v___x_3272_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_3271_);
v___x_3273_ = l_Lean_Syntax_isOfKind(v___x_3271_, v___x_3272_);
if (v___x_3273_ == 0)
{
lean_object* v___x_3274_; lean_object* v___x_3275_; 
lean_dec(v___x_3271_);
lean_dec(v_x_3263_);
v___x_3274_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3275_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3275_, 0, v___x_3274_);
lean_ctor_set(v___x_3275_, 1, v_a_3265_);
return v___x_3275_;
}
else
{
lean_object* v___x_3276_; lean_object* v_tk_3277_; lean_object* v___x_3278_; 
v___x_3276_ = lean_unsigned_to_nat(0u);
v_tk_3277_ = l_Lean_Syntax_getArg(v_x_3263_, v___x_3276_);
lean_dec(v_x_3263_);
v___x_3278_ = l_Lean_Fmt_fmt(v_tk_3277_, v_a_3264_, v_a_3265_);
if (lean_ptr_tag(v___x_3278_) == 0)
{
lean_object* v_a_3279_; lean_object* v_a_3280_; lean_object* v___x_3281_; 
v_a_3279_ = lean_ctor_get(v___x_3278_, 0);
lean_inc(v_a_3279_);
v_a_3280_ = lean_ctor_get(v___x_3278_, 1);
lean_inc(v_a_3280_);
lean_dec_ref_known(v___x_3278_, 2);
v___x_3281_ = l_Lean_Fmt_fmt(v___x_3271_, v_a_3264_, v_a_3280_);
if (lean_ptr_tag(v___x_3281_) == 0)
{
lean_object* v_a_3282_; lean_object* v_a_3283_; lean_object* v___x_3285_; uint8_t v_isShared_3286_; uint8_t v_isSharedCheck_3292_; 
v_a_3282_ = lean_ctor_get(v___x_3281_, 0);
v_a_3283_ = lean_ctor_get(v___x_3281_, 1);
v_isSharedCheck_3292_ = !lean_is_exclusive(v___x_3281_);
if (v_isSharedCheck_3292_ == 0)
{
v___x_3285_ = v___x_3281_;
v_isShared_3286_ = v_isSharedCheck_3292_;
goto v_resetjp_3284_;
}
else
{
lean_inc(v_a_3283_);
lean_inc(v_a_3282_);
lean_dec(v___x_3281_);
v___x_3285_ = lean_box(0);
v_isShared_3286_ = v_isSharedCheck_3292_;
goto v_resetjp_3284_;
}
v_resetjp_3284_:
{
uint8_t v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3290_; 
v___x_3287_ = 1;
v___x_3288_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_3279_, v_a_3282_, v___x_3287_);
if (v_isShared_3286_ == 0)
{
lean_ctor_set(v___x_3285_, 0, v___x_3288_);
v___x_3290_ = v___x_3285_;
goto v_reusejp_3289_;
}
else
{
lean_object* v_reuseFailAlloc_3291_; 
v_reuseFailAlloc_3291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3291_, 0, v___x_3288_);
lean_ctor_set(v_reuseFailAlloc_3291_, 1, v_a_3283_);
v___x_3290_ = v_reuseFailAlloc_3291_;
goto v_reusejp_3289_;
}
v_reusejp_3289_:
{
return v___x_3290_;
}
}
}
else
{
lean_dec(v_a_3279_);
return v___x_3281_;
}
}
else
{
lean_dec(v___x_3271_);
return v___x_3278_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFailIfSuccess___boxed(lean_object* v_x_3293_, lean_object* v_a_3294_, lean_object* v_a_3295_){
_start:
{
lean_object* v_res_3296_; 
v_res_3296_ = l_Lean_Fmt_fmtGrindFailIfSuccess(v_x_3293_, v_a_3294_, v_a_3295_);
lean_dec_ref(v_a_3294_);
return v_res_3296_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1(){
_start:
{
lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; 
v___x_3303_ = l_Lean_Fmt_fmtAttribute;
v___x_3304_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFailIfSuccess___closed__1));
v___x_3305_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___closed__1));
v___x_3306_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFailIfSuccess___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3303_, v___x_3304_, v___x_3305_, v___x_3306_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___boxed(lean_object* v_a_3309_){
_start:
{
lean_object* v_res_3310_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1();
v_res_3310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3310_, 0, _res.v0);
}
return v_res_3310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTry(lean_object* v_x_3318_, lean_object* v_a_3319_, lean_object* v_a_3320_){
_start:
{
lean_object* v___x_3321_; uint8_t v___x_3322_; 
v___x_3321_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTry___closed__1));
lean_inc(v_x_3318_);
v___x_3322_ = l_Lean_Syntax_isOfKind(v_x_3318_, v___x_3321_);
if (v___x_3322_ == 0)
{
lean_object* v___x_3323_; lean_object* v___x_3324_; 
lean_dec(v_x_3318_);
v___x_3323_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3324_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3324_, 0, v___x_3323_);
lean_ctor_set(v___x_3324_, 1, v_a_3320_);
return v___x_3324_;
}
else
{
lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; uint8_t v___x_3328_; 
v___x_3325_ = lean_unsigned_to_nat(1u);
v___x_3326_ = l_Lean_Syntax_getArg(v_x_3318_, v___x_3325_);
v___x_3327_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_3326_);
v___x_3328_ = l_Lean_Syntax_isOfKind(v___x_3326_, v___x_3327_);
if (v___x_3328_ == 0)
{
lean_object* v___x_3329_; lean_object* v___x_3330_; 
lean_dec(v___x_3326_);
lean_dec(v_x_3318_);
v___x_3329_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3330_, 0, v___x_3329_);
lean_ctor_set(v___x_3330_, 1, v_a_3320_);
return v___x_3330_;
}
else
{
lean_object* v___x_3331_; lean_object* v_tk_3332_; lean_object* v___x_3333_; 
v___x_3331_ = lean_unsigned_to_nat(0u);
v_tk_3332_ = l_Lean_Syntax_getArg(v_x_3318_, v___x_3331_);
lean_dec(v_x_3318_);
v___x_3333_ = l_Lean_Fmt_fmt(v_tk_3332_, v_a_3319_, v_a_3320_);
if (lean_ptr_tag(v___x_3333_) == 0)
{
lean_object* v_a_3334_; lean_object* v_a_3335_; lean_object* v___x_3336_; 
v_a_3334_ = lean_ctor_get(v___x_3333_, 0);
lean_inc(v_a_3334_);
v_a_3335_ = lean_ctor_get(v___x_3333_, 1);
lean_inc(v_a_3335_);
lean_dec_ref_known(v___x_3333_, 2);
v___x_3336_ = l_Lean_Fmt_fmt(v___x_3326_, v_a_3319_, v_a_3335_);
if (lean_ptr_tag(v___x_3336_) == 0)
{
lean_object* v_a_3337_; lean_object* v_a_3338_; lean_object* v___x_3340_; uint8_t v_isShared_3341_; uint8_t v_isSharedCheck_3347_; 
v_a_3337_ = lean_ctor_get(v___x_3336_, 0);
v_a_3338_ = lean_ctor_get(v___x_3336_, 1);
v_isSharedCheck_3347_ = !lean_is_exclusive(v___x_3336_);
if (v_isSharedCheck_3347_ == 0)
{
v___x_3340_ = v___x_3336_;
v_isShared_3341_ = v_isSharedCheck_3347_;
goto v_resetjp_3339_;
}
else
{
lean_inc(v_a_3338_);
lean_inc(v_a_3337_);
lean_dec(v___x_3336_);
v___x_3340_ = lean_box(0);
v_isShared_3341_ = v_isSharedCheck_3347_;
goto v_resetjp_3339_;
}
v_resetjp_3339_:
{
uint8_t v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3345_; 
v___x_3342_ = 1;
v___x_3343_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_3334_, v_a_3337_, v___x_3342_);
if (v_isShared_3341_ == 0)
{
lean_ctor_set(v___x_3340_, 0, v___x_3343_);
v___x_3345_ = v___x_3340_;
goto v_reusejp_3344_;
}
else
{
lean_object* v_reuseFailAlloc_3346_; 
v_reuseFailAlloc_3346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3346_, 0, v___x_3343_);
lean_ctor_set(v_reuseFailAlloc_3346_, 1, v_a_3338_);
v___x_3345_ = v_reuseFailAlloc_3346_;
goto v_reusejp_3344_;
}
v_reusejp_3344_:
{
return v___x_3345_;
}
}
}
else
{
lean_dec(v_a_3334_);
return v___x_3336_;
}
}
else
{
lean_dec(v___x_3326_);
return v___x_3333_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTry___boxed(lean_object* v_x_3348_, lean_object* v_a_3349_, lean_object* v_a_3350_){
_start:
{
lean_object* v_res_3351_; 
v_res_3351_ = l_Lean_Fmt_fmtGrindTry(v_x_3348_, v_a_3349_, v_a_3350_);
lean_dec_ref(v_a_3349_);
return v_res_3351_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1(){
_start:
{
lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; 
v___x_3358_ = l_Lean_Fmt_fmtAttribute;
v___x_3359_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTry___closed__1));
v___x_3360_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___closed__1));
v___x_3361_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindTry___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3358_, v___x_3359_, v___x_3360_, v___x_3361_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___boxed(lean_object* v_a_3364_){
_start:
{
lean_object* v_res_3365_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1();
v_res_3365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3365_, 0, _res.v0);
}
return v_res_3365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRepeat(lean_object* v_x_3373_, lean_object* v_a_3374_, lean_object* v_a_3375_){
_start:
{
lean_object* v___x_3376_; uint8_t v___x_3377_; 
v___x_3376_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRepeat___closed__1));
lean_inc(v_x_3373_);
v___x_3377_ = l_Lean_Syntax_isOfKind(v_x_3373_, v___x_3376_);
if (v___x_3377_ == 0)
{
lean_object* v___x_3378_; lean_object* v___x_3379_; 
lean_dec(v_x_3373_);
v___x_3378_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3379_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3379_, 0, v___x_3378_);
lean_ctor_set(v___x_3379_, 1, v_a_3375_);
return v___x_3379_;
}
else
{
lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; uint8_t v___x_3383_; 
v___x_3380_ = lean_unsigned_to_nat(1u);
v___x_3381_ = l_Lean_Syntax_getArg(v_x_3373_, v___x_3380_);
v___x_3382_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_3381_);
v___x_3383_ = l_Lean_Syntax_isOfKind(v___x_3381_, v___x_3382_);
if (v___x_3383_ == 0)
{
lean_object* v___x_3384_; lean_object* v___x_3385_; 
lean_dec(v___x_3381_);
lean_dec(v_x_3373_);
v___x_3384_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3385_, 0, v___x_3384_);
lean_ctor_set(v___x_3385_, 1, v_a_3375_);
return v___x_3385_;
}
else
{
lean_object* v___x_3386_; lean_object* v_tk_3387_; lean_object* v___x_3388_; 
v___x_3386_ = lean_unsigned_to_nat(0u);
v_tk_3387_ = l_Lean_Syntax_getArg(v_x_3373_, v___x_3386_);
lean_dec(v_x_3373_);
v___x_3388_ = l_Lean_Fmt_fmt(v_tk_3387_, v_a_3374_, v_a_3375_);
if (lean_ptr_tag(v___x_3388_) == 0)
{
lean_object* v_a_3389_; lean_object* v_a_3390_; lean_object* v___x_3391_; 
v_a_3389_ = lean_ctor_get(v___x_3388_, 0);
lean_inc(v_a_3389_);
v_a_3390_ = lean_ctor_get(v___x_3388_, 1);
lean_inc(v_a_3390_);
lean_dec_ref_known(v___x_3388_, 2);
v___x_3391_ = l_Lean_Fmt_fmt(v___x_3381_, v_a_3374_, v_a_3390_);
if (lean_ptr_tag(v___x_3391_) == 0)
{
lean_object* v_a_3392_; lean_object* v_a_3393_; lean_object* v___x_3395_; uint8_t v_isShared_3396_; uint8_t v_isSharedCheck_3402_; 
v_a_3392_ = lean_ctor_get(v___x_3391_, 0);
v_a_3393_ = lean_ctor_get(v___x_3391_, 1);
v_isSharedCheck_3402_ = !lean_is_exclusive(v___x_3391_);
if (v_isSharedCheck_3402_ == 0)
{
v___x_3395_ = v___x_3391_;
v_isShared_3396_ = v_isSharedCheck_3402_;
goto v_resetjp_3394_;
}
else
{
lean_inc(v_a_3393_);
lean_inc(v_a_3392_);
lean_dec(v___x_3391_);
v___x_3395_ = lean_box(0);
v_isShared_3396_ = v_isSharedCheck_3402_;
goto v_resetjp_3394_;
}
v_resetjp_3394_:
{
uint8_t v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3400_; 
v___x_3397_ = 1;
v___x_3398_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_3389_, v_a_3392_, v___x_3397_);
if (v_isShared_3396_ == 0)
{
lean_ctor_set(v___x_3395_, 0, v___x_3398_);
v___x_3400_ = v___x_3395_;
goto v_reusejp_3399_;
}
else
{
lean_object* v_reuseFailAlloc_3401_; 
v_reuseFailAlloc_3401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3401_, 0, v___x_3398_);
lean_ctor_set(v_reuseFailAlloc_3401_, 1, v_a_3393_);
v___x_3400_ = v_reuseFailAlloc_3401_;
goto v_reusejp_3399_;
}
v_reusejp_3399_:
{
return v___x_3400_;
}
}
}
else
{
lean_dec(v_a_3389_);
return v___x_3391_;
}
}
else
{
lean_dec(v___x_3381_);
return v___x_3388_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRepeat___boxed(lean_object* v_x_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_){
_start:
{
lean_object* v_res_3406_; 
v_res_3406_ = l_Lean_Fmt_fmtGrindRepeat(v_x_3403_, v_a_3404_, v_a_3405_);
lean_dec_ref(v_a_3404_);
return v_res_3406_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1(){
_start:
{
lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; 
v___x_3413_ = l_Lean_Fmt_fmtAttribute;
v___x_3414_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRepeat___closed__1));
v___x_3415_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___closed__1));
v___x_3416_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindRepeat___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3413_, v___x_3414_, v___x_3415_, v___x_3416_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___boxed(lean_object* v_a_3419_){
_start:
{
lean_object* v_res_3420_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1();
v_res_3420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3420_, 0, _res.v0);
}
return v_res_3420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNext(lean_object* v_x_3428_, lean_object* v_a_3429_, lean_object* v_a_3430_){
_start:
{
lean_object* v___x_3431_; uint8_t v___x_3432_; 
v___x_3431_ = ((lean_object*)(l_Lean_Fmt_fmtGrindNext___closed__1));
lean_inc(v_x_3428_);
v___x_3432_ = l_Lean_Syntax_isOfKind(v_x_3428_, v___x_3431_);
if (v___x_3432_ == 0)
{
lean_object* v___x_3433_; lean_object* v___x_3434_; 
lean_dec(v_x_3428_);
v___x_3433_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3434_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3434_, 0, v___x_3433_);
lean_ctor_set(v___x_3434_, 1, v_a_3430_);
return v___x_3434_;
}
else
{
lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; uint8_t v___x_3438_; 
v___x_3435_ = lean_unsigned_to_nat(3u);
v___x_3436_ = l_Lean_Syntax_getArg(v_x_3428_, v___x_3435_);
v___x_3437_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_3436_);
v___x_3438_ = l_Lean_Syntax_isOfKind(v___x_3436_, v___x_3437_);
if (v___x_3438_ == 0)
{
lean_object* v___x_3439_; lean_object* v___x_3440_; 
lean_dec(v___x_3436_);
lean_dec(v_x_3428_);
v___x_3439_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3440_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3440_, 0, v___x_3439_);
lean_ctor_set(v___x_3440_, 1, v_a_3430_);
return v___x_3440_;
}
else
{
lean_object* v___x_3441_; lean_object* v_nextTk_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v_arrowTk_3446_; lean_object* v_args_3447_; lean_object* v___x_3448_; 
v___x_3441_ = lean_unsigned_to_nat(0u);
v_nextTk_3442_ = l_Lean_Syntax_getArg(v_x_3428_, v___x_3441_);
v___x_3443_ = lean_unsigned_to_nat(1u);
v___x_3444_ = l_Lean_Syntax_getArg(v_x_3428_, v___x_3443_);
v___x_3445_ = lean_unsigned_to_nat(2u);
v_arrowTk_3446_ = l_Lean_Syntax_getArg(v_x_3428_, v___x_3445_);
lean_dec(v_x_3428_);
v_args_3447_ = l_Lean_Syntax_getArgs(v___x_3444_);
lean_dec(v___x_3444_);
v___x_3448_ = l_Lean_Fmt_fmtNextLike___redArg(v_nextTk_3442_, v_args_3447_, v_arrowTk_3446_, v___x_3436_, v_a_3429_, v_a_3430_);
return v___x_3448_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindNext___boxed(lean_object* v_x_3449_, lean_object* v_a_3450_, lean_object* v_a_3451_){
_start:
{
lean_object* v_res_3452_; 
v_res_3452_ = l_Lean_Fmt_fmtGrindNext(v_x_3449_, v_a_3450_, v_a_3451_);
lean_dec_ref(v_a_3450_);
return v_res_3452_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1(){
_start:
{
lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; 
v___x_3459_ = l_Lean_Fmt_fmtAttribute;
v___x_3460_ = ((lean_object*)(l_Lean_Fmt_fmtGrindNext___closed__1));
v___x_3461_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___closed__1));
v___x_3462_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindNext___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3459_, v___x_3460_, v___x_3461_, v___x_3462_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___boxed(lean_object* v_a_3465_){
_start:
{
lean_object* v_res_3466_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1();
v_res_3466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3466_, 0, _res.v0);
}
return v_res_3466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDot(lean_object* v_x_3474_, lean_object* v_a_3475_, lean_object* v_a_3476_){
_start:
{
lean_object* v___x_3477_; uint8_t v___x_3478_; 
v___x_3477_ = ((lean_object*)(l_Lean_Fmt_fmtGrindDot___closed__1));
lean_inc(v_x_3474_);
v___x_3478_ = l_Lean_Syntax_isOfKind(v_x_3474_, v___x_3477_);
if (v___x_3478_ == 0)
{
lean_object* v___x_3479_; lean_object* v___x_3480_; 
lean_dec(v_x_3474_);
v___x_3479_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3480_, 0, v___x_3479_);
lean_ctor_set(v___x_3480_, 1, v_a_3476_);
return v___x_3480_;
}
else
{
lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; uint8_t v___x_3484_; 
v___x_3481_ = lean_unsigned_to_nat(1u);
v___x_3482_ = l_Lean_Syntax_getArg(v_x_3474_, v___x_3481_);
v___x_3483_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_3482_);
v___x_3484_ = l_Lean_Syntax_isOfKind(v___x_3482_, v___x_3483_);
if (v___x_3484_ == 0)
{
lean_object* v___x_3485_; lean_object* v___x_3486_; 
lean_dec(v___x_3482_);
lean_dec(v_x_3474_);
v___x_3485_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3486_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3486_, 0, v___x_3485_);
lean_ctor_set(v___x_3486_, 1, v_a_3476_);
return v___x_3486_;
}
else
{
lean_object* v___x_3487_; lean_object* v_dotTk_3488_; lean_object* v___x_3489_; 
v___x_3487_ = lean_unsigned_to_nat(0u);
v_dotTk_3488_ = l_Lean_Syntax_getArg(v_x_3474_, v___x_3487_);
lean_dec(v_x_3474_);
v___x_3489_ = l_Lean_Fmt_fmt(v_dotTk_3488_, v_a_3475_, v_a_3476_);
if (lean_ptr_tag(v___x_3489_) == 0)
{
lean_object* v_a_3490_; lean_object* v_a_3491_; lean_object* v___x_3492_; 
v_a_3490_ = lean_ctor_get(v___x_3489_, 0);
lean_inc(v_a_3490_);
v_a_3491_ = lean_ctor_get(v___x_3489_, 1);
lean_inc(v_a_3491_);
lean_dec_ref_known(v___x_3489_, 2);
v___x_3492_ = l_Lean_Fmt_fmt(v___x_3482_, v_a_3475_, v_a_3491_);
if (lean_ptr_tag(v___x_3492_) == 0)
{
lean_object* v_a_3493_; lean_object* v_a_3494_; lean_object* v___x_3496_; uint8_t v_isShared_3497_; uint8_t v_isSharedCheck_3507_; 
v_a_3493_ = lean_ctor_get(v___x_3492_, 0);
v_a_3494_ = lean_ctor_get(v___x_3492_, 1);
v_isSharedCheck_3507_ = !lean_is_exclusive(v___x_3492_);
if (v_isSharedCheck_3507_ == 0)
{
v___x_3496_ = v___x_3492_;
v_isShared_3497_ = v_isSharedCheck_3507_;
goto v_resetjp_3495_;
}
else
{
lean_inc(v_a_3494_);
lean_inc(v_a_3493_);
lean_dec(v___x_3492_);
v___x_3496_ = lean_box(0);
v_isShared_3497_ = v_isSharedCheck_3507_;
goto v_resetjp_3495_;
}
v_resetjp_3495_:
{
lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3505_; 
v___x_3498_ = lean_unsigned_to_nat(2u);
v___x_3499_ = lean_mk_empty_array_with_capacity(v___x_3498_);
v___x_3500_ = lean_array_push(v___x_3499_, v_a_3490_);
v___x_3501_ = lean_array_push(v___x_3500_, v_a_3493_);
v___x_3502_ = l_Lean_Fmt_Layouts_softSpacedAtomic(v___x_3501_);
lean_dec_ref(v___x_3501_);
v___x_3503_ = l_Lean_Fmt_TaggedDoc_nested(v___x_3502_);
if (v_isShared_3497_ == 0)
{
lean_ctor_set(v___x_3496_, 0, v___x_3503_);
v___x_3505_ = v___x_3496_;
goto v_reusejp_3504_;
}
else
{
lean_object* v_reuseFailAlloc_3506_; 
v_reuseFailAlloc_3506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3506_, 0, v___x_3503_);
lean_ctor_set(v_reuseFailAlloc_3506_, 1, v_a_3494_);
v___x_3505_ = v_reuseFailAlloc_3506_;
goto v_reusejp_3504_;
}
v_reusejp_3504_:
{
return v___x_3505_;
}
}
}
else
{
lean_dec(v_a_3490_);
return v___x_3492_;
}
}
else
{
lean_dec(v___x_3482_);
return v___x_3489_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDot___boxed(lean_object* v_x_3508_, lean_object* v_a_3509_, lean_object* v_a_3510_){
_start:
{
lean_object* v_res_3511_; 
v_res_3511_ = l_Lean_Fmt_fmtGrindDot(v_x_3508_, v_a_3509_, v_a_3510_);
lean_dec_ref(v_a_3509_);
return v_res_3511_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1(){
_start:
{
lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; 
v___x_3518_ = l_Lean_Fmt_fmtAttribute;
v___x_3519_ = ((lean_object*)(l_Lean_Fmt_fmtGrindDot___closed__1));
v___x_3520_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___closed__1));
v___x_3521_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindDot___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3518_, v___x_3519_, v___x_3520_, v___x_3521_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___boxed(lean_object* v_a_3524_){
_start:
{
lean_object* v_res_3525_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1();
v_res_3525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3525_, 0, _res.v0);
}
return v_res_3525_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtGrindSeqFocus___closed__2(void){
_start:
{
lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; 
v___x_3532_ = lean_box(0);
v___x_3533_ = lean_unsigned_to_nat(16u);
v___x_3534_ = lean_mk_array(v___x_3533_, v___x_3532_);
return v___x_3534_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtGrindSeqFocus___closed__3(void){
_start:
{
lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; 
v___x_3535_ = lean_obj_once(&l_Lean_Fmt_fmtGrindSeqFocus___closed__2, &l_Lean_Fmt_fmtGrindSeqFocus___closed__2_once, _init_l_Lean_Fmt_fmtGrindSeqFocus___closed__2);
v___x_3536_ = lean_unsigned_to_nat(0u);
v___x_3537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3537_, 0, v___x_3536_);
lean_ctor_set(v___x_3537_, 1, v___x_3535_);
return v___x_3537_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtGrindSeqFocus___closed__4(void){
_start:
{
lean_object* v___x_3538_; lean_object* v___x_3539_; uint8_t v___x_3540_; lean_object* v___x_3541_; 
v___x_3538_ = lean_obj_once(&l_Lean_Fmt_fmtGrindSeqFocus___closed__3, &l_Lean_Fmt_fmtGrindSeqFocus___closed__3_once, _init_l_Lean_Fmt_fmtGrindSeqFocus___closed__3);
v___x_3539_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeqFocus___closed__1));
v___x_3540_ = 0;
v___x_3541_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_3541_, 0, v___x_3539_);
lean_ctor_set(v___x_3541_, 1, v___x_3538_);
lean_ctor_set_uint8(v___x_3541_, sizeof(void*)*2, v___x_3540_);
lean_ctor_set_uint8(v___x_3541_, sizeof(void*)*2 + 1, v___x_3540_);
return v___x_3541_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtGrindSeqFocus(void){
_start:
{
lean_object* v___x_3542_; 
v___x_3542_ = lean_obj_once(&l_Lean_Fmt_fmtGrindSeqFocus___closed__4, &l_Lean_Fmt_fmtGrindSeqFocus___closed__4_once, _init_l_Lean_Fmt_fmtGrindSeqFocus___closed__4);
return v___x_3542_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1(){
_start:
{
lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; 
v___x_3556_ = l_Lean_Fmt_infixFmtAttribute;
v___x_3557_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__1));
v___x_3558_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___closed__3));
v___x_3559_ = l_Lean_Fmt_fmtGrindSeqFocus;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3556_, v___x_3557_, v___x_3558_, v___x_3559_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___boxed(lean_object* v_a_3562_){
_start:
{
lean_object* v_res_3563_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1();
v_res_3563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3563_, 0, _res.v0);
}
return v_res_3563_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__1(size_t v_sz_3564_, size_t v_i_3565_, lean_object* v_bs_3566_){
_start:
{
uint8_t v___x_3567_; 
v___x_3567_ = lean_usize_dec_lt(v_i_3565_, v_sz_3564_);
if (v___x_3567_ == 0)
{
return v_bs_3566_;
}
else
{
lean_object* v_v_3568_; lean_object* v_snd_3569_; lean_object* v_snd_3570_; lean_object* v___x_3571_; lean_object* v_bs_x27_3572_; size_t v___x_3573_; size_t v___x_3574_; lean_object* v___x_3575_; 
v_v_3568_ = lean_array_uget_borrowed(v_bs_3566_, v_i_3565_);
v_snd_3569_ = lean_ctor_get(v_v_3568_, 1);
v_snd_3570_ = lean_ctor_get(v_snd_3569_, 1);
lean_inc(v_snd_3570_);
v___x_3571_ = lean_unsigned_to_nat(0u);
v_bs_x27_3572_ = lean_array_uset(v_bs_3566_, v_i_3565_, v___x_3571_);
v___x_3573_ = ((size_t)1ULL);
v___x_3574_ = lean_usize_add(v_i_3565_, v___x_3573_);
v___x_3575_ = lean_array_uset(v_bs_x27_3572_, v_i_3565_, v_snd_3570_);
v_i_3565_ = v___x_3574_;
v_bs_3566_ = v___x_3575_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__1___boxed(lean_object* v_sz_3577_, lean_object* v_i_3578_, lean_object* v_bs_3579_){
_start:
{
size_t v_sz_boxed_3580_; size_t v_i_boxed_3581_; lean_object* v_res_3582_; 
v_sz_boxed_3580_ = lean_unbox_usize(v_sz_3577_);
lean_dec(v_sz_3577_);
v_i_boxed_3581_ = lean_unbox_usize(v_i_3578_);
lean_dec(v_i_3578_);
v_res_3582_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__1(v_sz_boxed_3580_, v_i_boxed_3581_, v_bs_3579_);
return v_res_3582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__2(size_t v_sz_3583_, size_t v_i_3584_, lean_object* v_bs_3585_){
_start:
{
uint8_t v___x_3586_; 
v___x_3586_ = lean_usize_dec_lt(v_i_3584_, v_sz_3583_);
if (v___x_3586_ == 0)
{
return v_bs_3585_;
}
else
{
lean_object* v_v_3587_; lean_object* v_snd_3588_; lean_object* v_fst_3589_; lean_object* v___x_3590_; lean_object* v_bs_x27_3591_; size_t v___x_3592_; size_t v___x_3593_; lean_object* v___x_3594_; 
v_v_3587_ = lean_array_uget_borrowed(v_bs_3585_, v_i_3584_);
v_snd_3588_ = lean_ctor_get(v_v_3587_, 1);
v_fst_3589_ = lean_ctor_get(v_snd_3588_, 0);
lean_inc(v_fst_3589_);
v___x_3590_ = lean_unsigned_to_nat(0u);
v_bs_x27_3591_ = lean_array_uset(v_bs_3585_, v_i_3584_, v___x_3590_);
v___x_3592_ = ((size_t)1ULL);
v___x_3593_ = lean_usize_add(v_i_3584_, v___x_3592_);
v___x_3594_ = lean_array_uset(v_bs_x27_3591_, v_i_3584_, v_fst_3589_);
v_i_3584_ = v___x_3593_;
v_bs_3585_ = v___x_3594_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__2___boxed(lean_object* v_sz_3596_, lean_object* v_i_3597_, lean_object* v_bs_3598_){
_start:
{
size_t v_sz_boxed_3599_; size_t v_i_boxed_3600_; lean_object* v_res_3601_; 
v_sz_boxed_3599_ = lean_unbox_usize(v_sz_3596_);
lean_dec(v_sz_3596_);
v_i_boxed_3600_ = lean_unbox_usize(v_i_3597_);
lean_dec(v_i_3597_);
v_res_3601_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__2(v_sz_boxed_3599_, v_i_boxed_3600_, v_bs_3598_);
return v_res_3601_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0(size_t v_sz_3605_, size_t v_i_3606_, lean_object* v_bs_3607_){
_start:
{
uint8_t v___x_3608_; 
v___x_3608_ = lean_usize_dec_lt(v_i_3606_, v_sz_3605_);
if (v___x_3608_ == 0)
{
lean_object* v___x_3609_; 
v___x_3609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3609_, 0, v_bs_3607_);
return v___x_3609_;
}
else
{
lean_object* v_v_3610_; lean_object* v___x_3611_; uint8_t v___x_3612_; 
v_v_3610_ = lean_array_uget(v_bs_3607_, v_i_3606_);
v___x_3611_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0___closed__1));
lean_inc(v_v_3610_);
v___x_3612_ = l_Lean_Syntax_isOfKind(v_v_3610_, v___x_3611_);
if (v___x_3612_ == 0)
{
lean_object* v___x_3613_; 
lean_dec(v_v_3610_);
lean_dec_ref(v_bs_3607_);
v___x_3613_ = lean_box(0);
return v___x_3613_;
}
else
{
lean_object* v___x_3614_; lean_object* v_seqs_3615_; lean_object* v___x_3616_; uint8_t v___x_3617_; 
v___x_3614_ = lean_unsigned_to_nat(1u);
v_seqs_3615_ = l_Lean_Syntax_getArg(v_v_3610_, v___x_3614_);
v___x_3616_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v_seqs_3615_);
v___x_3617_ = l_Lean_Syntax_isOfKind(v_seqs_3615_, v___x_3616_);
if (v___x_3617_ == 0)
{
lean_object* v___x_3618_; 
lean_dec(v_seqs_3615_);
lean_dec(v_v_3610_);
lean_dec_ref(v_bs_3607_);
v___x_3618_ = lean_box(0);
return v___x_3618_;
}
else
{
lean_object* v___x_3619_; lean_object* v_bs_x27_3620_; lean_object* v_lbTks_3621_; lean_object* v___x_3622_; lean_object* v_rbTks_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; size_t v___x_3626_; size_t v___x_3627_; lean_object* v___x_3628_; 
v___x_3619_ = lean_unsigned_to_nat(0u);
v_bs_x27_3620_ = lean_array_uset(v_bs_3607_, v_i_3606_, v___x_3619_);
v_lbTks_3621_ = l_Lean_Syntax_getArg(v_v_3610_, v___x_3619_);
v___x_3622_ = lean_unsigned_to_nat(2u);
v_rbTks_3623_ = l_Lean_Syntax_getArg(v_v_3610_, v___x_3622_);
lean_dec(v_v_3610_);
v___x_3624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3624_, 0, v_seqs_3615_);
lean_ctor_set(v___x_3624_, 1, v_rbTks_3623_);
v___x_3625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3625_, 0, v_lbTks_3621_);
lean_ctor_set(v___x_3625_, 1, v___x_3624_);
v___x_3626_ = ((size_t)1ULL);
v___x_3627_ = lean_usize_add(v_i_3606_, v___x_3626_);
v___x_3628_ = lean_array_uset(v_bs_x27_3620_, v_i_3606_, v___x_3625_);
v_i_3606_ = v___x_3627_;
v_bs_3607_ = v___x_3628_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0___boxed(lean_object* v_sz_3630_, lean_object* v_i_3631_, lean_object* v_bs_3632_){
_start:
{
size_t v_sz_boxed_3633_; size_t v_i_boxed_3634_; lean_object* v_res_3635_; 
v_sz_boxed_3633_ = lean_unbox_usize(v_sz_3630_);
lean_dec(v_sz_3630_);
v_i_boxed_3634_ = lean_unbox_usize(v_i_3631_);
lean_dec(v_i_3631_);
v_res_3635_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0(v_sz_boxed_3633_, v_i_boxed_3634_, v_bs_3632_);
return v_res_3635_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__4(size_t v_sz_3636_, size_t v_i_3637_, lean_object* v_bs_3638_, lean_object* v___y_3639_, lean_object* v___y_3640_){
_start:
{
uint8_t v___x_3641_; 
v___x_3641_ = lean_usize_dec_lt(v_i_3637_, v_sz_3636_);
if (v___x_3641_ == 0)
{
lean_object* v___x_3642_; 
v___x_3642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3642_, 0, v_bs_3638_);
lean_ctor_set(v___x_3642_, 1, v___y_3640_);
return v___x_3642_;
}
else
{
lean_object* v_v_3643_; lean_object* v_snd_3644_; lean_object* v_fst_3645_; lean_object* v_fst_3646_; lean_object* v_snd_3647_; lean_object* v___x_3648_; 
v_v_3643_ = lean_array_uget_borrowed(v_bs_3638_, v_i_3637_);
v_snd_3644_ = lean_ctor_get(v_v_3643_, 1);
v_fst_3645_ = lean_ctor_get(v_v_3643_, 0);
v_fst_3646_ = lean_ctor_get(v_snd_3644_, 0);
v_snd_3647_ = lean_ctor_get(v_snd_3644_, 1);
lean_inc(v_fst_3645_);
v___x_3648_ = l_Lean_Fmt_fmt(v_fst_3645_, v___y_3639_, v___y_3640_);
if (lean_ptr_tag(v___x_3648_) == 0)
{
lean_object* v_a_3649_; lean_object* v_a_3650_; lean_object* v___x_3651_; 
v_a_3649_ = lean_ctor_get(v___x_3648_, 0);
lean_inc(v_a_3649_);
v_a_3650_ = lean_ctor_get(v___x_3648_, 1);
lean_inc(v_a_3650_);
lean_dec_ref_known(v___x_3648_, 2);
lean_inc(v_fst_3646_);
v___x_3651_ = l_Lean_Fmt_fmt(v_fst_3646_, v___y_3639_, v_a_3650_);
if (lean_ptr_tag(v___x_3651_) == 0)
{
lean_object* v_a_3652_; lean_object* v_a_3653_; lean_object* v___x_3654_; 
v_a_3652_ = lean_ctor_get(v___x_3651_, 0);
lean_inc(v_a_3652_);
v_a_3653_ = lean_ctor_get(v___x_3651_, 1);
lean_inc(v_a_3653_);
lean_dec_ref_known(v___x_3651_, 2);
lean_inc(v_snd_3647_);
v___x_3654_ = l_Lean_Fmt_fmt(v_snd_3647_, v___y_3639_, v_a_3653_);
if (lean_ptr_tag(v___x_3654_) == 0)
{
lean_object* v_a_3655_; lean_object* v_a_3656_; lean_object* v___x_3657_; lean_object* v_bs_x27_3658_; lean_object* v___x_3659_; size_t v___x_3660_; size_t v___x_3661_; lean_object* v___x_3662_; 
v_a_3655_ = lean_ctor_get(v___x_3654_, 0);
lean_inc(v_a_3655_);
v_a_3656_ = lean_ctor_get(v___x_3654_, 1);
lean_inc(v_a_3656_);
lean_dec_ref_known(v___x_3654_, 2);
v___x_3657_ = lean_unsigned_to_nat(0u);
v_bs_x27_3658_ = lean_array_uset(v_bs_3638_, v_i_3637_, v___x_3657_);
v___x_3659_ = l_Lean_Fmt_Layouts_parens(v_a_3649_, v_a_3652_, v_a_3655_);
v___x_3660_ = ((size_t)1ULL);
v___x_3661_ = lean_usize_add(v_i_3637_, v___x_3660_);
v___x_3662_ = lean_array_uset(v_bs_x27_3658_, v_i_3637_, v___x_3659_);
v_i_3637_ = v___x_3661_;
v_bs_3638_ = v___x_3662_;
v___y_3640_ = v_a_3656_;
goto _start;
}
else
{
lean_object* v_a_3664_; lean_object* v_a_3665_; lean_object* v___x_3667_; uint8_t v_isShared_3668_; uint8_t v_isSharedCheck_3672_; 
lean_dec(v_a_3652_);
lean_dec(v_a_3649_);
lean_dec_ref(v_bs_3638_);
v_a_3664_ = lean_ctor_get(v___x_3654_, 0);
v_a_3665_ = lean_ctor_get(v___x_3654_, 1);
v_isSharedCheck_3672_ = !lean_is_exclusive(v___x_3654_);
if (v_isSharedCheck_3672_ == 0)
{
v___x_3667_ = v___x_3654_;
v_isShared_3668_ = v_isSharedCheck_3672_;
goto v_resetjp_3666_;
}
else
{
lean_inc(v_a_3665_);
lean_inc(v_a_3664_);
lean_dec(v___x_3654_);
v___x_3667_ = lean_box(0);
v_isShared_3668_ = v_isSharedCheck_3672_;
goto v_resetjp_3666_;
}
v_resetjp_3666_:
{
lean_object* v___x_3670_; 
if (v_isShared_3668_ == 0)
{
v___x_3670_ = v___x_3667_;
goto v_reusejp_3669_;
}
else
{
lean_object* v_reuseFailAlloc_3671_; 
v_reuseFailAlloc_3671_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3671_, 0, v_a_3664_);
lean_ctor_set(v_reuseFailAlloc_3671_, 1, v_a_3665_);
v___x_3670_ = v_reuseFailAlloc_3671_;
goto v_reusejp_3669_;
}
v_reusejp_3669_:
{
return v___x_3670_;
}
}
}
}
else
{
lean_object* v_a_3673_; lean_object* v_a_3674_; lean_object* v___x_3676_; uint8_t v_isShared_3677_; uint8_t v_isSharedCheck_3681_; 
lean_dec(v_a_3649_);
lean_dec_ref(v_bs_3638_);
v_a_3673_ = lean_ctor_get(v___x_3651_, 0);
v_a_3674_ = lean_ctor_get(v___x_3651_, 1);
v_isSharedCheck_3681_ = !lean_is_exclusive(v___x_3651_);
if (v_isSharedCheck_3681_ == 0)
{
v___x_3676_ = v___x_3651_;
v_isShared_3677_ = v_isSharedCheck_3681_;
goto v_resetjp_3675_;
}
else
{
lean_inc(v_a_3674_);
lean_inc(v_a_3673_);
lean_dec(v___x_3651_);
v___x_3676_ = lean_box(0);
v_isShared_3677_ = v_isSharedCheck_3681_;
goto v_resetjp_3675_;
}
v_resetjp_3675_:
{
lean_object* v___x_3679_; 
if (v_isShared_3677_ == 0)
{
v___x_3679_ = v___x_3676_;
goto v_reusejp_3678_;
}
else
{
lean_object* v_reuseFailAlloc_3680_; 
v_reuseFailAlloc_3680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3680_, 0, v_a_3673_);
lean_ctor_set(v_reuseFailAlloc_3680_, 1, v_a_3674_);
v___x_3679_ = v_reuseFailAlloc_3680_;
goto v_reusejp_3678_;
}
v_reusejp_3678_:
{
return v___x_3679_;
}
}
}
}
else
{
lean_object* v_a_3682_; lean_object* v_a_3683_; lean_object* v___x_3685_; uint8_t v_isShared_3686_; uint8_t v_isSharedCheck_3690_; 
lean_dec_ref(v_bs_3638_);
v_a_3682_ = lean_ctor_get(v___x_3648_, 0);
v_a_3683_ = lean_ctor_get(v___x_3648_, 1);
v_isSharedCheck_3690_ = !lean_is_exclusive(v___x_3648_);
if (v_isSharedCheck_3690_ == 0)
{
v___x_3685_ = v___x_3648_;
v_isShared_3686_ = v_isSharedCheck_3690_;
goto v_resetjp_3684_;
}
else
{
lean_inc(v_a_3683_);
lean_inc(v_a_3682_);
lean_dec(v___x_3648_);
v___x_3685_ = lean_box(0);
v_isShared_3686_ = v_isSharedCheck_3690_;
goto v_resetjp_3684_;
}
v_resetjp_3684_:
{
lean_object* v___x_3688_; 
if (v_isShared_3686_ == 0)
{
v___x_3688_ = v___x_3685_;
goto v_reusejp_3687_;
}
else
{
lean_object* v_reuseFailAlloc_3689_; 
v_reuseFailAlloc_3689_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3689_, 0, v_a_3682_);
lean_ctor_set(v_reuseFailAlloc_3689_, 1, v_a_3683_);
v___x_3688_ = v_reuseFailAlloc_3689_;
goto v_reusejp_3687_;
}
v_reusejp_3687_:
{
return v___x_3688_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__4___boxed(lean_object* v_sz_3691_, lean_object* v_i_3692_, lean_object* v_bs_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_){
_start:
{
size_t v_sz_boxed_3696_; size_t v_i_boxed_3697_; lean_object* v_res_3698_; 
v_sz_boxed_3696_ = lean_unbox_usize(v_sz_3691_);
lean_dec(v_sz_3691_);
v_i_boxed_3697_ = lean_unbox_usize(v_i_3692_);
lean_dec(v_i_3692_);
v_res_3698_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__4(v_sz_boxed_3696_, v_i_boxed_3697_, v_bs_3693_, v___y_3694_, v___y_3695_);
lean_dec_ref(v___y_3694_);
return v_res_3698_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__3(size_t v_sz_3699_, size_t v_i_3700_, lean_object* v_bs_3701_){
_start:
{
uint8_t v___x_3702_; 
v___x_3702_ = lean_usize_dec_lt(v_i_3700_, v_sz_3699_);
if (v___x_3702_ == 0)
{
return v_bs_3701_;
}
else
{
lean_object* v_v_3703_; lean_object* v_fst_3704_; lean_object* v___x_3705_; lean_object* v_bs_x27_3706_; size_t v___x_3707_; size_t v___x_3708_; lean_object* v___x_3709_; 
v_v_3703_ = lean_array_uget_borrowed(v_bs_3701_, v_i_3700_);
v_fst_3704_ = lean_ctor_get(v_v_3703_, 0);
lean_inc(v_fst_3704_);
v___x_3705_ = lean_unsigned_to_nat(0u);
v_bs_x27_3706_ = lean_array_uset(v_bs_3701_, v_i_3700_, v___x_3705_);
v___x_3707_ = ((size_t)1ULL);
v___x_3708_ = lean_usize_add(v_i_3700_, v___x_3707_);
v___x_3709_ = lean_array_uset(v_bs_x27_3706_, v_i_3700_, v_fst_3704_);
v_i_3700_ = v___x_3708_;
v_bs_3701_ = v___x_3709_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__3___boxed(lean_object* v_sz_3711_, lean_object* v_i_3712_, lean_object* v_bs_3713_){
_start:
{
size_t v_sz_boxed_3714_; size_t v_i_boxed_3715_; lean_object* v_res_3716_; 
v_sz_boxed_3714_ = lean_unbox_usize(v_sz_3711_);
lean_dec(v_sz_3711_);
v_i_boxed_3715_ = lean_unbox_usize(v_i_3712_);
lean_dec(v_i_3712_);
v_res_3716_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__3(v_sz_boxed_3714_, v_i_boxed_3715_, v_bs_3713_);
return v_res_3716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFirst(lean_object* v_x_3724_, lean_object* v_a_3725_, lean_object* v_a_3726_){
_start:
{
lean_object* v___x_3727_; uint8_t v___x_3728_; 
v___x_3727_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFirst___closed__1));
lean_inc(v_x_3724_);
v___x_3728_ = l_Lean_Syntax_isOfKind(v_x_3724_, v___x_3727_);
if (v___x_3728_ == 0)
{
lean_object* v___x_3729_; lean_object* v___x_3730_; 
lean_dec(v_x_3724_);
v___x_3729_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3730_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3730_, 0, v___x_3729_);
lean_ctor_set(v___x_3730_, 1, v_a_3726_);
return v___x_3730_;
}
else
{
lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; size_t v_sz_3734_; size_t v___x_3735_; lean_object* v___x_3736_; 
v___x_3731_ = lean_unsigned_to_nat(1u);
v___x_3732_ = l_Lean_Syntax_getArg(v_x_3724_, v___x_3731_);
v___x_3733_ = l_Lean_Syntax_getArgs(v___x_3732_);
lean_dec(v___x_3732_);
v_sz_3734_ = lean_array_size(v___x_3733_);
v___x_3735_ = ((size_t)0ULL);
v___x_3736_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__0(v_sz_3734_, v___x_3735_, v___x_3733_);
if (!lean_is_scalar(v___x_3736_))
{
lean_object* v_val_3739_; lean_object* v___x_3740_; lean_object* v_firstTk_3741_; size_t v_sz_3742_; lean_object* v___x_3743_; 
v_val_3739_ = lean_ctor_get(v___x_3736_, 0);
lean_inc(v_val_3739_);
lean_dec_ref_known(v___x_3736_, 1);
v___x_3740_ = lean_unsigned_to_nat(0u);
v_firstTk_3741_ = l_Lean_Syntax_getArg(v_x_3724_, v___x_3740_);
lean_dec(v_x_3724_);
v_sz_3742_ = lean_array_size(v_val_3739_);
v___x_3743_ = l_Lean_Fmt_fmt(v_firstTk_3741_, v_a_3725_, v_a_3726_);
if (lean_ptr_tag(v___x_3743_) == 0)
{
lean_object* v_a_3744_; lean_object* v_a_3745_; lean_object* v_rbTks_3746_; lean_object* v_seqs_3747_; lean_object* v_lbTks_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; size_t v_sz_3751_; lean_object* v___x_3752_; 
v_a_3744_ = lean_ctor_get(v___x_3743_, 0);
lean_inc(v_a_3744_);
v_a_3745_ = lean_ctor_get(v___x_3743_, 1);
lean_inc(v_a_3745_);
lean_dec_ref_known(v___x_3743_, 2);
lean_inc_n(v_val_3739_, 2);
v_rbTks_3746_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__1(v_sz_3742_, v___x_3735_, v_val_3739_);
v_seqs_3747_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__2(v_sz_3742_, v___x_3735_, v_val_3739_);
v_lbTks_3748_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__3(v_sz_3742_, v___x_3735_, v_val_3739_);
v___x_3749_ = l_Array_zip___redArg(v_seqs_3747_, v_rbTks_3746_);
lean_dec_ref(v_rbTks_3746_);
lean_dec_ref(v_seqs_3747_);
v___x_3750_ = l_Array_zip___redArg(v_lbTks_3748_, v___x_3749_);
lean_dec_ref(v___x_3749_);
lean_dec_ref(v_lbTks_3748_);
v_sz_3751_ = lean_array_size(v___x_3750_);
v___x_3752_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindFirst_spec__4(v_sz_3751_, v___x_3735_, v___x_3750_, v_a_3725_, v_a_3745_);
if (lean_ptr_tag(v___x_3752_) == 0)
{
lean_object* v_a_3753_; lean_object* v_a_3754_; lean_object* v___x_3756_; uint8_t v_isShared_3757_; uint8_t v_isSharedCheck_3766_; 
v_a_3753_ = lean_ctor_get(v___x_3752_, 0);
v_a_3754_ = lean_ctor_get(v___x_3752_, 1);
v_isSharedCheck_3766_ = !lean_is_exclusive(v___x_3752_);
if (v_isSharedCheck_3766_ == 0)
{
v___x_3756_ = v___x_3752_;
v_isShared_3757_ = v_isSharedCheck_3766_;
goto v_resetjp_3755_;
}
else
{
lean_inc(v_a_3754_);
lean_inc(v_a_3753_);
lean_dec(v___x_3752_);
v___x_3756_ = lean_box(0);
v_isShared_3757_ = v_isSharedCheck_3766_;
goto v_resetjp_3755_;
}
v_resetjp_3755_:
{
lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3764_; 
v___x_3758_ = lean_mk_empty_array_with_capacity(v___x_3731_);
v___x_3759_ = lean_array_push(v___x_3758_, v_a_3744_);
v___x_3760_ = l_Array_append___redArg(v___x_3759_, v_a_3753_);
lean_dec(v_a_3753_);
v___x_3761_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_3760_, v___x_3728_);
lean_dec_ref(v___x_3760_);
v___x_3762_ = l_Lean_Fmt_TaggedDoc_nested(v___x_3761_);
if (v_isShared_3757_ == 0)
{
lean_ctor_set(v___x_3756_, 0, v___x_3762_);
v___x_3764_ = v___x_3756_;
goto v_reusejp_3763_;
}
else
{
lean_object* v_reuseFailAlloc_3765_; 
v_reuseFailAlloc_3765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3765_, 0, v___x_3762_);
lean_ctor_set(v_reuseFailAlloc_3765_, 1, v_a_3754_);
v___x_3764_ = v_reuseFailAlloc_3765_;
goto v_reusejp_3763_;
}
v_reusejp_3763_:
{
return v___x_3764_;
}
}
}
else
{
lean_object* v_a_3767_; lean_object* v_a_3768_; lean_object* v___x_3770_; uint8_t v_isShared_3771_; uint8_t v_isSharedCheck_3775_; 
lean_dec(v_a_3744_);
v_a_3767_ = lean_ctor_get(v___x_3752_, 0);
v_a_3768_ = lean_ctor_get(v___x_3752_, 1);
v_isSharedCheck_3775_ = !lean_is_exclusive(v___x_3752_);
if (v_isSharedCheck_3775_ == 0)
{
v___x_3770_ = v___x_3752_;
v_isShared_3771_ = v_isSharedCheck_3775_;
goto v_resetjp_3769_;
}
else
{
lean_inc(v_a_3768_);
lean_inc(v_a_3767_);
lean_dec(v___x_3752_);
v___x_3770_ = lean_box(0);
v_isShared_3771_ = v_isSharedCheck_3775_;
goto v_resetjp_3769_;
}
v_resetjp_3769_:
{
lean_object* v___x_3773_; 
if (v_isShared_3771_ == 0)
{
v___x_3773_ = v___x_3770_;
goto v_reusejp_3772_;
}
else
{
lean_object* v_reuseFailAlloc_3774_; 
v_reuseFailAlloc_3774_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3774_, 0, v_a_3767_);
lean_ctor_set(v_reuseFailAlloc_3774_, 1, v_a_3768_);
v___x_3773_ = v_reuseFailAlloc_3774_;
goto v_reusejp_3772_;
}
v_reusejp_3772_:
{
return v___x_3773_;
}
}
}
}
else
{
lean_dec(v_val_3739_);
return v___x_3743_;
}
}
else
{
lean_object* v___x_3737_; lean_object* v___x_3738_; 
lean_dec(v_x_3724_);
v___x_3737_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3738_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3738_, 0, v___x_3737_);
lean_ctor_set(v___x_3738_, 1, v_a_3726_);
return v___x_3738_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindFirst___boxed(lean_object* v_x_3776_, lean_object* v_a_3777_, lean_object* v_a_3778_){
_start:
{
lean_object* v_res_3779_; 
v_res_3779_ = l_Lean_Fmt_fmtGrindFirst(v_x_3776_, v_a_3777_, v_a_3778_);
lean_dec_ref(v_a_3777_);
return v_res_3779_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1(){
_start:
{
lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; 
v___x_3786_ = l_Lean_Fmt_fmtAttribute;
v___x_3787_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFirst___closed__1));
v___x_3788_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___closed__1));
v___x_3789_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindFirst___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3786_, v___x_3787_, v___x_3788_, v___x_3789_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___boxed(lean_object* v_a_3792_){
_start:
{
lean_object* v_res_3793_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1();
v_res_3793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3793_, 0, _res.v0);
}
return v_res_3793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindParen(lean_object* v_x_3801_, lean_object* v_a_3802_, lean_object* v_a_3803_){
_start:
{
lean_object* v___x_3804_; uint8_t v___x_3805_; 
v___x_3804_ = ((lean_object*)(l_Lean_Fmt_fmtGrindParen___closed__1));
lean_inc(v_x_3801_);
v___x_3805_ = l_Lean_Syntax_isOfKind(v_x_3801_, v___x_3804_);
if (v___x_3805_ == 0)
{
lean_object* v___x_3806_; lean_object* v___x_3807_; 
lean_dec(v_x_3801_);
v___x_3806_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3807_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3807_, 0, v___x_3806_);
lean_ctor_set(v___x_3807_, 1, v_a_3803_);
return v___x_3807_;
}
else
{
lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; uint8_t v___x_3811_; 
v___x_3808_ = lean_unsigned_to_nat(1u);
v___x_3809_ = l_Lean_Syntax_getArg(v_x_3801_, v___x_3808_);
v___x_3810_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_3809_);
v___x_3811_ = l_Lean_Syntax_isOfKind(v___x_3809_, v___x_3810_);
if (v___x_3811_ == 0)
{
lean_object* v___x_3812_; lean_object* v___x_3813_; 
lean_dec(v___x_3809_);
lean_dec(v_x_3801_);
v___x_3812_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3813_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3813_, 0, v___x_3812_);
lean_ctor_set(v___x_3813_, 1, v_a_3803_);
return v___x_3813_;
}
else
{
lean_object* v___x_3814_; lean_object* v_lbTk_3815_; lean_object* v___x_3816_; 
v___x_3814_ = lean_unsigned_to_nat(0u);
v_lbTk_3815_ = l_Lean_Syntax_getArg(v_x_3801_, v___x_3814_);
v___x_3816_ = l_Lean_Fmt_fmt(v_lbTk_3815_, v_a_3802_, v_a_3803_);
if (lean_ptr_tag(v___x_3816_) == 0)
{
lean_object* v_a_3817_; lean_object* v_a_3818_; lean_object* v___x_3819_; 
v_a_3817_ = lean_ctor_get(v___x_3816_, 0);
lean_inc(v_a_3817_);
v_a_3818_ = lean_ctor_get(v___x_3816_, 1);
lean_inc(v_a_3818_);
lean_dec_ref_known(v___x_3816_, 2);
v___x_3819_ = l_Lean_Fmt_fmt(v___x_3809_, v_a_3802_, v_a_3818_);
if (lean_ptr_tag(v___x_3819_) == 0)
{
lean_object* v_a_3820_; lean_object* v_a_3821_; lean_object* v___x_3822_; lean_object* v_rbTk_3823_; lean_object* v___x_3824_; 
v_a_3820_ = lean_ctor_get(v___x_3819_, 0);
lean_inc(v_a_3820_);
v_a_3821_ = lean_ctor_get(v___x_3819_, 1);
lean_inc(v_a_3821_);
lean_dec_ref_known(v___x_3819_, 2);
v___x_3822_ = lean_unsigned_to_nat(2u);
v_rbTk_3823_ = l_Lean_Syntax_getArg(v_x_3801_, v___x_3822_);
lean_dec(v_x_3801_);
v___x_3824_ = l_Lean_Fmt_fmt(v_rbTk_3823_, v_a_3802_, v_a_3821_);
if (lean_ptr_tag(v___x_3824_) == 0)
{
lean_object* v_a_3825_; lean_object* v_a_3826_; lean_object* v___x_3828_; uint8_t v_isShared_3829_; uint8_t v_isSharedCheck_3834_; 
v_a_3825_ = lean_ctor_get(v___x_3824_, 0);
v_a_3826_ = lean_ctor_get(v___x_3824_, 1);
v_isSharedCheck_3834_ = !lean_is_exclusive(v___x_3824_);
if (v_isSharedCheck_3834_ == 0)
{
v___x_3828_ = v___x_3824_;
v_isShared_3829_ = v_isSharedCheck_3834_;
goto v_resetjp_3827_;
}
else
{
lean_inc(v_a_3826_);
lean_inc(v_a_3825_);
lean_dec(v___x_3824_);
v___x_3828_ = lean_box(0);
v_isShared_3829_ = v_isSharedCheck_3834_;
goto v_resetjp_3827_;
}
v_resetjp_3827_:
{
lean_object* v___x_3830_; lean_object* v___x_3832_; 
v___x_3830_ = l_Lean_Fmt_Layouts_parenthesizedSeq(v_a_3817_, v_a_3820_, v_a_3825_);
if (v_isShared_3829_ == 0)
{
lean_ctor_set(v___x_3828_, 0, v___x_3830_);
v___x_3832_ = v___x_3828_;
goto v_reusejp_3831_;
}
else
{
lean_object* v_reuseFailAlloc_3833_; 
v_reuseFailAlloc_3833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3833_, 0, v___x_3830_);
lean_ctor_set(v_reuseFailAlloc_3833_, 1, v_a_3826_);
v___x_3832_ = v_reuseFailAlloc_3833_;
goto v_reusejp_3831_;
}
v_reusejp_3831_:
{
return v___x_3832_;
}
}
}
else
{
lean_dec(v_a_3820_);
lean_dec(v_a_3817_);
return v___x_3824_;
}
}
else
{
lean_dec(v_a_3817_);
lean_dec(v_x_3801_);
return v___x_3819_;
}
}
else
{
lean_dec(v___x_3809_);
lean_dec(v_x_3801_);
return v___x_3816_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindParen___boxed(lean_object* v_x_3835_, lean_object* v_a_3836_, lean_object* v_a_3837_){
_start:
{
lean_object* v_res_3838_; 
v_res_3838_ = l_Lean_Fmt_fmtGrindParen(v_x_3835_, v_a_3836_, v_a_3837_);
lean_dec_ref(v_a_3836_);
return v_res_3838_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1(){
_start:
{
lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; 
v___x_3845_ = l_Lean_Fmt_fmtAttribute;
v___x_3846_ = ((lean_object*)(l_Lean_Fmt_fmtGrindParen___closed__1));
v___x_3847_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___closed__1));
v___x_3848_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindParen___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3845_, v___x_3846_, v___x_3847_, v___x_3848_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___boxed(lean_object* v_a_3851_){
_start:
{
lean_object* v_res_3852_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1();
v_res_3852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3852_, 0, _res.v0);
}
return v_res_3852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSetOption(lean_object* v_x_3862_, lean_object* v_a_3863_, lean_object* v_a_3864_){
_start:
{
lean_object* v___x_3865_; uint8_t v___x_3866_; 
v___x_3865_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSetOption___closed__1));
lean_inc(v_x_3862_);
v___x_3866_ = l_Lean_Syntax_isOfKind(v_x_3862_, v___x_3865_);
if (v___x_3866_ == 0)
{
lean_object* v___x_3867_; lean_object* v___x_3868_; 
lean_dec(v_x_3862_);
v___x_3867_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3868_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3868_, 0, v___x_3867_);
lean_ctor_set(v___x_3868_, 1, v_a_3864_);
return v___x_3868_;
}
else
{
lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; uint8_t v___x_3872_; lean_object* v___y_3874_; lean_object* v___y_3875_; lean_object* v___y_3876_; lean_object* v___y_3877_; lean_object* v___y_3878_; lean_object* v___y_3879_; lean_object* v___y_3880_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v___y_3883_; 
v___x_3869_ = lean_unsigned_to_nat(1u);
v___x_3870_ = l_Lean_Syntax_getArg(v_x_3862_, v___x_3869_);
v___x_3871_ = ((lean_object*)(l_Lean_Fmt_fmtGrindErase___closed__3));
lean_inc(v___x_3870_);
v___x_3872_ = l_Lean_Syntax_isOfKind(v___x_3870_, v___x_3871_);
if (v___x_3872_ == 0)
{
lean_object* v___x_3919_; lean_object* v___x_3920_; 
lean_dec(v___x_3870_);
lean_dec(v_x_3862_);
v___x_3919_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3920_, 0, v___x_3919_);
lean_ctor_set(v___x_3920_, 1, v_a_3864_);
return v___x_3920_;
}
else
{
lean_object* v___x_3921_; lean_object* v_setOptionTk_3922_; lean_object* v_dotTk_x3f_3924_; lean_object* v_idTail_x3f_3925_; lean_object* v___y_3926_; lean_object* v___y_3927_; lean_object* v___x_3956_; lean_object* v___x_3957_; uint8_t v___x_3958_; 
v___x_3921_ = lean_unsigned_to_nat(0u);
v_setOptionTk_3922_ = l_Lean_Syntax_getArg(v_x_3862_, v___x_3921_);
v___x_3956_ = lean_unsigned_to_nat(2u);
v___x_3957_ = l_Lean_Syntax_getArg(v_x_3862_, v___x_3956_);
v___x_3958_ = l_Lean_Syntax_isNone(v___x_3957_);
if (v___x_3958_ == 0)
{
uint8_t v___x_3959_; 
lean_inc(v___x_3957_);
v___x_3959_ = l_Lean_Syntax_matchesNull(v___x_3957_, v___x_3956_);
if (v___x_3959_ == 0)
{
lean_object* v___x_3960_; lean_object* v___x_3961_; 
lean_dec(v___x_3957_);
lean_dec(v_setOptionTk_3922_);
lean_dec(v___x_3870_);
lean_dec(v_x_3862_);
v___x_3960_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3961_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3961_, 0, v___x_3960_);
lean_ctor_set(v___x_3961_, 1, v_a_3864_);
return v___x_3961_;
}
else
{
lean_object* v_idTail_x3f_3962_; uint8_t v___x_3963_; 
v_idTail_x3f_3962_ = l_Lean_Syntax_getArg(v___x_3957_, v___x_3869_);
lean_inc(v_idTail_x3f_3962_);
v___x_3963_ = l_Lean_Syntax_isOfKind(v_idTail_x3f_3962_, v___x_3871_);
if (v___x_3963_ == 0)
{
lean_object* v___x_3964_; lean_object* v___x_3965_; 
lean_dec(v_idTail_x3f_3962_);
lean_dec(v___x_3957_);
lean_dec(v_setOptionTk_3922_);
lean_dec(v___x_3870_);
lean_dec(v_x_3862_);
v___x_3964_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3965_, 0, v___x_3964_);
lean_ctor_set(v___x_3965_, 1, v_a_3864_);
return v___x_3965_;
}
else
{
lean_object* v_dotTk_x3f_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; 
v_dotTk_x3f_3966_ = l_Lean_Syntax_getArg(v___x_3957_, v___x_3921_);
lean_dec(v___x_3957_);
v___x_3967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3967_, 0, v_dotTk_x3f_3966_);
v___x_3968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3968_, 0, v_idTail_x3f_3962_);
v_dotTk_x3f_3924_ = v___x_3967_;
v_idTail_x3f_3925_ = v___x_3968_;
v___y_3926_ = v_a_3863_;
v___y_3927_ = v_a_3864_;
goto v___jp_3923_;
}
}
}
else
{
lean_object* v___x_3969_; 
lean_dec(v___x_3957_);
v___x_3969_ = lean_box(0);
v_dotTk_x3f_3924_ = v___x_3969_;
v_idTail_x3f_3925_ = v___x_3969_;
v___y_3926_ = v_a_3863_;
v___y_3927_ = v_a_3864_;
goto v___jp_3923_;
}
v___jp_3923_:
{
lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; uint8_t v___x_3931_; 
v___x_3928_ = lean_unsigned_to_nat(5u);
v___x_3929_ = l_Lean_Syntax_getArg(v_x_3862_, v___x_3928_);
v___x_3930_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_3929_);
v___x_3931_ = l_Lean_Syntax_isOfKind(v___x_3929_, v___x_3930_);
if (v___x_3931_ == 0)
{
lean_object* v___x_3932_; lean_object* v___x_3933_; 
lean_dec(v___x_3929_);
lean_dec(v_idTail_x3f_3925_);
lean_dec(v_dotTk_x3f_3924_);
lean_dec(v_setOptionTk_3922_);
lean_dec(v___x_3870_);
lean_dec(v_x_3862_);
v___x_3932_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3933_, 0, v___x_3932_);
lean_ctor_set(v___x_3933_, 1, v___y_3927_);
return v___x_3933_;
}
else
{
lean_object* v___x_3934_; 
v___x_3934_ = l_Lean_Fmt_fmt(v_setOptionTk_3922_, v___y_3926_, v___y_3927_);
if (lean_ptr_tag(v___x_3934_) == 0)
{
lean_object* v_a_3935_; lean_object* v_a_3936_; lean_object* v___x_3937_; 
v_a_3935_ = lean_ctor_get(v___x_3934_, 0);
lean_inc(v_a_3935_);
v_a_3936_ = lean_ctor_get(v___x_3934_, 1);
lean_inc(v_a_3936_);
lean_dec_ref_known(v___x_3934_, 2);
v___x_3937_ = l_Lean_Fmt_fmt(v___x_3870_, v___y_3926_, v_a_3936_);
if (lean_ptr_tag(v___x_3937_) == 0)
{
lean_object* v_a_3938_; lean_object* v_a_3939_; lean_object* v___x_3940_; 
v_a_3938_ = lean_ctor_get(v___x_3937_, 0);
lean_inc(v_a_3938_);
v_a_3939_ = lean_ctor_get(v___x_3937_, 1);
lean_inc(v_a_3939_);
lean_dec_ref_known(v___x_3937_, 2);
v___x_3940_ = l_Lean_Fmt_fmt_x3f(v_dotTk_x3f_3924_, v___y_3926_, v_a_3939_);
if (lean_ptr_tag(v___x_3940_) == 0)
{
lean_object* v_a_3941_; lean_object* v_a_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v_inTk_3946_; 
v_a_3941_ = lean_ctor_get(v___x_3940_, 0);
lean_inc(v_a_3941_);
v_a_3942_ = lean_ctor_get(v___x_3940_, 1);
lean_inc(v_a_3942_);
lean_dec_ref_known(v___x_3940_, 2);
v___x_3943_ = lean_unsigned_to_nat(3u);
v___x_3944_ = l_Lean_Syntax_getArg(v_x_3862_, v___x_3943_);
v___x_3945_ = lean_unsigned_to_nat(4u);
v_inTk_3946_ = l_Lean_Syntax_getArg(v_x_3862_, v___x_3945_);
lean_dec(v_x_3862_);
if (!lean_is_scalar(v_idTail_x3f_3925_))
{
lean_object* v_val_3948_; lean_object* v___x_3950_; uint8_t v_isShared_3951_; uint8_t v_isSharedCheck_3955_; 
v_val_3948_ = lean_ctor_get(v_idTail_x3f_3925_, 0);
v_isSharedCheck_3955_ = !lean_is_exclusive(v_idTail_x3f_3925_);
if (v_isSharedCheck_3955_ == 0)
{
v___x_3950_ = v_idTail_x3f_3925_;
v_isShared_3951_ = v_isSharedCheck_3955_;
goto v_resetjp_3949_;
}
else
{
lean_inc(v_val_3948_);
lean_dec(v_idTail_x3f_3925_);
v___x_3950_ = lean_box(0);
v_isShared_3951_ = v_isSharedCheck_3955_;
goto v_resetjp_3949_;
}
v_resetjp_3949_:
{
lean_object* v___x_3953_; 
if (v_isShared_3951_ == 0)
{
v___x_3953_ = v___x_3950_;
goto v_reusejp_3952_;
}
else
{
lean_object* v_reuseFailAlloc_3954_; 
v_reuseFailAlloc_3954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3954_, 0, v_val_3948_);
v___x_3953_ = v_reuseFailAlloc_3954_;
goto v_reusejp_3952_;
}
v_reusejp_3952_:
{
v___y_3874_ = v___x_3943_;
v___y_3875_ = v___x_3944_;
v___y_3876_ = v_a_3938_;
v___y_3877_ = v___y_3926_;
v___y_3878_ = v_a_3941_;
v___y_3879_ = v_a_3942_;
v___y_3880_ = v_a_3935_;
v___y_3881_ = v___x_3929_;
v___y_3882_ = v_inTk_3946_;
v___y_3883_ = v___x_3953_;
goto v___jp_3873_;
}
}
}
else
{
lean_object* v___x_3947_; 
v___x_3947_ = lean_box(0);
v___y_3874_ = v___x_3943_;
v___y_3875_ = v___x_3944_;
v___y_3876_ = v_a_3938_;
v___y_3877_ = v___y_3926_;
v___y_3878_ = v_a_3941_;
v___y_3879_ = v_a_3942_;
v___y_3880_ = v_a_3935_;
v___y_3881_ = v___x_3929_;
v___y_3882_ = v_inTk_3946_;
v___y_3883_ = v___x_3947_;
goto v___jp_3873_;
}
}
else
{
lean_dec(v_a_3938_);
lean_dec(v_a_3935_);
lean_dec(v___x_3929_);
lean_dec(v_idTail_x3f_3925_);
lean_dec(v_x_3862_);
return v___x_3940_;
}
}
else
{
lean_dec(v_a_3935_);
lean_dec(v___x_3929_);
lean_dec(v_idTail_x3f_3925_);
lean_dec(v_dotTk_x3f_3924_);
lean_dec(v_x_3862_);
return v___x_3937_;
}
}
else
{
lean_dec(v___x_3929_);
lean_dec(v_idTail_x3f_3925_);
lean_dec(v_dotTk_x3f_3924_);
lean_dec(v___x_3870_);
lean_dec(v_x_3862_);
return v___x_3934_;
}
}
}
}
v___jp_3873_:
{
lean_object* v___x_3884_; 
v___x_3884_ = l_Lean_Fmt_fmt_x3f(v___y_3883_, v___y_3877_, v___y_3879_);
if (lean_ptr_tag(v___x_3884_) == 0)
{
lean_object* v_a_3885_; lean_object* v_a_3886_; lean_object* v___x_3887_; 
v_a_3885_ = lean_ctor_get(v___x_3884_, 0);
lean_inc(v_a_3885_);
v_a_3886_ = lean_ctor_get(v___x_3884_, 1);
lean_inc(v_a_3886_);
lean_dec_ref_known(v___x_3884_, 2);
v___x_3887_ = l_Lean_Fmt_fmt(v___y_3875_, v___y_3877_, v_a_3886_);
if (lean_ptr_tag(v___x_3887_) == 0)
{
lean_object* v_a_3888_; lean_object* v_a_3889_; lean_object* v___x_3890_; 
v_a_3888_ = lean_ctor_get(v___x_3887_, 0);
lean_inc(v_a_3888_);
v_a_3889_ = lean_ctor_get(v___x_3887_, 1);
lean_inc(v_a_3889_);
lean_dec_ref_known(v___x_3887_, 2);
v___x_3890_ = l_Lean_Fmt_fmt(v___y_3882_, v___y_3877_, v_a_3889_);
if (lean_ptr_tag(v___x_3890_) == 0)
{
lean_object* v_a_3891_; lean_object* v_a_3892_; lean_object* v___x_3893_; 
v_a_3891_ = lean_ctor_get(v___x_3890_, 0);
lean_inc(v_a_3891_);
v_a_3892_ = lean_ctor_get(v___x_3890_, 1);
lean_inc(v_a_3892_);
lean_dec_ref_known(v___x_3890_, 2);
v___x_3893_ = l_Lean_Fmt_fmt(v___y_3881_, v___y_3877_, v_a_3892_);
if (lean_ptr_tag(v___x_3893_) == 0)
{
lean_object* v_a_3894_; lean_object* v_a_3895_; lean_object* v___x_3897_; uint8_t v_isShared_3898_; uint8_t v_isSharedCheck_3918_; 
v_a_3894_ = lean_ctor_get(v___x_3893_, 0);
v_a_3895_ = lean_ctor_get(v___x_3893_, 1);
v_isSharedCheck_3918_ = !lean_is_exclusive(v___x_3893_);
if (v_isSharedCheck_3918_ == 0)
{
v___x_3897_ = v___x_3893_;
v_isShared_3898_ = v_isSharedCheck_3918_;
goto v_resetjp_3896_;
}
else
{
lean_inc(v_a_3895_);
lean_inc(v_a_3894_);
lean_dec(v___x_3893_);
v___x_3897_ = lean_box(0);
v_isShared_3898_ = v_isSharedCheck_3918_;
goto v_resetjp_3896_;
}
v_resetjp_3896_:
{
lean_object* v___x_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; uint8_t v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3916_; 
v___x_3899_ = lean_mk_empty_array_with_capacity(v___y_3874_);
lean_inc_ref(v___x_3899_);
v___x_3900_ = lean_array_push(v___x_3899_, v___y_3876_);
v___x_3901_ = lean_array_push(v___x_3900_, v___y_3878_);
v___x_3902_ = lean_array_push(v___x_3901_, v_a_3885_);
v___x_3903_ = l_Lean_Fmt_Layouts_atomic(v___x_3902_);
lean_dec_ref(v___x_3902_);
v___x_3904_ = lean_array_push(v___x_3899_, v___y_3880_);
v___x_3905_ = lean_array_push(v___x_3904_, v___x_3903_);
v___x_3906_ = lean_array_push(v___x_3905_, v_a_3888_);
v___x_3907_ = 0;
v___x_3908_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3908_, 0, v___x_3872_);
lean_ctor_set_uint8(v___x_3908_, 1, v___x_3907_);
lean_ctor_set_uint8(v___x_3908_, 2, v___x_3907_);
lean_ctor_set_uint8(v___x_3908_, 3, v___x_3907_);
v___x_3909_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3906_, v___x_3908_);
v___x_3910_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3910_, 0, v___x_3907_);
lean_ctor_set_uint8(v___x_3910_, 1, v___x_3872_);
lean_inc(v_a_3894_);
lean_inc(v_a_3891_);
lean_inc_ref(v___x_3909_);
v___x_3911_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_3909_, v_a_3891_, v_a_3894_, v___x_3910_);
v___x_3912_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSetOption___closed__2));
v___x_3913_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_3909_, v_a_3891_, v_a_3894_, v___x_3912_);
v___x_3914_ = l_Lean_Fmt_TaggedDoc_pseudoDedented(v___x_3911_, v___x_3913_);
if (v_isShared_3898_ == 0)
{
lean_ctor_set(v___x_3897_, 0, v___x_3914_);
v___x_3916_ = v___x_3897_;
goto v_reusejp_3915_;
}
else
{
lean_object* v_reuseFailAlloc_3917_; 
v_reuseFailAlloc_3917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3917_, 0, v___x_3914_);
lean_ctor_set(v_reuseFailAlloc_3917_, 1, v_a_3895_);
v___x_3916_ = v_reuseFailAlloc_3917_;
goto v_reusejp_3915_;
}
v_reusejp_3915_:
{
return v___x_3916_;
}
}
}
else
{
lean_dec(v_a_3891_);
lean_dec(v_a_3888_);
lean_dec(v_a_3885_);
lean_dec_ref(v___y_3880_);
lean_dec_ref(v___y_3878_);
lean_dec_ref(v___y_3876_);
return v___x_3893_;
}
}
else
{
lean_dec(v_a_3888_);
lean_dec(v_a_3885_);
lean_dec(v___y_3881_);
lean_dec_ref(v___y_3880_);
lean_dec_ref(v___y_3878_);
lean_dec_ref(v___y_3876_);
return v___x_3890_;
}
}
else
{
lean_dec(v_a_3885_);
lean_dec(v___y_3882_);
lean_dec(v___y_3881_);
lean_dec_ref(v___y_3880_);
lean_dec_ref(v___y_3878_);
lean_dec_ref(v___y_3876_);
return v___x_3887_;
}
}
else
{
lean_dec(v___y_3882_);
lean_dec(v___y_3881_);
lean_dec_ref(v___y_3880_);
lean_dec_ref(v___y_3878_);
lean_dec_ref(v___y_3876_);
lean_dec(v___y_3875_);
return v___x_3884_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSetOption___boxed(lean_object* v_x_3970_, lean_object* v_a_3971_, lean_object* v_a_3972_){
_start:
{
lean_object* v_res_3973_; 
v_res_3973_ = l_Lean_Fmt_fmtGrindSetOption(v_x_3970_, v_a_3971_, v_a_3972_);
lean_dec_ref(v_a_3971_);
return v_res_3973_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1(){
_start:
{
lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; 
v___x_3980_ = l_Lean_Fmt_fmtAttribute;
v___x_3981_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSetOption___closed__1));
v___x_3982_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___closed__1));
v___x_3983_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSetOption___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3980_, v___x_3981_, v___x_3982_, v___x_3983_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___boxed(lean_object* v_a_3986_){
_start:
{
lean_object* v_res_3987_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1();
v_res_3987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3987_, 0, _res.v0);
}
return v_res_3987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSetConfig(lean_object* v_x_3995_, lean_object* v_a_3996_, lean_object* v_a_3997_){
_start:
{
lean_object* v___x_3998_; uint8_t v___x_3999_; 
v___x_3998_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSetConfig___closed__1));
lean_inc(v_x_3995_);
v___x_3999_ = l_Lean_Syntax_isOfKind(v_x_3995_, v___x_3998_);
if (v___x_3999_ == 0)
{
lean_object* v___x_4000_; lean_object* v___x_4001_; 
lean_dec(v_x_3995_);
v___x_4000_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4001_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4001_, 0, v___x_4000_);
lean_ctor_set(v___x_4001_, 1, v_a_3997_);
return v___x_4001_;
}
else
{
lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; uint8_t v___x_4005_; 
v___x_4002_ = lean_unsigned_to_nat(3u);
v___x_4003_ = l_Lean_Syntax_getArg(v_x_3995_, v___x_4002_);
v___x_4004_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSeq___closed__1));
lean_inc(v___x_4003_);
v___x_4005_ = l_Lean_Syntax_isOfKind(v___x_4003_, v___x_4004_);
if (v___x_4005_ == 0)
{
lean_object* v___x_4006_; lean_object* v___x_4007_; 
lean_dec(v___x_4003_);
lean_dec(v_x_3995_);
v___x_4006_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4007_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4007_, 0, v___x_4006_);
lean_ctor_set(v___x_4007_, 1, v_a_3997_);
return v___x_4007_;
}
else
{
lean_object* v___x_4008_; lean_object* v_setConfigTk_4009_; lean_object* v___x_4010_; 
v___x_4008_ = lean_unsigned_to_nat(0u);
v_setConfigTk_4009_ = l_Lean_Syntax_getArg(v_x_3995_, v___x_4008_);
v___x_4010_ = l_Lean_Fmt_fmt(v_setConfigTk_4009_, v_a_3996_, v_a_3997_);
if (lean_ptr_tag(v___x_4010_) == 0)
{
lean_object* v_a_4011_; lean_object* v_a_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v_cfgItems_4015_; lean_object* v___x_4016_; 
v_a_4011_ = lean_ctor_get(v___x_4010_, 0);
lean_inc(v_a_4011_);
v_a_4012_ = lean_ctor_get(v___x_4010_, 1);
lean_inc(v_a_4012_);
lean_dec_ref_known(v___x_4010_, 2);
v___x_4013_ = lean_unsigned_to_nat(1u);
v___x_4014_ = l_Lean_Syntax_getArg(v_x_3995_, v___x_4013_);
v_cfgItems_4015_ = l_Lean_Syntax_getArgs(v___x_4014_);
lean_dec(v___x_4014_);
v___x_4016_ = l_Lean_Fmt_fmtArray___redArg(v_cfgItems_4015_, v_a_3996_, v_a_4012_);
if (lean_ptr_tag(v___x_4016_) == 0)
{
lean_object* v_a_4017_; lean_object* v_a_4018_; lean_object* v___x_4019_; lean_object* v_inTk_4020_; uint8_t v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; 
v_a_4017_ = lean_ctor_get(v___x_4016_, 0);
lean_inc(v_a_4017_);
v_a_4018_ = lean_ctor_get(v___x_4016_, 1);
lean_inc(v_a_4018_);
lean_dec_ref_known(v___x_4016_, 2);
v___x_4019_ = lean_unsigned_to_nat(2u);
v_inTk_4020_ = l_Lean_Syntax_getArg(v_x_3995_, v___x_4019_);
lean_dec(v_x_3995_);
v___x_4021_ = 0;
v___x_4022_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4022_, 0, v___x_4005_);
lean_ctor_set_uint8(v___x_4022_, 1, v___x_4021_);
lean_ctor_set_uint8(v___x_4022_, 2, v___x_4021_);
lean_ctor_set_uint8(v___x_4022_, 3, v___x_4021_);
v___x_4023_ = l_Lean_Fmt_fmt(v_inTk_4020_, v_a_3996_, v_a_4018_);
if (lean_ptr_tag(v___x_4023_) == 0)
{
lean_object* v_a_4024_; lean_object* v_a_4025_; lean_object* v___x_4026_; 
v_a_4024_ = lean_ctor_get(v___x_4023_, 0);
lean_inc(v_a_4024_);
v_a_4025_ = lean_ctor_get(v___x_4023_, 1);
lean_inc(v_a_4025_);
lean_dec_ref_known(v___x_4023_, 2);
v___x_4026_ = l_Lean_Fmt_fmt(v___x_4003_, v_a_3996_, v_a_4025_);
if (lean_ptr_tag(v___x_4026_) == 0)
{
lean_object* v_a_4027_; lean_object* v_a_4028_; lean_object* v___x_4030_; uint8_t v_isShared_4031_; uint8_t v_isSharedCheck_4044_; 
v_a_4027_ = lean_ctor_get(v___x_4026_, 0);
v_a_4028_ = lean_ctor_get(v___x_4026_, 1);
v_isSharedCheck_4044_ = !lean_is_exclusive(v___x_4026_);
if (v_isSharedCheck_4044_ == 0)
{
v___x_4030_ = v___x_4026_;
v_isShared_4031_ = v_isSharedCheck_4044_;
goto v_resetjp_4029_;
}
else
{
lean_inc(v_a_4028_);
lean_inc(v_a_4027_);
lean_dec(v___x_4026_);
v___x_4030_ = lean_box(0);
v_isShared_4031_ = v_isSharedCheck_4044_;
goto v_resetjp_4029_;
}
v_resetjp_4029_:
{
lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4042_; 
v___x_4032_ = lean_mk_empty_array_with_capacity(v___x_4013_);
v___x_4033_ = lean_array_push(v___x_4032_, v_a_4011_);
v___x_4034_ = l_Array_append___redArg(v___x_4033_, v_a_4017_);
lean_dec(v_a_4017_);
v___x_4035_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4034_, v___x_4022_);
v___x_4036_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_4036_, 0, v___x_4021_);
lean_ctor_set_uint8(v___x_4036_, 1, v___x_4005_);
lean_inc(v_a_4027_);
lean_inc(v_a_4024_);
lean_inc_ref(v___x_4035_);
v___x_4037_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_4035_, v_a_4024_, v_a_4027_, v___x_4036_);
v___x_4038_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSetOption___closed__2));
v___x_4039_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_4035_, v_a_4024_, v_a_4027_, v___x_4038_);
v___x_4040_ = l_Lean_Fmt_TaggedDoc_pseudoDedented(v___x_4037_, v___x_4039_);
if (v_isShared_4031_ == 0)
{
lean_ctor_set(v___x_4030_, 0, v___x_4040_);
v___x_4042_ = v___x_4030_;
goto v_reusejp_4041_;
}
else
{
lean_object* v_reuseFailAlloc_4043_; 
v_reuseFailAlloc_4043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4043_, 0, v___x_4040_);
lean_ctor_set(v_reuseFailAlloc_4043_, 1, v_a_4028_);
v___x_4042_ = v_reuseFailAlloc_4043_;
goto v_reusejp_4041_;
}
v_reusejp_4041_:
{
return v___x_4042_;
}
}
}
else
{
lean_dec(v_a_4024_);
lean_dec_ref_known(v___x_4022_, 0);
lean_dec(v_a_4017_);
lean_dec(v_a_4011_);
return v___x_4026_;
}
}
else
{
lean_dec_ref_known(v___x_4022_, 0);
lean_dec(v_a_4017_);
lean_dec(v_a_4011_);
lean_dec(v___x_4003_);
return v___x_4023_;
}
}
else
{
lean_object* v_a_4045_; lean_object* v_a_4046_; lean_object* v___x_4048_; uint8_t v_isShared_4049_; uint8_t v_isSharedCheck_4053_; 
lean_dec(v_a_4011_);
lean_dec(v___x_4003_);
lean_dec(v_x_3995_);
v_a_4045_ = lean_ctor_get(v___x_4016_, 0);
v_a_4046_ = lean_ctor_get(v___x_4016_, 1);
v_isSharedCheck_4053_ = !lean_is_exclusive(v___x_4016_);
if (v_isSharedCheck_4053_ == 0)
{
v___x_4048_ = v___x_4016_;
v_isShared_4049_ = v_isSharedCheck_4053_;
goto v_resetjp_4047_;
}
else
{
lean_inc(v_a_4046_);
lean_inc(v_a_4045_);
lean_dec(v___x_4016_);
v___x_4048_ = lean_box(0);
v_isShared_4049_ = v_isSharedCheck_4053_;
goto v_resetjp_4047_;
}
v_resetjp_4047_:
{
lean_object* v___x_4051_; 
if (v_isShared_4049_ == 0)
{
v___x_4051_ = v___x_4048_;
goto v_reusejp_4050_;
}
else
{
lean_object* v_reuseFailAlloc_4052_; 
v_reuseFailAlloc_4052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4052_, 0, v_a_4045_);
lean_ctor_set(v_reuseFailAlloc_4052_, 1, v_a_4046_);
v___x_4051_ = v_reuseFailAlloc_4052_;
goto v_reusejp_4050_;
}
v_reusejp_4050_:
{
return v___x_4051_;
}
}
}
}
else
{
lean_dec(v___x_4003_);
lean_dec(v_x_3995_);
return v___x_4010_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSetConfig___boxed(lean_object* v_x_4054_, lean_object* v_a_4055_, lean_object* v_a_4056_){
_start:
{
lean_object* v_res_4057_; 
v_res_4057_ = l_Lean_Fmt_fmtGrindSetConfig(v_x_4054_, v_a_4055_, v_a_4056_);
lean_dec_ref(v_a_4055_);
return v_res_4057_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1(){
_start:
{
lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; 
v___x_4064_ = l_Lean_Fmt_fmtAttribute;
v___x_4065_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSetConfig___closed__1));
v___x_4066_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___closed__1));
v___x_4067_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSetConfig___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4064_, v___x_4065_, v___x_4066_, v___x_4067_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___boxed(lean_object* v_a_4070_){
_start:
{
lean_object* v_res_4071_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1();
v_res_4071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4071_, 0, _res.v0);
}
return v_res_4071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntro(lean_object* v_x_4079_, lean_object* v_a_4080_, lean_object* v_a_4081_){
_start:
{
lean_object* v___x_4082_; uint8_t v___x_4083_; lean_object* v___y_4085_; lean_object* v___y_4086_; lean_object* v___y_4087_; lean_object* v___y_4088_; lean_object* v___y_4089_; lean_object* v___y_4090_; lean_object* v___y_4091_; lean_object* v___y_4092_; lean_object* v___y_4093_; lean_object* v___y_4094_; 
v___x_4082_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSymIntro___closed__1));
lean_inc(v_x_4079_);
v___x_4083_ = l_Lean_Syntax_isOfKind(v_x_4079_, v___x_4082_);
if (v___x_4083_ == 0)
{
lean_object* v___x_4128_; lean_object* v___x_4129_; 
lean_dec(v_x_4079_);
v___x_4128_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4129_, 0, v___x_4128_);
lean_ctor_set(v___x_4129_, 1, v_a_4081_);
return v___x_4129_;
}
else
{
lean_object* v___x_4130_; lean_object* v_introTk_4131_; lean_object* v_lbTk_x3f_4133_; lean_object* v_intTk_x3f_4134_; lean_object* v_ceqTk_x3f_4135_; lean_object* v_bVal_x3f_4136_; lean_object* v_rbTk_x3f_4137_; lean_object* v___y_4138_; lean_object* v___y_4139_; lean_object* v___x_4156_; lean_object* v___x_4157_; uint8_t v___x_4158_; 
v___x_4130_ = lean_unsigned_to_nat(0u);
v_introTk_4131_ = l_Lean_Syntax_getArg(v_x_4079_, v___x_4130_);
v___x_4156_ = lean_unsigned_to_nat(1u);
v___x_4157_ = l_Lean_Syntax_getArg(v_x_4079_, v___x_4156_);
v___x_4158_ = l_Lean_Syntax_isNone(v___x_4157_);
if (v___x_4158_ == 0)
{
lean_object* v___x_4159_; uint8_t v___x_4160_; 
v___x_4159_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_4157_);
v___x_4160_ = l_Lean_Syntax_matchesNull(v___x_4157_, v___x_4159_);
if (v___x_4160_ == 0)
{
lean_object* v___x_4161_; lean_object* v___x_4162_; 
lean_dec(v___x_4157_);
lean_dec(v_introTk_4131_);
lean_dec(v_x_4079_);
v___x_4161_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4162_, 0, v___x_4161_);
lean_ctor_set(v___x_4162_, 1, v_a_4081_);
return v___x_4162_;
}
else
{
lean_object* v_lbTk_x3f_4163_; lean_object* v_intTk_x3f_4164_; lean_object* v___x_4165_; lean_object* v_ceqTk_x3f_4166_; lean_object* v___x_4167_; lean_object* v_bVal_x3f_4168_; lean_object* v___x_4169_; lean_object* v_rbTk_x3f_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; 
v_lbTk_x3f_4163_ = l_Lean_Syntax_getArg(v___x_4157_, v___x_4130_);
v_intTk_x3f_4164_ = l_Lean_Syntax_getArg(v___x_4157_, v___x_4156_);
v___x_4165_ = lean_unsigned_to_nat(2u);
v_ceqTk_x3f_4166_ = l_Lean_Syntax_getArg(v___x_4157_, v___x_4165_);
v___x_4167_ = lean_unsigned_to_nat(3u);
v_bVal_x3f_4168_ = l_Lean_Syntax_getArg(v___x_4157_, v___x_4167_);
v___x_4169_ = lean_unsigned_to_nat(4u);
v_rbTk_x3f_4170_ = l_Lean_Syntax_getArg(v___x_4157_, v___x_4169_);
lean_dec(v___x_4157_);
v___x_4171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4171_, 0, v_lbTk_x3f_4163_);
v___x_4172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4172_, 0, v_intTk_x3f_4164_);
v___x_4173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4173_, 0, v_ceqTk_x3f_4166_);
v___x_4174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4174_, 0, v_bVal_x3f_4168_);
v___x_4175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4175_, 0, v_rbTk_x3f_4170_);
v_lbTk_x3f_4133_ = v___x_4171_;
v_intTk_x3f_4134_ = v___x_4172_;
v_ceqTk_x3f_4135_ = v___x_4173_;
v_bVal_x3f_4136_ = v___x_4174_;
v_rbTk_x3f_4137_ = v___x_4175_;
v___y_4138_ = v_a_4080_;
v___y_4139_ = v_a_4081_;
goto v___jp_4132_;
}
}
else
{
lean_object* v___x_4176_; 
lean_dec(v___x_4157_);
v___x_4176_ = lean_box(0);
v_lbTk_x3f_4133_ = v___x_4176_;
v_intTk_x3f_4134_ = v___x_4176_;
v_ceqTk_x3f_4135_ = v___x_4176_;
v_bVal_x3f_4136_ = v___x_4176_;
v_rbTk_x3f_4137_ = v___x_4176_;
v___y_4138_ = v_a_4080_;
v___y_4139_ = v_a_4081_;
goto v___jp_4132_;
}
v___jp_4132_:
{
lean_object* v___x_4140_; 
v___x_4140_ = l_Lean_Fmt_fmt(v_introTk_4131_, v___y_4138_, v___y_4139_);
if (lean_ptr_tag(v___x_4140_) == 0)
{
lean_object* v_a_4141_; lean_object* v_a_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v_ids_4145_; 
v_a_4141_ = lean_ctor_get(v___x_4140_, 0);
lean_inc(v_a_4141_);
v_a_4142_ = lean_ctor_get(v___x_4140_, 1);
lean_inc(v_a_4142_);
lean_dec_ref_known(v___x_4140_, 2);
v___x_4143_ = lean_unsigned_to_nat(2u);
v___x_4144_ = l_Lean_Syntax_getArg(v_x_4079_, v___x_4143_);
lean_dec(v_x_4079_);
v_ids_4145_ = l_Lean_Syntax_getArgs(v___x_4144_);
lean_dec(v___x_4144_);
if (!lean_is_scalar(v_bVal_x3f_4136_))
{
lean_object* v_val_4147_; lean_object* v___x_4149_; uint8_t v_isShared_4150_; uint8_t v_isSharedCheck_4155_; 
v_val_4147_ = lean_ctor_get(v_bVal_x3f_4136_, 0);
v_isSharedCheck_4155_ = !lean_is_exclusive(v_bVal_x3f_4136_);
if (v_isSharedCheck_4155_ == 0)
{
v___x_4149_ = v_bVal_x3f_4136_;
v_isShared_4150_ = v_isSharedCheck_4155_;
goto v_resetjp_4148_;
}
else
{
lean_inc(v_val_4147_);
lean_dec(v_bVal_x3f_4136_);
v___x_4149_ = lean_box(0);
v_isShared_4150_ = v_isSharedCheck_4155_;
goto v_resetjp_4148_;
}
v_resetjp_4148_:
{
lean_object* v___x_4151_; lean_object* v___x_4153_; 
v___x_4151_ = l_Lean_Syntax_getArg(v_val_4147_, v___x_4130_);
lean_dec(v_val_4147_);
if (v_isShared_4150_ == 0)
{
lean_ctor_set(v___x_4149_, 0, v___x_4151_);
v___x_4153_ = v___x_4149_;
goto v_reusejp_4152_;
}
else
{
lean_object* v_reuseFailAlloc_4154_; 
v_reuseFailAlloc_4154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4154_, 0, v___x_4151_);
v___x_4153_ = v_reuseFailAlloc_4154_;
goto v_reusejp_4152_;
}
v_reusejp_4152_:
{
v___y_4085_ = v_a_4142_;
v___y_4086_ = v_lbTk_x3f_4133_;
v___y_4087_ = v_rbTk_x3f_4137_;
v___y_4088_ = v_ceqTk_x3f_4135_;
v___y_4089_ = v_intTk_x3f_4134_;
v___y_4090_ = v___y_4138_;
v___y_4091_ = v_a_4141_;
v___y_4092_ = v___x_4143_;
v___y_4093_ = v_ids_4145_;
v___y_4094_ = v___x_4153_;
goto v___jp_4084_;
}
}
}
else
{
lean_object* v___x_4146_; 
v___x_4146_ = lean_box(0);
v___y_4085_ = v_a_4142_;
v___y_4086_ = v_lbTk_x3f_4133_;
v___y_4087_ = v_rbTk_x3f_4137_;
v___y_4088_ = v_ceqTk_x3f_4135_;
v___y_4089_ = v_intTk_x3f_4134_;
v___y_4090_ = v___y_4138_;
v___y_4091_ = v_a_4141_;
v___y_4092_ = v___x_4143_;
v___y_4093_ = v_ids_4145_;
v___y_4094_ = v___x_4146_;
goto v___jp_4084_;
}
}
else
{
lean_dec(v_rbTk_x3f_4137_);
lean_dec(v_bVal_x3f_4136_);
lean_dec(v_ceqTk_x3f_4135_);
lean_dec(v_intTk_x3f_4134_);
lean_dec(v_lbTk_x3f_4133_);
lean_dec(v_x_4079_);
return v___x_4140_;
}
}
}
v___jp_4084_:
{
lean_object* v___x_4095_; 
v___x_4095_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_4086_, v___y_4089_, v___y_4088_, v___y_4094_, v___y_4087_, v___y_4090_, v___y_4085_);
if (lean_ptr_tag(v___x_4095_) == 0)
{
lean_object* v_a_4096_; lean_object* v_a_4097_; uint8_t v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; 
v_a_4096_ = lean_ctor_get(v___x_4095_, 0);
lean_inc(v_a_4096_);
v_a_4097_ = lean_ctor_get(v___x_4095_, 1);
lean_inc(v_a_4097_);
lean_dec_ref_known(v___x_4095_, 2);
v___x_4098_ = 0;
v___x_4099_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4099_, 0, v___x_4083_);
lean_ctor_set_uint8(v___x_4099_, 1, v___x_4098_);
lean_ctor_set_uint8(v___x_4099_, 2, v___x_4098_);
lean_ctor_set_uint8(v___x_4099_, 3, v___x_4098_);
v___x_4100_ = l_Lean_Fmt_fmtArray___redArg(v___y_4093_, v___y_4090_, v_a_4097_);
if (lean_ptr_tag(v___x_4100_) == 0)
{
lean_object* v_a_4101_; lean_object* v_a_4102_; lean_object* v___x_4104_; uint8_t v_isShared_4105_; uint8_t v_isSharedCheck_4118_; 
v_a_4101_ = lean_ctor_get(v___x_4100_, 0);
v_a_4102_ = lean_ctor_get(v___x_4100_, 1);
v_isSharedCheck_4118_ = !lean_is_exclusive(v___x_4100_);
if (v_isSharedCheck_4118_ == 0)
{
v___x_4104_ = v___x_4100_;
v_isShared_4105_ = v_isSharedCheck_4118_;
goto v_resetjp_4103_;
}
else
{
lean_inc(v_a_4102_);
lean_inc(v_a_4101_);
lean_dec(v___x_4100_);
v___x_4104_ = lean_box(0);
v_isShared_4105_ = v_isSharedCheck_4118_;
goto v_resetjp_4103_;
}
v_resetjp_4103_:
{
lean_object* v___x_4106_; lean_object* v___x_4107_; lean_object* v___x_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4116_; 
v___x_4106_ = lean_mk_empty_array_with_capacity(v___y_4092_);
v___x_4107_ = lean_array_push(v___x_4106_, v___y_4091_);
v___x_4108_ = lean_array_push(v___x_4107_, v_a_4096_);
lean_inc_ref(v___x_4099_);
v___x_4109_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4108_, v___x_4099_);
v___x_4110_ = lean_unsigned_to_nat(1u);
v___x_4111_ = lean_mk_empty_array_with_capacity(v___x_4110_);
v___x_4112_ = lean_array_push(v___x_4111_, v___x_4109_);
v___x_4113_ = l_Array_append___redArg(v___x_4112_, v_a_4101_);
lean_dec(v_a_4101_);
v___x_4114_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4113_, v___x_4099_);
if (v_isShared_4105_ == 0)
{
lean_ctor_set(v___x_4104_, 0, v___x_4114_);
v___x_4116_ = v___x_4104_;
goto v_reusejp_4115_;
}
else
{
lean_object* v_reuseFailAlloc_4117_; 
v_reuseFailAlloc_4117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4117_, 0, v___x_4114_);
lean_ctor_set(v_reuseFailAlloc_4117_, 1, v_a_4102_);
v___x_4116_ = v_reuseFailAlloc_4117_;
goto v_reusejp_4115_;
}
v_reusejp_4115_:
{
return v___x_4116_;
}
}
}
else
{
lean_object* v_a_4119_; lean_object* v_a_4120_; lean_object* v___x_4122_; uint8_t v_isShared_4123_; uint8_t v_isSharedCheck_4127_; 
lean_dec_ref_known(v___x_4099_, 0);
lean_dec(v_a_4096_);
lean_dec_ref(v___y_4091_);
v_a_4119_ = lean_ctor_get(v___x_4100_, 0);
v_a_4120_ = lean_ctor_get(v___x_4100_, 1);
v_isSharedCheck_4127_ = !lean_is_exclusive(v___x_4100_);
if (v_isSharedCheck_4127_ == 0)
{
v___x_4122_ = v___x_4100_;
v_isShared_4123_ = v_isSharedCheck_4127_;
goto v_resetjp_4121_;
}
else
{
lean_inc(v_a_4120_);
lean_inc(v_a_4119_);
lean_dec(v___x_4100_);
v___x_4122_ = lean_box(0);
v_isShared_4123_ = v_isSharedCheck_4127_;
goto v_resetjp_4121_;
}
v_resetjp_4121_:
{
lean_object* v___x_4125_; 
if (v_isShared_4123_ == 0)
{
v___x_4125_ = v___x_4122_;
goto v_reusejp_4124_;
}
else
{
lean_object* v_reuseFailAlloc_4126_; 
v_reuseFailAlloc_4126_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4126_, 0, v_a_4119_);
lean_ctor_set(v_reuseFailAlloc_4126_, 1, v_a_4120_);
v___x_4125_ = v_reuseFailAlloc_4126_;
goto v_reusejp_4124_;
}
v_reusejp_4124_:
{
return v___x_4125_;
}
}
}
}
else
{
lean_dec_ref(v___y_4093_);
lean_dec_ref(v___y_4091_);
return v___x_4095_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntro___boxed(lean_object* v_x_4177_, lean_object* v_a_4178_, lean_object* v_a_4179_){
_start:
{
lean_object* v_res_4180_; 
v_res_4180_ = l_Lean_Fmt_fmtGrindSymIntro(v_x_4177_, v_a_4178_, v_a_4179_);
lean_dec_ref(v_a_4178_);
return v_res_4180_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1(){
_start:
{
lean_object* v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; 
v___x_4187_ = l_Lean_Fmt_fmtAttribute;
v___x_4188_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSymIntro___closed__1));
v___x_4189_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___closed__1));
v___x_4190_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSymIntro___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4187_, v___x_4188_, v___x_4189_, v___x_4190_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___boxed(lean_object* v_a_4193_){
_start:
{
lean_object* v_res_4194_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1();
v_res_4194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4194_, 0, _res.v0);
}
return v_res_4194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntroLight(lean_object* v_x_4202_, lean_object* v_a_4203_, lean_object* v_a_4204_){
_start:
{
lean_object* v___x_4205_; uint8_t v___x_4206_; 
v___x_4205_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSymIntroLight___closed__1));
lean_inc(v_x_4202_);
v___x_4206_ = l_Lean_Syntax_isOfKind(v_x_4202_, v___x_4205_);
if (v___x_4206_ == 0)
{
lean_object* v___x_4207_; lean_object* v___x_4208_; 
lean_dec(v_x_4202_);
v___x_4207_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4208_, 0, v___x_4207_);
lean_ctor_set(v___x_4208_, 1, v_a_4204_);
return v___x_4208_;
}
else
{
lean_object* v___x_4209_; lean_object* v_introTk_4210_; lean_object* v___x_4211_; 
v___x_4209_ = lean_unsigned_to_nat(0u);
v_introTk_4210_ = l_Lean_Syntax_getArg(v_x_4202_, v___x_4209_);
v___x_4211_ = l_Lean_Fmt_fmt(v_introTk_4210_, v_a_4203_, v_a_4204_);
if (lean_ptr_tag(v___x_4211_) == 0)
{
lean_object* v_a_4212_; lean_object* v_a_4213_; lean_object* v___x_4214_; lean_object* v_tildeTk_4215_; lean_object* v___x_4216_; 
v_a_4212_ = lean_ctor_get(v___x_4211_, 0);
lean_inc(v_a_4212_);
v_a_4213_ = lean_ctor_get(v___x_4211_, 1);
lean_inc(v_a_4213_);
lean_dec_ref_known(v___x_4211_, 2);
v___x_4214_ = lean_unsigned_to_nat(1u);
v_tildeTk_4215_ = l_Lean_Syntax_getArg(v_x_4202_, v___x_4214_);
v___x_4216_ = l_Lean_Fmt_fmt(v_tildeTk_4215_, v_a_4203_, v_a_4213_);
if (lean_ptr_tag(v___x_4216_) == 0)
{
lean_object* v_a_4217_; lean_object* v_a_4218_; lean_object* v___x_4219_; lean_object* v___x_4220_; lean_object* v_ids_4221_; lean_object* v___x_4222_; 
v_a_4217_ = lean_ctor_get(v___x_4216_, 0);
lean_inc(v_a_4217_);
v_a_4218_ = lean_ctor_get(v___x_4216_, 1);
lean_inc(v_a_4218_);
lean_dec_ref_known(v___x_4216_, 2);
v___x_4219_ = lean_unsigned_to_nat(2u);
v___x_4220_ = l_Lean_Syntax_getArg(v_x_4202_, v___x_4219_);
lean_dec(v_x_4202_);
v_ids_4221_ = l_Lean_Syntax_getArgs(v___x_4220_);
lean_dec(v___x_4220_);
v___x_4222_ = l_Lean_Fmt_fmtArray___redArg(v_ids_4221_, v_a_4203_, v_a_4218_);
if (lean_ptr_tag(v___x_4222_) == 0)
{
lean_object* v_a_4223_; lean_object* v_a_4224_; lean_object* v___x_4226_; uint8_t v_isShared_4227_; uint8_t v_isSharedCheck_4241_; 
v_a_4223_ = lean_ctor_get(v___x_4222_, 0);
v_a_4224_ = lean_ctor_get(v___x_4222_, 1);
v_isSharedCheck_4241_ = !lean_is_exclusive(v___x_4222_);
if (v_isSharedCheck_4241_ == 0)
{
v___x_4226_ = v___x_4222_;
v_isShared_4227_ = v_isSharedCheck_4241_;
goto v_resetjp_4225_;
}
else
{
lean_inc(v_a_4224_);
lean_inc(v_a_4223_);
lean_dec(v___x_4222_);
v___x_4226_ = lean_box(0);
v_isShared_4227_ = v_isSharedCheck_4241_;
goto v_resetjp_4225_;
}
v_resetjp_4225_:
{
lean_object* v___x_4228_; lean_object* v___x_4229_; lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; uint8_t v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4239_; 
v___x_4228_ = lean_mk_empty_array_with_capacity(v___x_4219_);
v___x_4229_ = lean_array_push(v___x_4228_, v_a_4212_);
v___x_4230_ = lean_array_push(v___x_4229_, v_a_4217_);
v___x_4231_ = l_Lean_Fmt_Layouts_atomic(v___x_4230_);
lean_dec_ref(v___x_4230_);
v___x_4232_ = lean_mk_empty_array_with_capacity(v___x_4214_);
v___x_4233_ = lean_array_push(v___x_4232_, v___x_4231_);
v___x_4234_ = l_Array_append___redArg(v___x_4233_, v_a_4223_);
lean_dec(v_a_4223_);
v___x_4235_ = 0;
v___x_4236_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4236_, 0, v___x_4206_);
lean_ctor_set_uint8(v___x_4236_, 1, v___x_4235_);
lean_ctor_set_uint8(v___x_4236_, 2, v___x_4235_);
lean_ctor_set_uint8(v___x_4236_, 3, v___x_4235_);
v___x_4237_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4234_, v___x_4236_);
if (v_isShared_4227_ == 0)
{
lean_ctor_set(v___x_4226_, 0, v___x_4237_);
v___x_4239_ = v___x_4226_;
goto v_reusejp_4238_;
}
else
{
lean_object* v_reuseFailAlloc_4240_; 
v_reuseFailAlloc_4240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4240_, 0, v___x_4237_);
lean_ctor_set(v_reuseFailAlloc_4240_, 1, v_a_4224_);
v___x_4239_ = v_reuseFailAlloc_4240_;
goto v_reusejp_4238_;
}
v_reusejp_4238_:
{
return v___x_4239_;
}
}
}
else
{
lean_object* v_a_4242_; lean_object* v_a_4243_; lean_object* v___x_4245_; uint8_t v_isShared_4246_; uint8_t v_isSharedCheck_4250_; 
lean_dec(v_a_4217_);
lean_dec(v_a_4212_);
v_a_4242_ = lean_ctor_get(v___x_4222_, 0);
v_a_4243_ = lean_ctor_get(v___x_4222_, 1);
v_isSharedCheck_4250_ = !lean_is_exclusive(v___x_4222_);
if (v_isSharedCheck_4250_ == 0)
{
v___x_4245_ = v___x_4222_;
v_isShared_4246_ = v_isSharedCheck_4250_;
goto v_resetjp_4244_;
}
else
{
lean_inc(v_a_4243_);
lean_inc(v_a_4242_);
lean_dec(v___x_4222_);
v___x_4245_ = lean_box(0);
v_isShared_4246_ = v_isSharedCheck_4250_;
goto v_resetjp_4244_;
}
v_resetjp_4244_:
{
lean_object* v___x_4248_; 
if (v_isShared_4246_ == 0)
{
v___x_4248_ = v___x_4245_;
goto v_reusejp_4247_;
}
else
{
lean_object* v_reuseFailAlloc_4249_; 
v_reuseFailAlloc_4249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4249_, 0, v_a_4242_);
lean_ctor_set(v_reuseFailAlloc_4249_, 1, v_a_4243_);
v___x_4248_ = v_reuseFailAlloc_4249_;
goto v_reusejp_4247_;
}
v_reusejp_4247_:
{
return v___x_4248_;
}
}
}
}
else
{
lean_dec(v_a_4212_);
lean_dec(v_x_4202_);
return v___x_4216_;
}
}
else
{
lean_dec(v_x_4202_);
return v___x_4211_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntroLight___boxed(lean_object* v_x_4251_, lean_object* v_a_4252_, lean_object* v_a_4253_){
_start:
{
lean_object* v_res_4254_; 
v_res_4254_ = l_Lean_Fmt_fmtGrindSymIntroLight(v_x_4251_, v_a_4252_, v_a_4253_);
lean_dec_ref(v_a_4252_);
return v_res_4254_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1(){
_start:
{
lean_object* v___x_4261_; lean_object* v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; 
v___x_4261_ = l_Lean_Fmt_fmtAttribute;
v___x_4262_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSymIntroLight___closed__1));
v___x_4263_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___closed__1));
v___x_4264_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSymIntroLight___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4261_, v___x_4262_, v___x_4263_, v___x_4264_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___boxed(lean_object* v_a_4267_){
_start:
{
lean_object* v_res_4268_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1();
v_res_4268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4268_, 0, _res.v0);
}
return v_res_4268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntros(lean_object* v_x_4276_, lean_object* v_a_4277_, lean_object* v_a_4278_){
_start:
{
lean_object* v___x_4279_; uint8_t v___x_4280_; lean_object* v___y_4282_; lean_object* v___y_4283_; lean_object* v___y_4284_; lean_object* v___y_4285_; lean_object* v___y_4286_; lean_object* v___y_4287_; lean_object* v___y_4288_; lean_object* v___y_4289_; 
v___x_4279_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSymIntros___closed__1));
lean_inc(v_x_4276_);
v___x_4280_ = l_Lean_Syntax_isOfKind(v_x_4276_, v___x_4279_);
if (v___x_4280_ == 0)
{
lean_object* v___x_4307_; lean_object* v___x_4308_; 
lean_dec(v_x_4276_);
v___x_4307_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4308_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4308_, 0, v___x_4307_);
lean_ctor_set(v___x_4308_, 1, v_a_4278_);
return v___x_4308_;
}
else
{
lean_object* v___x_4309_; lean_object* v_introsTk_4310_; lean_object* v_lbTk_x3f_4312_; lean_object* v_intTk_x3f_4313_; lean_object* v_ceqTk_x3f_4314_; lean_object* v_bVal_x3f_4315_; lean_object* v_rbTk_x3f_4316_; lean_object* v___y_4317_; lean_object* v___y_4318_; lean_object* v___x_4334_; lean_object* v___x_4335_; uint8_t v___x_4336_; 
v___x_4309_ = lean_unsigned_to_nat(0u);
v_introsTk_4310_ = l_Lean_Syntax_getArg(v_x_4276_, v___x_4309_);
v___x_4334_ = lean_unsigned_to_nat(1u);
v___x_4335_ = l_Lean_Syntax_getArg(v_x_4276_, v___x_4334_);
lean_dec(v_x_4276_);
v___x_4336_ = l_Lean_Syntax_isNone(v___x_4335_);
if (v___x_4336_ == 0)
{
lean_object* v___x_4337_; uint8_t v___x_4338_; 
v___x_4337_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_4335_);
v___x_4338_ = l_Lean_Syntax_matchesNull(v___x_4335_, v___x_4337_);
if (v___x_4338_ == 0)
{
lean_object* v___x_4339_; lean_object* v___x_4340_; 
lean_dec(v___x_4335_);
lean_dec(v_introsTk_4310_);
v___x_4339_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4340_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4340_, 0, v___x_4339_);
lean_ctor_set(v___x_4340_, 1, v_a_4278_);
return v___x_4340_;
}
else
{
lean_object* v_lbTk_x3f_4341_; lean_object* v_intTk_x3f_4342_; lean_object* v___x_4343_; lean_object* v_ceqTk_x3f_4344_; lean_object* v___x_4345_; lean_object* v_bVal_x3f_4346_; lean_object* v___x_4347_; lean_object* v_rbTk_x3f_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; 
v_lbTk_x3f_4341_ = l_Lean_Syntax_getArg(v___x_4335_, v___x_4309_);
v_intTk_x3f_4342_ = l_Lean_Syntax_getArg(v___x_4335_, v___x_4334_);
v___x_4343_ = lean_unsigned_to_nat(2u);
v_ceqTk_x3f_4344_ = l_Lean_Syntax_getArg(v___x_4335_, v___x_4343_);
v___x_4345_ = lean_unsigned_to_nat(3u);
v_bVal_x3f_4346_ = l_Lean_Syntax_getArg(v___x_4335_, v___x_4345_);
v___x_4347_ = lean_unsigned_to_nat(4u);
v_rbTk_x3f_4348_ = l_Lean_Syntax_getArg(v___x_4335_, v___x_4347_);
lean_dec(v___x_4335_);
v___x_4349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4349_, 0, v_lbTk_x3f_4341_);
v___x_4350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4350_, 0, v_intTk_x3f_4342_);
v___x_4351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4351_, 0, v_ceqTk_x3f_4344_);
v___x_4352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4352_, 0, v_bVal_x3f_4346_);
v___x_4353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4353_, 0, v_rbTk_x3f_4348_);
v_lbTk_x3f_4312_ = v___x_4349_;
v_intTk_x3f_4313_ = v___x_4350_;
v_ceqTk_x3f_4314_ = v___x_4351_;
v_bVal_x3f_4315_ = v___x_4352_;
v_rbTk_x3f_4316_ = v___x_4353_;
v___y_4317_ = v_a_4277_;
v___y_4318_ = v_a_4278_;
goto v___jp_4311_;
}
}
else
{
lean_object* v___x_4354_; 
lean_dec(v___x_4335_);
v___x_4354_ = lean_box(0);
v_lbTk_x3f_4312_ = v___x_4354_;
v_intTk_x3f_4313_ = v___x_4354_;
v_ceqTk_x3f_4314_ = v___x_4354_;
v_bVal_x3f_4315_ = v___x_4354_;
v_rbTk_x3f_4316_ = v___x_4354_;
v___y_4317_ = v_a_4277_;
v___y_4318_ = v_a_4278_;
goto v___jp_4311_;
}
v___jp_4311_:
{
lean_object* v___x_4319_; 
v___x_4319_ = l_Lean_Fmt_fmt(v_introsTk_4310_, v___y_4317_, v___y_4318_);
if (lean_ptr_tag(v___x_4319_) == 0)
{
if (!lean_is_scalar(v_bVal_x3f_4315_))
{
lean_object* v_a_4323_; lean_object* v_a_4324_; lean_object* v_val_4325_; lean_object* v___x_4327_; uint8_t v_isShared_4328_; uint8_t v_isSharedCheck_4333_; 
v_a_4323_ = lean_ctor_get(v___x_4319_, 0);
lean_inc(v_a_4323_);
v_a_4324_ = lean_ctor_get(v___x_4319_, 1);
lean_inc(v_a_4324_);
lean_dec_ref_known(v___x_4319_, 2);
v_val_4325_ = lean_ctor_get(v_bVal_x3f_4315_, 0);
v_isSharedCheck_4333_ = !lean_is_exclusive(v_bVal_x3f_4315_);
if (v_isSharedCheck_4333_ == 0)
{
v___x_4327_ = v_bVal_x3f_4315_;
v_isShared_4328_ = v_isSharedCheck_4333_;
goto v_resetjp_4326_;
}
else
{
lean_inc(v_val_4325_);
lean_dec(v_bVal_x3f_4315_);
v___x_4327_ = lean_box(0);
v_isShared_4328_ = v_isSharedCheck_4333_;
goto v_resetjp_4326_;
}
v_resetjp_4326_:
{
lean_object* v___x_4329_; lean_object* v___x_4331_; 
v___x_4329_ = l_Lean_Syntax_getArg(v_val_4325_, v___x_4309_);
lean_dec(v_val_4325_);
if (v_isShared_4328_ == 0)
{
lean_ctor_set(v___x_4327_, 0, v___x_4329_);
v___x_4331_ = v___x_4327_;
goto v_reusejp_4330_;
}
else
{
lean_object* v_reuseFailAlloc_4332_; 
v_reuseFailAlloc_4332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4332_, 0, v___x_4329_);
v___x_4331_ = v_reuseFailAlloc_4332_;
goto v_reusejp_4330_;
}
v_reusejp_4330_:
{
v___y_4282_ = v_ceqTk_x3f_4314_;
v___y_4283_ = v_rbTk_x3f_4316_;
v___y_4284_ = v_intTk_x3f_4313_;
v___y_4285_ = v_a_4324_;
v___y_4286_ = v_lbTk_x3f_4312_;
v___y_4287_ = v___y_4317_;
v___y_4288_ = v_a_4323_;
v___y_4289_ = v___x_4331_;
goto v___jp_4281_;
}
}
}
else
{
lean_object* v_a_4320_; lean_object* v_a_4321_; lean_object* v___x_4322_; 
v_a_4320_ = lean_ctor_get(v___x_4319_, 0);
lean_inc(v_a_4320_);
v_a_4321_ = lean_ctor_get(v___x_4319_, 1);
lean_inc(v_a_4321_);
lean_dec_ref_known(v___x_4319_, 2);
v___x_4322_ = lean_box(0);
v___y_4282_ = v_ceqTk_x3f_4314_;
v___y_4283_ = v_rbTk_x3f_4316_;
v___y_4284_ = v_intTk_x3f_4313_;
v___y_4285_ = v_a_4321_;
v___y_4286_ = v_lbTk_x3f_4312_;
v___y_4287_ = v___y_4317_;
v___y_4288_ = v_a_4320_;
v___y_4289_ = v___x_4322_;
goto v___jp_4281_;
}
}
else
{
lean_dec(v_rbTk_x3f_4316_);
lean_dec(v_bVal_x3f_4315_);
lean_dec(v_ceqTk_x3f_4314_);
lean_dec(v_intTk_x3f_4313_);
lean_dec(v_lbTk_x3f_4312_);
return v___x_4319_;
}
}
}
v___jp_4281_:
{
lean_object* v___x_4290_; 
v___x_4290_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v___y_4286_, v___y_4284_, v___y_4282_, v___y_4289_, v___y_4283_, v___y_4287_, v___y_4285_);
if (lean_ptr_tag(v___x_4290_) == 0)
{
lean_object* v_a_4291_; lean_object* v_a_4292_; lean_object* v___x_4294_; uint8_t v_isShared_4295_; uint8_t v_isSharedCheck_4306_; 
v_a_4291_ = lean_ctor_get(v___x_4290_, 0);
v_a_4292_ = lean_ctor_get(v___x_4290_, 1);
v_isSharedCheck_4306_ = !lean_is_exclusive(v___x_4290_);
if (v_isSharedCheck_4306_ == 0)
{
v___x_4294_ = v___x_4290_;
v_isShared_4295_ = v_isSharedCheck_4306_;
goto v_resetjp_4293_;
}
else
{
lean_inc(v_a_4292_);
lean_inc(v_a_4291_);
lean_dec(v___x_4290_);
v___x_4294_ = lean_box(0);
v_isShared_4295_ = v_isSharedCheck_4306_;
goto v_resetjp_4293_;
}
v_resetjp_4293_:
{
lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; lean_object* v___x_4299_; uint8_t v___x_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; lean_object* v___x_4304_; 
v___x_4296_ = lean_unsigned_to_nat(2u);
v___x_4297_ = lean_mk_empty_array_with_capacity(v___x_4296_);
v___x_4298_ = lean_array_push(v___x_4297_, v___y_4288_);
v___x_4299_ = lean_array_push(v___x_4298_, v_a_4291_);
v___x_4300_ = 0;
v___x_4301_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4301_, 0, v___x_4280_);
lean_ctor_set_uint8(v___x_4301_, 1, v___x_4300_);
lean_ctor_set_uint8(v___x_4301_, 2, v___x_4300_);
lean_ctor_set_uint8(v___x_4301_, 3, v___x_4300_);
v___x_4302_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4299_, v___x_4301_);
if (v_isShared_4295_ == 0)
{
lean_ctor_set(v___x_4294_, 0, v___x_4302_);
v___x_4304_ = v___x_4294_;
goto v_reusejp_4303_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v___x_4302_);
lean_ctor_set(v_reuseFailAlloc_4305_, 1, v_a_4292_);
v___x_4304_ = v_reuseFailAlloc_4305_;
goto v_reusejp_4303_;
}
v_reusejp_4303_:
{
return v___x_4304_;
}
}
}
else
{
lean_dec_ref(v___y_4288_);
return v___x_4290_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntros___boxed(lean_object* v_x_4355_, lean_object* v_a_4356_, lean_object* v_a_4357_){
_start:
{
lean_object* v_res_4358_; 
v_res_4358_ = l_Lean_Fmt_fmtGrindSymIntros(v_x_4355_, v_a_4356_, v_a_4357_);
lean_dec_ref(v_a_4356_);
return v_res_4358_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1(){
_start:
{
lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; lean_object* v___x_4368_; 
v___x_4365_ = l_Lean_Fmt_fmtAttribute;
v___x_4366_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSymIntros___closed__1));
v___x_4367_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___closed__1));
v___x_4368_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSymIntros___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4365_, v___x_4366_, v___x_4367_, v___x_4368_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___boxed(lean_object* v_a_4371_){
_start:
{
lean_object* v_res_4372_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1();
v_res_4372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4372_, 0, _res.v0);
}
return v_res_4372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntrosLight(lean_object* v_x_4380_, lean_object* v_a_4381_, lean_object* v_a_4382_){
_start:
{
lean_object* v___x_4383_; uint8_t v___x_4384_; 
v___x_4383_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1));
lean_inc(v_x_4380_);
v___x_4384_ = l_Lean_Syntax_isOfKind(v_x_4380_, v___x_4383_);
if (v___x_4384_ == 0)
{
lean_object* v___x_4385_; lean_object* v___x_4386_; 
lean_dec(v_x_4380_);
v___x_4385_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4386_, 0, v___x_4385_);
lean_ctor_set(v___x_4386_, 1, v_a_4382_);
return v___x_4386_;
}
else
{
lean_object* v___x_4387_; lean_object* v_introsTk_4388_; lean_object* v___x_4389_; 
v___x_4387_ = lean_unsigned_to_nat(0u);
v_introsTk_4388_ = l_Lean_Syntax_getArg(v_x_4380_, v___x_4387_);
v___x_4389_ = l_Lean_Fmt_fmt(v_introsTk_4388_, v_a_4381_, v_a_4382_);
if (lean_ptr_tag(v___x_4389_) == 0)
{
lean_object* v_a_4390_; lean_object* v_a_4391_; lean_object* v___x_4392_; lean_object* v_tildeTk_4393_; lean_object* v___x_4394_; 
v_a_4390_ = lean_ctor_get(v___x_4389_, 0);
lean_inc(v_a_4390_);
v_a_4391_ = lean_ctor_get(v___x_4389_, 1);
lean_inc(v_a_4391_);
lean_dec_ref_known(v___x_4389_, 2);
v___x_4392_ = lean_unsigned_to_nat(1u);
v_tildeTk_4393_ = l_Lean_Syntax_getArg(v_x_4380_, v___x_4392_);
lean_dec(v_x_4380_);
v___x_4394_ = l_Lean_Fmt_fmt(v_tildeTk_4393_, v_a_4381_, v_a_4391_);
if (lean_ptr_tag(v___x_4394_) == 0)
{
lean_object* v_a_4395_; lean_object* v_a_4396_; lean_object* v___x_4398_; uint8_t v_isShared_4399_; uint8_t v_isSharedCheck_4408_; 
v_a_4395_ = lean_ctor_get(v___x_4394_, 0);
v_a_4396_ = lean_ctor_get(v___x_4394_, 1);
v_isSharedCheck_4408_ = !lean_is_exclusive(v___x_4394_);
if (v_isSharedCheck_4408_ == 0)
{
v___x_4398_ = v___x_4394_;
v_isShared_4399_ = v_isSharedCheck_4408_;
goto v_resetjp_4397_;
}
else
{
lean_inc(v_a_4396_);
lean_inc(v_a_4395_);
lean_dec(v___x_4394_);
v___x_4398_ = lean_box(0);
v_isShared_4399_ = v_isSharedCheck_4408_;
goto v_resetjp_4397_;
}
v_resetjp_4397_:
{
lean_object* v___x_4400_; lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4406_; 
v___x_4400_ = lean_unsigned_to_nat(2u);
v___x_4401_ = lean_mk_empty_array_with_capacity(v___x_4400_);
v___x_4402_ = lean_array_push(v___x_4401_, v_a_4390_);
v___x_4403_ = lean_array_push(v___x_4402_, v_a_4395_);
v___x_4404_ = l_Lean_Fmt_Layouts_atomic(v___x_4403_);
lean_dec_ref(v___x_4403_);
if (v_isShared_4399_ == 0)
{
lean_ctor_set(v___x_4398_, 0, v___x_4404_);
v___x_4406_ = v___x_4398_;
goto v_reusejp_4405_;
}
else
{
lean_object* v_reuseFailAlloc_4407_; 
v_reuseFailAlloc_4407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4407_, 0, v___x_4404_);
lean_ctor_set(v_reuseFailAlloc_4407_, 1, v_a_4396_);
v___x_4406_ = v_reuseFailAlloc_4407_;
goto v_reusejp_4405_;
}
v_reusejp_4405_:
{
return v___x_4406_;
}
}
}
else
{
lean_dec(v_a_4390_);
return v___x_4394_;
}
}
else
{
lean_dec(v_x_4380_);
return v___x_4389_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSymIntrosLight___boxed(lean_object* v_x_4409_, lean_object* v_a_4410_, lean_object* v_a_4411_){
_start:
{
lean_object* v_res_4412_; 
v_res_4412_ = l_Lean_Fmt_fmtGrindSymIntrosLight(v_x_4409_, v_a_4410_, v_a_4411_);
lean_dec_ref(v_a_4410_);
return v_res_4412_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1(){
_start:
{
lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; 
v___x_4419_ = l_Lean_Fmt_fmtAttribute;
v___x_4420_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSymIntrosLight___closed__1));
v___x_4421_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___closed__1));
v___x_4422_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSymIntrosLight___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4419_, v___x_4420_, v___x_4421_, v___x_4422_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___boxed(lean_object* v_a_4425_){
_start:
{
lean_object* v_res_4426_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1();
v_res_4426_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4426_, 0, _res.v0);
}
return v_res_4426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSimp(lean_object* v_x_4434_, lean_object* v_a_4435_, lean_object* v_a_4436_){
_start:
{
lean_object* v___x_4437_; uint8_t v___x_4438_; lean_object* v___y_4440_; lean_object* v___y_4441_; lean_object* v___y_4442_; lean_object* v___y_4443_; lean_object* v___y_4444_; lean_object* v___y_4445_; lean_object* v___y_4446_; lean_object* v___y_4447_; 
v___x_4437_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSimp___closed__1));
lean_inc(v_x_4434_);
v___x_4438_ = l_Lean_Syntax_isOfKind(v_x_4434_, v___x_4437_);
if (v___x_4438_ == 0)
{
lean_object* v___x_4480_; lean_object* v___x_4481_; 
lean_dec(v_x_4434_);
v___x_4480_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4481_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4481_, 0, v___x_4480_);
lean_ctor_set(v___x_4481_, 1, v_a_4436_);
return v___x_4481_;
}
else
{
lean_object* v___x_4482_; lean_object* v___y_4484_; lean_object* v___y_4485_; lean_object* v___y_4486_; lean_object* v___y_4487_; lean_object* v___y_4488_; lean_object* v___y_4489_; lean_object* v___y_4490_; lean_object* v_simpTk_4500_; lean_object* v___y_4502_; lean_object* v_lbTk_x3f_4503_; lean_object* v_thms_x3f_4504_; lean_object* v_rbTk_x3f_4505_; lean_object* v___y_4506_; lean_object* v___y_4507_; lean_object* v___x_4522_; lean_object* v_variant_x3f_4524_; lean_object* v___y_4525_; lean_object* v___y_4526_; lean_object* v___x_4542_; uint8_t v___x_4543_; 
v___x_4482_ = lean_unsigned_to_nat(0u);
v_simpTk_4500_ = l_Lean_Syntax_getArg(v_x_4434_, v___x_4482_);
v___x_4522_ = lean_unsigned_to_nat(1u);
v___x_4542_ = l_Lean_Syntax_getArg(v_x_4434_, v___x_4522_);
v___x_4543_ = l_Lean_Syntax_isNone(v___x_4542_);
if (v___x_4543_ == 0)
{
uint8_t v___x_4544_; 
lean_inc(v___x_4542_);
v___x_4544_ = l_Lean_Syntax_matchesNull(v___x_4542_, v___x_4522_);
if (v___x_4544_ == 0)
{
lean_object* v___x_4545_; lean_object* v___x_4546_; 
lean_dec(v___x_4542_);
lean_dec(v_simpTk_4500_);
lean_dec(v_x_4434_);
v___x_4545_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4546_, 0, v___x_4545_);
lean_ctor_set(v___x_4546_, 1, v_a_4436_);
return v___x_4546_;
}
else
{
lean_object* v_variant_x3f_4547_; lean_object* v___x_4548_; uint8_t v___x_4549_; 
v_variant_x3f_4547_ = l_Lean_Syntax_getArg(v___x_4542_, v___x_4482_);
lean_dec(v___x_4542_);
v___x_4548_ = ((lean_object*)(l_Lean_Fmt_fmtGrindErase___closed__3));
lean_inc(v_variant_x3f_4547_);
v___x_4549_ = l_Lean_Syntax_isOfKind(v_variant_x3f_4547_, v___x_4548_);
if (v___x_4549_ == 0)
{
lean_object* v___x_4550_; lean_object* v___x_4551_; 
lean_dec(v_variant_x3f_4547_);
lean_dec(v_simpTk_4500_);
lean_dec(v_x_4434_);
v___x_4550_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4551_, 0, v___x_4550_);
lean_ctor_set(v___x_4551_, 1, v_a_4436_);
return v___x_4551_;
}
else
{
lean_object* v___x_4552_; 
v___x_4552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4552_, 0, v_variant_x3f_4547_);
v_variant_x3f_4524_ = v___x_4552_;
v___y_4525_ = v_a_4435_;
v___y_4526_ = v_a_4436_;
goto v___jp_4523_;
}
}
}
else
{
lean_object* v___x_4553_; 
lean_dec(v___x_4542_);
v___x_4553_ = lean_box(0);
v_variant_x3f_4524_ = v___x_4553_;
v___y_4525_ = v_a_4435_;
v___y_4526_ = v_a_4436_;
goto v___jp_4523_;
}
v___jp_4483_:
{
lean_object* v___x_4491_; 
v___x_4491_ = l_Lean_Fmt_fmt_x3f(v___y_4490_, v___y_4485_, v___y_4487_);
if (lean_ptr_tag(v___x_4491_) == 0)
{
lean_object* v_a_4492_; lean_object* v_a_4493_; lean_object* v___x_4494_; 
v_a_4492_ = lean_ctor_get(v___x_4491_, 0);
lean_inc(v_a_4492_);
v_a_4493_ = lean_ctor_get(v___x_4491_, 1);
lean_inc(v_a_4493_);
lean_dec_ref_known(v___x_4491_, 2);
v___x_4494_ = l_Lean_Fmt_fmt_x3f(v___y_4486_, v___y_4485_, v_a_4493_);
if (lean_ptr_tag(v___x_4494_) == 0)
{
lean_object* v_a_4495_; lean_object* v_a_4496_; lean_object* v___x_4497_; 
v_a_4495_ = lean_ctor_get(v___x_4494_, 0);
lean_inc(v_a_4495_);
v_a_4496_ = lean_ctor_get(v___x_4494_, 1);
lean_inc(v_a_4496_);
lean_dec_ref_known(v___x_4494_, 2);
v___x_4497_ = ((lean_object*)(l_Lean_Fmt_fmtGrindInstantiate___closed__2));
if (!lean_is_scalar(v___y_4489_))
{
lean_object* v_val_4499_; 
v_val_4499_ = lean_ctor_get(v___y_4489_, 0);
lean_inc(v_val_4499_);
lean_dec_ref_known(v___y_4489_, 1);
v___y_4440_ = v___y_4484_;
v___y_4441_ = v___y_4485_;
v___y_4442_ = v___x_4497_;
v___y_4443_ = v_a_4492_;
v___y_4444_ = v_a_4496_;
v___y_4445_ = v___y_4488_;
v___y_4446_ = v_a_4495_;
v___y_4447_ = v_val_4499_;
goto v___jp_4439_;
}
else
{
lean_object* v___x_4498_; 
v___x_4498_ = ((lean_object*)(l_Lean_Fmt_fmtGrindInstantiate___closed__3));
v___y_4440_ = v___y_4484_;
v___y_4441_ = v___y_4485_;
v___y_4442_ = v___x_4497_;
v___y_4443_ = v_a_4492_;
v___y_4444_ = v_a_4496_;
v___y_4445_ = v___y_4488_;
v___y_4446_ = v_a_4495_;
v___y_4447_ = v___x_4498_;
goto v___jp_4439_;
}
}
else
{
lean_dec(v_a_4492_);
lean_dec(v___y_4489_);
lean_dec(v___y_4488_);
lean_dec_ref(v___y_4484_);
return v___x_4494_;
}
}
else
{
lean_dec(v___y_4489_);
lean_dec(v___y_4488_);
lean_dec(v___y_4486_);
lean_dec_ref(v___y_4484_);
return v___x_4491_;
}
}
v___jp_4501_:
{
lean_object* v___x_4508_; 
v___x_4508_ = l_Lean_Fmt_fmt(v_simpTk_4500_, v___y_4506_, v___y_4507_);
if (lean_ptr_tag(v___x_4508_) == 0)
{
if (!lean_is_scalar(v___y_4502_))
{
lean_object* v_a_4512_; lean_object* v_a_4513_; lean_object* v_val_4514_; lean_object* v___x_4516_; uint8_t v_isShared_4517_; uint8_t v_isSharedCheck_4521_; 
v_a_4512_ = lean_ctor_get(v___x_4508_, 0);
lean_inc(v_a_4512_);
v_a_4513_ = lean_ctor_get(v___x_4508_, 1);
lean_inc(v_a_4513_);
lean_dec_ref_known(v___x_4508_, 2);
v_val_4514_ = lean_ctor_get(v___y_4502_, 0);
v_isSharedCheck_4521_ = !lean_is_exclusive(v___y_4502_);
if (v_isSharedCheck_4521_ == 0)
{
v___x_4516_ = v___y_4502_;
v_isShared_4517_ = v_isSharedCheck_4521_;
goto v_resetjp_4515_;
}
else
{
lean_inc(v_val_4514_);
lean_dec(v___y_4502_);
v___x_4516_ = lean_box(0);
v_isShared_4517_ = v_isSharedCheck_4521_;
goto v_resetjp_4515_;
}
v_resetjp_4515_:
{
lean_object* v___x_4519_; 
if (v_isShared_4517_ == 0)
{
v___x_4519_ = v___x_4516_;
goto v_reusejp_4518_;
}
else
{
lean_object* v_reuseFailAlloc_4520_; 
v_reuseFailAlloc_4520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4520_, 0, v_val_4514_);
v___x_4519_ = v_reuseFailAlloc_4520_;
goto v_reusejp_4518_;
}
v_reusejp_4518_:
{
v___y_4484_ = v_a_4512_;
v___y_4485_ = v___y_4506_;
v___y_4486_ = v_lbTk_x3f_4503_;
v___y_4487_ = v_a_4513_;
v___y_4488_ = v_rbTk_x3f_4505_;
v___y_4489_ = v_thms_x3f_4504_;
v___y_4490_ = v___x_4519_;
goto v___jp_4483_;
}
}
}
else
{
lean_object* v_a_4509_; lean_object* v_a_4510_; lean_object* v___x_4511_; 
v_a_4509_ = lean_ctor_get(v___x_4508_, 0);
lean_inc(v_a_4509_);
v_a_4510_ = lean_ctor_get(v___x_4508_, 1);
lean_inc(v_a_4510_);
lean_dec_ref_known(v___x_4508_, 2);
v___x_4511_ = lean_box(0);
v___y_4484_ = v_a_4509_;
v___y_4485_ = v___y_4506_;
v___y_4486_ = v_lbTk_x3f_4503_;
v___y_4487_ = v_a_4510_;
v___y_4488_ = v_rbTk_x3f_4505_;
v___y_4489_ = v_thms_x3f_4504_;
v___y_4490_ = v___x_4511_;
goto v___jp_4483_;
}
}
else
{
lean_dec(v_rbTk_x3f_4505_);
lean_dec(v_thms_x3f_4504_);
lean_dec(v_lbTk_x3f_4503_);
lean_dec(v___y_4502_);
return v___x_4508_;
}
}
v___jp_4523_:
{
lean_object* v___x_4527_; lean_object* v___x_4528_; uint8_t v___x_4529_; 
v___x_4527_ = lean_unsigned_to_nat(2u);
v___x_4528_ = l_Lean_Syntax_getArg(v_x_4434_, v___x_4527_);
lean_dec(v_x_4434_);
v___x_4529_ = l_Lean_Syntax_isNone(v___x_4528_);
if (v___x_4529_ == 0)
{
lean_object* v___x_4530_; uint8_t v___x_4531_; 
v___x_4530_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_4528_);
v___x_4531_ = l_Lean_Syntax_matchesNull(v___x_4528_, v___x_4530_);
if (v___x_4531_ == 0)
{
lean_object* v___x_4532_; lean_object* v___x_4533_; 
lean_dec(v___x_4528_);
lean_dec(v_variant_x3f_4524_);
lean_dec(v_simpTk_4500_);
v___x_4532_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4533_, 0, v___x_4532_);
lean_ctor_set(v___x_4533_, 1, v___y_4526_);
return v___x_4533_;
}
else
{
lean_object* v_lbTk_x3f_4534_; lean_object* v___x_4535_; lean_object* v_rbTk_x3f_4536_; lean_object* v_thms_x3f_4537_; lean_object* v___x_4538_; lean_object* v___x_4539_; lean_object* v___x_4540_; 
v_lbTk_x3f_4534_ = l_Lean_Syntax_getArg(v___x_4528_, v___x_4482_);
v___x_4535_ = l_Lean_Syntax_getArg(v___x_4528_, v___x_4522_);
v_rbTk_x3f_4536_ = l_Lean_Syntax_getArg(v___x_4528_, v___x_4527_);
lean_dec(v___x_4528_);
v_thms_x3f_4537_ = l_Lean_Syntax_getArgs(v___x_4535_);
lean_dec(v___x_4535_);
v___x_4538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4538_, 0, v_lbTk_x3f_4534_);
v___x_4539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4539_, 0, v_thms_x3f_4537_);
v___x_4540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4540_, 0, v_rbTk_x3f_4536_);
v___y_4502_ = v_variant_x3f_4524_;
v_lbTk_x3f_4503_ = v___x_4538_;
v_thms_x3f_4504_ = v___x_4539_;
v_rbTk_x3f_4505_ = v___x_4540_;
v___y_4506_ = v___y_4525_;
v___y_4507_ = v___y_4526_;
goto v___jp_4501_;
}
}
else
{
lean_object* v___x_4541_; 
lean_dec(v___x_4528_);
v___x_4541_ = lean_box(0);
v___y_4502_ = v_variant_x3f_4524_;
v_lbTk_x3f_4503_ = v___x_4541_;
v_thms_x3f_4504_ = v___x_4541_;
v_rbTk_x3f_4505_ = v___x_4541_;
v___y_4506_ = v___y_4525_;
v___y_4507_ = v___y_4526_;
goto v___jp_4501_;
}
}
}
v___jp_4439_:
{
lean_object* v___x_4448_; 
v___x_4448_ = l_Lean_Fmt_fmtTSepArray___redArg(v___y_4447_, v___y_4441_, v___y_4444_);
if (lean_ptr_tag(v___x_4448_) == 0)
{
lean_object* v_a_4449_; lean_object* v_a_4450_; lean_object* v___x_4451_; 
v_a_4449_ = lean_ctor_get(v___x_4448_, 0);
lean_inc(v_a_4449_);
v_a_4450_ = lean_ctor_get(v___x_4448_, 1);
lean_inc(v_a_4450_);
lean_dec_ref_known(v___x_4448_, 2);
v___x_4451_ = l_Lean_Fmt_fmt_x3f(v___y_4445_, v___y_4441_, v_a_4450_);
if (lean_ptr_tag(v___x_4451_) == 0)
{
lean_object* v_a_4452_; lean_object* v_a_4453_; lean_object* v___x_4455_; uint8_t v_isShared_4456_; uint8_t v_isSharedCheck_4470_; 
v_a_4452_ = lean_ctor_get(v___x_4451_, 0);
v_a_4453_ = lean_ctor_get(v___x_4451_, 1);
v_isSharedCheck_4470_ = !lean_is_exclusive(v___x_4451_);
if (v_isSharedCheck_4470_ == 0)
{
v___x_4455_ = v___x_4451_;
v_isShared_4456_ = v_isSharedCheck_4470_;
goto v_resetjp_4454_;
}
else
{
lean_inc(v_a_4453_);
lean_inc(v_a_4452_);
lean_dec(v___x_4451_);
v___x_4455_ = lean_box(0);
v_isShared_4456_ = v_isSharedCheck_4470_;
goto v_resetjp_4454_;
}
v_resetjp_4454_:
{
uint8_t v___x_4457_; lean_object* v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___x_4468_; 
v___x_4457_ = 0;
v___x_4458_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_4458_, 0, v___x_4457_);
lean_ctor_set_uint8(v___x_4458_, 1, v___x_4438_);
lean_inc_ref(v___y_4442_);
v___x_4459_ = l_Lean_Fmt_Layouts_collection(v___y_4442_, v___y_4446_, v_a_4449_, v_a_4452_, v___x_4458_);
lean_dec(v_a_4449_);
v___x_4460_ = lean_unsigned_to_nat(3u);
v___x_4461_ = lean_mk_empty_array_with_capacity(v___x_4460_);
v___x_4462_ = lean_array_push(v___x_4461_, v___y_4440_);
v___x_4463_ = lean_array_push(v___x_4462_, v___y_4443_);
v___x_4464_ = lean_array_push(v___x_4463_, v___x_4459_);
v___x_4465_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4465_, 0, v___x_4438_);
lean_ctor_set_uint8(v___x_4465_, 1, v___x_4457_);
lean_ctor_set_uint8(v___x_4465_, 2, v___x_4457_);
lean_ctor_set_uint8(v___x_4465_, 3, v___x_4457_);
v___x_4466_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4464_, v___x_4465_);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 0, v___x_4466_);
v___x_4468_ = v___x_4455_;
goto v_reusejp_4467_;
}
else
{
lean_object* v_reuseFailAlloc_4469_; 
v_reuseFailAlloc_4469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4469_, 0, v___x_4466_);
lean_ctor_set(v_reuseFailAlloc_4469_, 1, v_a_4453_);
v___x_4468_ = v_reuseFailAlloc_4469_;
goto v_reusejp_4467_;
}
v_reusejp_4467_:
{
return v___x_4468_;
}
}
}
else
{
lean_dec(v_a_4449_);
lean_dec_ref(v___y_4446_);
lean_dec_ref(v___y_4443_);
lean_dec_ref(v___y_4440_);
return v___x_4451_;
}
}
else
{
lean_object* v_a_4471_; lean_object* v_a_4472_; lean_object* v___x_4474_; uint8_t v_isShared_4475_; uint8_t v_isSharedCheck_4479_; 
lean_dec_ref(v___y_4446_);
lean_dec(v___y_4445_);
lean_dec_ref(v___y_4443_);
lean_dec_ref(v___y_4440_);
v_a_4471_ = lean_ctor_get(v___x_4448_, 0);
v_a_4472_ = lean_ctor_get(v___x_4448_, 1);
v_isSharedCheck_4479_ = !lean_is_exclusive(v___x_4448_);
if (v_isSharedCheck_4479_ == 0)
{
v___x_4474_ = v___x_4448_;
v_isShared_4475_ = v_isSharedCheck_4479_;
goto v_resetjp_4473_;
}
else
{
lean_inc(v_a_4472_);
lean_inc(v_a_4471_);
lean_dec(v___x_4448_);
v___x_4474_ = lean_box(0);
v_isShared_4475_ = v_isSharedCheck_4479_;
goto v_resetjp_4473_;
}
v_resetjp_4473_:
{
lean_object* v___x_4477_; 
if (v_isShared_4475_ == 0)
{
v___x_4477_ = v___x_4474_;
goto v_reusejp_4476_;
}
else
{
lean_object* v_reuseFailAlloc_4478_; 
v_reuseFailAlloc_4478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4478_, 0, v_a_4471_);
lean_ctor_set(v_reuseFailAlloc_4478_, 1, v_a_4472_);
v___x_4477_ = v_reuseFailAlloc_4478_;
goto v_reusejp_4476_;
}
v_reusejp_4476_:
{
return v___x_4477_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindSimp___boxed(lean_object* v_x_4554_, lean_object* v_a_4555_, lean_object* v_a_4556_){
_start:
{
lean_object* v_res_4557_; 
v_res_4557_ = l_Lean_Fmt_fmtGrindSimp(v_x_4554_, v_a_4555_, v_a_4556_);
lean_dec_ref(v_a_4555_);
return v_res_4557_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1(){
_start:
{
lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; 
v___x_4564_ = l_Lean_Fmt_fmtAttribute;
v___x_4565_ = ((lean_object*)(l_Lean_Fmt_fmtGrindSimp___closed__1));
v___x_4566_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___closed__1));
v___x_4567_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindSimp___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4564_, v___x_4565_, v___x_4566_, v___x_4567_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___boxed(lean_object* v_a_4570_){
_start:
{
lean_object* v_res_4571_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1();
v_res_4571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4571_, 0, _res.v0);
}
return v_res_4571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDSimp___lam__0(lean_object* v_e_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_){
_start:
{
uint8_t v___x_4575_; 
v___x_4575_ = l_Lean_Syntax_isIdent(v_e_4572_);
if (v___x_4575_ == 0)
{
lean_object* v___x_4576_; 
v___x_4576_ = l_Lean_Fmt_fmtAtomic(v_e_4572_, v___y_4573_, v___y_4574_);
return v___x_4576_;
}
else
{
lean_object* v___x_4577_; 
v___x_4577_ = l_Lean_Fmt_fmt(v_e_4572_, v___y_4573_, v___y_4574_);
return v___x_4577_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDSimp___lam__0___boxed(lean_object* v_e_4578_, lean_object* v___y_4579_, lean_object* v___y_4580_){
_start:
{
lean_object* v_res_4581_; 
v_res_4581_ = l_Lean_Fmt_fmtGrindDSimp___lam__0(v_e_4578_, v___y_4579_, v___y_4580_);
lean_dec_ref(v___y_4579_);
return v_res_4581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDSimp(lean_object* v_x_4593_, lean_object* v_a_4594_, lean_object* v_a_4595_){
_start:
{
lean_object* v___x_4596_; uint8_t v___x_4597_; 
v___x_4596_ = ((lean_object*)(l_Lean_Fmt_fmtGrindDSimp___closed__1));
lean_inc(v_x_4593_);
v___x_4597_ = l_Lean_Syntax_isOfKind(v_x_4593_, v___x_4596_);
if (v___x_4597_ == 0)
{
lean_object* v___x_4598_; lean_object* v___x_4599_; 
lean_dec(v_x_4593_);
v___x_4598_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4599_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4599_, 0, v___x_4598_);
lean_ctor_set(v___x_4599_, 1, v_a_4595_);
return v___x_4599_;
}
else
{
lean_object* v___f_4600_; lean_object* v___y_4602_; lean_object* v___y_4603_; lean_object* v___y_4604_; lean_object* v___y_4605_; lean_object* v___y_4606_; lean_object* v___y_4607_; lean_object* v___y_4608_; lean_object* v___y_4609_; lean_object* v___y_4610_; lean_object* v___x_4643_; lean_object* v___y_4645_; lean_object* v___y_4646_; lean_object* v___y_4647_; lean_object* v___y_4648_; lean_object* v___y_4649_; lean_object* v___y_4650_; lean_object* v___y_4651_; lean_object* v_dsimpTk_4662_; lean_object* v___y_4664_; lean_object* v_lbTk_x3f_4665_; lean_object* v_thms_x3f_4666_; lean_object* v_rbTk_x3f_4667_; lean_object* v___y_4668_; lean_object* v___y_4669_; lean_object* v___x_4684_; lean_object* v_variant_x3f_4686_; lean_object* v___y_4687_; lean_object* v___y_4688_; lean_object* v___x_4704_; uint8_t v___x_4705_; 
v___f_4600_ = ((lean_object*)(l_Lean_Fmt_fmtGrindDSimp___closed__2));
v___x_4643_ = lean_unsigned_to_nat(0u);
v_dsimpTk_4662_ = l_Lean_Syntax_getArg(v_x_4593_, v___x_4643_);
v___x_4684_ = lean_unsigned_to_nat(1u);
v___x_4704_ = l_Lean_Syntax_getArg(v_x_4593_, v___x_4684_);
v___x_4705_ = l_Lean_Syntax_isNone(v___x_4704_);
if (v___x_4705_ == 0)
{
uint8_t v___x_4706_; 
lean_inc(v___x_4704_);
v___x_4706_ = l_Lean_Syntax_matchesNull(v___x_4704_, v___x_4684_);
if (v___x_4706_ == 0)
{
lean_object* v___x_4707_; lean_object* v___x_4708_; 
lean_dec(v___x_4704_);
lean_dec(v_dsimpTk_4662_);
lean_dec(v_x_4593_);
v___x_4707_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4708_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4708_, 0, v___x_4707_);
lean_ctor_set(v___x_4708_, 1, v_a_4595_);
return v___x_4708_;
}
else
{
lean_object* v_variant_x3f_4709_; lean_object* v___x_4710_; uint8_t v___x_4711_; 
v_variant_x3f_4709_ = l_Lean_Syntax_getArg(v___x_4704_, v___x_4643_);
lean_dec(v___x_4704_);
v___x_4710_ = ((lean_object*)(l_Lean_Fmt_fmtGrindErase___closed__3));
lean_inc(v_variant_x3f_4709_);
v___x_4711_ = l_Lean_Syntax_isOfKind(v_variant_x3f_4709_, v___x_4710_);
if (v___x_4711_ == 0)
{
lean_object* v___x_4712_; lean_object* v___x_4713_; 
lean_dec(v_variant_x3f_4709_);
lean_dec(v_dsimpTk_4662_);
lean_dec(v_x_4593_);
v___x_4712_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4713_, 0, v___x_4712_);
lean_ctor_set(v___x_4713_, 1, v_a_4595_);
return v___x_4713_;
}
else
{
lean_object* v___x_4714_; 
v___x_4714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4714_, 0, v_variant_x3f_4709_);
v_variant_x3f_4686_ = v___x_4714_;
v___y_4687_ = v_a_4594_;
v___y_4688_ = v_a_4595_;
goto v___jp_4685_;
}
}
}
else
{
lean_object* v___x_4715_; 
lean_dec(v___x_4704_);
v___x_4715_ = lean_box(0);
v_variant_x3f_4686_ = v___x_4715_;
v___y_4687_ = v_a_4594_;
v___y_4688_ = v_a_4595_;
goto v___jp_4685_;
}
v___jp_4601_:
{
lean_object* v___x_4611_; 
lean_inc(v___y_4606_);
v___x_4611_ = l_Lean_Fmt_fmtTSepArrayWith___redArg(v___f_4600_, v___y_4606_, v___y_4610_, v___y_4603_, v___y_4602_);
if (lean_ptr_tag(v___x_4611_) == 0)
{
lean_object* v_a_4612_; lean_object* v_a_4613_; lean_object* v___x_4614_; 
v_a_4612_ = lean_ctor_get(v___x_4611_, 0);
lean_inc(v_a_4612_);
v_a_4613_ = lean_ctor_get(v___x_4611_, 1);
lean_inc(v_a_4613_);
lean_dec_ref_known(v___x_4611_, 2);
v___x_4614_ = l_Lean_Fmt_fmt_x3f(v___y_4608_, v___y_4603_, v_a_4613_);
if (lean_ptr_tag(v___x_4614_) == 0)
{
lean_object* v_a_4615_; lean_object* v_a_4616_; lean_object* v___x_4618_; uint8_t v_isShared_4619_; uint8_t v_isSharedCheck_4633_; 
v_a_4615_ = lean_ctor_get(v___x_4614_, 0);
v_a_4616_ = lean_ctor_get(v___x_4614_, 1);
v_isSharedCheck_4633_ = !lean_is_exclusive(v___x_4614_);
if (v_isSharedCheck_4633_ == 0)
{
v___x_4618_ = v___x_4614_;
v_isShared_4619_ = v_isSharedCheck_4633_;
goto v_resetjp_4617_;
}
else
{
lean_inc(v_a_4616_);
lean_inc(v_a_4615_);
lean_dec(v___x_4614_);
v___x_4618_ = lean_box(0);
v_isShared_4619_ = v_isSharedCheck_4633_;
goto v_resetjp_4617_;
}
v_resetjp_4617_:
{
uint8_t v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4631_; 
v___x_4620_ = 0;
v___x_4621_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_4621_, 0, v___x_4620_);
lean_ctor_set_uint8(v___x_4621_, 1, v___x_4597_);
lean_inc_ref(v___y_4609_);
v___x_4622_ = l_Lean_Fmt_Layouts_collection(v___y_4609_, v___y_4605_, v_a_4612_, v_a_4615_, v___x_4621_);
lean_dec(v_a_4612_);
v___x_4623_ = lean_unsigned_to_nat(3u);
v___x_4624_ = lean_mk_empty_array_with_capacity(v___x_4623_);
v___x_4625_ = lean_array_push(v___x_4624_, v___y_4604_);
v___x_4626_ = lean_array_push(v___x_4625_, v___y_4607_);
v___x_4627_ = lean_array_push(v___x_4626_, v___x_4622_);
v___x_4628_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4628_, 0, v___x_4597_);
lean_ctor_set_uint8(v___x_4628_, 1, v___x_4620_);
lean_ctor_set_uint8(v___x_4628_, 2, v___x_4620_);
lean_ctor_set_uint8(v___x_4628_, 3, v___x_4620_);
v___x_4629_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4627_, v___x_4628_);
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 0, v___x_4629_);
v___x_4631_ = v___x_4618_;
goto v_reusejp_4630_;
}
else
{
lean_object* v_reuseFailAlloc_4632_; 
v_reuseFailAlloc_4632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4632_, 0, v___x_4629_);
lean_ctor_set(v_reuseFailAlloc_4632_, 1, v_a_4616_);
v___x_4631_ = v_reuseFailAlloc_4632_;
goto v_reusejp_4630_;
}
v_reusejp_4630_:
{
return v___x_4631_;
}
}
}
else
{
lean_dec(v_a_4612_);
lean_dec_ref(v___y_4607_);
lean_dec_ref(v___y_4605_);
lean_dec_ref(v___y_4604_);
return v___x_4614_;
}
}
else
{
lean_object* v_a_4634_; lean_object* v_a_4635_; lean_object* v___x_4637_; uint8_t v_isShared_4638_; uint8_t v_isSharedCheck_4642_; 
lean_dec(v___y_4608_);
lean_dec_ref(v___y_4607_);
lean_dec_ref(v___y_4605_);
lean_dec_ref(v___y_4604_);
v_a_4634_ = lean_ctor_get(v___x_4611_, 0);
v_a_4635_ = lean_ctor_get(v___x_4611_, 1);
v_isSharedCheck_4642_ = !lean_is_exclusive(v___x_4611_);
if (v_isSharedCheck_4642_ == 0)
{
v___x_4637_ = v___x_4611_;
v_isShared_4638_ = v_isSharedCheck_4642_;
goto v_resetjp_4636_;
}
else
{
lean_inc(v_a_4635_);
lean_inc(v_a_4634_);
lean_dec(v___x_4611_);
v___x_4637_ = lean_box(0);
v_isShared_4638_ = v_isSharedCheck_4642_;
goto v_resetjp_4636_;
}
v_resetjp_4636_:
{
lean_object* v___x_4640_; 
if (v_isShared_4638_ == 0)
{
v___x_4640_ = v___x_4637_;
goto v_reusejp_4639_;
}
else
{
lean_object* v_reuseFailAlloc_4641_; 
v_reuseFailAlloc_4641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4641_, 0, v_a_4634_);
lean_ctor_set(v_reuseFailAlloc_4641_, 1, v_a_4635_);
v___x_4640_ = v_reuseFailAlloc_4641_;
goto v_reusejp_4639_;
}
v_reusejp_4639_:
{
return v___x_4640_;
}
}
}
}
v___jp_4644_:
{
lean_object* v___x_4652_; 
v___x_4652_ = l_Lean_Fmt_fmt_x3f(v___y_4651_, v___y_4646_, v___y_4649_);
if (lean_ptr_tag(v___x_4652_) == 0)
{
lean_object* v_a_4653_; lean_object* v_a_4654_; lean_object* v___x_4655_; 
v_a_4653_ = lean_ctor_get(v___x_4652_, 0);
lean_inc(v_a_4653_);
v_a_4654_ = lean_ctor_get(v___x_4652_, 1);
lean_inc(v_a_4654_);
lean_dec_ref_known(v___x_4652_, 2);
v___x_4655_ = l_Lean_Fmt_fmt_x3f(v___y_4645_, v___y_4646_, v_a_4654_);
if (lean_ptr_tag(v___x_4655_) == 0)
{
lean_object* v_a_4656_; lean_object* v_a_4657_; lean_object* v___x_4658_; lean_object* v___x_4659_; 
v_a_4656_ = lean_ctor_get(v___x_4655_, 0);
lean_inc(v_a_4656_);
v_a_4657_ = lean_ctor_get(v___x_4655_, 1);
lean_inc(v_a_4657_);
lean_dec_ref_known(v___x_4655_, 2);
v___x_4658_ = ((lean_object*)(l_Lean_Fmt_fmtGrindInstantiate___closed__2));
v___x_4659_ = ((lean_object*)(l_Lean_Fmt_fmtGrindDSimp___closed__4));
if (!lean_is_scalar(v___y_4647_))
{
lean_object* v_val_4661_; 
v_val_4661_ = lean_ctor_get(v___y_4647_, 0);
lean_inc(v_val_4661_);
lean_dec_ref_known(v___y_4647_, 1);
v___y_4602_ = v_a_4657_;
v___y_4603_ = v___y_4646_;
v___y_4604_ = v___y_4648_;
v___y_4605_ = v_a_4656_;
v___y_4606_ = v___x_4659_;
v___y_4607_ = v_a_4653_;
v___y_4608_ = v___y_4650_;
v___y_4609_ = v___x_4658_;
v___y_4610_ = v_val_4661_;
goto v___jp_4601_;
}
else
{
lean_object* v___x_4660_; 
v___x_4660_ = ((lean_object*)(l_Lean_Fmt_fmtGrindInstantiate___closed__3));
v___y_4602_ = v_a_4657_;
v___y_4603_ = v___y_4646_;
v___y_4604_ = v___y_4648_;
v___y_4605_ = v_a_4656_;
v___y_4606_ = v___x_4659_;
v___y_4607_ = v_a_4653_;
v___y_4608_ = v___y_4650_;
v___y_4609_ = v___x_4658_;
v___y_4610_ = v___x_4660_;
goto v___jp_4601_;
}
}
else
{
lean_dec(v_a_4653_);
lean_dec(v___y_4650_);
lean_dec_ref(v___y_4648_);
lean_dec(v___y_4647_);
return v___x_4655_;
}
}
else
{
lean_dec(v___y_4650_);
lean_dec_ref(v___y_4648_);
lean_dec(v___y_4647_);
lean_dec(v___y_4645_);
return v___x_4652_;
}
}
v___jp_4663_:
{
lean_object* v___x_4670_; 
v___x_4670_ = l_Lean_Fmt_fmt(v_dsimpTk_4662_, v___y_4668_, v___y_4669_);
if (lean_ptr_tag(v___x_4670_) == 0)
{
if (!lean_is_scalar(v___y_4664_))
{
lean_object* v_a_4674_; lean_object* v_a_4675_; lean_object* v_val_4676_; lean_object* v___x_4678_; uint8_t v_isShared_4679_; uint8_t v_isSharedCheck_4683_; 
v_a_4674_ = lean_ctor_get(v___x_4670_, 0);
lean_inc(v_a_4674_);
v_a_4675_ = lean_ctor_get(v___x_4670_, 1);
lean_inc(v_a_4675_);
lean_dec_ref_known(v___x_4670_, 2);
v_val_4676_ = lean_ctor_get(v___y_4664_, 0);
v_isSharedCheck_4683_ = !lean_is_exclusive(v___y_4664_);
if (v_isSharedCheck_4683_ == 0)
{
v___x_4678_ = v___y_4664_;
v_isShared_4679_ = v_isSharedCheck_4683_;
goto v_resetjp_4677_;
}
else
{
lean_inc(v_val_4676_);
lean_dec(v___y_4664_);
v___x_4678_ = lean_box(0);
v_isShared_4679_ = v_isSharedCheck_4683_;
goto v_resetjp_4677_;
}
v_resetjp_4677_:
{
lean_object* v___x_4681_; 
if (v_isShared_4679_ == 0)
{
v___x_4681_ = v___x_4678_;
goto v_reusejp_4680_;
}
else
{
lean_object* v_reuseFailAlloc_4682_; 
v_reuseFailAlloc_4682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4682_, 0, v_val_4676_);
v___x_4681_ = v_reuseFailAlloc_4682_;
goto v_reusejp_4680_;
}
v_reusejp_4680_:
{
v___y_4645_ = v_lbTk_x3f_4665_;
v___y_4646_ = v___y_4668_;
v___y_4647_ = v_thms_x3f_4666_;
v___y_4648_ = v_a_4674_;
v___y_4649_ = v_a_4675_;
v___y_4650_ = v_rbTk_x3f_4667_;
v___y_4651_ = v___x_4681_;
goto v___jp_4644_;
}
}
}
else
{
lean_object* v_a_4671_; lean_object* v_a_4672_; lean_object* v___x_4673_; 
v_a_4671_ = lean_ctor_get(v___x_4670_, 0);
lean_inc(v_a_4671_);
v_a_4672_ = lean_ctor_get(v___x_4670_, 1);
lean_inc(v_a_4672_);
lean_dec_ref_known(v___x_4670_, 2);
v___x_4673_ = lean_box(0);
v___y_4645_ = v_lbTk_x3f_4665_;
v___y_4646_ = v___y_4668_;
v___y_4647_ = v_thms_x3f_4666_;
v___y_4648_ = v_a_4671_;
v___y_4649_ = v_a_4672_;
v___y_4650_ = v_rbTk_x3f_4667_;
v___y_4651_ = v___x_4673_;
goto v___jp_4644_;
}
}
else
{
lean_dec(v_rbTk_x3f_4667_);
lean_dec(v_thms_x3f_4666_);
lean_dec(v_lbTk_x3f_4665_);
lean_dec(v___y_4664_);
return v___x_4670_;
}
}
v___jp_4685_:
{
lean_object* v___x_4689_; lean_object* v___x_4690_; uint8_t v___x_4691_; 
v___x_4689_ = lean_unsigned_to_nat(2u);
v___x_4690_ = l_Lean_Syntax_getArg(v_x_4593_, v___x_4689_);
lean_dec(v_x_4593_);
v___x_4691_ = l_Lean_Syntax_isNone(v___x_4690_);
if (v___x_4691_ == 0)
{
lean_object* v___x_4692_; uint8_t v___x_4693_; 
v___x_4692_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_4690_);
v___x_4693_ = l_Lean_Syntax_matchesNull(v___x_4690_, v___x_4692_);
if (v___x_4693_ == 0)
{
lean_object* v___x_4694_; lean_object* v___x_4695_; 
lean_dec(v___x_4690_);
lean_dec(v_variant_x3f_4686_);
lean_dec(v_dsimpTk_4662_);
v___x_4694_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4695_, 0, v___x_4694_);
lean_ctor_set(v___x_4695_, 1, v___y_4688_);
return v___x_4695_;
}
else
{
lean_object* v_lbTk_x3f_4696_; lean_object* v___x_4697_; lean_object* v_rbTk_x3f_4698_; lean_object* v_thms_x3f_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v___x_4702_; 
v_lbTk_x3f_4696_ = l_Lean_Syntax_getArg(v___x_4690_, v___x_4643_);
v___x_4697_ = l_Lean_Syntax_getArg(v___x_4690_, v___x_4684_);
v_rbTk_x3f_4698_ = l_Lean_Syntax_getArg(v___x_4690_, v___x_4689_);
lean_dec(v___x_4690_);
v_thms_x3f_4699_ = l_Lean_Syntax_getArgs(v___x_4697_);
lean_dec(v___x_4697_);
v___x_4700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4700_, 0, v_lbTk_x3f_4696_);
v___x_4701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4701_, 0, v_thms_x3f_4699_);
v___x_4702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4702_, 0, v_rbTk_x3f_4698_);
v___y_4664_ = v_variant_x3f_4686_;
v_lbTk_x3f_4665_ = v___x_4700_;
v_thms_x3f_4666_ = v___x_4701_;
v_rbTk_x3f_4667_ = v___x_4702_;
v___y_4668_ = v___y_4687_;
v___y_4669_ = v___y_4688_;
goto v___jp_4663_;
}
}
else
{
lean_object* v___x_4703_; 
lean_dec(v___x_4690_);
v___x_4703_ = lean_box(0);
v___y_4664_ = v_variant_x3f_4686_;
v_lbTk_x3f_4665_ = v___x_4703_;
v_thms_x3f_4666_ = v___x_4703_;
v_rbTk_x3f_4667_ = v___x_4703_;
v___y_4668_ = v___y_4687_;
v___y_4669_ = v___y_4688_;
goto v___jp_4663_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindDSimp___boxed(lean_object* v_x_4716_, lean_object* v_a_4717_, lean_object* v_a_4718_){
_start:
{
lean_object* v_res_4719_; 
v_res_4719_ = l_Lean_Fmt_fmtGrindDSimp(v_x_4716_, v_a_4717_, v_a_4718_);
lean_dec_ref(v_a_4717_);
return v_res_4719_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1(){
_start:
{
lean_object* v___x_4726_; lean_object* v___x_4727_; lean_object* v___x_4728_; lean_object* v___x_4729_; 
v___x_4726_ = l_Lean_Fmt_fmtAttribute;
v___x_4727_ = ((lean_object*)(l_Lean_Fmt_fmtGrindDSimp___closed__1));
v___x_4728_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___closed__1));
v___x_4729_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindDSimp___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4726_, v___x_4727_, v___x_4728_, v___x_4729_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___boxed(lean_object* v_a_4732_){
_start:
{
lean_object* v_res_4733_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1();
v_res_4733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4733_, 0, _res.v0);
}
return v_res_4733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRw(lean_object* v_x_4747_, lean_object* v_a_4748_, lean_object* v_a_4749_){
_start:
{
lean_object* v___x_4750_; uint8_t v___x_4751_; 
v___x_4750_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRw___closed__1));
lean_inc(v_x_4747_);
v___x_4751_ = l_Lean_Syntax_isOfKind(v_x_4747_, v___x_4750_);
if (v___x_4751_ == 0)
{
lean_object* v___x_4752_; lean_object* v___x_4753_; 
lean_dec(v_x_4747_);
v___x_4752_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4753_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4753_, 0, v___x_4752_);
lean_ctor_set(v___x_4753_, 1, v_a_4749_);
return v___x_4753_;
}
else
{
lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; uint8_t v___x_4757_; 
v___x_4754_ = lean_unsigned_to_nat(1u);
v___x_4755_ = l_Lean_Syntax_getArg(v_x_4747_, v___x_4754_);
v___x_4756_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRw___closed__3));
lean_inc(v___x_4755_);
v___x_4757_ = l_Lean_Syntax_isOfKind(v___x_4755_, v___x_4756_);
if (v___x_4757_ == 0)
{
lean_object* v___x_4758_; lean_object* v___x_4759_; 
lean_dec(v___x_4755_);
lean_dec(v_x_4747_);
v___x_4758_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4759_, 0, v___x_4758_);
lean_ctor_set(v___x_4759_, 1, v_a_4749_);
return v___x_4759_;
}
else
{
lean_object* v___x_4760_; lean_object* v_rwTk_4761_; lean_object* v___x_4762_; lean_object* v___x_4763_; 
v___x_4760_ = lean_unsigned_to_nat(0u);
v_rwTk_4761_ = l_Lean_Syntax_getArg(v_x_4747_, v___x_4760_);
lean_dec(v_x_4747_);
v___x_4762_ = lean_box(0);
v___x_4763_ = l_Lean_Fmt_fmtRwLike(v_rwTk_4761_, v___x_4762_, v___x_4755_, v___x_4762_, v_a_4748_, v_a_4749_);
return v___x_4763_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindRw___boxed(lean_object* v_x_4764_, lean_object* v_a_4765_, lean_object* v_a_4766_){
_start:
{
lean_object* v_res_4767_; 
v_res_4767_ = l_Lean_Fmt_fmtGrindRw(v_x_4764_, v_a_4765_, v_a_4766_);
lean_dec_ref(v_a_4765_);
return v_res_4767_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1(){
_start:
{
lean_object* v___x_4774_; lean_object* v___x_4775_; lean_object* v___x_4776_; lean_object* v___x_4777_; 
v___x_4774_ = l_Lean_Fmt_fmtAttribute;
v___x_4775_ = ((lean_object*)(l_Lean_Fmt_fmtGrindRw___closed__1));
v___x_4776_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___closed__1));
v___x_4777_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindRw___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4774_, v___x_4775_, v___x_4776_, v___x_4777_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___boxed(lean_object* v_a_4780_){
_start:
{
lean_object* v_res_4781_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1();
v_res_4781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4781_, 0, _res.v0);
}
return v_res_4781_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindBvNormalize_spec__0(size_t v_sz_4782_, size_t v_i_4783_, lean_object* v_bs_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_){
_start:
{
uint8_t v___x_4787_; 
v___x_4787_ = lean_usize_dec_lt(v_i_4783_, v_sz_4782_);
if (v___x_4787_ == 0)
{
lean_object* v___x_4788_; 
v___x_4788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4788_, 0, v_bs_4784_);
lean_ctor_set(v___x_4788_, 1, v___y_4786_);
return v___x_4788_;
}
else
{
lean_object* v_v_4789_; lean_object* v___x_4790_; 
v_v_4789_ = lean_array_uget_borrowed(v_bs_4784_, v_i_4783_);
lean_inc(v_v_4789_);
v___x_4790_ = l_Lean_Fmt_fmt(v_v_4789_, v___y_4785_, v___y_4786_);
if (lean_ptr_tag(v___x_4790_) == 0)
{
lean_object* v_a_4791_; lean_object* v_a_4792_; lean_object* v___x_4793_; lean_object* v_bs_x27_4794_; size_t v___x_4795_; size_t v___x_4796_; lean_object* v___x_4797_; 
v_a_4791_ = lean_ctor_get(v___x_4790_, 0);
lean_inc(v_a_4791_);
v_a_4792_ = lean_ctor_get(v___x_4790_, 1);
lean_inc(v_a_4792_);
lean_dec_ref_known(v___x_4790_, 2);
v___x_4793_ = lean_unsigned_to_nat(0u);
v_bs_x27_4794_ = lean_array_uset(v_bs_4784_, v_i_4783_, v___x_4793_);
v___x_4795_ = ((size_t)1ULL);
v___x_4796_ = lean_usize_add(v_i_4783_, v___x_4795_);
v___x_4797_ = lean_array_uset(v_bs_x27_4794_, v_i_4783_, v_a_4791_);
v_i_4783_ = v___x_4796_;
v_bs_4784_ = v___x_4797_;
v___y_4786_ = v_a_4792_;
goto _start;
}
else
{
lean_object* v_a_4799_; lean_object* v_a_4800_; lean_object* v___x_4802_; uint8_t v_isShared_4803_; uint8_t v_isSharedCheck_4807_; 
lean_dec_ref(v_bs_4784_);
v_a_4799_ = lean_ctor_get(v___x_4790_, 0);
v_a_4800_ = lean_ctor_get(v___x_4790_, 1);
v_isSharedCheck_4807_ = !lean_is_exclusive(v___x_4790_);
if (v_isSharedCheck_4807_ == 0)
{
v___x_4802_ = v___x_4790_;
v_isShared_4803_ = v_isSharedCheck_4807_;
goto v_resetjp_4801_;
}
else
{
lean_inc(v_a_4800_);
lean_inc(v_a_4799_);
lean_dec(v___x_4790_);
v___x_4802_ = lean_box(0);
v_isShared_4803_ = v_isSharedCheck_4807_;
goto v_resetjp_4801_;
}
v_resetjp_4801_:
{
lean_object* v___x_4805_; 
if (v_isShared_4803_ == 0)
{
v___x_4805_ = v___x_4802_;
goto v_reusejp_4804_;
}
else
{
lean_object* v_reuseFailAlloc_4806_; 
v_reuseFailAlloc_4806_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4806_, 0, v_a_4799_);
lean_ctor_set(v_reuseFailAlloc_4806_, 1, v_a_4800_);
v___x_4805_ = v_reuseFailAlloc_4806_;
goto v_reusejp_4804_;
}
v_reusejp_4804_:
{
return v___x_4805_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindBvNormalize_spec__0___boxed(lean_object* v_sz_4808_, lean_object* v_i_4809_, lean_object* v_bs_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_){
_start:
{
size_t v_sz_boxed_4813_; size_t v_i_boxed_4814_; lean_object* v_res_4815_; 
v_sz_boxed_4813_ = lean_unbox_usize(v_sz_4808_);
lean_dec(v_sz_4808_);
v_i_boxed_4814_ = lean_unbox_usize(v_i_4809_);
lean_dec(v_i_4809_);
v_res_4815_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindBvNormalize_spec__0(v_sz_boxed_4813_, v_i_boxed_4814_, v_bs_4810_, v___y_4811_, v___y_4812_);
lean_dec_ref(v___y_4811_);
return v_res_4815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvNormalize(lean_object* v_x_4835_, lean_object* v_a_4836_, lean_object* v_a_4837_){
_start:
{
lean_object* v___x_4838_; uint8_t v___x_4839_; 
v___x_4838_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvNormalize___closed__1));
lean_inc(v_x_4835_);
v___x_4839_ = l_Lean_Syntax_isOfKind(v_x_4835_, v___x_4838_);
if (v___x_4839_ == 0)
{
lean_object* v___x_4840_; lean_object* v___x_4841_; 
lean_dec(v_x_4835_);
v___x_4840_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4841_, 0, v___x_4840_);
lean_ctor_set(v___x_4841_, 1, v_a_4837_);
return v___x_4841_;
}
else
{
lean_object* v___x_4842_; lean_object* v_cfg_4843_; lean_object* v___x_4844_; uint8_t v___x_4845_; lean_object* v___y_4847_; lean_object* v___y_4848_; lean_object* v___y_4849_; lean_object* v___y_4850_; lean_object* v___y_4851_; 
v___x_4842_ = lean_unsigned_to_nat(1u);
v_cfg_4843_ = l_Lean_Syntax_getArg(v_x_4835_, v___x_4842_);
v___x_4844_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvNormalize___closed__3));
lean_inc(v_cfg_4843_);
v___x_4845_ = l_Lean_Syntax_isOfKind(v_cfg_4843_, v___x_4844_);
if (v___x_4845_ == 0)
{
lean_object* v___x_4875_; lean_object* v___x_4876_; 
lean_dec(v_cfg_4843_);
lean_dec(v_x_4835_);
v___x_4875_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4876_, 0, v___x_4875_);
lean_ctor_set(v___x_4876_, 1, v_a_4837_);
return v___x_4876_;
}
else
{
lean_object* v___x_4877_; lean_object* v_bvNormalizeTk_4878_; lean_object* v_types_x3f_4880_; lean_object* v___y_4881_; lean_object* v___y_4882_; lean_object* v___x_4923_; lean_object* v___x_4924_; uint8_t v___x_4925_; 
v___x_4877_ = lean_unsigned_to_nat(0u);
v_bvNormalizeTk_4878_ = l_Lean_Syntax_getArg(v_x_4835_, v___x_4877_);
v___x_4923_ = lean_unsigned_to_nat(2u);
v___x_4924_ = l_Lean_Syntax_getArg(v_x_4835_, v___x_4923_);
lean_dec(v_x_4835_);
v___x_4925_ = l_Lean_Syntax_isNone(v___x_4924_);
if (v___x_4925_ == 0)
{
uint8_t v___x_4926_; 
lean_inc(v___x_4924_);
v___x_4926_ = l_Lean_Syntax_matchesNull(v___x_4924_, v___x_4842_);
if (v___x_4926_ == 0)
{
lean_object* v___x_4927_; lean_object* v___x_4928_; 
lean_dec(v___x_4924_);
lean_dec(v_bvNormalizeTk_4878_);
lean_dec(v_cfg_4843_);
v___x_4927_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4928_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4928_, 0, v___x_4927_);
lean_ctor_set(v___x_4928_, 1, v_a_4837_);
return v___x_4928_;
}
else
{
lean_object* v_types_x3f_4929_; lean_object* v___x_4930_; uint8_t v___x_4931_; 
v_types_x3f_4929_ = l_Lean_Syntax_getArg(v___x_4924_, v___x_4877_);
lean_dec(v___x_4924_);
v___x_4930_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvNormalize___closed__5));
lean_inc(v_types_x3f_4929_);
v___x_4931_ = l_Lean_Syntax_isOfKind(v_types_x3f_4929_, v___x_4930_);
if (v___x_4931_ == 0)
{
lean_object* v___x_4932_; lean_object* v___x_4933_; 
lean_dec(v_types_x3f_4929_);
lean_dec(v_bvNormalizeTk_4878_);
lean_dec(v_cfg_4843_);
v___x_4932_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4933_, 0, v___x_4932_);
lean_ctor_set(v___x_4933_, 1, v_a_4837_);
return v___x_4933_;
}
else
{
lean_object* v___x_4934_; 
v___x_4934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4934_, 0, v_types_x3f_4929_);
v_types_x3f_4880_ = v___x_4934_;
v___y_4881_ = v_a_4836_;
v___y_4882_ = v_a_4837_;
goto v___jp_4879_;
}
}
}
else
{
lean_object* v___x_4935_; 
lean_dec(v___x_4924_);
v___x_4935_ = lean_box(0);
v_types_x3f_4880_ = v___x_4935_;
v___y_4881_ = v_a_4836_;
v___y_4882_ = v_a_4837_;
goto v___jp_4879_;
}
v___jp_4879_:
{
lean_object* v___x_4883_; 
v___x_4883_ = l_Lean_Fmt_fmt(v_bvNormalizeTk_4878_, v___y_4881_, v___y_4882_);
if (lean_ptr_tag(v___x_4883_) == 0)
{
lean_object* v_a_4884_; lean_object* v_a_4885_; lean_object* v___x_4886_; 
v_a_4884_ = lean_ctor_get(v___x_4883_, 0);
lean_inc(v_a_4884_);
v_a_4885_ = lean_ctor_get(v___x_4883_, 1);
lean_inc(v_a_4885_);
lean_dec_ref_known(v___x_4883_, 2);
v___x_4886_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v_cfg_4843_, v_a_4885_);
if (lean_ptr_tag(v___x_4886_) == 0)
{
lean_object* v_a_4887_; lean_object* v_a_4888_; size_t v_sz_4889_; size_t v___x_4890_; lean_object* v___x_4891_; 
v_a_4887_ = lean_ctor_get(v___x_4886_, 0);
lean_inc(v_a_4887_);
v_a_4888_ = lean_ctor_get(v___x_4886_, 1);
lean_inc(v_a_4888_);
lean_dec_ref_known(v___x_4886_, 2);
v_sz_4889_ = lean_array_size(v_a_4887_);
v___x_4890_ = ((size_t)0ULL);
v___x_4891_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindBvNormalize_spec__0(v_sz_4889_, v___x_4890_, v_a_4887_, v___y_4881_, v_a_4888_);
if (lean_ptr_tag(v___x_4891_) == 0)
{
if (!lean_is_scalar(v_types_x3f_4880_))
{
lean_object* v_a_4895_; lean_object* v_a_4896_; lean_object* v_val_4897_; lean_object* v___x_4899_; uint8_t v_isShared_4900_; uint8_t v_isSharedCheck_4904_; 
v_a_4895_ = lean_ctor_get(v___x_4891_, 0);
lean_inc(v_a_4895_);
v_a_4896_ = lean_ctor_get(v___x_4891_, 1);
lean_inc(v_a_4896_);
lean_dec_ref_known(v___x_4891_, 2);
v_val_4897_ = lean_ctor_get(v_types_x3f_4880_, 0);
v_isSharedCheck_4904_ = !lean_is_exclusive(v_types_x3f_4880_);
if (v_isSharedCheck_4904_ == 0)
{
v___x_4899_ = v_types_x3f_4880_;
v_isShared_4900_ = v_isSharedCheck_4904_;
goto v_resetjp_4898_;
}
else
{
lean_inc(v_val_4897_);
lean_dec(v_types_x3f_4880_);
v___x_4899_ = lean_box(0);
v_isShared_4900_ = v_isSharedCheck_4904_;
goto v_resetjp_4898_;
}
v_resetjp_4898_:
{
lean_object* v___x_4902_; 
if (v_isShared_4900_ == 0)
{
v___x_4902_ = v___x_4899_;
goto v_reusejp_4901_;
}
else
{
lean_object* v_reuseFailAlloc_4903_; 
v_reuseFailAlloc_4903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4903_, 0, v_val_4897_);
v___x_4902_ = v_reuseFailAlloc_4903_;
goto v_reusejp_4901_;
}
v_reusejp_4901_:
{
v___y_4847_ = v___y_4881_;
v___y_4848_ = v_a_4884_;
v___y_4849_ = v_a_4896_;
v___y_4850_ = v_a_4895_;
v___y_4851_ = v___x_4902_;
goto v___jp_4846_;
}
}
}
else
{
lean_object* v_a_4892_; lean_object* v_a_4893_; lean_object* v___x_4894_; 
v_a_4892_ = lean_ctor_get(v___x_4891_, 0);
lean_inc(v_a_4892_);
v_a_4893_ = lean_ctor_get(v___x_4891_, 1);
lean_inc(v_a_4893_);
lean_dec_ref_known(v___x_4891_, 2);
v___x_4894_ = lean_box(0);
v___y_4847_ = v___y_4881_;
v___y_4848_ = v_a_4884_;
v___y_4849_ = v_a_4893_;
v___y_4850_ = v_a_4892_;
v___y_4851_ = v___x_4894_;
goto v___jp_4846_;
}
}
else
{
lean_object* v_a_4905_; lean_object* v_a_4906_; lean_object* v___x_4908_; uint8_t v_isShared_4909_; uint8_t v_isSharedCheck_4913_; 
lean_dec(v_a_4884_);
lean_dec(v_types_x3f_4880_);
v_a_4905_ = lean_ctor_get(v___x_4891_, 0);
v_a_4906_ = lean_ctor_get(v___x_4891_, 1);
v_isSharedCheck_4913_ = !lean_is_exclusive(v___x_4891_);
if (v_isSharedCheck_4913_ == 0)
{
v___x_4908_ = v___x_4891_;
v_isShared_4909_ = v_isSharedCheck_4913_;
goto v_resetjp_4907_;
}
else
{
lean_inc(v_a_4906_);
lean_inc(v_a_4905_);
lean_dec(v___x_4891_);
v___x_4908_ = lean_box(0);
v_isShared_4909_ = v_isSharedCheck_4913_;
goto v_resetjp_4907_;
}
v_resetjp_4907_:
{
lean_object* v___x_4911_; 
if (v_isShared_4909_ == 0)
{
v___x_4911_ = v___x_4908_;
goto v_reusejp_4910_;
}
else
{
lean_object* v_reuseFailAlloc_4912_; 
v_reuseFailAlloc_4912_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4912_, 0, v_a_4905_);
lean_ctor_set(v_reuseFailAlloc_4912_, 1, v_a_4906_);
v___x_4911_ = v_reuseFailAlloc_4912_;
goto v_reusejp_4910_;
}
v_reusejp_4910_:
{
return v___x_4911_;
}
}
}
}
else
{
lean_object* v_a_4914_; lean_object* v_a_4915_; lean_object* v___x_4917_; uint8_t v_isShared_4918_; uint8_t v_isSharedCheck_4922_; 
lean_dec(v_a_4884_);
lean_dec(v_types_x3f_4880_);
v_a_4914_ = lean_ctor_get(v___x_4886_, 0);
v_a_4915_ = lean_ctor_get(v___x_4886_, 1);
v_isSharedCheck_4922_ = !lean_is_exclusive(v___x_4886_);
if (v_isSharedCheck_4922_ == 0)
{
v___x_4917_ = v___x_4886_;
v_isShared_4918_ = v_isSharedCheck_4922_;
goto v_resetjp_4916_;
}
else
{
lean_inc(v_a_4915_);
lean_inc(v_a_4914_);
lean_dec(v___x_4886_);
v___x_4917_ = lean_box(0);
v_isShared_4918_ = v_isSharedCheck_4922_;
goto v_resetjp_4916_;
}
v_resetjp_4916_:
{
lean_object* v___x_4920_; 
if (v_isShared_4918_ == 0)
{
v___x_4920_ = v___x_4917_;
goto v_reusejp_4919_;
}
else
{
lean_object* v_reuseFailAlloc_4921_; 
v_reuseFailAlloc_4921_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4921_, 0, v_a_4914_);
lean_ctor_set(v_reuseFailAlloc_4921_, 1, v_a_4915_);
v___x_4920_ = v_reuseFailAlloc_4921_;
goto v_reusejp_4919_;
}
v_reusejp_4919_:
{
return v___x_4920_;
}
}
}
}
else
{
lean_dec(v_types_x3f_4880_);
lean_dec(v_cfg_4843_);
return v___x_4883_;
}
}
}
v___jp_4846_:
{
lean_object* v___x_4852_; 
v___x_4852_ = l_Lean_Fmt_fmt_x3f(v___y_4851_, v___y_4847_, v___y_4849_);
if (lean_ptr_tag(v___x_4852_) == 0)
{
lean_object* v_a_4853_; lean_object* v_a_4854_; lean_object* v___x_4856_; uint8_t v_isShared_4857_; uint8_t v_isSharedCheck_4874_; 
v_a_4853_ = lean_ctor_get(v___x_4852_, 0);
v_a_4854_ = lean_ctor_get(v___x_4852_, 1);
v_isSharedCheck_4874_ = !lean_is_exclusive(v___x_4852_);
if (v_isSharedCheck_4874_ == 0)
{
v___x_4856_ = v___x_4852_;
v_isShared_4857_ = v_isSharedCheck_4874_;
goto v_resetjp_4855_;
}
else
{
lean_inc(v_a_4854_);
lean_inc(v_a_4853_);
lean_dec(v___x_4852_);
v___x_4856_ = lean_box(0);
v_isShared_4857_ = v_isSharedCheck_4874_;
goto v_resetjp_4855_;
}
v_resetjp_4855_:
{
lean_object* v___x_4858_; lean_object* v___x_4859_; lean_object* v___x_4860_; uint8_t v___x_4861_; lean_object* v___x_4862_; lean_object* v___x_4863_; lean_object* v___x_4864_; lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4867_; lean_object* v___x_4868_; lean_object* v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4872_; 
v___x_4858_ = lean_mk_empty_array_with_capacity(v___x_4842_);
v___x_4859_ = lean_array_push(v___x_4858_, v___y_4848_);
v___x_4860_ = l_Array_append___redArg(v___x_4859_, v___y_4850_);
lean_dec_ref(v___y_4850_);
v___x_4861_ = 0;
v___x_4862_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4862_, 0, v___x_4845_);
lean_ctor_set_uint8(v___x_4862_, 1, v___x_4861_);
lean_ctor_set_uint8(v___x_4862_, 2, v___x_4861_);
lean_ctor_set_uint8(v___x_4862_, 3, v___x_4861_);
v___x_4863_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4860_, v___x_4862_);
v___x_4864_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4864_, 0, v___x_4863_);
lean_ctor_set_uint8(v___x_4864_, sizeof(void*)*1, v___x_4845_);
v___x_4865_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4865_, 0, v_a_4853_);
lean_ctor_set_uint8(v___x_4865_, sizeof(void*)*1, v___x_4845_);
v___x_4866_ = lean_unsigned_to_nat(2u);
v___x_4867_ = lean_mk_empty_array_with_capacity(v___x_4866_);
v___x_4868_ = lean_array_push(v___x_4867_, v___x_4864_);
v___x_4869_ = lean_array_push(v___x_4868_, v___x_4865_);
v___x_4870_ = l_Lean_Fmt_Layouts_blocks(v___x_4869_, v___x_4845_);
lean_dec_ref(v___x_4869_);
if (v_isShared_4857_ == 0)
{
lean_ctor_set(v___x_4856_, 0, v___x_4870_);
v___x_4872_ = v___x_4856_;
goto v_reusejp_4871_;
}
else
{
lean_object* v_reuseFailAlloc_4873_; 
v_reuseFailAlloc_4873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4873_, 0, v___x_4870_);
lean_ctor_set(v_reuseFailAlloc_4873_, 1, v_a_4854_);
v___x_4872_ = v_reuseFailAlloc_4873_;
goto v_reusejp_4871_;
}
v_reusejp_4871_:
{
return v___x_4872_;
}
}
}
else
{
lean_dec_ref(v___y_4850_);
lean_dec_ref(v___y_4848_);
return v___x_4852_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvNormalize___boxed(lean_object* v_x_4936_, lean_object* v_a_4937_, lean_object* v_a_4938_){
_start:
{
lean_object* v_res_4939_; 
v_res_4939_ = l_Lean_Fmt_fmtGrindBvNormalize(v_x_4936_, v_a_4937_, v_a_4938_);
lean_dec_ref(v_a_4937_);
return v_res_4939_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1(){
_start:
{
lean_object* v___x_4946_; lean_object* v___x_4947_; lean_object* v___x_4948_; lean_object* v___x_4949_; 
v___x_4946_ = l_Lean_Fmt_fmtAttribute;
v___x_4947_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvNormalize___closed__1));
v___x_4948_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___closed__1));
v___x_4949_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindBvNormalize___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4946_, v___x_4947_, v___x_4948_, v___x_4949_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___boxed(lean_object* v_a_4952_){
_start:
{
lean_object* v_res_4953_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1();
v_res_4953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4953_, 0, _res.v0);
}
return v_res_4953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvDecide(lean_object* v_x_4961_, lean_object* v_a_4962_, lean_object* v_a_4963_){
_start:
{
lean_object* v___x_4964_; uint8_t v___x_4965_; 
v___x_4964_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvDecide___closed__1));
lean_inc(v_x_4961_);
v___x_4965_ = l_Lean_Syntax_isOfKind(v_x_4961_, v___x_4964_);
if (v___x_4965_ == 0)
{
lean_object* v___x_4966_; lean_object* v___x_4967_; 
lean_dec(v_x_4961_);
v___x_4966_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4967_, 0, v___x_4966_);
lean_ctor_set(v___x_4967_, 1, v_a_4963_);
return v___x_4967_;
}
else
{
lean_object* v___x_4968_; lean_object* v_cfg_4969_; lean_object* v___x_4970_; uint8_t v___x_4971_; lean_object* v___y_4973_; lean_object* v___y_4974_; lean_object* v___y_4975_; lean_object* v___y_4976_; lean_object* v___y_4977_; 
v___x_4968_ = lean_unsigned_to_nat(1u);
v_cfg_4969_ = l_Lean_Syntax_getArg(v_x_4961_, v___x_4968_);
v___x_4970_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvNormalize___closed__3));
lean_inc(v_cfg_4969_);
v___x_4971_ = l_Lean_Syntax_isOfKind(v_cfg_4969_, v___x_4970_);
if (v___x_4971_ == 0)
{
lean_object* v___x_5001_; lean_object* v___x_5002_; 
lean_dec(v_cfg_4969_);
lean_dec(v_x_4961_);
v___x_5001_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5002_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5002_, 0, v___x_5001_);
lean_ctor_set(v___x_5002_, 1, v_a_4963_);
return v___x_5002_;
}
else
{
lean_object* v___x_5003_; lean_object* v_bvDecideTk_5004_; lean_object* v_types_x3f_5006_; lean_object* v___y_5007_; lean_object* v___y_5008_; lean_object* v___x_5049_; lean_object* v___x_5050_; uint8_t v___x_5051_; 
v___x_5003_ = lean_unsigned_to_nat(0u);
v_bvDecideTk_5004_ = l_Lean_Syntax_getArg(v_x_4961_, v___x_5003_);
v___x_5049_ = lean_unsigned_to_nat(2u);
v___x_5050_ = l_Lean_Syntax_getArg(v_x_4961_, v___x_5049_);
lean_dec(v_x_4961_);
v___x_5051_ = l_Lean_Syntax_isNone(v___x_5050_);
if (v___x_5051_ == 0)
{
uint8_t v___x_5052_; 
lean_inc(v___x_5050_);
v___x_5052_ = l_Lean_Syntax_matchesNull(v___x_5050_, v___x_4968_);
if (v___x_5052_ == 0)
{
lean_object* v___x_5053_; lean_object* v___x_5054_; 
lean_dec(v___x_5050_);
lean_dec(v_bvDecideTk_5004_);
lean_dec(v_cfg_4969_);
v___x_5053_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5054_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5054_, 0, v___x_5053_);
lean_ctor_set(v___x_5054_, 1, v_a_4963_);
return v___x_5054_;
}
else
{
lean_object* v_types_x3f_5055_; lean_object* v___x_5056_; uint8_t v___x_5057_; 
v_types_x3f_5055_ = l_Lean_Syntax_getArg(v___x_5050_, v___x_5003_);
lean_dec(v___x_5050_);
v___x_5056_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvNormalize___closed__5));
lean_inc(v_types_x3f_5055_);
v___x_5057_ = l_Lean_Syntax_isOfKind(v_types_x3f_5055_, v___x_5056_);
if (v___x_5057_ == 0)
{
lean_object* v___x_5058_; lean_object* v___x_5059_; 
lean_dec(v_types_x3f_5055_);
lean_dec(v_bvDecideTk_5004_);
lean_dec(v_cfg_4969_);
v___x_5058_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5059_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5059_, 0, v___x_5058_);
lean_ctor_set(v___x_5059_, 1, v_a_4963_);
return v___x_5059_;
}
else
{
lean_object* v___x_5060_; 
v___x_5060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5060_, 0, v_types_x3f_5055_);
v_types_x3f_5006_ = v___x_5060_;
v___y_5007_ = v_a_4962_;
v___y_5008_ = v_a_4963_;
goto v___jp_5005_;
}
}
}
else
{
lean_object* v___x_5061_; 
lean_dec(v___x_5050_);
v___x_5061_ = lean_box(0);
v_types_x3f_5006_ = v___x_5061_;
v___y_5007_ = v_a_4962_;
v___y_5008_ = v_a_4963_;
goto v___jp_5005_;
}
v___jp_5005_:
{
lean_object* v___x_5009_; 
v___x_5009_ = l_Lean_Fmt_fmt(v_bvDecideTk_5004_, v___y_5007_, v___y_5008_);
if (lean_ptr_tag(v___x_5009_) == 0)
{
lean_object* v_a_5010_; lean_object* v_a_5011_; lean_object* v___x_5012_; 
v_a_5010_ = lean_ctor_get(v___x_5009_, 0);
lean_inc(v_a_5010_);
v_a_5011_ = lean_ctor_get(v___x_5009_, 1);
lean_inc(v_a_5011_);
lean_dec_ref_known(v___x_5009_, 2);
v___x_5012_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v_cfg_4969_, v_a_5011_);
if (lean_ptr_tag(v___x_5012_) == 0)
{
lean_object* v_a_5013_; lean_object* v_a_5014_; size_t v_sz_5015_; size_t v___x_5016_; lean_object* v___x_5017_; 
v_a_5013_ = lean_ctor_get(v___x_5012_, 0);
lean_inc(v_a_5013_);
v_a_5014_ = lean_ctor_get(v___x_5012_, 1);
lean_inc(v_a_5014_);
lean_dec_ref_known(v___x_5012_, 2);
v_sz_5015_ = lean_array_size(v_a_5013_);
v___x_5016_ = ((size_t)0ULL);
v___x_5017_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindBvNormalize_spec__0(v_sz_5015_, v___x_5016_, v_a_5013_, v___y_5007_, v_a_5014_);
if (lean_ptr_tag(v___x_5017_) == 0)
{
if (!lean_is_scalar(v_types_x3f_5006_))
{
lean_object* v_a_5021_; lean_object* v_a_5022_; lean_object* v_val_5023_; lean_object* v___x_5025_; uint8_t v_isShared_5026_; uint8_t v_isSharedCheck_5030_; 
v_a_5021_ = lean_ctor_get(v___x_5017_, 0);
lean_inc(v_a_5021_);
v_a_5022_ = lean_ctor_get(v___x_5017_, 1);
lean_inc(v_a_5022_);
lean_dec_ref_known(v___x_5017_, 2);
v_val_5023_ = lean_ctor_get(v_types_x3f_5006_, 0);
v_isSharedCheck_5030_ = !lean_is_exclusive(v_types_x3f_5006_);
if (v_isSharedCheck_5030_ == 0)
{
v___x_5025_ = v_types_x3f_5006_;
v_isShared_5026_ = v_isSharedCheck_5030_;
goto v_resetjp_5024_;
}
else
{
lean_inc(v_val_5023_);
lean_dec(v_types_x3f_5006_);
v___x_5025_ = lean_box(0);
v_isShared_5026_ = v_isSharedCheck_5030_;
goto v_resetjp_5024_;
}
v_resetjp_5024_:
{
lean_object* v___x_5028_; 
if (v_isShared_5026_ == 0)
{
v___x_5028_ = v___x_5025_;
goto v_reusejp_5027_;
}
else
{
lean_object* v_reuseFailAlloc_5029_; 
v_reuseFailAlloc_5029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5029_, 0, v_val_5023_);
v___x_5028_ = v_reuseFailAlloc_5029_;
goto v_reusejp_5027_;
}
v_reusejp_5027_:
{
v___y_4973_ = v___y_5007_;
v___y_4974_ = v_a_5010_;
v___y_4975_ = v_a_5022_;
v___y_4976_ = v_a_5021_;
v___y_4977_ = v___x_5028_;
goto v___jp_4972_;
}
}
}
else
{
lean_object* v_a_5018_; lean_object* v_a_5019_; lean_object* v___x_5020_; 
v_a_5018_ = lean_ctor_get(v___x_5017_, 0);
lean_inc(v_a_5018_);
v_a_5019_ = lean_ctor_get(v___x_5017_, 1);
lean_inc(v_a_5019_);
lean_dec_ref_known(v___x_5017_, 2);
v___x_5020_ = lean_box(0);
v___y_4973_ = v___y_5007_;
v___y_4974_ = v_a_5010_;
v___y_4975_ = v_a_5019_;
v___y_4976_ = v_a_5018_;
v___y_4977_ = v___x_5020_;
goto v___jp_4972_;
}
}
else
{
lean_object* v_a_5031_; lean_object* v_a_5032_; lean_object* v___x_5034_; uint8_t v_isShared_5035_; uint8_t v_isSharedCheck_5039_; 
lean_dec(v_a_5010_);
lean_dec(v_types_x3f_5006_);
v_a_5031_ = lean_ctor_get(v___x_5017_, 0);
v_a_5032_ = lean_ctor_get(v___x_5017_, 1);
v_isSharedCheck_5039_ = !lean_is_exclusive(v___x_5017_);
if (v_isSharedCheck_5039_ == 0)
{
v___x_5034_ = v___x_5017_;
v_isShared_5035_ = v_isSharedCheck_5039_;
goto v_resetjp_5033_;
}
else
{
lean_inc(v_a_5032_);
lean_inc(v_a_5031_);
lean_dec(v___x_5017_);
v___x_5034_ = lean_box(0);
v_isShared_5035_ = v_isSharedCheck_5039_;
goto v_resetjp_5033_;
}
v_resetjp_5033_:
{
lean_object* v___x_5037_; 
if (v_isShared_5035_ == 0)
{
v___x_5037_ = v___x_5034_;
goto v_reusejp_5036_;
}
else
{
lean_object* v_reuseFailAlloc_5038_; 
v_reuseFailAlloc_5038_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5038_, 0, v_a_5031_);
lean_ctor_set(v_reuseFailAlloc_5038_, 1, v_a_5032_);
v___x_5037_ = v_reuseFailAlloc_5038_;
goto v_reusejp_5036_;
}
v_reusejp_5036_:
{
return v___x_5037_;
}
}
}
}
else
{
lean_object* v_a_5040_; lean_object* v_a_5041_; lean_object* v___x_5043_; uint8_t v_isShared_5044_; uint8_t v_isSharedCheck_5048_; 
lean_dec(v_a_5010_);
lean_dec(v_types_x3f_5006_);
v_a_5040_ = lean_ctor_get(v___x_5012_, 0);
v_a_5041_ = lean_ctor_get(v___x_5012_, 1);
v_isSharedCheck_5048_ = !lean_is_exclusive(v___x_5012_);
if (v_isSharedCheck_5048_ == 0)
{
v___x_5043_ = v___x_5012_;
v_isShared_5044_ = v_isSharedCheck_5048_;
goto v_resetjp_5042_;
}
else
{
lean_inc(v_a_5041_);
lean_inc(v_a_5040_);
lean_dec(v___x_5012_);
v___x_5043_ = lean_box(0);
v_isShared_5044_ = v_isSharedCheck_5048_;
goto v_resetjp_5042_;
}
v_resetjp_5042_:
{
lean_object* v___x_5046_; 
if (v_isShared_5044_ == 0)
{
v___x_5046_ = v___x_5043_;
goto v_reusejp_5045_;
}
else
{
lean_object* v_reuseFailAlloc_5047_; 
v_reuseFailAlloc_5047_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5047_, 0, v_a_5040_);
lean_ctor_set(v_reuseFailAlloc_5047_, 1, v_a_5041_);
v___x_5046_ = v_reuseFailAlloc_5047_;
goto v_reusejp_5045_;
}
v_reusejp_5045_:
{
return v___x_5046_;
}
}
}
}
else
{
lean_dec(v_types_x3f_5006_);
lean_dec(v_cfg_4969_);
return v___x_5009_;
}
}
}
v___jp_4972_:
{
lean_object* v___x_4978_; 
v___x_4978_ = l_Lean_Fmt_fmt_x3f(v___y_4977_, v___y_4973_, v___y_4975_);
if (lean_ptr_tag(v___x_4978_) == 0)
{
lean_object* v_a_4979_; lean_object* v_a_4980_; lean_object* v___x_4982_; uint8_t v_isShared_4983_; uint8_t v_isSharedCheck_5000_; 
v_a_4979_ = lean_ctor_get(v___x_4978_, 0);
v_a_4980_ = lean_ctor_get(v___x_4978_, 1);
v_isSharedCheck_5000_ = !lean_is_exclusive(v___x_4978_);
if (v_isSharedCheck_5000_ == 0)
{
v___x_4982_ = v___x_4978_;
v_isShared_4983_ = v_isSharedCheck_5000_;
goto v_resetjp_4981_;
}
else
{
lean_inc(v_a_4980_);
lean_inc(v_a_4979_);
lean_dec(v___x_4978_);
v___x_4982_ = lean_box(0);
v_isShared_4983_ = v_isSharedCheck_5000_;
goto v_resetjp_4981_;
}
v_resetjp_4981_:
{
lean_object* v___x_4984_; lean_object* v___x_4985_; lean_object* v___x_4986_; uint8_t v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; lean_object* v___x_4998_; 
v___x_4984_ = lean_mk_empty_array_with_capacity(v___x_4968_);
v___x_4985_ = lean_array_push(v___x_4984_, v___y_4974_);
v___x_4986_ = l_Array_append___redArg(v___x_4985_, v___y_4976_);
lean_dec_ref(v___y_4976_);
v___x_4987_ = 0;
v___x_4988_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4988_, 0, v___x_4971_);
lean_ctor_set_uint8(v___x_4988_, 1, v___x_4987_);
lean_ctor_set_uint8(v___x_4988_, 2, v___x_4987_);
lean_ctor_set_uint8(v___x_4988_, 3, v___x_4987_);
v___x_4989_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4986_, v___x_4988_);
v___x_4990_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4990_, 0, v___x_4989_);
lean_ctor_set_uint8(v___x_4990_, sizeof(void*)*1, v___x_4971_);
v___x_4991_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4991_, 0, v_a_4979_);
lean_ctor_set_uint8(v___x_4991_, sizeof(void*)*1, v___x_4971_);
v___x_4992_ = lean_unsigned_to_nat(2u);
v___x_4993_ = lean_mk_empty_array_with_capacity(v___x_4992_);
v___x_4994_ = lean_array_push(v___x_4993_, v___x_4990_);
v___x_4995_ = lean_array_push(v___x_4994_, v___x_4991_);
v___x_4996_ = l_Lean_Fmt_Layouts_blocks(v___x_4995_, v___x_4971_);
lean_dec_ref(v___x_4995_);
if (v_isShared_4983_ == 0)
{
lean_ctor_set(v___x_4982_, 0, v___x_4996_);
v___x_4998_ = v___x_4982_;
goto v_reusejp_4997_;
}
else
{
lean_object* v_reuseFailAlloc_4999_; 
v_reuseFailAlloc_4999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4999_, 0, v___x_4996_);
lean_ctor_set(v_reuseFailAlloc_4999_, 1, v_a_4980_);
v___x_4998_ = v_reuseFailAlloc_4999_;
goto v_reusejp_4997_;
}
v_reusejp_4997_:
{
return v___x_4998_;
}
}
}
else
{
lean_dec_ref(v___y_4976_);
lean_dec_ref(v___y_4974_);
return v___x_4978_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvDecide___boxed(lean_object* v_x_5062_, lean_object* v_a_5063_, lean_object* v_a_5064_){
_start:
{
lean_object* v_res_5065_; 
v_res_5065_ = l_Lean_Fmt_fmtGrindBvDecide(v_x_5062_, v_a_5063_, v_a_5064_);
lean_dec_ref(v_a_5063_);
return v_res_5065_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1(){
_start:
{
lean_object* v___x_5072_; lean_object* v___x_5073_; lean_object* v___x_5074_; lean_object* v___x_5075_; 
v___x_5072_ = l_Lean_Fmt_fmtAttribute;
v___x_5073_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvDecide___closed__1));
v___x_5074_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___closed__1));
v___x_5075_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindBvDecide___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5072_, v___x_5073_, v___x_5074_, v___x_5075_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___boxed(lean_object* v_a_5078_){
_start:
{
lean_object* v_res_5079_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1();
v_res_5079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5079_, 0, _res.v0);
}
return v_res_5079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvTrace(lean_object* v_x_5087_, lean_object* v_a_5088_, lean_object* v_a_5089_){
_start:
{
lean_object* v___x_5090_; uint8_t v___x_5091_; 
v___x_5090_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvTrace___closed__1));
lean_inc(v_x_5087_);
v___x_5091_ = l_Lean_Syntax_isOfKind(v_x_5087_, v___x_5090_);
if (v___x_5091_ == 0)
{
lean_object* v___x_5092_; lean_object* v___x_5093_; 
lean_dec(v_x_5087_);
v___x_5092_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5093_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5093_, 0, v___x_5092_);
lean_ctor_set(v___x_5093_, 1, v_a_5089_);
return v___x_5093_;
}
else
{
lean_object* v___x_5094_; lean_object* v_cfg_5095_; lean_object* v___x_5096_; uint8_t v___x_5097_; lean_object* v___y_5099_; lean_object* v___y_5100_; lean_object* v___y_5101_; lean_object* v___y_5102_; lean_object* v___y_5103_; 
v___x_5094_ = lean_unsigned_to_nat(1u);
v_cfg_5095_ = l_Lean_Syntax_getArg(v_x_5087_, v___x_5094_);
v___x_5096_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvNormalize___closed__3));
lean_inc(v_cfg_5095_);
v___x_5097_ = l_Lean_Syntax_isOfKind(v_cfg_5095_, v___x_5096_);
if (v___x_5097_ == 0)
{
lean_object* v___x_5127_; lean_object* v___x_5128_; 
lean_dec(v_cfg_5095_);
lean_dec(v_x_5087_);
v___x_5127_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5128_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5128_, 0, v___x_5127_);
lean_ctor_set(v___x_5128_, 1, v_a_5089_);
return v___x_5128_;
}
else
{
lean_object* v___x_5129_; lean_object* v_bvTraceTk_5130_; lean_object* v_types_x3f_5132_; lean_object* v___y_5133_; lean_object* v___y_5134_; lean_object* v___x_5175_; lean_object* v___x_5176_; uint8_t v___x_5177_; 
v___x_5129_ = lean_unsigned_to_nat(0u);
v_bvTraceTk_5130_ = l_Lean_Syntax_getArg(v_x_5087_, v___x_5129_);
v___x_5175_ = lean_unsigned_to_nat(2u);
v___x_5176_ = l_Lean_Syntax_getArg(v_x_5087_, v___x_5175_);
lean_dec(v_x_5087_);
v___x_5177_ = l_Lean_Syntax_isNone(v___x_5176_);
if (v___x_5177_ == 0)
{
uint8_t v___x_5178_; 
lean_inc(v___x_5176_);
v___x_5178_ = l_Lean_Syntax_matchesNull(v___x_5176_, v___x_5094_);
if (v___x_5178_ == 0)
{
lean_object* v___x_5179_; lean_object* v___x_5180_; 
lean_dec(v___x_5176_);
lean_dec(v_bvTraceTk_5130_);
lean_dec(v_cfg_5095_);
v___x_5179_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5180_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5180_, 0, v___x_5179_);
lean_ctor_set(v___x_5180_, 1, v_a_5089_);
return v___x_5180_;
}
else
{
lean_object* v_types_x3f_5181_; lean_object* v___x_5182_; uint8_t v___x_5183_; 
v_types_x3f_5181_ = l_Lean_Syntax_getArg(v___x_5176_, v___x_5129_);
lean_dec(v___x_5176_);
v___x_5182_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvNormalize___closed__5));
lean_inc(v_types_x3f_5181_);
v___x_5183_ = l_Lean_Syntax_isOfKind(v_types_x3f_5181_, v___x_5182_);
if (v___x_5183_ == 0)
{
lean_object* v___x_5184_; lean_object* v___x_5185_; 
lean_dec(v_types_x3f_5181_);
lean_dec(v_bvTraceTk_5130_);
lean_dec(v_cfg_5095_);
v___x_5184_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5185_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5185_, 0, v___x_5184_);
lean_ctor_set(v___x_5185_, 1, v_a_5089_);
return v___x_5185_;
}
else
{
lean_object* v___x_5186_; 
v___x_5186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5186_, 0, v_types_x3f_5181_);
v_types_x3f_5132_ = v___x_5186_;
v___y_5133_ = v_a_5088_;
v___y_5134_ = v_a_5089_;
goto v___jp_5131_;
}
}
}
else
{
lean_object* v___x_5187_; 
lean_dec(v___x_5176_);
v___x_5187_ = lean_box(0);
v_types_x3f_5132_ = v___x_5187_;
v___y_5133_ = v_a_5088_;
v___y_5134_ = v_a_5089_;
goto v___jp_5131_;
}
v___jp_5131_:
{
lean_object* v___x_5135_; 
v___x_5135_ = l_Lean_Fmt_fmt(v_bvTraceTk_5130_, v___y_5133_, v___y_5134_);
if (lean_ptr_tag(v___x_5135_) == 0)
{
lean_object* v_a_5136_; lean_object* v_a_5137_; lean_object* v___x_5138_; 
v_a_5136_ = lean_ctor_get(v___x_5135_, 0);
lean_inc(v_a_5136_);
v_a_5137_ = lean_ctor_get(v___x_5135_, 1);
lean_inc(v_a_5137_);
lean_dec_ref_known(v___x_5135_, 2);
v___x_5138_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v_cfg_5095_, v_a_5137_);
if (lean_ptr_tag(v___x_5138_) == 0)
{
lean_object* v_a_5139_; lean_object* v_a_5140_; size_t v_sz_5141_; size_t v___x_5142_; lean_object* v___x_5143_; 
v_a_5139_ = lean_ctor_get(v___x_5138_, 0);
lean_inc(v_a_5139_);
v_a_5140_ = lean_ctor_get(v___x_5138_, 1);
lean_inc(v_a_5140_);
lean_dec_ref_known(v___x_5138_, 2);
v_sz_5141_ = lean_array_size(v_a_5139_);
v___x_5142_ = ((size_t)0ULL);
v___x_5143_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindBvNormalize_spec__0(v_sz_5141_, v___x_5142_, v_a_5139_, v___y_5133_, v_a_5140_);
if (lean_ptr_tag(v___x_5143_) == 0)
{
if (!lean_is_scalar(v_types_x3f_5132_))
{
lean_object* v_a_5147_; lean_object* v_a_5148_; lean_object* v_val_5149_; lean_object* v___x_5151_; uint8_t v_isShared_5152_; uint8_t v_isSharedCheck_5156_; 
v_a_5147_ = lean_ctor_get(v___x_5143_, 0);
lean_inc(v_a_5147_);
v_a_5148_ = lean_ctor_get(v___x_5143_, 1);
lean_inc(v_a_5148_);
lean_dec_ref_known(v___x_5143_, 2);
v_val_5149_ = lean_ctor_get(v_types_x3f_5132_, 0);
v_isSharedCheck_5156_ = !lean_is_exclusive(v_types_x3f_5132_);
if (v_isSharedCheck_5156_ == 0)
{
v___x_5151_ = v_types_x3f_5132_;
v_isShared_5152_ = v_isSharedCheck_5156_;
goto v_resetjp_5150_;
}
else
{
lean_inc(v_val_5149_);
lean_dec(v_types_x3f_5132_);
v___x_5151_ = lean_box(0);
v_isShared_5152_ = v_isSharedCheck_5156_;
goto v_resetjp_5150_;
}
v_resetjp_5150_:
{
lean_object* v___x_5154_; 
if (v_isShared_5152_ == 0)
{
v___x_5154_ = v___x_5151_;
goto v_reusejp_5153_;
}
else
{
lean_object* v_reuseFailAlloc_5155_; 
v_reuseFailAlloc_5155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5155_, 0, v_val_5149_);
v___x_5154_ = v_reuseFailAlloc_5155_;
goto v_reusejp_5153_;
}
v_reusejp_5153_:
{
v___y_5099_ = v___y_5133_;
v___y_5100_ = v_a_5148_;
v___y_5101_ = v_a_5136_;
v___y_5102_ = v_a_5147_;
v___y_5103_ = v___x_5154_;
goto v___jp_5098_;
}
}
}
else
{
lean_object* v_a_5144_; lean_object* v_a_5145_; lean_object* v___x_5146_; 
v_a_5144_ = lean_ctor_get(v___x_5143_, 0);
lean_inc(v_a_5144_);
v_a_5145_ = lean_ctor_get(v___x_5143_, 1);
lean_inc(v_a_5145_);
lean_dec_ref_known(v___x_5143_, 2);
v___x_5146_ = lean_box(0);
v___y_5099_ = v___y_5133_;
v___y_5100_ = v_a_5145_;
v___y_5101_ = v_a_5136_;
v___y_5102_ = v_a_5144_;
v___y_5103_ = v___x_5146_;
goto v___jp_5098_;
}
}
else
{
lean_object* v_a_5157_; lean_object* v_a_5158_; lean_object* v___x_5160_; uint8_t v_isShared_5161_; uint8_t v_isSharedCheck_5165_; 
lean_dec(v_a_5136_);
lean_dec(v_types_x3f_5132_);
v_a_5157_ = lean_ctor_get(v___x_5143_, 0);
v_a_5158_ = lean_ctor_get(v___x_5143_, 1);
v_isSharedCheck_5165_ = !lean_is_exclusive(v___x_5143_);
if (v_isSharedCheck_5165_ == 0)
{
v___x_5160_ = v___x_5143_;
v_isShared_5161_ = v_isSharedCheck_5165_;
goto v_resetjp_5159_;
}
else
{
lean_inc(v_a_5158_);
lean_inc(v_a_5157_);
lean_dec(v___x_5143_);
v___x_5160_ = lean_box(0);
v_isShared_5161_ = v_isSharedCheck_5165_;
goto v_resetjp_5159_;
}
v_resetjp_5159_:
{
lean_object* v___x_5163_; 
if (v_isShared_5161_ == 0)
{
v___x_5163_ = v___x_5160_;
goto v_reusejp_5162_;
}
else
{
lean_object* v_reuseFailAlloc_5164_; 
v_reuseFailAlloc_5164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5164_, 0, v_a_5157_);
lean_ctor_set(v_reuseFailAlloc_5164_, 1, v_a_5158_);
v___x_5163_ = v_reuseFailAlloc_5164_;
goto v_reusejp_5162_;
}
v_reusejp_5162_:
{
return v___x_5163_;
}
}
}
}
else
{
lean_object* v_a_5166_; lean_object* v_a_5167_; lean_object* v___x_5169_; uint8_t v_isShared_5170_; uint8_t v_isSharedCheck_5174_; 
lean_dec(v_a_5136_);
lean_dec(v_types_x3f_5132_);
v_a_5166_ = lean_ctor_get(v___x_5138_, 0);
v_a_5167_ = lean_ctor_get(v___x_5138_, 1);
v_isSharedCheck_5174_ = !lean_is_exclusive(v___x_5138_);
if (v_isSharedCheck_5174_ == 0)
{
v___x_5169_ = v___x_5138_;
v_isShared_5170_ = v_isSharedCheck_5174_;
goto v_resetjp_5168_;
}
else
{
lean_inc(v_a_5167_);
lean_inc(v_a_5166_);
lean_dec(v___x_5138_);
v___x_5169_ = lean_box(0);
v_isShared_5170_ = v_isSharedCheck_5174_;
goto v_resetjp_5168_;
}
v_resetjp_5168_:
{
lean_object* v___x_5172_; 
if (v_isShared_5170_ == 0)
{
v___x_5172_ = v___x_5169_;
goto v_reusejp_5171_;
}
else
{
lean_object* v_reuseFailAlloc_5173_; 
v_reuseFailAlloc_5173_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5173_, 0, v_a_5166_);
lean_ctor_set(v_reuseFailAlloc_5173_, 1, v_a_5167_);
v___x_5172_ = v_reuseFailAlloc_5173_;
goto v_reusejp_5171_;
}
v_reusejp_5171_:
{
return v___x_5172_;
}
}
}
}
else
{
lean_dec(v_types_x3f_5132_);
lean_dec(v_cfg_5095_);
return v___x_5135_;
}
}
}
v___jp_5098_:
{
lean_object* v___x_5104_; 
v___x_5104_ = l_Lean_Fmt_fmt_x3f(v___y_5103_, v___y_5099_, v___y_5100_);
if (lean_ptr_tag(v___x_5104_) == 0)
{
lean_object* v_a_5105_; lean_object* v_a_5106_; lean_object* v___x_5108_; uint8_t v_isShared_5109_; uint8_t v_isSharedCheck_5126_; 
v_a_5105_ = lean_ctor_get(v___x_5104_, 0);
v_a_5106_ = lean_ctor_get(v___x_5104_, 1);
v_isSharedCheck_5126_ = !lean_is_exclusive(v___x_5104_);
if (v_isSharedCheck_5126_ == 0)
{
v___x_5108_ = v___x_5104_;
v_isShared_5109_ = v_isSharedCheck_5126_;
goto v_resetjp_5107_;
}
else
{
lean_inc(v_a_5106_);
lean_inc(v_a_5105_);
lean_dec(v___x_5104_);
v___x_5108_ = lean_box(0);
v_isShared_5109_ = v_isSharedCheck_5126_;
goto v_resetjp_5107_;
}
v_resetjp_5107_:
{
lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v___x_5112_; uint8_t v___x_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; lean_object* v___x_5117_; lean_object* v___x_5118_; lean_object* v___x_5119_; lean_object* v___x_5120_; lean_object* v___x_5121_; lean_object* v___x_5122_; lean_object* v___x_5124_; 
v___x_5110_ = lean_mk_empty_array_with_capacity(v___x_5094_);
v___x_5111_ = lean_array_push(v___x_5110_, v___y_5101_);
v___x_5112_ = l_Array_append___redArg(v___x_5111_, v___y_5102_);
lean_dec_ref(v___y_5102_);
v___x_5113_ = 0;
v___x_5114_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_5114_, 0, v___x_5097_);
lean_ctor_set_uint8(v___x_5114_, 1, v___x_5113_);
lean_ctor_set_uint8(v___x_5114_, 2, v___x_5113_);
lean_ctor_set_uint8(v___x_5114_, 3, v___x_5113_);
v___x_5115_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_5112_, v___x_5114_);
v___x_5116_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5116_, 0, v___x_5115_);
lean_ctor_set_uint8(v___x_5116_, sizeof(void*)*1, v___x_5097_);
v___x_5117_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5117_, 0, v_a_5105_);
lean_ctor_set_uint8(v___x_5117_, sizeof(void*)*1, v___x_5097_);
v___x_5118_ = lean_unsigned_to_nat(2u);
v___x_5119_ = lean_mk_empty_array_with_capacity(v___x_5118_);
v___x_5120_ = lean_array_push(v___x_5119_, v___x_5116_);
v___x_5121_ = lean_array_push(v___x_5120_, v___x_5117_);
v___x_5122_ = l_Lean_Fmt_Layouts_blocks(v___x_5121_, v___x_5097_);
lean_dec_ref(v___x_5121_);
if (v_isShared_5109_ == 0)
{
lean_ctor_set(v___x_5108_, 0, v___x_5122_);
v___x_5124_ = v___x_5108_;
goto v_reusejp_5123_;
}
else
{
lean_object* v_reuseFailAlloc_5125_; 
v_reuseFailAlloc_5125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5125_, 0, v___x_5122_);
lean_ctor_set(v_reuseFailAlloc_5125_, 1, v_a_5106_);
v___x_5124_ = v_reuseFailAlloc_5125_;
goto v_reusejp_5123_;
}
v_reusejp_5123_:
{
return v___x_5124_;
}
}
}
else
{
lean_dec_ref(v___y_5102_);
lean_dec_ref(v___y_5101_);
return v___x_5104_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvTrace___boxed(lean_object* v_x_5188_, lean_object* v_a_5189_, lean_object* v_a_5190_){
_start:
{
lean_object* v_res_5191_; 
v_res_5191_ = l_Lean_Fmt_fmtGrindBvTrace(v_x_5188_, v_a_5189_, v_a_5190_);
lean_dec_ref(v_a_5189_);
return v_res_5191_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1(){
_start:
{
lean_object* v___x_5198_; lean_object* v___x_5199_; lean_object* v___x_5200_; lean_object* v___x_5201_; 
v___x_5198_ = l_Lean_Fmt_fmtAttribute;
v___x_5199_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvTrace___closed__1));
v___x_5200_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___closed__1));
v___x_5201_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindBvTrace___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5198_, v___x_5199_, v___x_5200_, v___x_5201_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___boxed(lean_object* v_a_5204_){
_start:
{
lean_object* v_res_5205_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1();
v_res_5205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5205_, 0, _res.v0);
}
return v_res_5205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvCheck(lean_object* v_x_5213_, lean_object* v_a_5214_, lean_object* v_a_5215_){
_start:
{
lean_object* v___x_5216_; uint8_t v___x_5217_; 
v___x_5216_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvCheck___closed__1));
lean_inc(v_x_5213_);
v___x_5217_ = l_Lean_Syntax_isOfKind(v_x_5213_, v___x_5216_);
if (v___x_5217_ == 0)
{
lean_object* v___x_5218_; lean_object* v___x_5219_; 
lean_dec(v_x_5213_);
v___x_5218_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5219_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5219_, 0, v___x_5218_);
lean_ctor_set(v___x_5219_, 1, v_a_5215_);
return v___x_5219_;
}
else
{
lean_object* v___x_5220_; lean_object* v_cfg_5221_; lean_object* v___x_5222_; uint8_t v___x_5223_; lean_object* v___y_5225_; lean_object* v___y_5226_; lean_object* v___y_5227_; lean_object* v___y_5228_; lean_object* v___y_5229_; lean_object* v___y_5230_; lean_object* v___y_5231_; 
v___x_5220_ = lean_unsigned_to_nat(1u);
v_cfg_5221_ = l_Lean_Syntax_getArg(v_x_5213_, v___x_5220_);
v___x_5222_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvNormalize___closed__3));
lean_inc(v_cfg_5221_);
v___x_5223_ = l_Lean_Syntax_isOfKind(v_cfg_5221_, v___x_5222_);
if (v___x_5223_ == 0)
{
lean_object* v___x_5259_; lean_object* v___x_5260_; 
lean_dec(v_cfg_5221_);
lean_dec(v_x_5213_);
v___x_5259_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5260_, 0, v___x_5259_);
lean_ctor_set(v___x_5260_, 1, v_a_5215_);
return v___x_5260_;
}
else
{
lean_object* v___x_5261_; lean_object* v_bvCheckTk_5262_; lean_object* v_types_x3f_5264_; lean_object* v___y_5265_; lean_object* v___y_5266_; lean_object* v___x_5313_; lean_object* v___x_5314_; uint8_t v___x_5315_; 
v___x_5261_ = lean_unsigned_to_nat(0u);
v_bvCheckTk_5262_ = l_Lean_Syntax_getArg(v_x_5213_, v___x_5261_);
v___x_5313_ = lean_unsigned_to_nat(2u);
v___x_5314_ = l_Lean_Syntax_getArg(v_x_5213_, v___x_5313_);
v___x_5315_ = l_Lean_Syntax_isNone(v___x_5314_);
if (v___x_5315_ == 0)
{
uint8_t v___x_5316_; 
lean_inc(v___x_5314_);
v___x_5316_ = l_Lean_Syntax_matchesNull(v___x_5314_, v___x_5220_);
if (v___x_5316_ == 0)
{
lean_object* v___x_5317_; lean_object* v___x_5318_; 
lean_dec(v___x_5314_);
lean_dec(v_bvCheckTk_5262_);
lean_dec(v_cfg_5221_);
lean_dec(v_x_5213_);
v___x_5317_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5318_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5318_, 0, v___x_5317_);
lean_ctor_set(v___x_5318_, 1, v_a_5215_);
return v___x_5318_;
}
else
{
lean_object* v_types_x3f_5319_; lean_object* v___x_5320_; uint8_t v___x_5321_; 
v_types_x3f_5319_ = l_Lean_Syntax_getArg(v___x_5314_, v___x_5261_);
lean_dec(v___x_5314_);
v___x_5320_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvNormalize___closed__5));
lean_inc(v_types_x3f_5319_);
v___x_5321_ = l_Lean_Syntax_isOfKind(v_types_x3f_5319_, v___x_5320_);
if (v___x_5321_ == 0)
{
lean_object* v___x_5322_; lean_object* v___x_5323_; 
lean_dec(v_types_x3f_5319_);
lean_dec(v_bvCheckTk_5262_);
lean_dec(v_cfg_5221_);
lean_dec(v_x_5213_);
v___x_5322_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5323_, 0, v___x_5322_);
lean_ctor_set(v___x_5323_, 1, v_a_5215_);
return v___x_5323_;
}
else
{
lean_object* v___x_5324_; 
v___x_5324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5324_, 0, v_types_x3f_5319_);
v_types_x3f_5264_ = v___x_5324_;
v___y_5265_ = v_a_5214_;
v___y_5266_ = v_a_5215_;
goto v___jp_5263_;
}
}
}
else
{
lean_object* v___x_5325_; 
lean_dec(v___x_5314_);
v___x_5325_ = lean_box(0);
v_types_x3f_5264_ = v___x_5325_;
v___y_5265_ = v_a_5214_;
v___y_5266_ = v_a_5215_;
goto v___jp_5263_;
}
v___jp_5263_:
{
lean_object* v___x_5267_; lean_object* v___x_5268_; lean_object* v___x_5269_; uint8_t v___x_5270_; 
v___x_5267_ = lean_unsigned_to_nat(3u);
v___x_5268_ = l_Lean_Syntax_getArg(v_x_5213_, v___x_5267_);
lean_dec(v_x_5213_);
v___x_5269_ = ((lean_object*)(l_Lean_Fmt_fmtGrindFail___closed__3));
lean_inc(v___x_5268_);
v___x_5270_ = l_Lean_Syntax_isOfKind(v___x_5268_, v___x_5269_);
if (v___x_5270_ == 0)
{
lean_object* v___x_5271_; lean_object* v___x_5272_; 
lean_dec(v___x_5268_);
lean_dec(v_types_x3f_5264_);
lean_dec(v_bvCheckTk_5262_);
lean_dec(v_cfg_5221_);
v___x_5271_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5272_, 0, v___x_5271_);
lean_ctor_set(v___x_5272_, 1, v___y_5266_);
return v___x_5272_;
}
else
{
lean_object* v___x_5273_; 
v___x_5273_ = l_Lean_Fmt_fmt(v_bvCheckTk_5262_, v___y_5265_, v___y_5266_);
if (lean_ptr_tag(v___x_5273_) == 0)
{
lean_object* v_a_5274_; lean_object* v_a_5275_; lean_object* v___x_5276_; 
v_a_5274_ = lean_ctor_get(v___x_5273_, 0);
lean_inc(v_a_5274_);
v_a_5275_ = lean_ctor_get(v___x_5273_, 1);
lean_inc(v_a_5275_);
lean_dec_ref_known(v___x_5273_, 2);
v___x_5276_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v_cfg_5221_, v_a_5275_);
if (lean_ptr_tag(v___x_5276_) == 0)
{
lean_object* v_a_5277_; lean_object* v_a_5278_; size_t v_sz_5279_; size_t v___x_5280_; lean_object* v___x_5281_; 
v_a_5277_ = lean_ctor_get(v___x_5276_, 0);
lean_inc(v_a_5277_);
v_a_5278_ = lean_ctor_get(v___x_5276_, 1);
lean_inc(v_a_5278_);
lean_dec_ref_known(v___x_5276_, 2);
v_sz_5279_ = lean_array_size(v_a_5277_);
v___x_5280_ = ((size_t)0ULL);
v___x_5281_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindBvNormalize_spec__0(v_sz_5279_, v___x_5280_, v_a_5277_, v___y_5265_, v_a_5278_);
if (lean_ptr_tag(v___x_5281_) == 0)
{
if (!lean_is_scalar(v_types_x3f_5264_))
{
lean_object* v_a_5285_; lean_object* v_a_5286_; lean_object* v_val_5287_; lean_object* v___x_5289_; uint8_t v_isShared_5290_; uint8_t v_isSharedCheck_5294_; 
v_a_5285_ = lean_ctor_get(v___x_5281_, 0);
lean_inc(v_a_5285_);
v_a_5286_ = lean_ctor_get(v___x_5281_, 1);
lean_inc(v_a_5286_);
lean_dec_ref_known(v___x_5281_, 2);
v_val_5287_ = lean_ctor_get(v_types_x3f_5264_, 0);
v_isSharedCheck_5294_ = !lean_is_exclusive(v_types_x3f_5264_);
if (v_isSharedCheck_5294_ == 0)
{
v___x_5289_ = v_types_x3f_5264_;
v_isShared_5290_ = v_isSharedCheck_5294_;
goto v_resetjp_5288_;
}
else
{
lean_inc(v_val_5287_);
lean_dec(v_types_x3f_5264_);
v___x_5289_ = lean_box(0);
v_isShared_5290_ = v_isSharedCheck_5294_;
goto v_resetjp_5288_;
}
v_resetjp_5288_:
{
lean_object* v___x_5292_; 
if (v_isShared_5290_ == 0)
{
v___x_5292_ = v___x_5289_;
goto v_reusejp_5291_;
}
else
{
lean_object* v_reuseFailAlloc_5293_; 
v_reuseFailAlloc_5293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5293_, 0, v_val_5287_);
v___x_5292_ = v_reuseFailAlloc_5293_;
goto v_reusejp_5291_;
}
v_reusejp_5291_:
{
v___y_5225_ = v___y_5265_;
v___y_5226_ = v_a_5274_;
v___y_5227_ = v_a_5285_;
v___y_5228_ = v_a_5286_;
v___y_5229_ = v___x_5267_;
v___y_5230_ = v___x_5268_;
v___y_5231_ = v___x_5292_;
goto v___jp_5224_;
}
}
}
else
{
lean_object* v_a_5282_; lean_object* v_a_5283_; lean_object* v___x_5284_; 
v_a_5282_ = lean_ctor_get(v___x_5281_, 0);
lean_inc(v_a_5282_);
v_a_5283_ = lean_ctor_get(v___x_5281_, 1);
lean_inc(v_a_5283_);
lean_dec_ref_known(v___x_5281_, 2);
v___x_5284_ = lean_box(0);
v___y_5225_ = v___y_5265_;
v___y_5226_ = v_a_5274_;
v___y_5227_ = v_a_5282_;
v___y_5228_ = v_a_5283_;
v___y_5229_ = v___x_5267_;
v___y_5230_ = v___x_5268_;
v___y_5231_ = v___x_5284_;
goto v___jp_5224_;
}
}
else
{
lean_object* v_a_5295_; lean_object* v_a_5296_; lean_object* v___x_5298_; uint8_t v_isShared_5299_; uint8_t v_isSharedCheck_5303_; 
lean_dec(v_a_5274_);
lean_dec(v___x_5268_);
lean_dec(v_types_x3f_5264_);
v_a_5295_ = lean_ctor_get(v___x_5281_, 0);
v_a_5296_ = lean_ctor_get(v___x_5281_, 1);
v_isSharedCheck_5303_ = !lean_is_exclusive(v___x_5281_);
if (v_isSharedCheck_5303_ == 0)
{
v___x_5298_ = v___x_5281_;
v_isShared_5299_ = v_isSharedCheck_5303_;
goto v_resetjp_5297_;
}
else
{
lean_inc(v_a_5296_);
lean_inc(v_a_5295_);
lean_dec(v___x_5281_);
v___x_5298_ = lean_box(0);
v_isShared_5299_ = v_isSharedCheck_5303_;
goto v_resetjp_5297_;
}
v_resetjp_5297_:
{
lean_object* v___x_5301_; 
if (v_isShared_5299_ == 0)
{
v___x_5301_ = v___x_5298_;
goto v_reusejp_5300_;
}
else
{
lean_object* v_reuseFailAlloc_5302_; 
v_reuseFailAlloc_5302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5302_, 0, v_a_5295_);
lean_ctor_set(v_reuseFailAlloc_5302_, 1, v_a_5296_);
v___x_5301_ = v_reuseFailAlloc_5302_;
goto v_reusejp_5300_;
}
v_reusejp_5300_:
{
return v___x_5301_;
}
}
}
}
else
{
lean_object* v_a_5304_; lean_object* v_a_5305_; lean_object* v___x_5307_; uint8_t v_isShared_5308_; uint8_t v_isSharedCheck_5312_; 
lean_dec(v_a_5274_);
lean_dec(v___x_5268_);
lean_dec(v_types_x3f_5264_);
v_a_5304_ = lean_ctor_get(v___x_5276_, 0);
v_a_5305_ = lean_ctor_get(v___x_5276_, 1);
v_isSharedCheck_5312_ = !lean_is_exclusive(v___x_5276_);
if (v_isSharedCheck_5312_ == 0)
{
v___x_5307_ = v___x_5276_;
v_isShared_5308_ = v_isSharedCheck_5312_;
goto v_resetjp_5306_;
}
else
{
lean_inc(v_a_5305_);
lean_inc(v_a_5304_);
lean_dec(v___x_5276_);
v___x_5307_ = lean_box(0);
v_isShared_5308_ = v_isSharedCheck_5312_;
goto v_resetjp_5306_;
}
v_resetjp_5306_:
{
lean_object* v___x_5310_; 
if (v_isShared_5308_ == 0)
{
v___x_5310_ = v___x_5307_;
goto v_reusejp_5309_;
}
else
{
lean_object* v_reuseFailAlloc_5311_; 
v_reuseFailAlloc_5311_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5311_, 0, v_a_5304_);
lean_ctor_set(v_reuseFailAlloc_5311_, 1, v_a_5305_);
v___x_5310_ = v_reuseFailAlloc_5311_;
goto v_reusejp_5309_;
}
v_reusejp_5309_:
{
return v___x_5310_;
}
}
}
}
else
{
lean_dec(v___x_5268_);
lean_dec(v_types_x3f_5264_);
lean_dec(v_cfg_5221_);
return v___x_5273_;
}
}
}
}
v___jp_5224_:
{
lean_object* v___x_5232_; 
v___x_5232_ = l_Lean_Fmt_fmt_x3f(v___y_5231_, v___y_5225_, v___y_5228_);
if (lean_ptr_tag(v___x_5232_) == 0)
{
lean_object* v_a_5233_; lean_object* v_a_5234_; lean_object* v___x_5235_; 
v_a_5233_ = lean_ctor_get(v___x_5232_, 0);
lean_inc(v_a_5233_);
v_a_5234_ = lean_ctor_get(v___x_5232_, 1);
lean_inc(v_a_5234_);
lean_dec_ref_known(v___x_5232_, 2);
v___x_5235_ = l_Lean_Fmt_fmt(v___y_5230_, v___y_5225_, v_a_5234_);
if (lean_ptr_tag(v___x_5235_) == 0)
{
lean_object* v_a_5236_; lean_object* v_a_5237_; lean_object* v___x_5239_; uint8_t v_isShared_5240_; uint8_t v_isSharedCheck_5258_; 
v_a_5236_ = lean_ctor_get(v___x_5235_, 0);
v_a_5237_ = lean_ctor_get(v___x_5235_, 1);
v_isSharedCheck_5258_ = !lean_is_exclusive(v___x_5235_);
if (v_isSharedCheck_5258_ == 0)
{
v___x_5239_ = v___x_5235_;
v_isShared_5240_ = v_isSharedCheck_5258_;
goto v_resetjp_5238_;
}
else
{
lean_inc(v_a_5237_);
lean_inc(v_a_5236_);
lean_dec(v___x_5235_);
v___x_5239_ = lean_box(0);
v_isShared_5240_ = v_isSharedCheck_5258_;
goto v_resetjp_5238_;
}
v_resetjp_5238_:
{
lean_object* v___x_5241_; lean_object* v___x_5242_; lean_object* v___x_5243_; uint8_t v___x_5244_; lean_object* v___x_5245_; lean_object* v___x_5246_; lean_object* v___x_5247_; lean_object* v___x_5248_; lean_object* v___x_5249_; lean_object* v___x_5250_; lean_object* v___x_5251_; lean_object* v___x_5252_; lean_object* v___x_5253_; lean_object* v___x_5254_; lean_object* v___x_5256_; 
v___x_5241_ = lean_mk_empty_array_with_capacity(v___x_5220_);
v___x_5242_ = lean_array_push(v___x_5241_, v___y_5226_);
v___x_5243_ = l_Array_append___redArg(v___x_5242_, v___y_5227_);
lean_dec_ref(v___y_5227_);
v___x_5244_ = 0;
v___x_5245_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_5245_, 0, v___x_5223_);
lean_ctor_set_uint8(v___x_5245_, 1, v___x_5244_);
lean_ctor_set_uint8(v___x_5245_, 2, v___x_5244_);
lean_ctor_set_uint8(v___x_5245_, 3, v___x_5244_);
v___x_5246_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_5243_, v___x_5245_);
v___x_5247_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5247_, 0, v___x_5246_);
lean_ctor_set_uint8(v___x_5247_, sizeof(void*)*1, v___x_5223_);
v___x_5248_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5248_, 0, v_a_5233_);
lean_ctor_set_uint8(v___x_5248_, sizeof(void*)*1, v___x_5223_);
v___x_5249_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5249_, 0, v_a_5236_);
lean_ctor_set_uint8(v___x_5249_, sizeof(void*)*1, v___x_5223_);
v___x_5250_ = lean_mk_empty_array_with_capacity(v___y_5229_);
v___x_5251_ = lean_array_push(v___x_5250_, v___x_5247_);
v___x_5252_ = lean_array_push(v___x_5251_, v___x_5248_);
v___x_5253_ = lean_array_push(v___x_5252_, v___x_5249_);
v___x_5254_ = l_Lean_Fmt_Layouts_blocks(v___x_5253_, v___x_5223_);
lean_dec_ref(v___x_5253_);
if (v_isShared_5240_ == 0)
{
lean_ctor_set(v___x_5239_, 0, v___x_5254_);
v___x_5256_ = v___x_5239_;
goto v_reusejp_5255_;
}
else
{
lean_object* v_reuseFailAlloc_5257_; 
v_reuseFailAlloc_5257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5257_, 0, v___x_5254_);
lean_ctor_set(v_reuseFailAlloc_5257_, 1, v_a_5237_);
v___x_5256_ = v_reuseFailAlloc_5257_;
goto v_reusejp_5255_;
}
v_reusejp_5255_:
{
return v___x_5256_;
}
}
}
else
{
lean_dec(v_a_5233_);
lean_dec_ref(v___y_5227_);
lean_dec_ref(v___y_5226_);
return v___x_5235_;
}
}
else
{
lean_dec(v___y_5230_);
lean_dec_ref(v___y_5227_);
lean_dec_ref(v___y_5226_);
return v___x_5232_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvCheck___boxed(lean_object* v_x_5326_, lean_object* v_a_5327_, lean_object* v_a_5328_){
_start:
{
lean_object* v_res_5329_; 
v_res_5329_ = l_Lean_Fmt_fmtGrindBvCheck(v_x_5326_, v_a_5327_, v_a_5328_);
lean_dec_ref(v_a_5327_);
return v_res_5329_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1(){
_start:
{
lean_object* v___x_5336_; lean_object* v___x_5337_; lean_object* v___x_5338_; lean_object* v___x_5339_; 
v___x_5336_ = l_Lean_Fmt_fmtAttribute;
v___x_5337_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvCheck___closed__1));
v___x_5338_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___closed__1));
v___x_5339_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindBvCheck___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5336_, v___x_5337_, v___x_5338_, v___x_5339_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___boxed(lean_object* v_a_5342_){
_start:
{
lean_object* v_res_5343_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1();
v_res_5343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5343_, 0, _res.v0);
}
return v_res_5343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvDecidePush(lean_object* v_x_5351_, lean_object* v_a_5352_, lean_object* v_a_5353_){
_start:
{
lean_object* v___x_5354_; uint8_t v___x_5355_; 
v___x_5354_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvDecidePush___closed__1));
lean_inc(v_x_5351_);
v___x_5355_ = l_Lean_Syntax_isOfKind(v_x_5351_, v___x_5354_);
if (v___x_5355_ == 0)
{
lean_object* v___x_5356_; lean_object* v___x_5357_; 
lean_dec(v_x_5351_);
v___x_5356_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5357_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5357_, 0, v___x_5356_);
lean_ctor_set(v___x_5357_, 1, v_a_5353_);
return v___x_5357_;
}
else
{
lean_object* v___x_5358_; lean_object* v_cfg_5359_; lean_object* v___x_5360_; uint8_t v___x_5361_; 
v___x_5358_ = lean_unsigned_to_nat(1u);
v_cfg_5359_ = l_Lean_Syntax_getArg(v_x_5351_, v___x_5358_);
v___x_5360_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvNormalize___closed__3));
lean_inc(v_cfg_5359_);
v___x_5361_ = l_Lean_Syntax_isOfKind(v_cfg_5359_, v___x_5360_);
if (v___x_5361_ == 0)
{
lean_object* v___x_5362_; lean_object* v___x_5363_; 
lean_dec(v_cfg_5359_);
lean_dec(v_x_5351_);
v___x_5362_ = l_Lean_Fmt_Error_partialFormatter;
v___x_5363_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5363_, 0, v___x_5362_);
lean_ctor_set(v___x_5363_, 1, v_a_5353_);
return v___x_5363_;
}
else
{
lean_object* v___x_5364_; lean_object* v_bvDecidePushTk_5365_; lean_object* v___x_5366_; 
v___x_5364_ = lean_unsigned_to_nat(0u);
v_bvDecidePushTk_5365_ = l_Lean_Syntax_getArg(v_x_5351_, v___x_5364_);
lean_dec(v_x_5351_);
v___x_5366_ = l_Lean_Fmt_fmt(v_bvDecidePushTk_5365_, v_a_5352_, v_a_5353_);
if (lean_ptr_tag(v___x_5366_) == 0)
{
lean_object* v_a_5367_; lean_object* v_a_5368_; lean_object* v___x_5369_; 
v_a_5367_ = lean_ctor_get(v___x_5366_, 0);
lean_inc(v_a_5367_);
v_a_5368_ = lean_ctor_get(v___x_5366_, 1);
lean_inc(v_a_5368_);
lean_dec_ref_known(v___x_5366_, 2);
v___x_5369_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v_cfg_5359_, v_a_5368_);
if (lean_ptr_tag(v___x_5369_) == 0)
{
lean_object* v_a_5370_; lean_object* v_a_5371_; size_t v_sz_5372_; size_t v___x_5373_; lean_object* v___x_5374_; 
v_a_5370_ = lean_ctor_get(v___x_5369_, 0);
lean_inc(v_a_5370_);
v_a_5371_ = lean_ctor_get(v___x_5369_, 1);
lean_inc(v_a_5371_);
lean_dec_ref_known(v___x_5369_, 2);
v_sz_5372_ = lean_array_size(v_a_5370_);
v___x_5373_ = ((size_t)0ULL);
v___x_5374_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtGrindBvNormalize_spec__0(v_sz_5372_, v___x_5373_, v_a_5370_, v_a_5352_, v_a_5371_);
if (lean_ptr_tag(v___x_5374_) == 0)
{
lean_object* v_a_5375_; lean_object* v_a_5376_; lean_object* v___x_5378_; uint8_t v_isShared_5379_; uint8_t v_isSharedCheck_5389_; 
v_a_5375_ = lean_ctor_get(v___x_5374_, 0);
v_a_5376_ = lean_ctor_get(v___x_5374_, 1);
v_isSharedCheck_5389_ = !lean_is_exclusive(v___x_5374_);
if (v_isSharedCheck_5389_ == 0)
{
v___x_5378_ = v___x_5374_;
v_isShared_5379_ = v_isSharedCheck_5389_;
goto v_resetjp_5377_;
}
else
{
lean_inc(v_a_5376_);
lean_inc(v_a_5375_);
lean_dec(v___x_5374_);
v___x_5378_ = lean_box(0);
v_isShared_5379_ = v_isSharedCheck_5389_;
goto v_resetjp_5377_;
}
v_resetjp_5377_:
{
lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; uint8_t v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5387_; 
v___x_5380_ = lean_mk_empty_array_with_capacity(v___x_5358_);
v___x_5381_ = lean_array_push(v___x_5380_, v_a_5367_);
v___x_5382_ = l_Array_append___redArg(v___x_5381_, v_a_5375_);
lean_dec(v_a_5375_);
v___x_5383_ = 0;
v___x_5384_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_5384_, 0, v___x_5361_);
lean_ctor_set_uint8(v___x_5384_, 1, v___x_5383_);
lean_ctor_set_uint8(v___x_5384_, 2, v___x_5383_);
lean_ctor_set_uint8(v___x_5384_, 3, v___x_5383_);
v___x_5385_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_5382_, v___x_5384_);
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 0, v___x_5385_);
v___x_5387_ = v___x_5378_;
goto v_reusejp_5386_;
}
else
{
lean_object* v_reuseFailAlloc_5388_; 
v_reuseFailAlloc_5388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5388_, 0, v___x_5385_);
lean_ctor_set(v_reuseFailAlloc_5388_, 1, v_a_5376_);
v___x_5387_ = v_reuseFailAlloc_5388_;
goto v_reusejp_5386_;
}
v_reusejp_5386_:
{
return v___x_5387_;
}
}
}
else
{
lean_object* v_a_5390_; lean_object* v_a_5391_; lean_object* v___x_5393_; uint8_t v_isShared_5394_; uint8_t v_isSharedCheck_5398_; 
lean_dec(v_a_5367_);
v_a_5390_ = lean_ctor_get(v___x_5374_, 0);
v_a_5391_ = lean_ctor_get(v___x_5374_, 1);
v_isSharedCheck_5398_ = !lean_is_exclusive(v___x_5374_);
if (v_isSharedCheck_5398_ == 0)
{
v___x_5393_ = v___x_5374_;
v_isShared_5394_ = v_isSharedCheck_5398_;
goto v_resetjp_5392_;
}
else
{
lean_inc(v_a_5391_);
lean_inc(v_a_5390_);
lean_dec(v___x_5374_);
v___x_5393_ = lean_box(0);
v_isShared_5394_ = v_isSharedCheck_5398_;
goto v_resetjp_5392_;
}
v_resetjp_5392_:
{
lean_object* v___x_5396_; 
if (v_isShared_5394_ == 0)
{
v___x_5396_ = v___x_5393_;
goto v_reusejp_5395_;
}
else
{
lean_object* v_reuseFailAlloc_5397_; 
v_reuseFailAlloc_5397_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5397_, 0, v_a_5390_);
lean_ctor_set(v_reuseFailAlloc_5397_, 1, v_a_5391_);
v___x_5396_ = v_reuseFailAlloc_5397_;
goto v_reusejp_5395_;
}
v_reusejp_5395_:
{
return v___x_5396_;
}
}
}
}
else
{
lean_object* v_a_5399_; lean_object* v_a_5400_; lean_object* v___x_5402_; uint8_t v_isShared_5403_; uint8_t v_isSharedCheck_5407_; 
lean_dec(v_a_5367_);
v_a_5399_ = lean_ctor_get(v___x_5369_, 0);
v_a_5400_ = lean_ctor_get(v___x_5369_, 1);
v_isSharedCheck_5407_ = !lean_is_exclusive(v___x_5369_);
if (v_isSharedCheck_5407_ == 0)
{
v___x_5402_ = v___x_5369_;
v_isShared_5403_ = v_isSharedCheck_5407_;
goto v_resetjp_5401_;
}
else
{
lean_inc(v_a_5400_);
lean_inc(v_a_5399_);
lean_dec(v___x_5369_);
v___x_5402_ = lean_box(0);
v_isShared_5403_ = v_isSharedCheck_5407_;
goto v_resetjp_5401_;
}
v_resetjp_5401_:
{
lean_object* v___x_5405_; 
if (v_isShared_5403_ == 0)
{
v___x_5405_ = v___x_5402_;
goto v_reusejp_5404_;
}
else
{
lean_object* v_reuseFailAlloc_5406_; 
v_reuseFailAlloc_5406_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5406_, 0, v_a_5399_);
lean_ctor_set(v_reuseFailAlloc_5406_, 1, v_a_5400_);
v___x_5405_ = v_reuseFailAlloc_5406_;
goto v_reusejp_5404_;
}
v_reusejp_5404_:
{
return v___x_5405_;
}
}
}
}
else
{
lean_dec(v_cfg_5359_);
return v___x_5366_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindBvDecidePush___boxed(lean_object* v_x_5408_, lean_object* v_a_5409_, lean_object* v_a_5410_){
_start:
{
lean_object* v_res_5411_; 
v_res_5411_ = l_Lean_Fmt_fmtGrindBvDecidePush(v_x_5408_, v_a_5409_, v_a_5410_);
lean_dec_ref(v_a_5409_);
return v_res_5411_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1(){
_start:
{
lean_object* v___x_5418_; lean_object* v___x_5419_; lean_object* v___x_5420_; lean_object* v___x_5421_; 
v___x_5418_ = l_Lean_Fmt_fmtAttribute;
v___x_5419_ = ((lean_object*)(l_Lean_Fmt_fmtGrindBvDecidePush___closed__1));
v___x_5420_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___closed__1));
v___x_5421_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindBvDecidePush___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5418_, v___x_5419_, v___x_5420_, v___x_5421_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___boxed(lean_object* v_a_5424_){
_start:
{
lean_object* v_res_5425_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1();
v_res_5425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5425_, 0, _res.v0);
}
return v_res_5425_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Tactics(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Grind_Interactive(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnchor___regBuiltin_Lean_Fmt_fmtGrindAnchor__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemma___regBuiltin_Lean_Fmt_fmtGrindLemma__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindLemmaMin___regBuiltin_Lean_Fmt_fmtGrindLemmaMin__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindErase___regBuiltin_Lean_Fmt_fmtGrindErase__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParam___regBuiltin_Lean_Fmt_fmtGrindParam__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThmNs___regBuiltin_Lean_Fmt_fmtGrindThmNs__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindThm___regBuiltin_Lean_Fmt_fmtGrindThm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterIdent___regBuiltin_Lean_Fmt_fmtGrindFilterIdent__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLt___regBuiltin_Lean_Fmt_fmtGrindFilterGenLt__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenEq___regBuiltin_Lean_Fmt_fmtGrindFilterGenEq__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenNe___regBuiltin_Lean_Fmt_fmtGrindFilterGenNe__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLe___regBuiltin_Lean_Fmt_fmtGrindFilterGenLe__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenLeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenLeAscii__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGt___regBuiltin_Lean_Fmt_fmtGrindFilterGenGt__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGe___regBuiltin_Lean_Fmt_fmtGrindFilterGenGe__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterGenGeAscii___regBuiltin_Lean_Fmt_fmtGrindFilterGenGeAscii__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterParen___regBuiltin_Lean_Fmt_fmtGrindFilterParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterAnd___regBuiltin_Lean_Fmt_fmtGrindFilterAnd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterOr___regBuiltin_Lean_Fmt_fmtGrindFilterOr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilterNot___regBuiltin_Lean_Fmt_fmtGrindFilterNot__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFilter___regBuiltin_Lean_Fmt_fmtGrindFilter__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchor___regBuiltin_Lean_Fmt_fmtGrindRefAnchor__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefAnchordOrd___regBuiltin_Lean_Fmt_fmtGrindRefAnchordOrd__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRefTerm___regBuiltin_Lean_Fmt_fmtGrindRefTerm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindStep___regBuiltin_Lean_Fmt_fmtGrindStep__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq1Indented___regBuiltin_Lean_Fmt_fmtGrindSeq1Indented__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqBracketed___regBuiltin_Lean_Fmt_fmtGrindSeqBracketed__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeq___regBuiltin_Lean_Fmt_fmtGrindSeq__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowAsserted___regBuiltin_Lean_Fmt_fmtGrindShowAsserted__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTrue___regBuiltin_Lean_Fmt_fmtGrindShowTrue__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowFalse___regBuiltin_Lean_Fmt_fmtGrindShowFalse__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowEqcs___regBuiltin_Lean_Fmt_fmtGrindShowEqcs__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowCases___regBuiltin_Lean_Fmt_fmtGrindShowCases__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowState___regBuiltin_Lean_Fmt_fmtGrindShowState__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCasesTrace___regBuiltin_Lean_Fmt_fmtGrindCasesTrace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindShowTerm___regBuiltin_Lean_Fmt_fmtGrindShowTerm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTacticCases___regBuiltin_Lean_Fmt_fmtGrindTacticCases__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindWithAnnotateState___regBuiltin_Lean_Fmt_fmtGrindWithAnnotateState__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFail___regBuiltin_Lean_Fmt_fmtGrindFail__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRenameI___regBuiltin_Lean_Fmt_fmtGrindRenameI__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindApply___regBuiltin_Lean_Fmt_fmtGrindApply__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInternalize___regBuiltin_Lean_Fmt_fmtGrindInternalize__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindExact___regBuiltin_Lean_Fmt_fmtGrindExact__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindInstantiate___regBuiltin_Lean_Fmt_fmtGrindInstantiate__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindUse___regBuiltin_Lean_Fmt_fmtGrindUse__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinish___regBuiltin_Lean_Fmt_fmtGrindFinish__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFinishTrace___regBuiltin_Lean_Fmt_fmtGrindFinishTrace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHave___regBuiltin_Lean_Fmt_fmtGrindHave__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindHaveSilent___regBuiltin_Lean_Fmt_fmtGrindHaveSilent__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNestedTacticCore___regBuiltin_Lean_Fmt_fmtGrindNestedTacticCore__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAllGoals___regBuiltin_Lean_Fmt_fmtGrindAllGoals__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindCase___regBuiltin_Lean_Fmt_fmtGrindCase__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindAnyGoals___regBuiltin_Lean_Fmt_fmtGrindAnyGoals__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFocus___regBuiltin_Lean_Fmt_fmtGrindFocus__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFailIfSuccess___regBuiltin_Lean_Fmt_fmtGrindFailIfSuccess__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindTry___regBuiltin_Lean_Fmt_fmtGrindTry__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRepeat___regBuiltin_Lean_Fmt_fmtGrindRepeat__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindNext___regBuiltin_Lean_Fmt_fmtGrindNext__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDot___regBuiltin_Lean_Fmt_fmtGrindDot__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtGrindSeqFocus = _init_l_Lean_Fmt_fmtGrindSeqFocus();
lean_mark_persistent(l_Lean_Fmt_fmtGrindSeqFocus);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSeqFocus___regBuiltin_Lean_Fmt_fmtGrindSeqFocus__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindFirst___regBuiltin_Lean_Fmt_fmtGrindFirst__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindParen___regBuiltin_Lean_Fmt_fmtGrindParen__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetOption___regBuiltin_Lean_Fmt_fmtGrindSetOption__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSetConfig___regBuiltin_Lean_Fmt_fmtGrindSetConfig__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntro___regBuiltin_Lean_Fmt_fmtGrindSymIntro__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntroLight___regBuiltin_Lean_Fmt_fmtGrindSymIntroLight__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntros___regBuiltin_Lean_Fmt_fmtGrindSymIntros__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSymIntrosLight___regBuiltin_Lean_Fmt_fmtGrindSymIntrosLight__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindSimp___regBuiltin_Lean_Fmt_fmtGrindSimp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindDSimp___regBuiltin_Lean_Fmt_fmtGrindDSimp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindRw___regBuiltin_Lean_Fmt_fmtGrindRw__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvNormalize___regBuiltin_Lean_Fmt_fmtGrindBvNormalize__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecide___regBuiltin_Lean_Fmt_fmtGrindBvDecide__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvTrace___regBuiltin_Lean_Fmt_fmtGrindBvTrace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvCheck___regBuiltin_Lean_Fmt_fmtGrindBvCheck__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Interactive_0__Lean_Fmt_fmtGrindBvDecidePush___regBuiltin_Lean_Fmt_fmtGrindBvDecidePush__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Grind_Interactive(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Attr(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Grind_Interactive(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Grind_Interactive(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Init_Tactics(uint8_t builtin);
lean_object* initialize_Init_Grind_Interactive(uint8_t builtin);
lean_object* initialize_Init_Grind_Attr(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Grind_Interactive(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Init_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Interactive(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Grind_Interactive(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Grind_Interactive(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Grind_Interactive(builtin);
}
#ifdef __cplusplus
}
#endif
